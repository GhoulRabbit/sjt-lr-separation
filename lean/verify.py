"""Recompile the local Lean sources and audit the named theorems."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report", type=Path, default=Path("verification.txt"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    sources = {p.stem: p for p in sorted(root.glob("*.lean"))}
    if not sources:
        raise RuntimeError("No Lean sources found")
    dependencies = {}
    for name, path in sources.items():
        imports = re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf-8"), re.M)
        dependencies[name] = set(imports).intersection(sources)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    search = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    external = [p for p in search if p != root and not p.is_relative_to(root / ".lake" / "build")
                and not any((p / (module + ".olean")).exists() for module in sources)]
    if not any((p / "Mathlib").is_dir() for p in external):
        parser.error("Run with lake env, or put the pinned mathlib build on LEAN_PATH.")
    checked = {}
    with tempfile.TemporaryDirectory(prefix="sjt-lean-") as tmp:
        environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *external])))

        def compile_one(name):
            path = sources[name]
            cmd = [args.lean, "-j", "3", "-DwarningAsError=true", "-o", str(Path(tmp) / (name + ".olean")), str(path)]
            proc = subprocess.run(cmd, cwd=root, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                raise RuntimeError(name + "\n" + proc.stdout)
            audits = []
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
                used = {a.strip() for a in axioms.split(",") if a.strip()}
                if not used.issubset(allowed):
                    raise RuntimeError(theorem + " uses " + str(used - allowed))
                audits.append(theorem + " [" + ", ".join(sorted(used)) + "]")
            audits.extend(t + " []" for t in re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout))
            if len(audits) != len(re.findall(r"^#print axioms\s", path.read_text(encoding="utf-8"), re.M)) or not audits:
                raise RuntimeError("Missing axiom audit for " + name + "\n" + proc.stdout)
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            return [path.name + "  SHA-256 " + digest, *("  " + a for a in audits)]

        pending = set(sources)
        running = {}
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            while pending or running:
                for name in sorted(pending.copy()):
                    if dependencies[name] <= checked.keys():
                        running[pool.submit(compile_one, name)] = name
                        pending.remove(name)
                if not running:
                    raise RuntimeError("Cyclic local imports " + str(pending))
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    name = running.pop(future)
                    checked[name] = future.result()
                    print("Verified " + name, flush=True)

    report = [version, "All local modules rebuilt in an empty object directory.",
              "Dependency and toolchain pins are in lakefile.toml and lean-toolchain.",
              "Compiler option: -DwarningAsError=true", ""]
    for name in sorted(checked):
        report.extend(checked[name])
    report.extend(["", f"{len(checked)} local modules passed.", "Exit status 0."])
    args.report.write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
