"""Finite checks for SJT reducibility does not imply LR reducibility.

Python 3.10+, standard library. Run with assertions enabled.
No halting oracle is simulated. The concrete machines below have an exact
finite decision procedure. No finite experiment verifies the limiting tree.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O, so that the checks are executed.")


def histories():
    """All increasing convergence profiles on four named coordinates.
    Values on first appearance are all distinct (maximal multiplicity).
    None of the later steps can change the value on the continuing trial.
    """
    count = charged_boundaries = 0
    for n in (1, 2, 4, 8):
        masks = [subset for a in range(min(4, n//2)+1)
                 for subset in combinations(range(4), a)]
        for start in product(range(n+1), repeat=4):
            # n is the sentinel for never active.
            profile = [{q for q in range(4) if start[q] <= j} for j in range(n)]
            newly = [p - (profile[j-1] if j else set()) for j, p in enumerate(profile)]
            for tight in masks:
                lose = {j for j, d in enumerate(newly) if d.intersection(tight)}
                assert len(lose) <= len(tight) and 2*len(lose) <= n
                charged_boundaries += 2*len(lose) == n
                for r in (1, 2):
                    k = 2*r + 1
                    values = [set() for q in start]
                    for j, p in enumerate(profile):
                        if j not in lose:
                            for q in p:
                                for t in range(1, k):
                                    values[q].add((start[q], t if q in newly[j] else 0))
                    for q in profile[-1]:
                        values[q].add((start[q], 0))
                    for q, vs in enumerate(values):
                        assert len(vs) <= (1 if q in tight else k)
                        assert len(vs) == (0 if start[q] == n else 1 if start[q] in lose else k)
                    count += 1
    assert charged_boundaries > 0
    print("Increasing histories, tight sets and split sizes checked:", count)
    print("Histories and tight sets with exactly half the steps discarded:", charged_boundaries)


def wt(s):
    return sum((F(1, 2**m) for m, _ in s), F(0))


def code(s):
    return ''.join('1'*m+'0'+'1'*z+'0' for m, z in s)


def decide(rule, x, a):
    """The machine reads j+1 spine records of exponent 3 and the jth
    parameter record. It can require parity agreement on that record.
    An optional trailing test reads an extra record (5,0).
    All witnesses used here respect strict inequalities.
    """
    j, parity, tail = rule
    # The test suite decides only on trials with local allowance <= 1/8.
    # A missing spine record of exponent 3 exhausts that entire allowance.
    assert 0 < x[1] <= F(1, 8)
    sx, bx = x
    sa, ba = a
    if len(sx) <= j or any(m != 3 for m, _ in sx[:j+1]):
        return None, x, a
    z = sx[j][1]
    extra = ()
    if tail:
        if len(sx) > j+1:
            if sx[j+1] != (5, 0):
                return None, x, a
        else:
            extra = ((5, 0),)
    if wt(extra) >= bx:
        return None, x, a
    target = (6, z % 2 if parity else 0)
    # The parameter test below requires the first j records to have
    # exponent 6 and labels in {0,1}, and the next to equal target.
    if any(m != 6 or v not in (0, 1) for m, v in sa[:j]):
        return None, x, a
    pad = ()
    if len(sa) <= j:
        pad = ((6, 0),)*(j-len(sa))+(target,)
    elif sa[j] != target:
        return None, x, a
    if wt(pad) >= ba:
        return None, x, a
    return (j, z, target[1]), (sx+extra, bx-wt(extra)), (sa+pad, ba-wt(pad))


def concrete():
    """A split with two tight queries, changes to a common parameter,
    and later appearances after a previous negative answer on the spine.
    """
    rules = [(0, True, False), (1, False, False), (2, True, False),
             (3, False, True), (1, True, False)]
    tight = {1, 3}
    n, k, delta = 4, 3, F(1,8)
    params = ((), F(1))
    seen = set()
    spine = ()
    sides, marks, lost = [], [[], []], []
    trials = 0
    for j in range(n):
        buckets = {}
        for z in range((k-1)*2**len(rules)+1):
            x = (spine+((3,z),), delta)
            ans = {}
            for q, rule in enumerate(rules):
                v, x, params = decide(rule, x, params)
                if v is not None:
                    ans[q] = v
            p = frozenset(ans)
            assert seen <= p
            buckets.setdefault(p, []).append((x, ans))
            trials += 1
        p = next(p for p in buckets if len(buckets[p]) >= k)
        chosen = buckets[p][:k]
        if tight & (p-seen):
            lost.append(j)
        else:
            for i, alt in enumerate(chosen[1:]):
                sides.append(alt)
                marks[i].append(alt[0][0][:j+1])
        seen = p
        last = chosen[0]
        spine = last[0][0]
        assert wt(spine) < 2*(j+1)*delta
    assert lost == [1,3]
    assert params[0] == ((6,0),)*4
    leaves = sides+[last]
    for ((sx, bx), ans) in leaves:
        assert 0 < bx and wt(sx)+bx <= 1
        for q, rule in enumerate(rules):
            value, xnew, anew = decide(rule, (sx, bx), params)
            assert (value, xnew, anew) == (ans.get(q), (sx, bx), params)
    for t, u in permutations([code(s[0][0]) for s in leaves], 2):
        assert not t.startswith(u)
    for same_color in marks:
        assert sum((F(1, 2**m[-1][0]) for m in same_color), F(0)) >= F(1,4)
        for m in same_color:
            assert sum(code(x[0]).startswith(code(m)) for x, _ in leaves) == 1
    nums = [len({a[q] for _, a in leaves if q in a}) for q in range(len(rules))]
    assert nums == [3,1,3,1,1]
    # Dropping the first local cap admits a second answer to tight query 1.
    (sx, bx), a = sides[0]
    assert 1 not in a and bx == delta and wt(sx)+delta < 1
    bad_x = (sx+((3,99),), delta)
    unexpected = decide(rules[1], bad_x, params)[0]
    assert unexpected is not None and unexpected != last[1][1]
    print("Finite machines, labels tried:", trials, " retained leaves:", len(leaves))
    print("Distinct output counts:", nums, " (tight coordinates 1 and 3)")
    print("Negative control: removing an early side cap breaks the singleton bound.")


def accounting():
    def m(l):
        return sum(factorial(l)//factorial(l-j) for j in range(1,l+1))
    for l in range(1, 9):
        assert m(l) == sum(1 for a in range(1,l+1) for _ in permutations(range(l),a))
        for k in (3, 5, 17):
            for w in (m(l), k*m(l)-1, k*m(l), k*m(l)+1):
                assert m(l)*(1 if w < k*m(l) else k) <= w
    # A query discarded at the provisional cutoff must be rescheduled.
    sizes = [1, 3, 7, 9, 15]
    for g in range(1, 5000):
        stages = [j for j,(l,lp) in enumerate(zip(sizes,sizes[1:])) if m(l)<=g<m(lp)]
        assert len(stages) == 1
    print("Ordered tuples through size 8, width boundaries and 4999 cutoff tests passed.")


def probability():
    cases = 0
    for s, j, n in product(range(12), range(5), (1, 2, 4, 8, 16)):
        b = F(1, 2**j)
        r = int(4*(s+2)/b)
        d = b/(2*n)
        for c in range(n//2+1):
            marks = (n-c)*r
            assert marks*d >= s+2
            den = d.denominator
            assert d.numerator == 1
            assert (den-1)**marks * 2**(s+2) <= den**marks
            cases += 1
    # Exact finite block model, count all bit patterns and all hit tails.
    patterns = 0
    for ms in ((1,2,3,4), (2,2,2,2), (3,3,3,3,3)):
        n = sum(ms)
        counts = Counter()
        for w in range(1 << n):
            rest, hits = w, 0
            for m in ms:
                hits += rest % (1 << m) == 0
                rest >>= m
            assert rest == 0
            counts[hits] += 1
        patterns += 1 << n
        assert counts[0] == prod(2**m-1 for m in ms)
        assert sum(t*c for t, c in counts.items()) <= 1 << n
        for d in range(4):
            assert sum(c for t, c in counts.items() if t >= 2**d)*2**d <= 1 << n
    print("Exact two-color miss estimates checked per color:", cases)
    print("Disjoint block patterns checked for misses and hit thresholds:", patterns)


if __name__ == "__main__":
    histories()
    concrete()
    accounting()
    probability()
    print("Finite checks passed.")
