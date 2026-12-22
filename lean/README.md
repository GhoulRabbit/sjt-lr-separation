# The perfect-class construction in Lean

The main theorem is [SJT.perfect_class](SJT.lean). Given any program whose finite positive answers persist under extension, and any sequence of partial numerical functions, it constructs a common slow order, successive frontiers, one table of lists, and a nonempty compact perfect class in record space. The theorem proves the shared-list property, two families of open tests with the required measure bounds, dense capture of prescribed tapes, continuous data coding, and the existence of a captured tape passing any prescribed countable list of tests.

## Quantifiers in the program specification

* A program can ask about tuples of any positive finite arity. Its output on streams is defined by the existence of a finite witness. The index is supplied to the program independently of the tuple.
* The sequence of partial functions need not be a listing of orders. Every listed function that is a positive nondecreasing order eventually dominates the constructed bound. The cardinal bounds hold for the common table before choosing the tuple or external order. For each fixed tuple of distinct paths and each permitted bound, changing finitely many lists suffices. These changes need not be uniform.
* A tape has one disjoint block of independent fair bits per record prefix. In the file, exponent m encodes m+1. Word [] has an unused dummy block. For any tape outside some component of the tree test, a dense Gδ set of paths captures it in every component of their own tests. The selector is defined even on tapes failing the tree test. For any two tapes, equality of the resulting paths implies equality of the encoded data.
* The positions other than the head share one refinement throughout all trials. The local cap is relaxed only on the continuing stem. Negative decisions on the retained side branches remain valid. Positive rational residual budgets are allowed. The expansion rounds its input down to a power of two and uses the same dyadic charges as the paper.

## Guide to the proof

| Part of the paper | Main declarations and files |
| --- | --- |
| Profiles and finite decisions | [SJTCounting](SJTCounting.lean), [SJTProfiles](SJTProfiles.lean), [SJTRecords](SJTRecords.lean) |
| From a row to a complete expansion | [SJTRows](SJTRows.lean), [SJTSpine](SJTSpine.lean), [SJTLeaves](SJTLeaves.lean), [bounded_expansion](SJTExpansion.lean) |
| Query bands and joint estimates | [uniform_band](SJTBands.lean), [expansion_with_tests](SJTRealizations.lean) |
| Ordered tuples and the actual queue transition | [SJTQueries](SJTQueries.lean), [SJTQueues](SJTQueues.lean), [step_exists](SJTStep.lean) |
| Slow order, cutoff and one table for all tuples | [slow_order](SJTOrder.lean), [single_table](SJTCutoff.lean), [Forest.common_lists](SJTGlobal.lean) |
| Iteration, limits and perfectness | [SJTForest](SJTForest.lean), [SJTCylinders](SJTCylinders.lean), [SJTPaths](SJTPaths.lean), [SJTPerfect](SJTPerfect.lean) |
| Independent blocks and open tests | [SJTBlocks](SJTBlocks.lean), [SJTTests](SJTTests.lean), [SJTMeasure](SJTMeasure.lean), [SJTCapture](SJTCapture.lean) |
| Encoding and recovery, including fallback | [SJTCode](SJTCode.lean), [perfect_class](SJT.lean) |

## Scope

The code works with the finite-word model of computation. Its choices are classical. The step from finite witnesses to searches using the halting set, the implementation with a universal oracle machine, binary encodings, the effective openness of the tests, and the reduction and independence results in Section 5 use the arguments in the [paper](../paper.pdf). In particular the formal statement of a test asserts openness and a measure bound. It contains no oracle index. The result is a partial formalization of the paper.

## Reproduction

Use Lean 4.19.0 and the exact mathlib revision in [lakefile.toml](lakefile.toml). With elan, Lake and Python 3.10 or later available, run these commands in this directory.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report rerun.txt
```

The verifier rebuilds all 25 local modules in an empty object directory and treats warnings as errors. It checks 168 named theorems using `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) includes the SHA-256 of each Lean source. The separate Python checks in the parent directory can run without Lean.
