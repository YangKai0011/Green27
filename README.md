# Random repair trees and the least size of a set with no unique sums

**Jianfeng Hou and Kai Yang**

[Manuscript (TeX)](RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex) · [Lean project (ZIP)](Green27_Merged_Lean_Verification.zip?raw=1) · [Theorem index](output/Green27_Merged_Index.tsv) · [Combined statement](output/Merged.lean) · [Audit output](formal/merged_check/FullAudit.build)

## Lean formalization for the 13-section manuscript

The current formalization covers the prime-field bounds, the random repair tree theorem, and the growth and sharpness results at the logarithmic difference threshold. The manuscript and theorem index above use the same 13-section numbering.

For an odd prime $p$, write $m(p)$ for the least size of a set of at least two elements of $\mathbb F_p$ in which each sum has at least two unordered representations, allowing repeated summands. The prime-field result is $m(p)\asymp(\log p)^2$. For the prior result and the extension to nontrivial finite abelian groups of odd order, see [Zecheng Li's paper](https://doi.org/10.5281/zenodo.25440649) and [Lean project](https://github.com/lang1lang1/Green-Problem-27).

The declaration `Green27.Repair.Merged.headlines` in [Merged.lean](output/Merged.lean) collects the following results.

| Manuscript | Lean declaration | Proof entry |
| --- | --- | --- |
| Theorem 1.1, prime-field estimate | `Green27.Repair.Rectangle.Exact.prime_field` | [Rectangle](output/Green27Rectangle.lean) |
| Theorem 1.2, one subset for all signed lengths | `Green27.Repair.Merged.theorem12` | [Combined profile](output/Merged.lean) and [threshold transfer](output/CriticalJoint.lean) |
| Theorem 1.3, both sharpness assertions | `Green27.Repair.Boundary.theorem13` | [Sharpness](output/Boundary.lean) and [arbitrary diverging factors](output/Arbitrary.lean) |
| Theorem 6.2, random repair trees | `Green27.Repair.repair_tree` | [Proof](output/Green27RepairAudit.lean) and [expanded statement](formal/LatestEndpoints.lean) |

Under the repeated-pair density hypothesis, Theorem 1.2 uses $R(A)\log n\le K\sqrt n$. The subset is chosen before the length $h$. The sharpness construction in Theorem 1.3 works for every function tending to infinity, with one sequence of examples for all fixed relative densities. [CriticalPartition.lean](output/CriticalPartition.lean) treats fine covers and ranks. [CriticalConsequences.lean](output/CriticalConsequences.lean), [Details.lean](output/Details.lean), [Lifted.lean](output/Lifted.lean) and [ReductionMod.lean](output/ReductionMod.lean) give further consequences. Corollary 12.3 retains a fixed power saving for maps with local errors.

## Reproducing the checks

Install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.32.0-rc1 and [Mathlib commit 1082fe00](https://github.com/leanprover-community/mathlib4/commit/1082fe00c1d9aef84df818af79102460ba04ff85). From the repository root or the extracted Lean project, run

~~~sh
lake exe cache get
lake build
~~~

For a clean, separate rebuild and kernel replay of all 22 modules, use Python 3.10 or later and the matching `leanchecker` executable. The verifier works with the installed Mathlib dependencies and does not reuse project proof objects.

~~~sh
lake env python -B formal/verify_merged.py
~~~

The [verification script](formal/verify_merged.py) accepts `--lean PATH_TO_LEAN`, `--packages PATH_TO_LAKE_PACKAGES` and `--jobs 2` for independent modules. To check only the stored evidence and source digests without running Lean, use

~~~sh
python -B formal/verify_merged.py --records-only
~~~

From the repository root, you can also compare the 41 numbered TeX environments with the archived fingerprints after normalizing whitespace.

~~~sh
python -B formal/verify_merged.py --records-only --paper "RANDOM REPAIR TREES AND THE LEAST SIZE OF A SET WITH NO UNIQUE SUMS.tex"
~~~

This checks the text of the statements. The correspondence between a mathematical statement and its Lean formulation requires mathematical review.

## Reading the evidence

[FullAudit.lean](formal/FullAudit.lean) checks the proof dependencies of the main results and audits the mathematical modules for unsafe declarations, local axioms and unexpected axiom dependencies. In particular it checks that the critical growth argument does not rely on the earlier power-saving transfer. The [index](output/Green27_Merged_Index.tsv) covers 37 numbered mathematical results, Remark 7.2, the Section 9 construction and the unnumbered finite-group reduction. It uses theorem numbers and TeX labels so that references survive reflow. Some rows give explicit quantitative versions or components of an argument. The formal proofs can differ from the printed proofs.

The [evidence archive](formal/merged_check/evidence.zip) contains build output, replay logs and file digests for each module. The [module list](formal/merged_check/modules.json) records the source layout. Individual earlier modules and review files retain the comments and numbering of their own stage. The current entry points are `Merged.lean` and `FullAudit.lean`.

## Earlier 12-section project

[Earlier TeX source](https://github.com/YangKai0011/Green27/blob/3cfc28fb221dfbfcb159670760c4f24614634917/RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex) · [Previous Lean archive](Green27_Whole_Lean.zip?raw=1) · [Previous statement index](output/Green27_Whole_Index.tsv) · [Previous review](output/Green27_Whole_Report_zh.md)

The previous index covers 30 numbered results and the Section 9 upper bound. Its line numbers refer to the [earlier snapshot](https://github.com/YangKai0011/Green27/blob/ec5c1b5394f4325cdf3154f29db090118c8fd855/RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex). The legacy scripts check the 12-section manuscript. To reproduce those checks, run `lake env python -B formal/verify_complete.py` from [the matching checkout](https://github.com/YangKai0011/Green27/tree/3cfc28fb221dfbfcb159670760c4f24614634917).

## Earlier prime-field version

[Earlier manuscript (PDF)](Green27_resolution.pdf) · [Earlier LaTeX source](Green27_resolution.tex) · [Standalone proof](Green27Complete.lean) · [Explicit theorem statements](Green27/FinalStatement.lean)

The original standalone and modular proofs remain available through the explicit targets below. Use separate Lean sessions for the old and new sources because the two versions define some of the same names.

~~~sh
lake build Green27Complete
lake build Green27
lake build Green27.FinalAudit
lake env leanchecker --verbose Green27.FinalStatement
~~~

| Part | Source entry points |
| --- | --- |
| Definitions and bounds for small sets | [Basic](Green27/Basic.lean), [Endpoint](Green27/Endpoint.lean) |
| Completion and two-summand representations | [SparseGreedy](Green27/SparseGreedy.lean), [SparseRound](Green27/SparseRound.lean), [Proposition31](Green27/Proposition31.lean), [Extension41](Green27/Extension41.lean) |
| Table reduction and spreading | [TableStage](Green27/TableStage.lean), [WalkSize](Green27/WalkSize.lean), [WalkBound](Green27/WalkBound.lean) |
| Repair trees and intersections | [WalkTree](Green27/WalkTree.lean), [WalkGood](Green27/WalkGood.lean), [WeightApply](Green27/WeightApply.lean) |
| Phase estimation and counting | [ObservePoint](Green27/ObservePoint.lean), [ObserveVariance](Green27/ObserveVariance.lean), [CountBox](Green27/CountBox.lean) |
| Main theorem | [CountClose](Green27/CountClose.lean), [FinalStatement](Green27/FinalStatement.lean) |

[BlockDecay](Green27/BlockDecay.lean) and [OmittedDiagonal](OmittedDiagonal.lean) are supplementary results outside the dependency chain of the main theorem.
