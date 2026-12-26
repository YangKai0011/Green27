# Random repair trees and the least size of a set with no unique sums

**Jianfeng Hou and Kai Yang**

[Latest LaTeX source](RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex) · [Download the Lean verification project](Green27_Whole_Lean.zip?raw=1) · [Theorem index](output/Green27_Whole_Index_zh.md) · [Verification report](output/Green27_Whole_Report_zh.md)

For every odd prime $p$, let $m(p)$ be the smallest cardinality of a set $A\subseteq\mathbb F_p$ with at least two elements such that each sum has two distinct representations as an unordered pair with multiplicity. Diagonal sums are included. The manuscript proves

$$
c(\log p)^2 \le m(p) \le C(\log p)^2
$$

for positive absolute constants $c,C$. It also develops a weighted repair tree theorem for approximate phase relations and applies it to repeated sums in abelian groups.

## Manuscript versions

The LaTeX file above is the latest author revision. The Lean archive, recorded checks and source line numbers in the index refer to the [earlier manuscript](https://github.com/YangKai0011/Green27/blob/ec5c1b5394f4325cdf3154f29db090118c8fd855/RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex). The verification scripts check the revised source and the archived version separately. The Lean sources and recorded proof results are unchanged.

## Proofs and checks

| Source | Where to start |
| --- | --- |
| [Prime-field bounds and repair trees](output/Green27RepairAudit.lean) | `Green27.Repair.repair_tree` |
| [Repeated sums and Freiman applications](output/Green27NewChapters.lean) | `Green27.Repair.Selected.repeated_growth` |
| [Sparse violations and examples](output/Green27Remaining.lean) | `Green27.Repair.Robust.robust_packing` and `Green27.Repair.Robust.Coding.integer_lifts` |
| [Rectangle criterion and the revised lower bound](output/Green27Rectangle.lean) | `Green27.Repair.Rectangle.criterion` and `Green27.Repair.Rectangle.Exact.prime_field` |

The [whole-paper audit](formal/WholeReview.lean) checks that the revised lower bound uses the rectangle criterion and the repair tree theorem. The [index](output/Green27_Whole_Index.tsv) links the manuscript’s 30 numbered results and the Section 9 upper bound to Lean declarations. The correspondence between prose and formal statements requires mathematical review. Earlier scope comments in individual modules describe their own stage of the proof.

## Reproduce the verification

The toolchain is Lean 4.32.0-rc1 with [Mathlib at 1082fe00](https://github.com/leanprover-community/mathlib4/commit/1082fe00c1d9aef84df818af79102460ba04ff85). From the repository root or the extracted project, install [elan](https://github.com/leanprover/elan) and run

```sh
lake exe cache get
lake build
```

For a separate source build and kernel replay of the four mathematics modules and the four review files, run

```sh
lake env python -B formal/verify_complete.py
```

Use Python 3.10 or later. The verifier also accepts `--lean PATH_TO_LEAN` and `--packages PATH_TO_LAKE_PACKAGES`. See [the clean run](formal/whole_check/clean.log) and [the additional alignment proof](formal/ProofAlignment.lean). The published project preserves the verified Lean sources and logs. Local machine paths have been removed from the public scripts and metadata.

For the same prime-field order of magnitude and a generalization to finite abelian groups of odd order, see [Zecheng Li's paper](https://doi.org/10.5281/zenodo.25440649) and [Lean project](https://github.com/lang1lang1/Green-Problem-27).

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
