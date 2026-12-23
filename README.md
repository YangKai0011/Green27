# Green 27 · Sets with no unique sums

[Manuscript (PDF)](Green27_resolution.pdf) · [LaTeX source](Green27_resolution.tex) · [Standalone proof](Green27Complete.lean) · [Explicit theorem statements](Green27/FinalStatement.lean)

For an odd prime $p$, consider sets $A\subseteq\mathbb{F}_p$ of cardinality at least two. For every $a,b\in A$ there must be $u,v\in A$ with $a+b=u+v$ and $\{a,b\}\ne\{u,v\}$ as unordered pairs with multiplicity. Diagonal pairs are included. Let $m(p)$ be the minimum cardinality of such a set. The Lean development proves that there are absolute constants $c,C>0$ such that, for every odd prime $p$,

$$
c(\log p)^2 \le m(p) \le C(\log p)^2.
$$

The logarithm is natural. For the same order of growth and a generalization to finite abelian groups of odd order, see [Zecheng Li's paper](https://doi.org/10.5281/zenodo.25440649) and [Lean project](https://github.com/lang1lang1/Green-Problem-27).

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and run the following commands from the repository root. The toolchain is Lean 4.32.0-rc1 and mathlib is pinned to [1082fe00](https://github.com/leanprover-community/mathlib4/commit/1082fe00c1d9aef84df818af79102460ba04ff85).

```sh
lake exe cache get
lake build
lake env leanchecker --verbose Green27Complete
```

The default target is [Green27Complete.lean](Green27Complete.lean). It imports only mathlib and contains the complete proof. The closing declarations report the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Statement |
| --- | --- |
| `Green27.Checked.lower` | A uniform lower bound for every admissible set, with the repair condition expanded. |
| `Green27.Checked.allPrimes` | The lower bound and the existence of a set meeting the upper bound, for each odd prime. |
| `Green27.Checked.minimum` | Both bounds for the minimum, with its definition expanded. |

## Modular development

For work on individual arguments, build the modular entry point and audit separately.

```sh
lake build Green27
lake build Green27.FinalAudit
lake env leanchecker --verbose Green27.FinalStatement
```

[Green27.lean](Green27.lean) imports the modular proof. [FinalAudit.lean](Green27/FinalAudit.lean) inspects the project declarations, axioms and target types. It is separate from the mathematical proof. The standalone and modular versions define the same names. Import only one of the two versions in a Lean file.

| Part | Source entry points |
| --- | --- |
| Definitions and bounds for small sets | [Basic](Green27/Basic.lean), [Endpoint](Green27/Endpoint.lean) |
| Completion and two-summand representations | [SparseGreedy](Green27/SparseGreedy.lean), [SparseRound](Green27/SparseRound.lean), [Proposition31](Green27/Proposition31.lean), [Extension41](Green27/Extension41.lean) |
| Table reduction and spreading | [TableStage](Green27/TableStage.lean), [WalkSize](Green27/WalkSize.lean), [WalkBound](Green27/WalkBound.lean) |
| Repair trees and intersections | [WalkTree](Green27/WalkTree.lean), [WalkGood](Green27/WalkGood.lean), [WeightApply](Green27/WeightApply.lean) |
| Phase estimation and counting | [ObservePoint](Green27/ObservePoint.lean), [ObserveVariance](Green27/ObserveVariance.lean), [CountBox](Green27/CountBox.lean) |
| Main theorem | [CountClose](Green27/CountClose.lean), [FinalStatement](Green27/FinalStatement.lean) |

The manuscript and Lean proof have the same prime-field conclusion. In Section 8 the Lean proof uses a finite five-point observation law and counting argument in place of the Gaussian calculation in the manuscript.

[BlockDecay](Green27/BlockDecay.lean) and [OmittedDiagonal](OmittedDiagonal.lean) are supplementary results outside the dependency chain of the main theorem.
