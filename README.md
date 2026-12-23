# Oracle complexity in Lean 4

This project accompanies [*Optimal Oracle Complexity across All Dimensions with Quadratic Work per Iteration*](https://arxiv.org/abs/2612.37288) by Mark Obozov and Alexander Gasnikov. Lean verifies matching deterministic upper bounds and randomized lower bounds for the five query profiles in Table 1, allowing unrestricted computation between oracle calls.

## Measurable query algorithms

The [measurability guide](MEASURABILITY.md) covers the verification added after Appendix I. A strategy reads the tape and the previous replies. Its next query or final answer is jointly measurable in both arguments. All five rates hold on the [history model](Feasibility/HistoryModel.lean), which counts calls on successful and unsuccessful runs. The infimum ranges over the full fixed-oracle classes specified in [HistorySep](Feasibility/HistorySep.lean), [HistoryLip](Feasibility/HistoryLip.lean) and [HistorySmooth](Feasibility/HistorySmooth.lean).

The deterministic upper bounds use a measurable approximate center. On any jointly measurable family of oracle replies, the realized queries, outputs and counts are measurable in the input parameter. This proof allows unrestricted arithmetic between calls.

## Arithmetic results added after the preprint

Lean verifies a worst-case $O(n^2)$ arithmetic charge per internal iteration for the scheduled controller in an exact-real block model. The [cost model](ARITHMETIC.md#cost-model) assumes a dimension-independent price coefficient for block products of order $s^{12/5}$ and excludes work inside the oracle. Lean checks the inverse reduction and schedule. The fast multiplication algorithm itself is an external input.

**Deterministic high precision.** [HighPrecision.lean](Feasibility/HighPrecision.lean) proves the lower bound related to Jiang–Lee–Song–Wong for the explicit scalar machine in this project. Write $\ell=\log(R/\varepsilon)$ and $\kappa=nR/\varepsilon$. For sufficiently large $n$ and $\ell\ge n$, a correct terminating machine has a fixed ball and a fixed separation oracle requiring $T+nQ=\Omega(n^3\log\kappa)$. With a uniform cap $Q\le A n\log\kappa$, one hard run satisfies $Q>0$, $T=\Omega(n^3\log\kappa)$ and $T/Q=\Omega(n^2)$. The constants are uniform over machine code and initial advice for fixed library bounds. [MeasureReplay.lean](Feasibility/MeasureReplay.lean) proves both conclusions with a Borel hard oracle even when the machine guarantees apply only to Borel oracles.

[The high-precision proof guide](HIGH_PRECISION.md) explains the word model, the geometry, and the projected grid count. The machine theorems derive all these estimates, including the [HardBlocks premise in the generic replay argument](HIGH_PRECISION.md#where-the-proof-obtains-hardblocks). This is the deterministic high-precision part of the conjecture in the stated model. The randomized case and the full intermediate-precision lower bound remain open in this project. Lean also verifies the low-precision counterexample to a uniform cubic bound over all diverging ratios.

[Read the arithmetic proof guide](ARITHMETIC.md) · [Review the remaining tasks](PROOF_MAP.md#remaining-formalization-tasks)

## Companion technical report

[**Oracle Query Complexity across Dimensions in Lean**](paper/companion.pdf) · 15 pages · [LaTeX sources and build instructions](paper/README.md)

The report explains the original query proofs. Its scope predates the measurable history model and the subsequent arithmetic results. Its Theorem 1.1 states the five pairs of query bounds. Section 9 maps each pair to the Lean declarations. The table below links to their source files.

## Proofs by result

| Result | Lean source |
| --- | --- |
| Measurable decision trees with legal queries and exact counts | [MeasurableQuery.lean](Feasibility/MeasurableQuery.lean) |
| Measurable minimax rates on explicit oracle classes | [HistorySep.lean](Feasibility/HistorySep.lean), [HistoryLip.lean](Feasibility/HistoryLip.lean), [HistorySmooth.lean](Feasibility/HistorySmooth.lean) |
| Deterministic upper bounds with legal queries and exact query counts | [QueryTheorem.lean](Feasibility/QueryTheorem.lean) |
| Lower bounds for randomized algorithms | [Theorem24.lean](Feasibility/Theorem24.lean) |
| Two-sided bounds in the original minimax families | [Minimax.lean](Feasibility/Minimax.lean) |
| Inexact smooth oracles and a sufficient tolerance | [FreeInexact.lean](Feasibility/FreeInexact.lean) |
| Exact function values | [FreeValues.lean](Feasibility/FreeValues.lean) and [FreeValuesStrong.lean](Feasibility/FreeValuesStrong.lean) |
| Stochastic batches | [FreeBatchStream.lean](Feasibility/FreeBatchStream.lean) |
| A lower bound for fixed ball oracles with complete halfspace replies | [ScalarBox.lean](Feasibility/ScalarBox.lean) |
| Online controller, inverse schedule and per-edit charge | [ControllerCost.lean](Feasibility/ControllerCost.lean) and [CostDispatch.lean](Feasibility/CostDispatch.lean) |
| Combined cost in the original dimension | [EfficientIteration.lean](Feasibility/EfficientIteration.lean) |
| Five scheduled upper bounds | [Solver declarations](ARITHMETIC.md#scheduled-solvers) |
| Centroid depth, volume survival and fixed-map replay | [SurvivorRun.lean](Feasibility/SurvivorRun.lean) and [SurvivorGraph.lean](Feasibility/SurvivorGraph.lean) |
| Deterministic joint charge and average scalar cost on one hard ball | [HighPrecision.lean](Feasibility/HighPrecision.lean) and [WordBox.lean](Feasibility/WordBox.lean) |
| Semialgebraic gates, simultaneous regularity and projected coverings | [GateScalar.lean](Feasibility/GateScalar.lean), [BlockSard.lean](Feasibility/BlockSard.lean) and [GridCover.lean](Feasibility/GridCover.lean) |
| Low precision and conditional intermediate bounds | [PrecisionRegimes.lean](Feasibility/PrecisionRegimes.lean) |

## Read the formal results

For a quick review, [statements.txt](statements.txt) gives the Lean types of all 209 named endpoints with their hypotheses. The listing starts with the original query guarantees. Search for `Feasibility.History` for the measurable minimax theorems and `PartialOp.borel_` for the high-precision results with a Borel oracle.

Each strategy is chosen before quantifying over the instance. The inductive type [Access](Feasibility/FreeOraclesAccess.lean) rules out any query outside the allowed domain and proves that the count is exactly the number of calls. See [the proof map](PROOF_MAP.md) for all endpoints and assumptions.

[FreeSelector.lean](Feasibility/FreeSelector.lean) selects the first qualifying point of a fixed dense sequence using countably many comparisons. The proof gives no finite arithmetic bound for this rule. The charged controller uses a separate construction.

The original `Minimax` theorems use the families specified by the lower-bound solver predicates. The new `History` theorems state both bounds for the same measurable history programs on explicit oracle classes. In both sets of results, success and expected cost are required on each fixed instance, with an arbitrary external probability law. See [the comparison](MEASURABILITY.md#what-an-algorithm-can-observe).

## Reproduce the checks

Use Lean 4.19.0 via elan, Git, Bash, and Python 3.10 or later. The Mathlib version is pinned to v4.19.0 in the Lake configuration. The first two commands below download the dependencies and compiled Mathlib cache. They require internet access. Run from the directory containing this README.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get
lake env bash check.sh
```

The check compiles all 317 project modules into an empty temporary directory with warnings treated as errors, imports the aggregate, then runs the transitive axiom audit and the individual theorem reports with Lean's trust level set to zero. It also reruns the integer grid enumeration and compares every line with the saved output. Set CHECK_JOBS=1 before the final command to run serially on a small computer.

For interactive inspection, run the following after downloading the dependencies.

```bash
lake build Feasibility
lake env lean -t0 -DwarningAsError=true Endpoints.lean
lake env lean -t0 -DwarningAsError=true Statements.lean
lake env lean -t0 -DwarningAsError=true ProofTrace.lean
```

## Audit record

The clean run checked 5,077 theorem declarations in 317 proof modules, including generated declarations. It found exactly three transitive axioms. The 209 named endpoints are a subset of that audit.

- [kernel.log](kernel.log) records the clean build, audit, and regression test. The delivered check was run with the pinned toolchain and Mathlib v4.19.0 on the Lean search path. The project includes no compiled objects or machine-specific dependency paths.
- [Audit.lean](Audit.lean) traverses the dependencies of every imported theorem in modules under Feasibility, including generated declarations. It rejects a transitive axiom outside propext, Classical.choice and Quot.sound, including sorryAx. The declaration count includes compiler-generated theorems. See the proof map for the corresponding mathematical claims.
- [ProofTrace.lean](ProofTrace.lean) checks the dependencies of all five measurable history bounds and the machine-level proofs, including the selector, the lower bounds, the geometric construction, covering and Borel replay. It also checks the explicit constants for ordinary smooth minimization and the uniqueness of terminating executions. [proof-trace.txt](proof-trace.txt) records the result.
- [Statements.lean](Statements.lean) prints the types in the review listing. It introduces no declarations.
- [Endpoints.lean](Endpoints.lean) prints the dependencies of selected major declarations. [Feasibility.lean](Feasibility.lean) imports every module. The checker verifies that these imports agree with the files on disk.
- [audit_grid.py](audit_grid.py) checks twelve finite configurations and [grid.txt](grid.txt) records their counts. This Python test is separate from the Lean proofs.
- [SHA256SUMS](SHA256SUMS) lists the files in the release. On Linux, run `sha256sum -c SHA256SUMS` from this directory to check the extracted files.

AI assisted with proving and editing the manuscript.
