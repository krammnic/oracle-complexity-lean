# Oracle complexity in Lean 4

This project accompanies *Optimal Oracle Complexity across All Dimensions with Quadratic Work per Iteration* by Mark Obozov and Alexander Gasnikov. Lean verifies matching deterministic upper bounds and randomized lower bounds for the five query profiles in Table 1, allowing unrestricted computation between oracle calls.

## Companion technical report

[**Oracle Query Complexity across Dimensions in Lean**](paper/companion.pdf) · 15 pages · [LaTeX sources and build instructions](paper/README.md)

The report explains the arguments checked in Lean. Its Theorem 1.1 states the five pairs of query bounds. Section 9 maps each pair to the Lean declarations. The table below links to their source files.

The main paper also studies arithmetic work. The formalization does not yet cover the full execution and quadratic cost of Theorem 2.3 or establish the stronger proposed arithmetic lower bounds in Section 5. See the [remaining formalization tasks](PROOF_MAP.md#remaining-formalization-tasks).

## Proofs by result

| Result | Lean source |
| --- | --- |
| Deterministic upper bounds with legal queries and exact query counts | [QueryTheorem.lean](Feasibility/QueryTheorem.lean) |
| Lower bounds for randomized algorithms | [Theorem24.lean](Feasibility/Theorem24.lean) |
| Two-sided bounds on the minimax query complexity | [Minimax.lean](Feasibility/Minimax.lean) |
| Inexact smooth oracles and a sufficient tolerance | [FreeInexact.lean](Feasibility/FreeInexact.lean) |
| Exact function values | [FreeValues.lean](Feasibility/FreeValues.lean) and [FreeValuesStrong.lean](Feasibility/FreeValuesStrong.lean) |
| Stochastic batches | [FreeBatchStream.lean](Feasibility/FreeBatchStream.lean) |
| A lower bound for fixed ball oracles with complete halfspace replies | [ScalarBox.lean](Feasibility/ScalarBox.lean) |

## Read the formal results

For a quick review, [statements.txt](statements.txt) gives the Lean types of all 75 named endpoints with their hypotheses. The listing starts with the five public upper bounds, the five lower bounds and the five minimax theorems.

Each strategy is chosen before quantifying over the instance. The inductive type [Access](Feasibility/FreeOraclesAccess.lean) rules out any query outside the allowed domain and proves that the count is exactly the number of calls. See [the proof map](PROOF_MAP.md) for all endpoints and assumptions.

The query algorithms allow unrestricted computation between calls. They use classical choice to approximately minimize a potential constructed from the finite transcript. They make no assertion about the running time of this choice or its joint measurability on all inputs. The stochastic algorithm uses a countable rounding rule to make the experiment measurable.

The two-sided results use the same formal solver predicates in both directions. For any external tape law, Lean takes the infimum of all nonnegative uniform expected budgets for the tested families. Membership and optimization on the full domains have separate upper bounds. The arithmetic bound from queries alone is in [ScalarBox.lean](Feasibility/ScalarBox.lean).

## Reproduce the checks

Use Lean 4.19.0 via elan, Git, Bash, and Python 3.10 or later. The Mathlib version is pinned to v4.19.0 in the Lake configuration. The first two commands below download the dependencies and compiled Mathlib cache. They require internet access. Run from the directory containing this README.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get
lake env bash check.sh
```

The check compiles all 135 project modules into an empty temporary directory with warnings treated as errors, imports the aggregate, then runs the transitive axiom audit and the individual theorem reports with Lean's trust level set to zero. It also reruns the integer grid enumeration and compares every line with the saved output. Set CHECK_JOBS=1 before the final command to run serially on a small computer.

For interactive inspection, run the following after downloading the dependencies.

```bash
lake build Feasibility
lake env lean -t0 -DwarningAsError=true Endpoints.lean
lake env lean -t0 -DwarningAsError=true Statements.lean
```

## Audit record

The clean run checked 2,075 theorem declarations in 135 proof modules, including generated declarations. It found exactly three transitive axioms. The 75 named endpoints are a subset of that audit.

- [kernel.log](kernel.log) records the clean build, audit, and regression test. The delivered check was run with the pinned toolchain and Mathlib v4.19.0 on the Lean search path. The dependencies used a mixture of compiled Mathlib cache files and modules built locally from the pinned sources. The project includes no compiled objects or machine-specific dependency paths.
- [Audit.lean](Audit.lean) traverses the dependencies of every imported theorem in modules under Feasibility, including generated declarations. It rejects a transitive axiom outside propext, Classical.choice and Quot.sound, including sorryAx. The declaration count includes compiler-generated theorems. See the proof map for the corresponding mathematical claims.
- [Statements.lean](Statements.lean) prints the types in the review listing. It introduces no declarations.
- [Endpoints.lean](Endpoints.lean) prints the dependencies of selected major declarations. [Feasibility.lean](Feasibility.lean) imports every module. The checker verifies that these imports agree with the files on disk.
- [audit_grid.py](audit_grid.py) checks twelve finite configurations and [grid.txt](grid.txt) records their counts. This Python test is separate from the Lean proofs.
- [SHA256SUMS](SHA256SUMS) lists the files in the release. On Linux, run `sha256sum -c SHA256SUMS` from this directory to check the extracted files.

AI assisted with the proofs and editing of the manuscript.
