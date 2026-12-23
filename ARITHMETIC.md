# Arithmetic work and the precision regimes

This guide covers the arithmetic results added after the query proofs described in Appendix I of the [preprint](https://arxiv.org/abs/2612.37288). The companion PDF covers the original query proofs. The declaration names below omit the prefix `Feasibility.`. The [statement listing](statements.txt) includes the hypotheses of each selected result.

## What Lean checks

| Claim | Status | Main declarations |
| --- | --- | --- |
| Scheduled controller | Worst-case quadratic charge for every completed edit in the block model | `Edits.Controller.Memory.full_budget`, `Edits.Controller.Tape.full_slot` |
| Problem-specific work | Guarded objective and lifted smooth steps, including the extra coordinate | `Efficient.guarded_slot`, `Efficient.lifted_slot` |
| Upper bounds for five query profiles | Accuracy, legal access and query bounds for scheduled variants, with a separate accelerated branch | [Solver declarations](#scheduled-solvers) |
| Low precision | Unconditional example in the stated scalar model ruling out a cubic bound uniform over all diverging ratios | `BlockPrecision.ratio_diverges`, `BlockPrecision.below_cubic` |
| Deterministic high precision in Section 5 | Joint charge with arbitrary call count and scalar bounds under a call cap | [PartialOp.joint and high_precision](Feasibility/HighPrecision.lean) |
| Intermediate precision | Reduction with explicit geometric and numerical premises | `Survivors.graph_charge`, `Survivors.graph_scalar` |
| Randomized arithmetic lower bounds | Selected lemmas from Appendix F | [Proof map](PROOF_MAP.md#remaining-formalization-tasks) |

For the machine-level statements, start with [HighPrecision.lean](Feasibility/HighPrecision.lean) and its [Borel oracle corollaries](Feasibility/MeasureReplay.lean). The proof constructs the geometric data in `BlockWitness.Inputs` from the instructions and the fixed library bounds. The [proof guide](HIGH_PRECISION.md) describes which assumptions remain in the final types.

## Quadratic work per internal iteration

For an original dimension $n\ge1$, the controller uses $d=n$ or $d=n+1$ coordinates. Write $B(c)$ for `Edits.Controller.Tape.fullAllowance c`, where $c\ge1$ is a fixed price coefficient. [EfficientIteration.lean](Feasibility/EfficientIteration.lean) proves

$$
B(c)d^2 + w \le (4B(c)+34)n^2
\qquad (0\le d\le n+1,\ w\le34n).
$$

The bound holds for each slot individually. A slot is one internal iteration. The time spent by the oracle and the delay between any particular pair of calls are outside this statement.

1. [ControllerRows.lean](Feasibility/ControllerRows.lean) specifies correction of the largest discrepancy, with the first index winning ties. If no correction is needed, the first row of sufficiently small score is deleted. The problem rule runs when both tests fail. [ControllerRatio.lean](Feasibility/ControllerRatio.lean) proves that comparing ratios implements the same priority rule. [ControllerWeights.lean](Feasibility/ControllerWeights.lean) relates stored weights and changed rows to the logarithmic description.
2. [ControllerOnline.lean](Feasibility/ControllerOnline.lean) carries the row history through the edits. [ControllerCost.lean](Feasibility/ControllerCost.lean) connects a finite execution to its own schedule. The controller supplies its row and drift invariants. The computation uses the reference scores, the current inverse with the cap adjustment and the fixed-length recentering loop.
3. [CostDispatch.lean](Feasibility/CostDispatch.lean) assigns the ordered operations of a job to positions in its window. It checks parent readiness and reserves space for launch work. `Accounted` records the actual state changes and the charge inequality at each edit. The allowance covers quota search and even diagonal initialization. [ControllerQuota.lean](Feasibility/ControllerQuota.lean) proves the arithmetic tests for the integer quotas.
4. [EfficientGuard.lean](Feasibility/EfficientGuard.lean) charges at most $8n+10$ for a guarded objective probe, including normalization and the running minimum. [EfficientMix.lean](Feasibility/EfficientMix.lean) charges $20+14n$ for the lifted query, decision and candidate update. Both fit the displayed bound. The two wrappers are alternatives. [EfficientAcceleration.lean](Feasibility/EfficientAcceleration.lean) charges $14+8n$ for an accelerated step.

### Cost model

The calculation uses exact real arithmetic, shared scalar results, indexed access to stored data and jobs that can pause between operations. [CostBlocks.lean](Feasibility/CostBlocks.lean) charges a product with accumulation on a block of side at most $s$, or a square inverse at that scale, at $c s^{12/5}$. The implementation of block products partitions the actual index sets. [ControllerSchur.lean](Feasibility/ControllerSchur.lean) and [ControllerSchurUnit.lean](Feasibility/ControllerSchurUnit.lean) separately reduce a nonsingular inverse to square products and elementary operations with a bound of $98 c_0 s^{12/5}$ at multiplication price $c_0\ge1$. The controller coefficient can be chosen large enough to cover that reduction.

**The block price is a modeling assumption.** The project does not prove a fast square multiplication algorithm at this exponent. Some operations have explicit scalar expression trees, while others use assigned arithmetic allowances. The proof does not compile every data movement, primitive charge and pause to individual real-RAM instructions. It gives no floating-point, bit-complexity or wall-clock guarantee.

## Scheduled solvers

| Task | Lean entry points |
| --- | --- |
| Separation with a radius bound or a containing box | [Efficient.separation and separation_access](Feasibility/EfficientSeparation.lean), [Efficient.scheduled_box](Feasibility/EfficientAcceleration.lean) |
| Lipschitz, strongly convex Lipschitz, and approximate supports | [Efficient.scheduled_lipschitz, scheduled_strong and scheduled_inexact](Feasibility/EfficientLipschitzBudget.lean) |
| Smooth optimization | [Efficient.Lift.scheduled_smooth](Feasibility/EfficientSmooth.lean) |
| Strongly convex smooth optimization | [Efficient.Lift.scheduled_strong_smooth](Feasibility/EfficientAcceleration.lean) |

[Efficient.scheduled_full_search](Feasibility/EfficientLipschitzBudget.lean) and [Efficient.Lift.loop_full](Feasibility/EfficientFull.lean) attach the full charges to the final search and smooth histories. Use these declarations with $c\ge1$ for the expanded charge. The solver statements also expose a smaller base budget for any nonnegative price. The smooth solver counts its initial query separately from the loop. The accelerated branch applies when $\sqrt{L/\mu}\le n$. [ControllerCutoff.lean](Feasibility/ControllerCutoff.lean) bounds the setup and iteration cutoff using doubling and integer search. [EfficientCounters.lean](Feasibility/EfficientCounters.lean) checks the level, block, integer and restart counts, including equality cases.

There is an implementation difference from Section 4. The scheduled search and smooth loop may read the problem reply before learning that the controller will correct or delete a row. The paper skips the call in those cases. The formal bounds allow an eager probe per iteration. An out-of-domain guard can process a probe without calling the objective. The unrestricted algorithms in the companion report have separate proofs.

## Deterministic lower bounds

For the explicit word machine, `Survivors.Trial.PartialOp.joint` proves $T+nQ\ge c n^3\log\kappa$ for $\ell=\log(R/\varepsilon)\ge n$ in all sufficiently large dimensions. Here $\kappa=nR/\varepsilon$. The algorithm must be correct and terminate on every fixed separation map for every allowed closed ball. The proof finds such a map and a hard ball in the box. No query bound is used.

For each fixed $A>0$, `Survivors.Trial.PartialOp.high_precision` adds a uniform call cap $Q\le An\log\kappa$. It proves $Q>0$, $T\ge c n^3\log\kappa$, and $T/Q\ge c'n^2$ on one and the same run. The positive constants and dimension threshold may depend on $A$ and the fixed library bounds. The values of all precomputed words and the control program are arbitrary. See [WordBox.lean](Feasibility/WordBox.lean) for the explicit constants.

### Earlier reductions

Let $T$ count scalar work outside the oracle and $Q$ count calls. The graph construction takes $R=1$, $\varepsilon=e^{-\ell}$ and $\kappa=n/\varepsilon$. The conclusions exhibit a center, one valid fixed separation map and a terminating run returning a point of its ball. Repeated queries use the same replies.

| Endpoint | Conclusion for a hard input under the endpoint hypotheses |
| --- | --- |
| [Survivors.graph_charge](Feasibility/SurvivorGraph.lean) | $T+nQ\ge(\alpha/16384)n^2\ell\min(n,\ell)$ |
| [Survivors.graph_scalar](Feasibility/PrecisionRegimes.lean) | $T\ge(\alpha/32768)n^2\ell\min(n,\ell)$ under the call cap and size condition |
| [Survivors.cubic_joint](Feasibility/PrecisionRegimes.lean) | $T+nQ\ge(\alpha/32768)n^3\log\kappa$ for $\ell\ge n$, without a call cap |
| [Survivors.graph_cubic](Feasibility/SurvivorGraph.lean) | $T\ge(\alpha/65536)n^3\log\kappa$ and $T\ge(\alpha/(65536A))n^2Q$ for $\ell\ge n$ under the call cap and size condition |

The high-precision bounds use $n\ge192$, $d=2\lfloor n/4\rfloor$, $\alpha>0$ and $\alpha n\ge8$. The high-precision scalar statement further assumes $A>0$, $Q\le An\log\kappa$ on every valid input and $4A\le\alpha n/16384$. The inequality involving $n^2Q$ concerns total work on the exhibited run. It gives no lower bound on each individual iteration. The general bounds state their own dimension and precision inequalities. Taking $d=2\lfloor n/4\rfloor$ keeps both coordinate blocks of the graph in the ambient space. All four theorems assume correctness, termination, the matrix entry bound and the geometric input described below.

### Verified parts of the reduction

- [SurvivorBisect.lean](Feasibility/SurvivorBisect.lean), [BlockLimit.lean](Feasibility/BlockLimit.lean) and [BlockDepth.lean](Feasibility/BlockDepth.lean) prove the multiplicative Brunn–Minkowski inequality for the required compact convex sets and the one-third centroid depth bound. The construction uses matched volume cuts, subdivision and a limit of thickened sets.
- [SurvivorPlane.lean](Feasibility/SurvivorPlane.lean) finds a wide coordinate plane. [SurvivorVolume.lean](Feasibility/SurvivorVolume.lean) retains at least one quarter of the volume after the shifted cut. [SurvivorScale.lean](Feasibility/SurvivorScale.lean) keeps the volume above the required threshold for the whole sequence.
- [BlockComponents.lean](Feasibility/BlockComponents.lean), [BlockWitness.lean](Feasibility/BlockWitness.lean) and [BlockReduction.lean](Feasibility/BlockReduction.lean) give the common perturbation, differential rank and codimension arguments from local data. [BlockTrials.lean](Feasibility/BlockTrials.lean) and [BlockProbability.lean](Feasibility/BlockProbability.lean) turn the trial and covering estimates into one matrix that works across states.
- [SurvivorRun.lean](Feasibility/SurvivorRun.lean) and [FixedReplay.lean](Feasibility/FixedReplay.lean) turn a local one-cut guarantee into a sequence of compatible answers and a completed single oracle. This step derives the charge for an actual execution.

### Scope of the Jiang–Lee–Song–Wong result

The [machine proof](HIGH_PRECISION.md) establishes the deterministic high-precision case in the scalar model described there. The estimates from the earlier reductions are now proved for this range. The proof leaves the intermediate range below $n$ and the randomized arithmetic claim separate. The average-cost conclusion permits some calls to be inexpensive.

## Why precision matters

[BlockPrecision.lean](Feasibility/BlockPrecision.lean) constructs a normalized update for a box with a fixed separating oracle. Along the diverging ratio $R/\varepsilon=1+\sqrt{\log n}$, it satisfies $Q\le 2n\log\kappa$ and $T+nQ\le14n^2\log\kappa$ for $n\ge2$, where $\kappa=nR/\varepsilon$. The horizon is precomputed from the public parameters. [BlockPrecision.below_cubic](Feasibility/PrecisionRegimes.lean) proves that for every $a>0$, eventually this cost is strictly below $an^3\log\kappa$ on **every** such instance. This result uses no hypothesis from the high-precision reduction. The example lies outside $\ell\ge n$.
