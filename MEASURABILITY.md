# Measurable strategies for the five query problems

The five theorems below take the infimum over algorithms whose next action is jointly measurable in the random tape and the finite history of replies. Each problem is specified by its ordinary Euclidean oracle class. The same algorithm must work on every input in the class.

The [preprint](https://arxiv.org/abs/2612.37288) and [companion report](paper/companion.pdf) describe the earlier verification. In the [original source](https://github.com/krammnic/oracle-complexity-lean/blob/b5d870779874932bf8e6428fb41764e0bcf3fe87/Feasibility/FreeSearch.lean), an unconstrained choice provided the search point. The proof of a good point on each state did not establish measurability of that choice as the state varied. This revision changes the rule used by the search and proves measurability through the entire computation.

## The statements to check

Add the prefix `Feasibility.` to each name. Write $K=D\sqrt{L/\delta}$ and $B=1+b\log(1+v/b)$.

| Theorem | Class | $b$ | $v$ |
| --- | --- | --- | --- |
| [History.separation](Feasibility/HistorySep.lean) | Convex separation | $n$ | $D^2/r^2$ |
| [History.lipschitz](Feasibility/HistoryLip.lean) | Lipschitz on the closed ball | $n$ | $(GD/\delta)^2$ |
| [History.lipschitz_strong](Feasibility/HistoryLip.lean) | Strongly convex Lipschitz, $0<\mu D\le G/2$ | $n$ | $\min((GD/\delta)^2,G^2/(\mu\delta))$ |
| [History.smooth](Feasibility/HistorySmooth.lean) | Smooth convex | $n$ | $K$ |
| [History.smooth_strong](Feasibility/HistorySmooth.lean) | Strongly convex smooth, $\mu>0$, $L/\mu\ge2$ | $\min(n,\sqrt{L/\mu})$ | $K$ |

For each $n\ge1$, the stated parameter ranges, and each probability law on an arbitrary measurable tape space, let $S$ be the set of uniform nonnegative expected budgets defined by [History.budgets](Feasibility/HistoryModel.lean). Each theorem proves that $S$ is nonempty and that $Q^*=\inf S$ satisfies

$$
\frac{B}{10^{12}} \le 1+Q^* \le 201(10^{23}+1) B.
$$

The smooth minimax problems place the public starting point at zero. The [deterministic smooth upper bounds](Feasibility/MeasurableQuery.lean) allow any fixed starting point. The [printed theorem types](statements.txt) give the full assumptions. The final two examples in [ProofTrace.lean](ProofTrace.lean) check this numerical formula for the smooth convex problem and uniqueness of both output and count for a given terminating history execution.

## What an algorithm can observe

A strategy receives a random tape and a list of previous replies, newest first. It returns a legal query or a terminal answer. The rule is fixed before the input is quantified. The measurable structure on a list records its length and each optional entry, and an optional value uses the disjoint sum with a singleton. See [MeasureLipTypes.lean](Feasibility/MeasureLipTypes.lean).

- `History.Halt` counts zero calls for an output and one additional call for a query. On every fixed input, the reported output and cost agree with this execution almost surely. All calls count, including on unsuccessful runs. A single uniform bound controls the expectation on each input. Success probability is at least two thirds on each input.
- `History.sepClass` includes sets with no promised ball. Membership must be reported exactly. A negative answer is correct precisely when no radius-$r$ ball with center of norm at most $D$ is contained in the set. Returning any feasible point also succeeds.
- `History.lipClass` requires support, convexity and the Lipschitz inequality on the closed ball. Success includes feasibility. The theorem `lipClass.of_ball` extends a measurable oracle given only on legal points to a total map. No strategy can use the added values outside the ball.
- `History.smoothClass` uses exact function values and Fréchet gradients. The theorem `smoothClass.of_function` derives measurability from differentiability and the Lipschitz gradient bound.

The original `Minimax` theorems remain available for the earlier solver predicates. The new `History` proofs use those lower-bound techniques on explicit subclasses. The reduction `History.toPolicy` turns a history rule into a state machine that stores the replies. For Lipschitz problems the old success test may accept extra outputs outside the ball, so the reduction proves inclusion of success events. For separation `History.Halt.wins` recovers the successful runs needed by the original lower bound. These implications preserve the lower bounds without asserting that the two infima are equal.

## How the deterministic upper bound is checked

1. **Select the center.** [FreeSelector.lean](Feasibility/FreeSelector.lean) fixes a countable dense sequence once and chooses the least feasible index whose potential is at most $10^{-12}$ above each feasible sequence value. On a nonempty feasible domain with a lower bound, an index exists. Openness and continuity extend the comparison to every feasible point. A fixed zero fallback makes the rule total on other states with no qualifying index. Each candidate passes a countable collection of measurable tests. The proof covers all numerical coordinates of the state.
2. **Update the state.** [MeasureData.lean](Feasibility/MeasureData.lean) proves measurability of the cut width, including matrix inversion, and of insertion. [MeasureLog.lean](Feasibility/MeasureLog.lean), [MeasureLip.lean](Feasibility/MeasureLip.lean) and [MeasureSmooth.lean](Feasibility/MeasureSmooth.lean) cover zero cuts, domain checks, selection of recorded points, cap changes, restarts and acceleration. Domain checks that use no reply incur no oracle call.
3. **Observe decisions.** [StreamPlan.lean](Feasibility/StreamPlan.lean) and [Adaptive.lean](Feasibility/Adaptive.lean) construct measurable legal decision trees for the specified algorithms. Query $i$ depends only on replies with indices less than $i$. The composition proof shifts the reply stream by the actual stopping count of the first component. [MeasureAction.lean](Feasibility/MeasureAction.lean) recovers the measurable query-or-return decision on each finite history, even one inconsistent with any valid oracle.
4. **Run on varying inputs.** [MeasureLipInputs.lean](Feasibility/MeasureLipInputs.lean) proves that if $(u,x)\mapsto F_u(x)$ is jointly measurable, then the actual replies, queries, output and stopping count are measurable in $u$. The proof uses the strict-prefix property to construct the feedback sequence. [MeasurableQuery.lean](Feasibility/MeasurableQuery.lean) pairs the same strategy with correctness and the query bound. [MeasurableSolves.lean](Feasibility/MeasurableSolves.lean) also supplies witnesses for the earlier solver predicates.

The oracle is a fixed map of the query. A collection of individually measurable maps indexed arbitrarily need not give a jointly measurable family. The proof specifies the required hypothesis on the family explicitly. Public parameters are fixed. The selector uses countably many comparisons and carries no finite arithmetic cost guarantee.

## Deterministic high precision

There is a separate issue for the full-halfspace machine model. [MeasureReplay.lean](Feasibility/MeasureReplay.lean) shows that the entire run of a deterministic machine on any valid ball oracle can be reproduced by a Borel oracle. Retain the original responses on the countable set of queried points and use exact membership or radial support everywhere else. Every state and both counters agree at every time, including on infinite runs.

The theorems `Survivors.Trial.PartialOp.borel_joint` and `borel_high_precision` require correctness and termination only on measurable valid oracles, and return a measurable hard oracle. The second theorem also restricts its uniform call cap to such oracles. The construction depends on a single deterministic run. It gives no common replay for an uncountable set of random tapes. See [HIGH_PRECISION.md](HIGH_PRECISION.md) for the computational model and precision range.

## Reproducing the checks

After following the [build instructions](README.md#reproduce-the-checks), run the following in the project root.

```bash
lake build Feasibility
lake env lean -t0 -DwarningAsError=true ProofTrace.lean
```

[ProofTrace.lean](ProofTrace.lean) checks that each of the five measurable minimax proofs uses the new selector, the measurable decision and execution proofs, and the corresponding lower bound. It also checks the geometric and covering dependencies of the deterministic high-precision theorems. [proof-trace.txt](proof-trace.txt) records the results. The separate [project audit](Audit.lean) checks every theorem declaration in the proof modules.
