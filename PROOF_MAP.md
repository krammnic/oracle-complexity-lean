# Guide to the formal statements

The [arithmetic proof guide](ARITHMETIC.md) describes the scheduled solvers and the precise assumptions behind the deterministic lower bounds. The [companion report](paper/companion.pdf) focuses on query complexity with unrestricted work between calls.

## Measurable query bounds

Start with [the history model](Feasibility/HistoryModel.lean) and the [measurability guide](MEASURABILITY.md). The following endpoints use the explicit input classes from Section 2, with each oracle represented by one measurable reply map. Prefix each name with `Feasibility.`.

| Problem | Deterministic upper bound | Both bounds on the infimum over measurable strategies |
| --- | --- | --- |
| Separation, including negative decisions | MeasurableQuery.separation | History.separation |
| Lipschitz on the ball | MeasurableQuery.lipschitz | History.lipschitz |
| Strongly convex Lipschitz | MeasurableQuery.lipschitz_strong | History.lipschitz_strong |
| Smooth convex | MeasurableQuery.smooth | History.smooth |
| Strongly convex smooth | MeasurableQuery.smooth_strong | History.smooth_strong |

`History.Halt` counts all calls. Both unsuccessful and successful runs must terminate almost surely on every fixed input. A single rule, measurable jointly in tape and finite reply history, is chosen before the input. `History.compare` proves that the budget set is nonempty and bounds its infimum. The constants match those in the companion report. [MeasurableSolves.lean](Feasibility/MeasurableSolves.lean) supplies measurable witnesses for the earlier solver predicates as well.

## Original query bounds

The table gives the declarations for Theorem 1.1 in the [companion technical report](paper/companion.pdf) and the query rates in Table 1 of the main paper. Prefix each name with `Feasibility.` The upper theorem constructs one adaptive strategy on the entire indicated class. The lower theorem applies to any solver satisfying the fixed-input specification. The minimax theorem uses that same specification on both sides and takes the infimum over admissible budgets.

| Problem | Upper | Lower | Both bounds on the infimum |
| --- | --- | --- | --- |
| Separation | Query.separation | Theorem24.separation | Minimax.separation |
| Lipschitz | Query.lipschitz | Theorem24.lipschitz | Minimax.lipschitz |
| Strongly convex Lipschitz | Query.lipschitz_strong | Theorem24.lipschitz_strong | Minimax.lipschitz_strong |
| Smooth | Query.smooth | Theorem24.smooth | Minimax.smooth |
| Strongly convex smooth | Query.smooth_strong | Theorem24.smooth_strong | Minimax.smooth_strong |

The files are QueryTheorem.lean, Theorem24.lean and Minimax.lean. Minimax.matchesRate includes nonemptiness. Its bounds have constants 10¹² and 201(10²³+1). The solver predicates use a fixed arbitrary tape law, allowing internal state to vary with the minimization algorithm. They are defined on promised oracle families. The negative outcome in the public separation solver and query legality on the full objective domain are verified by the upper theorems independently of the lower-bound families.

| Additional result | Lean proof |
| --- | --- |
| Jensen gap and growth | Free.scalar_gap, Free.barrier_gap, Free.Data.growth |
| Insertion and cap progress | Free.Data.insert_gain, Free.Data.decrease_gain, Free.Data.advanced, Free.Lift.start_live |
| Unrestricted margin search | Free.final_bound, Free.search_bound, Free.search_spec |
| Exact balls and boxes | Separation.Ball.query_lower, Separation.Ball.Box.query_lower, Free.box, Free.box_solves |
| Close and equal curvatures | Boundary.query_lower, Reductions.Near.first_accuracy, Reductions.Near.equal, Free.Lift.near_solves, Free.Lift.equal_solves |
| Inexact supports and reported values | Free.inexact, Free.ordinary_access |
| Variable margin, inexact smooth replies and sufficient tolerance | Free.Lift.general_compare, Free.Lift.floor_cap, Free.Lift.variable_access, Free.Lift.inexact_smooth |
| Value-only smooth optimization | Free.Values.smooth, Free.Values.plain_access, Free.Values.strong_smooth, Free.Values.strong_access |
| Stochastic batches | FreeBatch.predictable, FreeBatch.measurable_trace, FreeBatch.stochastic |
| Work bound using full halfspace replies | ScalarTrace.Box.work, ScalarTrace.Box.precision |

### How the smooth algorithm is checked

FreeLift defines the spatial and level coordinates, the comparison point and a row invariant. Shape.more proves preservation on an insertion. Shape.less proves preservation under a cap change. FreeLoop.loop evaluates one value-gradient pair per step. FreeLoop is a filename, and its declaration namespace is Free.Lift. Theorem accurate propagates the candidate invariant, the stored margins, the row count and a lower bound on the potential. Theorem ceiling turns the final state into the error bound using Smooth.comparison_cutoff and the two-block determinant estimate. No run or successful-progress hypothesis occurs in the solver guarantees.

FreeSmooth handles initialization, the zero-curvature and zero-distance cases, and the choice between the lifted solver and restarted acceleration. FreeSmoothAccess proves decision-tree realizability, including the initial value query. The lifted solver uses an approximate minimizer of a data-dependent potential. Its count covers oracle calls, and its implementation is noncomputable in Lean. The measurable selector uses countably many comparisons and carries no arithmetic charge in the query proof. Stochastic queries are handled by a separate measurable construction.

### Inexact smooth queries

FreeGeneral and FreeInexact prove the variable-margin comparison and an actual inexact solver for the unrestricted query model. The cap starts with the reported value, assumed at most the optimum plus U/2. For the translated search T is the explicit generalBudget. Theorem inexact_smooth proves the gap δ+τ after exactly T+1 replies, including initialization. Its first sufficient condition, safe, is checked recursively at actual insertions before the target cap is reached. The alternative uses public parameters only. It suffices that τ ≤ δ²/(8AM), where M = 2+1024αT/c. The proof compares the potential before the last step and bounds the vertical distance component to obtain the cap slack lower bound δ/(2M). This estimates the cap for this particular choice of center and does not establish a cap floor for a different algorithm.

### Full halfspace replies

ScalarTrace.lean compresses the internal transitions before each visible action into a policy. ScalarBall.lean returns the entire first violated halfspace and completes it by exact membership or radial support of a fixed ball. ScalarBox.lean transfers both the nested and the small-ratio block arguments. For success at least two thirds on each fixed instance, a uniform nonnegative expected bound W on T+nQ gives

  n + n² log(1+((R−r)/r)²) ≤ 193(n+W).

When n ≥ 600 and R ≥ 3r, this implies n² log(R/r) ≤ 386 W. There is no assumption on the power of an internal scalar step. The result does not imply the larger expression in Table 2 of the full manuscript.

## Full manuscript

The numbering below refers to the 51-page COLT-format manuscript. Detailed notes for the alternative proofs and for the new analytic and probabilistic results follow the dependency map.

## Main results

For a fixed nonnegative budget Q, each lower bound has the form 1 + C_b(v) ≤ c (1 + Q), with C_b(v) = b log(1 + v/b). The constants are explicit and deliberately loose. The symbols refer to Table 1 of the accompanying manuscript. All names below begin with Feasibility.

| Paper | Formal declaration | Scope |
| --- | --- | --- |
| Theorem 2.4, separation | Theorem24.separation | All n ≥ 1, D ≥ 0 and r > 0. Constant 193. |
| Theorem 2.4, Lipschitz | Theorem24.lipschitz | All positive tolerances. Includes G = 0 and D = 0. |
| Theorem 2.4, strongly convex Lipschitz | Theorem24.lipschitz_strong | Both branches of the minimum under 0 < μD ≤ G/2 with μ,D positive. |
| Theorem 2.4, smooth | Theorem24.smooth | All positive tolerances. Includes L = 0 and D = 0. |
| Theorem 2.4, strongly convex smooth | Theorem24.smooth_strong | Both sides of the effective dimension transition, for L/μ ≥ 2. |
| Lemma 3.1 | Disclosure.Simulation.Parameters.average_disclosure | Arbitrary average success on the concrete padded smooth family. |
| Appendix A.4 | Separation.Box.query_lower | All 0 < r ≤ R, including the small-ratio block construction. |
| Appendix A.4, exact balls | Separation.Ball.query_lower and Separation.Ball.Box.query_lower | Fixed oracles returning strictly separating directions. Includes every admissible box size. |
| Section 2, 1 < L/μ < 2 | Boundary.query_lower and Reductions.Near.first_accuracy | Matching query rates with explicit constants. The separate Reductions.Near.equal covers L = μ. |
| Appendix G.2 | Batch.simultaneous and Batch.accuracy | The original accuracy proof is conditional on a run. FreeBatch.stochastic proves the guarantee for a complete unrestricted search with rounded batch means. |
| Theorem 2.3 | [Scheduled solvers](ARITHMETIC.md#scheduled-solvers), Edits.Controller.Memory.full_budget, Efficient.guarded_slot, Efficient.lifted_slot | Five query profiles and a quadratic charge per internal iteration in the block model. The scheduled variants may probe eagerly. The fast multiplication price is assumed. |
| Section 5 and Appendix E, deterministic high precision | [Survivors.Trial.PartialOp.joint and high_precision](Feasibility/HighPrecision.lean) | For $\ell\ge n$, joint charge without a call cap and scalar bounds under the cap. Both cover arbitrary positive box radii and use a fixed oracle. |
| Section 5 with measurable oracles | [Survivors.Trial.PartialOp.borel_joint and borel_high_precision](Feasibility/MeasureReplay.lean) | The same high-precision conclusions for a fixed Borel oracle. The machine is tested only on measurable valid oracles. |
| Section 5, intermediate precision | Survivors.graph_charge and Survivors.graph_scalar | General reductions with explicit geometric and size premises. |
| Section 5, low precision | BlockPrecision.solve_correct, BlockPrecision.ratio_diverges, BlockPrecision.below_cubic | A diverging ratio at which every positive cubic constant eventually fails in the stated scalar count. |
| Proposition G.1 | Certificates.accuracy and Certificates.lifted | Dual inequalities for nonnegative weights with positive total. The proof produces an index attaining the minimum over the sampled objective values. |

## Comparison with the query lower bounds

The five conclusions in `Theorem24.lean` use the profiles and parameter ranges in Table 1, including the additive 1. They bound the profile by a numerical constant times 1 + Q for any finite nonnegative uniform expected budget Q. None of the five endpoints assumes a valid transcript tree, an entropy bound, a complexity conjecture or a per-iteration work bound.

| Row | Formal meaning and comparison |
| --- | --- |
| Separation | The program depends on the tape and the full reply history. It can output an unqueried point or declare failure. The proof uses fixed intersections of halfspaces containing the promised closed ball, with measurable first-failed-test replies. The cost on failed tapes can be zero. This proves the separation row through a hypercube edge count. The exact-ball and containing-box proofs are described below. |
| Lipschitz and strongly convex Lipschitz | The input subclass has a continuous global supporting oracle, a global minimizer in the ball and the stated Lipschitz bound on the ball. Strong convexity and the restriction μD ≤ G/2 appear explicitly. Smooth hard functions replace the zero-smoothing tie rule. The model even allows calls outside the ball and accepts any output satisfying the gap. A solver restricted to the ball can ignore those options. The new History.lipClass.of_ball extends replies defined only on legal points. History.toPolicy converts the legal history rule for the lower bound. |
| Smooth convex | The optimizer sees exact values and Fréchet gradients in ordinary n-dimensional Euclidean coordinates. The minimizer is within D of zero. Selecting zero as the start is sufficient for a worst-case lower bound. Linear isometries, padding, the smoothing level, the number of hidden scales, the adaptive simulation and tape integration all enter the proof. |
| Smooth strongly convex | The same construction covers √(L/μ) ≥ 2048. For 2 ≤ L/μ ≤ 2048² the proof uses a compact piecewise quadratic perturbation and a fixed 1/512 scale ratio, giving the same profile via a separate argument. The range 1 < L/μ < 2 discussed outside Table 1 is not part of this endpoint. |

The original minimization model uses one deterministic state machine per external tape, fixed before choosing the input. Its state can hold the full history. For each fixed input, the measurable success indicator and integrable query count must coincide almost surely with a finite execution, including a final output even on unsuccessful tapes. The original separation lower bound needs matching executions only on successful tapes. History.separation applies this weaker lower-bound hypothesis to algorithms that pay for every call. Both models cover finite expected query counts with ordinary almost-sure output and the manuscript’s measurable success events. The file [Minimax.lean](Feasibility/Minimax.lean) bounds the infimum of expected query budgets over these specified families. It does not assert an equivalence with a separate programming language or a nonterminating computation model.

The intermediate arbitrary-success inequality of Lemma 3.1 is in `SimulationMean.lean`. The construction checks a result for the specified model, and several proofs deliberately use alternate valid hard families. It does not certify every intermediate claim of the original exposition. In particular these five theorems make no claim about the arithmetic lower bounds, upper bounds or experimentally reported results.

## Additional containing-box lower bound

The separate theorem `Feasibility.Separation.Box.query_lower` in `SimulationBoxSmall.lean` proves

\[
1+n\log(1+((R-r)/r)^2) \le 193(1+Q)
\]

for all \(0<r\le R\). The input class is restricted to fixed feasible convex sets contained in the box and containing a closed ball of radius \(r\). The center is unrestricted. A public wall oracle first handles points outside the box, with Borel fibers and unit normals. For \((R-r)/r\ge 4\), the proof uses the nested-coordinate tests from the separation row. For smaller positive ratios it constructs disjoint blocks of \(\lceil4r^2/(R-r)^2\rceil\) coordinates, normalizes their indicator vectors, and verifies the center, the ball and the halfspace inequalities. The additive one covers zero full blocks and the exact boundary \(r=R\). The theorem proves the query lower bound only, with the same program and successful-execution convention as the separation row.

The stronger statements in `BallSeparation.lean` and `BallBox.lean` restrict the accepted region to the closed ball itself. On queries that pass every coordinate test but still miss the ball, the fixed oracle picks the first strictly separating direction from a countable dense family and normalizes it. This ensures Borel preimages even for arbitrary sets of replies. The shared-reply argument on neighboring strings survives this refinement.

The upper reduction in `BoxUpper.lean` proves that every center has norm at most √n (R−r). For r ≤ R ≤ 2r, `Reductions.Box.short` gives a direct search and the required query bound. For wider boxes, `Reductions.Box.general` depends on the cutting-plane run conditions.

## Nearly equal curvatures

For μ < L ≤ 2μ define A = 512 (L+μ)/(L−μ). The files beginning with `Near` construct a nested perturbation of a quadratic of curvature (L+μ)/2 with radii D/Aˢ. Its derivative remains within the permitted slope range. The disclosure proof in `Near.hidden_signs` and the scale cutoff in `Transition.rate_of_hidden` give the following conclusion of `Boundary.query_lower`, where K = D√(L/δ).

\[
1 + \frac{\max(0,\log K)}{\log((L+\mu)/(L-\mu))} \le 462(1+Q).
\]

For D = 0 the left side is interpreted as 1. The upper proof in `ReductionsNear.lean` derives the gradient interpolation inequality and proves that a step of size 2/(L+μ) contracts distances by a factor at most (L−μ)/(L+μ). The stopping rule uses multiplication and comparison. It has a step count at most the left side of this display. At L = μ > 0 a step of size 1/L gives a minimizer.

## Upper bound, Section 4 and Appendices B–C

Lean checks the following results in the ten modules beginning with `Determinant`.

- `Determinant.reference_support` proves the supporting inequality for arbitrary positive reference and comparison slacks. It diagonalizes the two regularized Gram matrices simultaneously and uses scalar log concavity on each basis vector. `projection_row` and `total_score` give the individual, squared-row and total leverage bounds.
- `Endpoint.matrix_endpoint` deduces the potential comparison from the explicit gradient and its squared dual norm. A global bound for the logarithmic remainder avoids assumptions on the Hessian along the comparison segment. The comparison point must satisfy all active insertion inequalities and have positive cap slack. The affine contribution must be nonpositive, which `Endpoint.deleted_sum` proves for archived tangents whose insertion inequalities hold.
- `Determinant.separation_bound` and `lifted_bound` prove the endpoint determinant charges directly from the rows. `Endpoint.centeredRun` supplies the comparison required by the separation and Lipschitz reductions from a terminal center, consistent slacks, and a record of deleted tangents. `Endpoint.accuracy_of_centered_run` derives smooth accuracy given candidate updates, the iteration count, per-step gains, retained cut witnesses, the centered terminal state and its consistency conditions, including a nonpositive deleted affine term.
- `Determinant.matrix_recenter` bounds displacement, restores centering and proves the net gain. The proof constructs its spectral coordinates and uses the actual fixed-metric steps. It still requires metric comparisons, the local averaged Hessian bounds and gradient evolution, the post-edit gradient and value estimates, and the convex tangent estimate.

Edits.Run.comparison proves analytic progress and comparison for locally admissible histories. [Controller.lean](Feasibility/Controller.lean) and [ControllerOnline.lean](Feasibility/ControllerOnline.lean) supply the priority and state transitions. [CostDispatch.lean](Feasibility/CostDispatch.lean) records the cost of the edits, including the inverse schedule. See the [arithmetic proof guide](ARITHMETIC.md) for the precise block prices and the solver variants.

## Additional reductions and explicit query algorithms

The namespace prefix is `Feasibility.Reductions`. The table profile is `Profile.cost b v = b log(1+v/b)`. These query guarantees use exact real recurrences. They do not certify a real-RAM implementation, the cost of obtaining a query, or the maintenance of the Section 4 matrix state.

| Module | Key declarations and scope |
|---|---|
| Reductions | `near_optimal_ball`, `ball_margin`, `inside_cut`, `outside_cut` establish the geometric reductions of C.1, with no bound on a boundary subgradient. `Run.no_ball` and `Run.lipschitz` use the actual Gram determinant. Their input run must satisfy per-edit progress, a comparison with centering error at most one, the insertion count, and the specified row conditions. |
| ReductionsIteration | `Iteration.separation` and `Iteration.lipschitz` analyze elementary fixed-length recurrences, independently of the matrix algorithm. For v ≤ n the counts are at most 1+2 C_n(v) and 2+8 C_n(v), respectively. The separation loop issues at most one call per step. Lipschitz steps record a call counter and save the best in-domain value. The latter theorem uses exact subgradients and values for 0 < δ < GD. Use `zero_accurate` above that threshold. |
| ReductionsRestart | `Restart.growth` and `Restart.distance` derive the distance guarantee from convexity of the shifted function at a constrained minimizer. `Restart.phases_spec` analyzes geometric accuracy targets with 0 < μD ≤ G/2. |
| ReductionsStrong | `Restart.solve_spec` and `Restart.short_profile` select the public branch for strongly convex Lipschitz minimization. The solver uses at most 2+76v objective calls, at most 2+152 C_n(v) when v ≤ n. `Restart.finish` joins this solver to the high-precision final stage under the explicit Run hypotheses. |
| ReductionsAcceleration | `Acceleration.support`, `remainder`, and `upper` derive the supporting and quadratic inequalities from convexity, a Fréchet derivative represented by the gradient, and a Lipschitz bound on that gradient. `Acceleration.smooth` proves accuracy of a one-gradient-per-step recurrence with ⌊2K⌋+1 steps, at most 1+4 C_b(K) if K ≤ b. |
| ReductionsAccelerationRestart | `Acceleration.strong` proves accuracy of an explicit restarted method with at most 1+20 C_q(K) gradient steps, for q = √(L/μ) ≥ 1 and shifted convexity. This gives the table profile for q ≤ n. |
| ReductionsError | `Error.initial`, `trial`, `cap`, and `cut` prove the inexact smooth initialization, trial, cap update, and amplified-error inequality from the two-sided oracle model. `Error.margin` requires Aτ/h ≤ δ/4 on the cut in question. |
| ReductionsErrorValues | `Error.forward_norm`, `forward_accuracy`, `value_trial`, and `forward_cut` derive the finite-difference and trial estimates and the actual lifted margin for an exact-value cut. They require a positive dimension, positive scale parameters and a comparison point within the known radius. The values-only cap branch follows from `Error.interpolate` at zero error. |
| ReductionsErrorBudget | `Error.general_cutoff` derives the Appendix G variable-margin iteration cutoff using the actual lifted determinant, assuming the displayed progress and endpoint estimate, a retained row count and the margin for every retained row. This does not construct an execution or prove that the required bound on Aτ/h holds automatically. |

## Conditional batch concentration in Appendix G.2

The noise assumptions in `Batch.Noise` require an integrable vector of mean zero and a finite exponential-square moment bounded by exp(1). The space is a complete second-countable real inner product space with its Borel sets. The conditional laws in `Batch.History` must average to the original law on measurable events. Each increment is independent of the preceding partial sum under the conditional law. The proof allows dependence across query times.

- `Batch.vector` bounds the radial cosh increment pointwise, including at the origin. `Batch.one_step` integrates the inequality and cancels the centered first-order term.
- `Batch.moment_induction` proves integrability and bounds the moment by exp(b a² σ²) through product measures. `Batch.concentration` applies Markov's inequality and gives the norm tail 2 exp(−b s²/(4 σ²)) for threshold b s on the sum.
- `Batch.conditional` averages over histories and `Batch.simultaneous` bounds the probability of any failed threshold among T calls by ρ using the stated batch size. `Batch.accuracy` then proves that the probability of missing every δ-accurate query is at most ρ, **conditional on the cutting-plane run hypotheses**. This last result requires the progress, terminal comparison, row and budget assumptions of the deterministic argument.

## Other formal results

- The original Schedule and Woodbury modules handle the inverse-update identities, staleness and work quotas for a supplied trace and a block-operation cost model. They do not implement a fast matrix multiplication routine or certify its real-RAM cost. [ControllerSchurUnit.lean](Feasibility/ControllerSchurUnit.lean) gives a separate inverse reduction to multiplication. [ControllerCost.lean](Feasibility/ControllerCost.lean) supplies the controller trace. Progress contains local analytic lemmas and Smooth contains the earlier abstract-history proof.
- Inexact.error_of_norm and Inexact.selection prove the two deterministic error conversions in Appendix G.2. Inexact.good_query derives the noisy-query guarantee under the Run hypotheses. Inexact.batch_size and Inexact.batch_error check the scalar consequences of a concentration estimate.
- FixedReplay.one_fixed_map and FixedReplay.terminating_cost prove completion and replay on a single closed ball given a compatible block construction and surviving centers. FixedReplay.main_covers, FixedReplay.coordinate_cut and FixedReplay.row_cut prove containment estimates for the three cut types under the stated size bounds. Survivors.centroid_blocks derives the block construction from a local cut. Survivors.graph_charge connects that cut to the geometric and quantitative inputs in BlockReduction. Charges.block_rate converts integer cutoffs to an explicit dimension-dependent charge. Charges.scalar_rate separates the scalar costs when the call budget is small enough.
- Charges.selected_mass and Charges.selected_expectation handle the small-tape accounting. Charges.gate_mass, Charges.sum_gates and Charges.budgeted derive the gate probability and total-charge implications from the per-gate error bounds, passage, disjointness and level-weight hypotheses in Appendix F.

### Deterministic arithmetic at high precision

[HighPrecision.lean](Feasibility/HighPrecision.lean) quantifies the constants before the dimension and machine. The language in [BlockCubeDomain.lean](Feasibility/BlockCubeDomain.lean) includes partial semialgebraic operations. [GateMachinePaths.lean](Feasibility/GateMachinePaths.lean) derives the finite trace representation. [GateBound.lean](Feasibility/GateBound.lean) and [GateScaledRuns.lean](Feasibility/GateScaledRuns.lean) count the actual gates and labels. [WordBox.lean](Feasibility/WordBox.lean) transfers the execution to arbitrary positive box radii.

The geometric premises in the earlier reductions are discharged via [GateCompile.lean](Feasibility/GateCompile.lean), [BlockPolynomial.lean](Feasibility/BlockPolynomial.lean), and [SurvivorCircuit.lean](Feasibility/SurvivorCircuit.lean). See [the detailed proof guide](HIGH_PRECISION.md) for the alternative arguments for path selection and grid covering.

## Remaining formalization tasks

1. To replace the assigned block prices by an end-to-end scalar instruction bound, verify the fast multiplication routine and refine the remaining arithmetic and memory allowances to a machine execution. The controller and its schedule already have a per-slot bound in the stated block model.
2. For Appendix E, extend the machine-level lower bound to the entire intermediate regime $C_0\log n\le\ell<n$. The separate online upper bounds with free preprocessing also remain open in Lean. See [the proof guide](HIGH_PRECISION.md) for the completed $\ell\ge n$ case.
3. Derive the hard distributions, adaptive information inequalities, uniformity of the limiting rank argument and the remaining finite simulation and charging hypotheses in Appendix F. Neither randomized arithmetic claim follows just from the scalar consequences in Charges.
4. Verify the efficient versions of the remaining extensions, including batches, exact values and inexact smooth replies. Their unrestricted query executions have separate proofs. Efficient.scheduled_inexact covers the guarded approximate-support Lipschitz solver. The figures, reported benchmarks and any correspondence between numerical software and the Lean definitions remain outside the audit.

## Reading the dependency structure

The separation proof uses Edges, FirstFailure and Separation. The minimization proofs start with the Disclosure, Screening, Padding, Profile and Averaging modules. Simulation and SimulationLevels convert finite runs into disclosure trees. SimulationSmooth and SimulationClass prove that the local oracle tests apply to the actual functions in Euclidean coordinates. SimulationProfile, LipschitzLower, LipschitzClass and the interval construction select concrete parameters. Theorem24 collects the resulting inequalities. These proofs have no dependency on the proposed arithmetic results.

## Supplementary proof notes

### The unrestricted query proof for a cap change

FreeCap.lean in Feasibility.Free.

- initial_cap shows the ridge and initial cap have nonnegative combined potential if the ridge dominates the squared vertical displacement divided by U². The vertical displacement is t and the initial level slack is −A−t. Assumptions are U positive, A nonnegative and positive initial level slack.
- lower_cap proves a global lower bound on the increase in cap potential after any nonnegative downward shift that retains positive slack. lower_near proves a gain of at least 1/32 in the cap term when the old slack at the comparison point is at most twice that at the center.
- Data.decrease shifts the ceiling down by h(x)²/(8(h(x)+A)). Data.decrease_h computes the new slack at any test point. Data.decrease_ok proves feasibility of the center after the change.
- Data.decrease_gain shows every point feasible after the change has value at least the old center value plus Free.gain, given that the center was a Free.Data.good approximate minimizer before the change. It uses Free.far and Data.growth beyond distance 1/2, and the explicit cap increase and the approximate optimality tolerance otherwise.

The procedure counts queries and assumes unrestricted work between queries. The cost of finding an approximate minimizer is outside this argument.

### Unrestricted upper bounds for separation and Lipschitz problems

Theorems are in Feasibility.Free. They use the actual Free.logSearch recurrence, with a single oracle reply per queried point. The numerical factor is 100*C/gain+1, with C = 10¹¹ and gain = 10⁻¹⁰.

- FreeOracles.search_label and label identify every stored reply. log_count bounds the search length. Theorem separation proves correctness for decideBall for every positive radius and dimension. A returned point belongs to the target, and a negative result rules out an entire closed ball centered within the given radius of the starting point. The separator may use a weak inequality. Theorem box handles all R ≥ r and all positive dimensions. The respective query bounds are factor times 1+cost n (D²/r²) and factor times 1+n log(1+((R−r)/r)²).
- FreeOraclesLipschitz.assess tests the domain first, then obtains the value and gradient in one call. records retains only the actual objective replies. best uses List.argmin on their recorded values. records_spec and records_count verify legality and the count. accurate_record and minimize_ball prove the inexact result assuming a comparison ball, for arbitrary origins and search radii. The saved candidate loses at most twice the value tolerance beyond the error of the accurate query.
- FreeOraclesFinal.inexact and lipschitz construct the comparison ball and bound calls by 4*factor times 1+cost n ((GD/δ)²). The exact result uses a Lipschitz objective on the closed ball and any fixed value and subgradient oracle satisfying the supporting inequality on that domain. No boundary gradient bound is used. The inexact result allows additive supporting-plane error τ and absolute value error η. Its final gap is at most δ+τ+2η. Both return zero using no calls when GD ≤ δ.
- FreeOraclesFinal.solve_spec proves a translated solver with radius B+r about the current origin accounting for the inset comparison center. Theorem strong_lipschitz instantiates FreeLipschitz.strongCount with this solver. It bounds actual calls over the full restart sequence by 200*factor times 1+cost n (min ((GD/δ)²) (G²/(μδ))). Assumptions add strong convexity on the domain, a minimizer, positive μ and G, and μD ≤ G/2.

All these results count oracle calls with unrestricted computation between calls. They do not prove a quadratic arithmetic upper bound.

### Decision trees, actual calls, and the lower-bound solver predicates

- FreeOraclesAccess introduces Access allowed k. A fixed leaf costs zero. An internal node chooses an allowed point before receiving a reply and adds exactly one to the cost of the subtree chosen by that reply. The function k returns both the output and the exact natural-number cost on every oracle. Access.bind accounts for the sum of consecutive costs, and Access.map permits output processing without further calls.
- FreeOraclesAudit.search_access and log_access prove the count by induction on the terminating recursive search, with a Boolean tag indicating a paid call. separation_access applies to every separation search, including boxes. minimize_access, ordinary_access, solve_access, and strong_access prove objective queries are inside the domain and that the second component is exactly the number of such calls. The proofs apply even if an oracle fails the problem assumptions.
- FreeOraclesPolicy.Access.plan supplies a single well-founded tree before any oracle is chosen. Plan.outcome and Plan.per_input translate trees with a point output into the existing Disclosure.Simulation.Policy and PerInput model. Plan.program and Plan.wins translate separation trees into the history-based Separation.Program and Wins model. The latter requires a returned feasible point as expected in the promised lower-bound class.
- FreeOraclesSolves proves separation_solves, box_solves, lipschitz_solves, and strong_lipschitz_solves under exactly the corresponding solver predicates used by the lower bounds, with the costs above. The dimension is positive, r and δ are positive where used, and the box has R ≥ r. The ordinary result assumes G ≥ 0, and the strong result assumes μ and G positive and μD ≤ G/2. For every external probability space these are deterministic policies on every tape, with success probability one and the same exact cost on every tape for a fixed input. Only this connection to the lower-bound subclass uses its extra promises such as continuous objective replies or existence of a feasible ball.

### Smooth solver predicates

FreeSmoothSolves.lean instantiates the same Plan.policy and Plan.per_input semantics using Lift.plain_access and Lift.strong_access. The theorems Feasibility.Free.Lift.smooth_solves and Feasibility.Free.Lift.strong_smooth_solves supply a single deterministic initial state for SolvesSmooth on an arbitrary external probability space. Both assume positive n and δ. The convex case allows L ≥ 0. The strong case assumes μ > 0 and L/μ ≥ 1 and therefore covers the table regime L/μ ≥ 2. The query bound is (factor+1) times 1+cost b (D sqrt(L/δ)), for b = n in the convex case and b = min(n,sqrt(L/μ)) in the strong case. This gives the table profile and makes no claim to the sharper transition rate when L approaches μ.

The explicit Lean axiom audit on the four solver predicates in FreeOraclesSolves, both predicates in FreeSmoothSolves, and the geometric separation, box, inexact and strong Lipschitz theorems reports only propext, Classical.choice and Quot.sound.

### Transition and coincident curvatures

FreeNearSolves.lean links the boundary algorithms to the same decision trees and SolvesSmooth semantics. In Feasibility.Free.Lift, near_access counts one legal full first-order call per gradient update and equal_access counts a single reply. For μ > 0, L > μ, D ≥ 0 and δ > 0, near_solves uses the first passing test of the public scalar recurrence and proves the upper count 1+max(0,log K)/log((L+μ)/(L−μ)), with K = D sqrt(L/δ). This gives the sharp query profile when μ < L ≤ 2μ. At L = μ > 0, equal_solves proves a single call suffices for every δ ≥ 0, including exact minimization.

### Unrestricted computation with exact function values

Import `Feasibility.FreeValuesStrong`. All results below are in `Feasibility.Free.Values`. The two programs take a scalar function as their only oracle. A gradient appears in the hypotheses of their correctness proofs. The access proofs hold for every scalar oracle, including inputs violating the smoothness assumptions.

- `FreeValuesLoop` defines the spacing, trial and recursive algorithm. It uses the centered lifted state from `FreeLift` and `FreeLoop`, the current candidate, the cap and the forward differences from `ReductionsErrorValues`. The theorem `accurate` proves the candidate and geometric invariants inductively and invokes the determinant comparison at termination.
- `FreeValuesAccess` proves that sampling one coordinate perturbation for each index of a finite type uses exactly its cardinality in calls. The results `differences` and `run_access` give n+1 calls for the forward estimate and exactly k(n+2) calls for k iterations. The extra call evaluates the trial point. There is one initial scalar call per nontrivial invocation of the plain algorithm.
- `FreeValues` supplies `plain_access` and `smooth`. For dimension n at least one, δ positive, a convex differentiable objective on all of Euclidean space, gradient Lipschitz constant L at least zero, and a minimizer x within D of the starting point, the returned point has gap at most δ. With K = D√(L/δ), the call count is at most scale(n)(1 + cost(n,K)), where cost(n,K) = n log(1 + K/n) and scale(n) = (2 Free.factor + 1)(n+2). The bound includes initialization.
- `FreeValuesBlocks` proves a stage run to accuracy μR²/8 contracts the radius bound R to R/2 under shifted convexity. The recurrence `blocks` runs the next stage at the output of the previous one and adds the costs. Its access proof composes the plain oracle trees.
- `FreeValuesStrong` supplies `strong_access`, `strong_smooth` and `scale_linear`. For μ positive, L/μ at least one and convexity of f minus μ times the squared norm divided by two, let q = √(L/μ) and b = min(n,q). When q ≤ n and q < K, the algorithm applies ⌊log₂(K/q)⌋+1 stages at radii D/2ⁱ. Otherwise it calls the plain algorithm once. It attains gap at most δ in at most 20 scale(n)(1 + cost(b,K)) scalar calls. The scale bound is linear in n.

The proof uses internal lifted parameters 2L and δ/2. Thus the budget uses 2K. The comparison theorem takes benchmark f(x)+δ/4 and the target height f(x)+δ/2. The exact trial test produces the required cut margin δ/4 + ‖g‖√(A/(2L)), and the terminal cap bound implies gap at most 3δ/4 in the active branch. The theorem reports the requested δ. The forward spacing uses δ itself and uses the current stage origin and radius after a restart.

This result counts exact value queries and permits unrestricted computation between calls. It does not bound the cost of constructing the approximate global center, give finite precision guarantees, or verify the separate quadratic arithmetic implementation.

### Stochastic batches with an unrestricted query search

The endpoint is `Feasibility.FreeBatch.stochastic` in `FreeBatchStream.lean`. It constructs the actual adaptive computation and proves the probability statement. It does not require the completed cutting-plane run or row witnesses used in the older `Batch.accuracy` implication.

#### Inputs and result

The dimension is a finite nonempty coordinate type, D and G are positive, and 0 < δ < GD. The comparison point u is in the domain, and f has Lipschitz constant G there. Taking u to be a minimizer gives the optimization guarantee. The supporting oracle g may depend on the iteration and query. Each in-domain batch consists of b samples with the same supporting vector at that point plus the indexed noise. The probability space and measurable noise process are supplied as data.

For each iteration i < T, `Batch.History` assumes a family of component probability laws reproducing the ambient probability of each measurable event by integration. Under almost every component law the first b increments are integrable, centered, have finite exponential square moment at most e at scale σ, and each is independent of the previous within-batch partial sum. This is the precise mixture assumption used by the proof. A conditional-law model satisfying these requirements suffices. No construction of disintegrations or of a distribution from a family of abstract stochastic kernels is claimed. No independence across iterations is required. The noise array includes unused times, which may be padded. The confidence parameter is positive, with the meaningful guarantee for ρ < 1.

Set r = δ/(8G), T = N(n,D²/r²) and b = max(1, ceil(64 σ² D² log(2T/ρ) / δ²)). Then T ≤ 64 J (1 + C_n((GD/δ)²)), the total number of vector samples is at most bT, and with probability at least 1−ρ a point within δ of f(u) is queried. The event proved measurable in Lean says that the exact-value minimum of the recorded points belongs to the trace and has this gap. The trace uses only vectors. Returning the specific best point requires exact values. There is no claim of selection via noisy values or of efficient arithmetic.

#### Proof dependencies

* `FreeBatchSearch.lean` uses the actual row state, center rule, insertions and terminal bound of `FreeOraclesFinal` and its dependencies. The fixed-map API is replaced with time-indexed replies, so repeated points can receive different vectors. `walk_bound` counts domain-valid requests with unique time indices. `past` proves that a time-i query uses only replies at earlier times. `deterministic` proves the inexact guarantee for the constructed search using only support at actual queries. The nominal search target is δ/4.
* `FreeBatchRound.lean` rounds the average to the first element of a fixed countable dense sequence within δ/(8D). `measurable_walk` proves measurability for arbitrary predicates on the transcript by decomposing over countably many possible rounded directions at each node, avoiding a joint measurability assumption on the center selector. `predictable` gives the strict pre-sample property.
* `FreeBatch.lean` uses the dimension-free `Batch.simultaneous` estimate. The mean noise contributes at most δ/(4D) and rounding at most δ/(8D). Multiplication by the diameter yields supporting error 3δ/4. The extra quarter of tolerance for rounding changes only the search budget constant. `FreeBatch.accuracy` permits general measurable sample streams whose decomposition as supporting vector plus noise is valid almost surely on visited slots, including history-dependent subgradient choices satisfying that specification.
* `FreeBatchStream.lean` constructs the feedback stream from a fixed supporting oracle and realized noise alone. `preview`, `receive` and `unused` verify the agreement between provisional and final queries, the actual sampled responses and zero padding at other times. `measurable_generate` proves measurability of every generated coordinate. `stochastic` discharges the sample-stream compatibility requirement of `accuracy`.

### The analytic recentering step

All results below are in Feasibility.Center.

- CenterScalars proves the scalar secant identities rowSec_eq and capSec_eq, and rational bounds rowSec_bound and capSec_bound throughout the one-percent neighborhood.
- CenterMatrix proves the symmetric matrix representation shape_symm, shape_action, shape_form and the exact gradient_step formula using the actual Endpoint.gradient. These finite secants perform the role of the averaged Hessian.
- CenterLocal proves local_of_primal, metric_bounds and secant_bounds. The original matrix norm controls relative slack and cap displacement, and each secant and final metric is comparable to the starting metric.
- CenterStep proves tangent, constructs moved states preserving each slack, cap and affine functional at every point, and proves secant_update. A symmetric model matrix between half and twice the starting metric is allowed. Model.self constructs a valid exact choice.
- CenterDual proves dual_add, dual_smul, dual_of_row, dual_slack and dual_cap. Theorem grad_bound converts the old centering bound and one-sided comparison with the edited metric into the initial bound for the loop, given a dual bound on the gradient change.
- CenterLoop defines iter, a fixed-matrix damped update starting at zero displacement. Theorem inside proves feasibility for every iterate. Theorem recentered uses a dimension-independent number steps from Progress.fixed_steps. The proof uses the contraction and travel lemmas and Progress.recenter underlying Determinant.matrix_recenter so that the global iteration count stays explicit across all dimensions.
- CenterEdit.edit takes a centered old state, an edited state, a symmetric model as above, and the edit-specific metric, dual perturbation and value estimates. It produces a centered final state with potential gain at least α, distance below 1/1000, and all test-point functionals preserved from the edited state. Result pins its coordinates to the recurrence.

The proof concerns exact real operations. Edit-specific comparisons, an entire algorithm generating the edits, and time or storage accounting are separate obligations.

### Progress and comparison

Import `Feasibility.EditRun`. The statements below live in `Feasibility.Edits`.

- `EditRank` proves the determinant identity, the Sherman–Morrison inverse on every vector, the new score and the exact decrease of each retained score. Summing the decreases gives at most the new score. The ridge can be any strictly positive diagonal.
- `EditValue` proves the insertion, deletion and cap gains for `Endpoint.potential` at fixed coordinates. The insertion shift is the specified square root and deletion retains the two non-leverage penalties.
- `EditScale` and `EditCorrection` prove the reference gain in both directions, including ties. They bound the change of the scores by an exact rational difference and use supporting inequalities at the two endpoints. This proves the claimed gain without a derivative assumption on the log determinant.
- `EditMetric`, `EditGradient`, `EditReference` and `EditPost` prove all four bounds on the actual gradient changes in the updated dual metric and the one-sided metric comparisons used for recentering.
- `EditStep` combines these estimates with `Center.edit`. Each edit yields a legal fixed-length recentering loop, a centered output and an increase of at least α. The model matrix may be any admissible fixed matrix. `Step.run` selects the exact post-edit metric.
- `EditHistory` proves uniqueness of the output from the recurrence and the equations for the affine functions. The deletion tangent remains nonpositive at a comparison point satisfying the deleted cut. `EditOrder` proves invariance under arbitrary bijective row reindexing.
- `EditRun` defines finite executions. `Run.bound` proves centeredness, comparator validity, nonpositive accumulated affine value at that point and cumulative progress. `Run.comparison` proves the displayed comparison in the progress proposition, with remainder 4ξ²/c. The proof assumes no gains or centeredness certificates for intermediate states.

The execution starts with an empty centered state, nonnegative initial potential and nonpositive initial affine value at the comparator. It takes positive ridge entries, positive U, nonnegative A, locally admissible edits, and a model matrix between half and twice the post-edit metric. For insertion the comparator must satisfy the new halfspace. The comparison theorem additionally takes positive final cap slack there. The uncapped specialization can set z to zero, h and U to one and A to zero. A row selected for correction or deletion is represented in the last slot. The reordering constructor allows arbitrary row indexing without counting another iteration.

These results verify analytic progress for every such finite execution. The local numerical tests allow more choices than the paper's priority order. The controller enforces that order through Priority and the equality Edits.Controller.scan_eq. The efficient solver modules connect it to the oracle rules, while Memory.full_budget proves the dynamic implementation charge in the block model.

### Appendix F proof map

The seven Random modules verify individual steps of the proposed randomized arithmetic bounds. All compile with Lean 4.19 and warnings as errors. They do not establish either final randomized arithmetic theorem.

* RandomGate.excludes and RandomGate.retains verify the perturbed graph plane in the residual formulation for arbitrary real inner product spaces. The nearest-net error, the projection tests, the residual bound and the high-precision inequalities are explicit inputs. Retention covers even separate perturbations of each block by the stated radius. No complete oracle or random instance distribution is formalized.
* RandomInfo.event in RandomInfo.lean proves the binary-event inequality on a general probability space with an integrable normalized likelihood ratio and finite entropy integrand. It applies to a joint law against the conditional product law when the likelihood and integrability are established. It does not construct those conditional laws.
* RandomInfo.scan and scan_constant in RandomScan.lean prove the full aggregation over all positions in a scan. The conditional chances are calibrated to the disjoint rejection events. A weighted arithmetic-geometric mean inequality avoids a separate Jensen step, giving the factor k^(2/p) at most exp(2) for p at least log k. The input bound on information for a single fresh key, the log-Sobolev inequality with hard constraints, the entropy chain rule for this process and the flag estimates remain to be verified.
* RandomRank.cancellation proves the exact matrix/noise derivative identity directly from Fréchet derivatives by an observation-preserving path. RandomRank.outer_independent, rank and control_count prove the obstruction (d−1)r ≤ h from shared controls and at most r multipliers, independent limit gradients, and vanishing scaled derivative errors. Openness of linear independence replaces the projector compactness step.
* RandomRank.dyadic and dyadic_all in RandomLimit.lean prove almost sure vanishing of the scaled derivatives given uniform L¹ bounds, simultaneously for countably many tests and all subsequences. The same file proves simultaneous sign stabilization for nonzero limiting values and event convergence under eventual agreement. The proof still needs semialgebraic choice, cell decomposition and the uniform variation bound, plus extraction of nondegenerate limits and generic matrices. For this randomized argument, a uniform theorem over scalar libraries, programs and old words is still needed.
* RandomRank.simulate in RandomMeasurements.lean recovers a scalar differentiable test from a measurement span containing its gradients, using constancy along an affine fiber. Energy and tail bounds there give the recorded-direction exponential estimate from the exponential moment of the readings, allowing sample-dependent frames. Gaussian independence of the adaptively selected readings and their moment formula remain open. The bounded-tree reduction across levels and visits to arbitrarily large old tables remains open.
* RandomInfo.progress in RandomProgress.lean proves the lower-tail estimate for an adaptive sequence of success indicators when the conditional success probability given each previous count is bounded below. It requires no independence and proves an explicit exponential bound. The per-program probability, posterior estimates, conditional entropy drifts and completed table consistency are still manuscript arguments.
* Charges.lean handles the downstream accounting given the run and probability assumptions.
