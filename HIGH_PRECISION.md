# Deterministic high-precision separation

[HighPrecision.lean](Feasibility/HighPrecision.lean) contains the two final statements. Both quantify over programs written with a finite library of partial semialgebraic operations. Neither requires a geometric estimate, a probability bound, or a circuit simulation as an input.

## Result

Let $R,\varepsilon>0$, $\ell=\log(R/\varepsilon)$ and $\kappa=nR/\varepsilon$. Suppose $n$ is sufficiently large and $\ell\ge n$. Count scalar instructions outside the oracle by $T$ and oracle calls by $Q$. A program must terminate and be correct on every closed $\varepsilon$-ball in $[-R,R]^n$ and every valid fixed separation map for that ball.

| Declaration under `Feasibility.Survivors.Trial.PartialOp` | Additional hypothesis | Hard execution |
| --- | --- | --- |
| [joint](Feasibility/HighPrecision.lean) | None | $T+nQ\ge c n^3\log\kappa$ |
| [high_precision](Feasibility/HighPrecision.lean) | A fixed $A>0$ and $Q\le An\log\kappa$ on every allowed input | $Q>0$, $T\ge c n^3\log\kappa$, and $T/Q\ge c'n^2$ |

In each row the witness consists of one center, one fixed oracle function, a stopping time, and an output point in the ball. In the second row both lower bounds hold on that same run. The constants are positive and may differ between rows. The upper bound on calls lets the proof remove the $nQ$ term at sufficiently large $n$.

The order of the quantifiers matters. The library size, arity, number of discrete outcomes, number of polynomial tests and degree bound are fixed first, along with $A$ in the second row. The constants and dimension threshold come **before** the dimension, radii, library coefficients, code and initial memory. The explicit choices in [WordBox.lean](Feasibility/WordBox.lean) are conservative and intended for an asymptotic bound.

This is the deterministic high-precision case of the Jiang–Lee–Song–Wong question addressed by the paper. The average can be quadratic even if some calls are cheap. These declarations leave the randomized case and the full range $C_0\log n\le\ell<n$ outside their conclusions.

## Where the proof obtains `HardBlocks`

[FixedReplay.lean](Feasibility/FixedReplay.lean) isolates a reusable implication. Its comment at the definition of `HardBlocks` describes the geometric premise still needed **within that file**. [SurvivorRun.lean](Feasibility/SurvivorRun.lean) proves `Survivors.hard_blocks` from a local cut guarantee and supplies it to the replay argument. The scalar machine proofs derive the cut guarantee using the geometric and covering estimates below. Neither `PartialOp.joint` nor `PartialOp.high_precision` takes `HardBlocks` or the local cut guarantee as a hypothesis. [ProofTrace.lean](ProofTrace.lean) checks that the two proofs depend on `Survivors.hard_blocks` and the covering theorems, and repeats this check for the measurable-oracle variants.

## Restricting to measurable oracles

[MeasureReplay.lean](Feasibility/MeasureReplay.lean) proves `PartialOp.borel_joint` and `PartialOp.borel_high_precision` with the same rates. Each assumes the machine guarantees only for Borel oracles. The witness is itself Borel when a rejection is encoded by its normal and real offset and membership by a separate tag.

Fix a deterministic machine, initial state and valid oracle. The whole run has at most countably many query points, even if it never terminates. Preserve the replies at those points. On every other point, use membership in the same closed ball or its exact radial support. This produces a measurable map because the radial rule is Borel and the exceptional set is countable. Induction proves equality of states and both counters at every time. This transfers the hypotheses to the general fixed-map theorems and then gives a Borel witness for the resulting hard run. The construction is specific to one deterministic run.

## Model to inspect

- [BlockCubeDomain.lean](Feasibility/BlockCubeDomain.lean) defines `PartialOp`, `Command` and `machine`. Each instruction reads a bounded tuple of words, returns one real and a bounded discrete outcome, or makes an oracle call or terminates. The domain and the graph for each outcome are specified by Boolean predicates on polynomial signs. An undefined operation reaches an invalid state. The graph and domain descriptions are part of the data specifying a legal primitive.
- [GateMachineOps.lean](Feasibility/GateMachineOps.lean) defines how memory and control change. Control selects source addresses. A scalar outcome can change the next control state and route stored words or the new result. A query takes its coordinates by reference. The returned normal and offset can be read as scalar words. Memory and control types may be arbitrary, and the initial words can contain arbitrary precomputed reals. The starting state is fixed before the oracle is chosen.
- [FixedReplay.lean](Feasibility/FixedReplay.lean) defines the actual counters and full halfspace replies. A map accepts a query only in the ball. Each rejection strictly excludes that query and contains the whole ball. Repeating a query uses the same map. Correctness excludes negative and invalid terminal states and forces every output to be in the ball. Termination is an explicit assumption.
- [WordScaleRun.lean](Feasibility/WordScaleRun.lean) defines `Box` and `Budget`. The dimension cutoffs use arity at least three, at least one sign test per primitive description and a degree allowance at least two. Bounds can be chosen with unused input and test slots. The extra arithmetic needed for the proof is constructed in [GateBasic.lean](Feasibility/GateBasic.lean). These are exact real operations. No claim is made about bit complexity or a machine with unit-cost vector arithmetic.

The two entry points are lower bounds on a subclass of valid instances. A solver for the entire feasibility problem also has to solve these ball instances.

## From words to one family of polynomial equations

1. **Unroll a finite block.** [GateMachinePaths.lean](Feasibility/GateMachinePaths.lean) proves an equivalence for every forced reply sequence. At scalar budget $s$ and call budget $q$, its alphabet of $b$ scalar outcomes plus query, output and idle gives at most $(b+3)^{s+q}$ paths. Each operand refers to a starting word, an earlier gate, or a reply. [BlockCubeTrace.lean](Feasibility/BlockCubeTrace.lean) treats a rejected output as a possible extra table entry without incrementing the call counter.
2. **Represent the oracle.** [BlockCubeLabels.lean](Feasibility/BlockCubeLabels.lean) enumerates the old table and the $4d+1$ new reply types. [GateChecked.lean](Feasibility/GateChecked.lean) encodes repeated queries and noncollisions. [BlockCubePre.lean](Feasibility/BlockCubePre.lean) computes the forced replies. [BlockCubePost.lean](Feasibility/BlockCubePost.lean) checks strict rejection. [GatePipeline.lean](Feasibility/GatePipeline.lean) and [GateSim.lean](Feasibility/GateSim.lean) prove both directions of the resulting simulation.
3. **Account for scale and advice.** A normalized query is divided by $R$. A returned offset is multiplied by $R$ and the normal is unchanged. [WordScaleGates.lean](Feasibility/WordScaleGates.lean) adds $q+nq$ gates to the description for this conversion. [WordScaleRun.lean](Feasibility/WordScaleRun.lean) proves exact equality of the charged runs with the corresponding oracle. [GateLiteral.lean](Feasibility/GateLiteral.lean) reserves one real slot per operand for arbitrary literals. The description size depends on the used operands, even when the original memory is unbounded.
4. **Lift scalar gates.** In [GateScalar.lean](Feasibility/GateScalar.lean), single-valuedness forces a nonzero univariate polynomial to vanish at the output after the inputs are fixed. At a root of multiplicity $k$, the $(k-1)$st derivative has a simple root. [GateCircuit.lean](Feasibility/GateCircuit.lean) proves triangularity and invertibility of the Jacobian in the output variables. [GateBranch.lean](Feasibility/GateBranch.lean) recovers the precise domain and sign conditions.
5. **Choose a regular local branch.** For each fixed sampled column, the admissible free perturbations contain an open ball. [GateBaire.lean](Feasibility/GateBaire.lean) uses compact pieces and the Baire category theorem to find a path that holds throughout a relative neighborhood. [GateContinuation.lean](Feasibility/GateContinuation.lean) propagates analytic equalities over the connected component. The finitely many noncollision conditions hold on a dense subset. This argument needs neither a global cell decomposition nor a measurable choice of a path for each column.
6. **Produce regular witnesses.** A failed replay bounds the range of the free coordinates on the selected component. For $s$ strict guards of degree at most $D$, [GateBarrier.lean](Feasibility/GateBarrier.lean) proves compactness of positive superlevel sets for $\prod_i P_i(x)/(1+\|x\|^2)^{sD+1}$. [GateWires.lean](Feasibility/GateWires.lean) computes that score with $s+1$ auxiliary variables. The equations have degree at most $2D+3$, independent of $s$. [BlockSard.lean](Feasibility/BlockSard.lean) proves nullity of the critical tilts on local charts. [BlockKKTTrial.lean](Feasibility/BlockKKTTrial.lean) and [BlockReduction.lean](Feasibility/BlockReduction.lean) use a common regular tilt and construct the corresponding multipliers. [BlockRecipeDegree.lean](Feasibility/BlockRecipeDegree.lean) checks the degree of the actual stationarity equations.
7. **Share the parameter list.** [GateCompile.lean](Feasibility/GateCompile.lean) constructs one finite family indexed by a coordinate mask, gate routing and gate certificates. The real values of the shared parameters are variables. With $d=2r$, the projected matrix and $r$ columns have $d^2+dr$ coordinates. The system has dimension parameter $k=d^2+dr+h+r-r^2$ for $h$ shared values. The saving is $r^2-h-r$. [BlockCircuitCounts.lean](Feasibility/BlockCircuitCounts.lean) and [BlockCubeCounts.lean](Feasibility/BlockCubeCounts.lean) bound both the number of local paths and the number of global descriptions.

## Projected covering estimate

[GridCover.lean](Feasibility/GridCover.lean) proves `Feasibility.Grid.uniform`. Consider $B$ systems of $v-k$ polynomial equations in $v$ real variables of degree at most $D$. Fix a coordinate projection and a mesh $\rho>0$. A sequence of perturbed fibers covers the regular zeros in the following sense.

- For every zero at which the derivative is surjective, its projection is within coordinatewise distance $\rho$ of the projected fiber at all sufficiently late stages. The first such stage can depend on the zero.
- At each stage, the projected fiber inside $[-2,2]$ in every visible coordinate has a grid of radius $\rho$ with at most

$$
B\,[3(2D+1)]^v\,\lceil 5/\rho\rceil^k
$$

points. The theorem allows singular zeros elsewhere and unbounded hidden variables. The two approximation steps are distinct.

**Proof of the count.** [GridGeneric.lean](Feasibility/GridGeneric.lean) perturbs the right-hand sides to avoid grid faces of codimension greater than $k$. Every such face has image of measure zero by the dimension inequality and the Jacobian theorem. Surjectivity gives the local approximation at regular zeros. In each occupied closed cell, minimize

$$
\sum_i x_i^{2D+2}+t\sum_j(F_j(x)-y_j)^2 .
$$

[GridFaces.lean](Feasibility/GridFaces.lean) proves that a single sufficiently large $t$ works for the finite collection of cells. The first term gives compact sublevel sets. The minimizing point can have at most $k$ active sides. On every free coordinate, stationarity gives an equation $x_i^{2D+1}=f_i(x)$ with $\deg f_i<2D+1$. On active coordinates the values are fixed.

[GridRoots.lean](Feasibility/GridRoots.lean) bounds the number of solutions of the resulting system by $(2D+1)^v$. Reduction of powers spans polynomial evaluations by monomials of individual exponents below $2D+1$. Interpolation on any finite set of distinct solutions then bounds its cardinality. [GridCount.lean](Feasibility/GridCount.lean) records three possible statuses per coordinate and at most $k$ interval addresses. Within each class the minimizer determines its cell. This gives the displayed count directly.

## From the count to a fixed hard instance

[BlockPolynomial.lean](Feasibility/BlockPolynomial.lean) combines the grid with the sampled matrix law, the separation estimates and the joint density bounds. [BlockProbability.lean](Feasibility/BlockProbability.lean) gives a single matrix that works for all starting configurations. The argument avoids taking a probability union over memory states. [SurvivorRun.lean](Feasibility/SurvivorRun.lean) iterates the local cuts while preserving positive volume. [FixedReplay.lean](Feasibility/FixedReplay.lean) completes the surviving table to one fixed map. [WordAverage.lean](Feasibility/WordAverage.lean) rules out zero calls by comparing disjoint balls. [HighPrecision.lean](Feasibility/HighPrecision.lean) puts the quantifiers and constants together.

## Verification

Follow the [build instructions](README.md#reproduce-the-checks). The full declarations are printed in [statements.txt](statements.txt). The named results in [kernel.log](kernel.log) include both final theorems and the projected covering theorem. [Audit.lean](Audit.lean) checks transitive dependencies for every project theorem. The separate finite Python regression plays no role in the polynomial covering proof.


The optional [ProofTrace.lean](ProofTrace.lean) checks the dependency graph of each endpoint separately. It verifies 26 selected dependencies shared by both proofs and the extra positive-call theorem for the scalar result. It reads the types and proof terms stored in the checked environment. [proof-trace.txt](proof-trace.txt) contains the output.

```bash
lake build Feasibility
lake env lean -t0 -DwarningAsError=true ProofTrace.lean
```
