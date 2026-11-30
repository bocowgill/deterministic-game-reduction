# Reduction to deterministic stochastic games

Lean proves that the universal uniform Nash payoff existence question is equivalent for three classes of finite games.

- Games with arbitrary stochastic transitions.
- Games with deterministic transitions.
- Games with deterministic transitions that award exactly one unit prize per date.

Any counterexample in the first class gives a counterexample in the second through a deterministic simulator with one extra strategic player. The unit-prize equivalence uses a further prize-block encoding. These equivalences reduce the open existence question to the unit-prize class. [Main theorem](DeterministicGame/DeterministicReduction.lean) · [Proof map](PROOF.md)

Each player independently randomizes at public state-action histories. One profile per accuracy must work from all initial states, against every unilateral behavioral deviation, and at every sufficiently large finite horizon. A single payoff vector must serve all accuracies. [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957) · [Lean target](DeterministicGame/Target.lean)

Working paper forthcoming. OpenAI Codex helped with the Lean formalization.

## Lean verification

- The scored audit of a transition row has zero expected score under truthful sampling. A biased row admits a profitable challenge. A finite-tree accounting identity bounds the weighted incidence of testing. [Transition audit](DeterministicGame/TransitionAudit.lean)
- The continuation-ceiling transport preserves the conditional expectation under every action law, including an arbitrary unilateral override. [Likelihood-ratio transport](DeterministicGame/LikelihoodTransport.lean)
- Integer tickets and a passive residual claimant give exact prize totals and durations. The encoded game has deterministic transitions, exactly one recipient per date, and forced actions between decision dates. [Prize blocks](DeterministicGame/PrizeBlocks.lean) · [Encoded game](DeterministicGame/UnitPrizeGame.lean)
- A source public history embeds into the prize game, including histories that are null under a given profile. The encoding commutes with appending a full block. Projecting a lifted unilateral deviation recovers the original deviation, and the joint product probabilities agree at a decision date. [Public-history correspondence](DeterministicGame/BlockHistories.lean)
- Each turn marginal follows the original stochastic game's kernel, and finite-horizon average payoffs equal the sum of integrals against those marginals. [Trajectory identities](DeterministicGame/FiniteTrajectory.lean) · [Prizes along an encoded block](DeterministicGame/BlockTurns.lean)

## Complete prize equivalence

For every independently randomized profile in the encoded prize game, the expected payoff at a complete-block horizon equals the original expected integer entitlement divided by the number of microdates. This holds for profiles formed by lifting any source deviation. A uniform approximation bound for real rewards and compactness of the finite payoff cube remove rounding and recover one payoff vector for all accuracies. [Complete-block payoff theorem](DeterministicGame/BlockPayoffs.lean) · [Prize equivalence in Lean](DeterministicGame/Rounding.lean)

## Deterministic simulation

The simulator uses two dates per physical stage. The original players choose the physical move. A new player then names a legal successor while the original players independently decide whether to challenge its distribution. Lean proves the expected-payoff comparison at every even horizon, including against arbitrary deviations that reach histories of zero honest probability. The required audit stakes depend on the row tolerance. Uniform equilibria in the resulting simulator family give one corrected row rule and profile per accuracy whose regret is small across all sufficiently large horizons. [Simulator game](DeterministicGame/AuditGame.lean) · [Regret transfer](DeterministicGame/AuditSimulation.lean)

## Adaptive rows and off-path minmax

- The augmented table game realizes each history-dependent transition array by drawing a fresh independent table at the physical history. Lean checks the joint law of the physical move and successor. [Augmented game](DeterministicGame/AugmentedTable.lean) · [Exact table law](DeterministicGame/CanonicalTables.lean)
- Lean computes the actual expected average by backward recursion. At any feasible physical history, a horizon-dependent physical response dominates every augmented deviation, including deviations that observe all past tables. The finite-horizon upper minmax of the augmented game is therefore a lower bound on the physical best-response payoff. [Payoff evaluation](DeterministicGame/AdaptiveEvaluation.lean) · [Response comparison](DeterministicGame/ResponseProjection.lean) · [Off-path bound](DeterministicGame/OffPathFloor.lean)
- The finite-horizon upper minmax satisfies the normalized state Bellman recursion. Lean also proves the discounted Bellman value equals the stationary upper minmax and bounds its perturbation in the actual table game uniformly in the discount and table count. Lean proves summable variation of the sampled discounted values. One threshold works across players, histories, admissible row rules, and fixed opposing strategies. [Bellman recursion](DeterministicGame/MinmaxBellman.lean) · [Discounted comparison and uniform floor](DeterministicGame/TableDiscount.lean)
- The finite-tree correction absorbs local residuals with a rank and a quadratic potential. One corrected potential gives a bound independent of tree depth, with different admissible perturbations at different nodes. [Adaptive certificate](DeterministicGame/AdaptiveCertificate.lean)

## Discounted-value regularity and adaptive stopping

- Lean proves unary real quantifier elimination for the ordered-field formulas used by the Bellman recursion. The proof connects the signed pseudo-remainder chain to the pinned TauCeti Sturm–Tarski theorem, preserves all realizable sign patterns, and eliminates each finite block one scalar at a time. This gives eventual monotonicity of each sampled discounted coordinate and discharges the elimination premise of the uniform off-path lower bound. [Sturm–Tarski bridge](DeterministicGame/ScalarSturmTarski.lean) · [Quantifier elimination](DeterministicGame/UnaryElimination.lean)
- The adaptive witness gives simultaneous limits of honest payoffs and optimal deviation payoffs at every feasible public history, with one shared sequence of deadlines. Lean verifies the honest Bellman equality, the deviation Bellman inequalities, and the root regret bound. [Continuation accounts](DeterministicGame/AdaptiveAccounts.lean)
- Given terminal choices, Lean bounds the finite stopping cost independently of depth and allows a good terminal history to have different honest payoffs and deviation ceilings. [Stopping cost](DeterministicGame/AdaptiveStoppingCost.lean)
- The actual pre-action crossing hazard averages the adaptive row over the prescribed independent action law. Almost surely, the hazard of leaving the recurrent state set is summable and every proper internal cut has divergent total crossing hazard. Lean also proves an empirical flow-balance identity in expectation on every measurable trajectory event. [Pre-action law](DeterministicGame/AdaptivePreAction.lean) · [Recurrent hazards](DeterministicGame/RecurrentHazards.lean) · [Empirical flow](DeterministicGame/AdaptiveOccupation.lean)

## From adaptive trajectories to finite public trees

- Lean verifies conditional rewards and balanced finite occupations on positive-probability recurrent cells. Every occupied mode stays in the region exactly and satisfies the pure-deviation caps. Each proper cut also has an exactly closed crossing mode with arbitrarily small cap slack. [Conditional rewards](DeterministicGame/ConditionalOccupation.lean) · [Balanced modes](DeterministicGame/CellOccupation.lean) · [Cut crossings](DeterministicGame/RegionalBridge.lean)
- Convergence of the continuation accounts supplies a public record test for choosing a regional option. At one common finite date, failures of that test have arbitrarily small honest probability. Lean proves the exact timeout probability and produces arbitrarily small adaptive tree costs from adaptive witnesses, given common augmented finite-horizon and discounted minmax limits. [Public menu selection](DeterministicGame/RecordMenus.lean) · [Terminal assignment](DeterministicGame/RegionalStopping.lean) · [Small-cost trees](DeterministicGame/AdaptiveSmallTrees.lean)
- Lean proves uniform approximation of nearby regional menus by nominal ones in a strictly larger payoff box. The proof transfers cut witnesses at late finite indices, where they still cross with positive probability. [Menu stability](DeterministicGame/RegionalStability.lean)
- A positive lower certificate contradicts the small-cost trees. Lean telescopes the certificate through the actual adaptive history tree and applies the algebraic rank and variance correction once its local estimates are supplied. Lean verifies the quadratic drift and the shifted terminal bounds. [Lower certificates](DeterministicGame/RegionalCertificates.lean) · [Transport estimates](DeterministicGame/RegionalAnalytic.lean)

## Nominal trees and smooth lower bounds

- The finite timeout classifier now uses the game's actual public histories and physical transition rows. Pure-plan backward induction extends its bound to every unilateral behavioral deviation. [Public stopping trees](DeterministicGame/PublicStoppingTree.lean) · [Timeout identification](DeterministicGame/PublicTimeout.lean)
- Lean constructs independent opponents that enforce the nominal minmax limit up to any prescribed error. One threshold works after every feasible public history. The punishment is initialized at that history and works against every behavioral deviation at every sufficiently large horizon. [Uniform punishment](DeterministicGame/NominalPunishment.lean)
- Lean realizes the nominal cost as honest timeout probability plus the sum of root-ceiling gaps. One pasted profile and one threshold meet the payoff and deviation comparisons at all longer horizons. Arbitrarily cheap trees give one uniform payoff target. [Cost correspondence](DeterministicGame/NominalTreeMeaning.lean) · [Uniform implementation](DeterministicGame/NominalTreeUniform.lean)
- Every closed nominal regional menu pair has a monitored behavioral implementation. A deterministic visit schedule represents the occupation weights with bounded discrepancy. The public alarm records the first unsupported action or score crossing and starts a minmax punishment at the actual successor. Honest payoff approximation and unilateral caps use one threshold across longer horizons. [Visit schedule](DeterministicGame/WeightedVisit.lean) · [Public alarm](DeterministicGame/RegionalAlarm.lean) · [Regional controller](DeterministicGame/NominalRegionalController.lean)
- A lower-semicontinuous right-limit version of the nominal price preserves the exact Bellman and terminal inequalities. Smoothing over a common upward shift gives a twice continuously differentiable nominal certificate and preserves a positive root margin for small shifts. [Right-limit price](DeterministicGame/NominalPriceEnvelope.lean) · [Smooth nominal certificate](DeterministicGame/SmoothNominalPrice.lean)

## Transport to a fixed positive row tolerance

- A finite simplex grid reproduces each admissible product's nominal successor law for the rank calculation. The controlled rank pays for interclass jumps, and the right-limit nominal prices agree inside a closed class. [Grid reproduction](DeterministicGame/ProductGrid.lean) · [Finite patch rank](DeterministicGame/NominalPatchRank.lean)
- A smooth partition by squares combines the patch ranks. The change in the nominal price is bounded by the weighted probability of a class change and by the squared continuation displacement. The rank and a quadratic potential absorb these errors uniformly over all public histories. [Smooth partition](DeterministicGame/SquaredPatchPartition.lean) · [Actual row identities](DeterministicGame/TransportedRow.lean) · [Local estimates](DeterministicGame/LocalPatchTransport.lean)
- Convergence of the augmented minmax floors and uniform approximation of the regional menus give one strictly positive row tolerance at which the corrected certificate has a positive root margin. The certificate telescopes through trees of arbitrary depth, yielding adaptive extraction and the full equivalences. [Positive certificate](DeterministicGame/TransportCertificate.lean) · [Main theorem](DeterministicGame/DeterministicReduction.lean)

## Local verification

Every included Lean module passed a serial warnings-as-errors replay. The reported theorems use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored stochastic-game definitions match [the frozen Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) and retain their [Apache-2.0 license](FormalConjecturesForMathlib/LICENSE). The [Sturm–Tarski backport](SturmTarskiBackport/README.md) retains its upstream Apache-2.0 license. The license for new material is pending review.
