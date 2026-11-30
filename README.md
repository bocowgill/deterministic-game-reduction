# Reduction to deterministic stochastic games

Lean proves that universal uniform Nash payoff existence for finite games with deterministic transitions is equivalent to universal existence for deterministic games that award one unit prize per date. The reduction from arbitrary stochastic transitions to deterministic transitions remains in development.

Each player independently randomizes at public state-action histories. One profile per accuracy must work from all initial states, against every unilateral behavioral deviation, and at every sufficiently large finite horizon. A single payoff vector must serve all accuracies. [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957) · [Lean target](DeterministicGame/Target.lean)

Working paper forthcoming. OpenAI Codex helped with the Lean formalization.

## Lean verification

- The scored audit of a transition row has zero expected score under truthful sampling. A biased row admits a profitable challenge. A finite-tree accounting identity bounds the weighted incidence of testing. [Transition audit](DeterministicGame/TransitionAudit.lean)
- The continuation-ceiling transport preserves the conditional expectation under every action law, including an arbitrary unilateral override. [Likelihood-ratio transport](DeterministicGame/LikelihoodTransport.lean)
- Integer tickets and a passive residual claimant give exact prize totals and durations. The encoded game has deterministic transitions, exactly one recipient per date, and forced actions between decision dates. [Prize blocks](DeterministicGame/PrizeBlocks.lean) · [Encoded game](DeterministicGame/UnitPrizeGame.lean)
- The uniform-payoff transfer lemmas treat exact preservation at full blocks, uniform payoff perturbations, and extraction of a single target by compactness. The full-block transfer takes the concrete expected-payoff identities as hypotheses. [Uniform payoff transfer](DeterministicGame/UniformTransfer.lean)

- A source public history embeds into the prize game, including histories that are null under a given profile. The encoding commutes with appending a full block. Projecting a lifted unilateral deviation recovers the original deviation, and the joint product probabilities agree at a decision date. [Public-history correspondence](DeterministicGame/BlockHistories.lean)
- Each turn marginal follows the original stochastic game's kernel, and finite-horizon average payoffs equal the sum of integrals against those marginals. [Trajectory identities](DeterministicGame/FiniteTrajectory.lean) · [Prizes along an encoded block](DeterministicGame/BlockTurns.lean)

## Complete prize equivalence

For every independently randomized profile in the encoded prize game, the expected payoff at a complete-block horizon equals the original expected integer entitlement divided by the number of microdates. This holds for profiles formed by lifting any source deviation. A uniform approximation bound for real rewards and compactness of the finite payoff cube remove rounding and recover one payoff vector for all accuracies. [Complete-block payoff theorem](DeterministicGame/BlockPayoffs.lean) · [Prize equivalence in Lean](DeterministicGame/Rounding.lean)

## Adaptive rows and off-path minmax

- The augmented table game realizes each history-dependent transition array by drawing a fresh independent table at the physical history. Lean checks the joint law of the physical move and successor. [Augmented game](DeterministicGame/AugmentedTable.lean) · [Exact table law](DeterministicGame/CanonicalTables.lean)
- Lean computes the actual expected average by backward recursion. At any feasible physical history, a horizon-dependent physical response dominates every augmented deviation, including deviations that observe all past tables. The finite-horizon upper minmax of the augmented game is therefore a lower bound on the physical best-response payoff. [Payoff evaluation](DeterministicGame/AdaptiveEvaluation.lean) · [Response comparison](DeterministicGame/ResponseProjection.lean) · [Off-path bound](DeterministicGame/OffPathFloor.lean)
- The finite-horizon upper minmax satisfies the normalized state Bellman recursion. Lean also proves the discounted Bellman value equals the stationary upper minmax and bounds its perturbation in the actual table game uniformly in the discount and table count. With summable variation of the sampled discounted values, one threshold works across players, histories, admissible row rules, and fixed opposing strategies. [Bellman recursion](DeterministicGame/MinmaxBellman.lean) · [Discounted comparison and uniform floor](DeterministicGame/TableDiscount.lean)
- The finite-tree correction absorbs local residuals with a rank and a quadratic potential. One corrected potential gives a bound independent of tree depth, with different admissible perturbations at different nodes. [Adaptive certificate](DeterministicGame/AdaptiveCertificate.lean)

## Discounted-value regularity and adaptive stopping

- Lean proves continuity and gives an ordered-field formula for the discounted Bellman curve. It proves eventual monotonicity of each sampled coordinate and the uniform off-path lower bound conditional on unary real quantifier elimination. A separate lemma reduces a polynomial sign test to roots of a carrier polynomial or its derivative and the signs at either tail. [Discounted regularity](DeterministicGame/DiscountRegularity.lean) · [Exact formulas and off-path bound](DeterministicGame/DiscountFormula.lean) · [Root and tail witnesses](DeterministicGame/PolynomialRootWitness.lean)
- The adaptive witness gives simultaneous limits of honest payoffs and optimal deviation payoffs at every feasible public history, with one shared sequence of deadlines. Lean verifies the honest Bellman equality, the deviation Bellman inequalities, and the root regret bound. [Continuation accounts](DeterministicGame/AdaptiveAccounts.lean)
- Given terminal choices, Lean bounds the finite stopping cost independently of depth and allows a good terminal history to have different honest payoffs and deviation ceilings. [Stopping cost](DeterministicGame/AdaptiveStoppingCost.lean)
- The actual pre-action crossing hazard averages the adaptive row over the prescribed independent action law. Almost surely, the hazard of leaving the recurrent state set is summable and every proper internal cut has divergent total crossing hazard. Lean also proves an empirical flow-balance identity in expectation on every measurable trajectory event. [Pre-action law](DeterministicGame/AdaptivePreAction.lean) · [Recurrent hazards](DeterministicGame/RecurrentHazards.lean) · [Empirical flow](DeterministicGame/AdaptiveOccupation.lean)

## Open proof obligations

The stochastic-to-deterministic implication remains open in Lean. The regularity branch needs quantifier elimination for the exhibited unary formulas with real parameters. The adaptive transfer still needs to identify conditional reward and cap occupations, turn them into good terminal menus, and implement those menus and uniform punishments in the nominal game. The local rank and variance estimates for the actual perturbation certificate and the simulator's complete expected-payoff comparison also remain open. [Proof map](PROOF.md)

## Local verification

Every included Lean module passed a serial warnings-as-errors replay. The reported theorems use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored stochastic-game definitions match [the frozen Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) and retain their [Apache-2.0 license](FormalConjecturesForMathlib/LICENSE). The license for new material is pending review.
