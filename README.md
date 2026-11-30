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
- Given convergence of the augmented upper minmax and a bound comparing its limit to the nominal floor, one threshold works across players, histories, admissible row rules, and fixed opposing strategies. The discounted comparison for fixed stationary choices is verified by eliminating states, with an error uniform in the discount. A separate lemma transfers the discounted limit to finite horizons when the discounted values have summable variation. [Off-path threshold](DeterministicGame/OffPathFloor.lean) · [State elimination](DeterministicGame/DiscountedRows.lean) · [Horizon limits](DeterministicGame/HorizonLimits.lean)
- The finite-tree correction absorbs local residuals with a rank and a quadratic potential. One corrected potential gives a bound independent of tree depth, with different admissible perturbations at different nodes. [Adaptive certificate](DeterministicGame/AdaptiveCertificate.lean)

## Open proof obligations

The stochastic-to-deterministic implication remains open in Lean. The minmax comparison needs the finite-game convergence and discounted optimization results that connect the checked matrix bound to the nominal floor. Adaptive extraction needs conditional occupation and stopping-tree construction, convergence of the feasible regional payoff sets, and verification of the local rank and variance estimates for the actual game. The scored deterministic simulator also needs an end-to-end expected-payoff comparison. [Proof map](PROOF.md)

## Local verification

Every included Lean module passed a serial warnings-as-errors replay. The reported theorems use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored stochastic-game definitions match [the frozen Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) and retain their [Apache-2.0 license](FormalConjecturesForMathlib/LICENSE). The license for new material is pending review.
