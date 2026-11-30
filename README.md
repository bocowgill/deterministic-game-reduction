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

## Adaptive transition groundwork

Lean defines the history-dependent law on exactly the nominal feasible public histories. For each nominal row it constructs a finite catalog of admissible probability distributions. An independently randomized table from these catalogs realizes the entire adaptive array in expectation. The finite-product and normalized-weight estimates needed for the stationary minmax comparison also have checked proofs. [Adaptive law](DeterministicGame/AdaptiveRows.lean) · [Finite table mixtures](DeterministicGame/AdaptiveCatalog.lean) · [Tree weight estimates](DeterministicGame/TreeWeights.lean)

The augmented finite game now has the original physical actions and one separate table chooser. Lean checks projection of all feasible histories, preservation of physical unilateral policy changes, and the off-path one-step Bellman comparison for a supplied table mixture that realizes the adaptive row. [Augmented game and comparison](DeterministicGame/AugmentedTable.lean)

## Open proof obligations

The implication from universal deterministic-transition existence to universal finite stochastic-game existence remains open in Lean. Connect the scored simulator to the actual expected averages, then prove the adaptive transition extraction theorem. The extraction uses robust independent upper minmax bounds at all histories, conditional occupation extraction, finite stopping certificates, and transport of the Bellman inequalities over history-dependent rows. [Proof map](PROOF.md)

A Palomar package for the full reduction requires this remaining implication and a matching Challenge and Solution comparison.

## Local verification

Every included Lean module passed a serial warnings-as-errors replay. The reported theorems use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored stochastic-game definitions match [the frozen Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) and retain their [Apache-2.0 license](FormalConjecturesForMathlib/LICENSE). The license for new material is pending review.
