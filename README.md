# Reduction to deterministic stochastic games

This is a work-in-progress Lean formalization for review. The target is the equivalence between uniform Nash payoff existence in all finite stochastic games, in games with deterministic transitions, and in deterministic games that award one unit prize per date.

Each player independently randomizes at public state-action histories. One profile per accuracy must work from all initial states, against every unilateral behavioral deviation, and at every sufficiently large finite horizon. A single payoff vector must serve all accuracies. [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957) · [Lean target](DeterministicGame/Target.lean)

Working paper forthcoming. OpenAI Codex helped with the Lean formalization.

## Lean verification

- The scored audit of a transition row has zero expected score under truthful sampling. A biased row admits a profitable challenge. A finite-tree accounting identity bounds the weighted incidence of testing. [Transition audit](DeterministicGame/TransitionAudit.lean)
- The continuation-ceiling transport preserves the conditional expectation under every action law, including an arbitrary unilateral override. [Likelihood-ratio transport](DeterministicGame/LikelihoodTransport.lean)
- Integer tickets and a passive residual claimant give exact prize totals and durations. The encoded game has deterministic transitions, exactly one recipient per date, and forced actions between decision dates. [Prize blocks](DeterministicGame/PrizeBlocks.lean) · [Encoded game](DeterministicGame/UnitPrizeGame.lean)
- The uniform-payoff transfer lemmas treat exact preservation at full blocks, uniform payoff perturbations, and extraction of a single target by compactness. The full-block transfer takes the concrete expected-payoff identities as hypotheses. [Uniform payoff transfer](DeterministicGame/UniformTransfer.lean)

- A source public history embeds into the prize game, including histories that are null under a given profile. The encoding commutes with appending a full block. Projecting a lifted unilateral deviation recovers the original deviation, and the joint product probabilities agree at a decision date. [Public-history correspondence](DeterministicGame/BlockHistories.lean)
- Each turn marginal follows the original stochastic game's kernel, and finite-horizon average payoffs equal the sum of integrals against those marginals. [Trajectory identities](DeterministicGame/FiniteTrajectory.lean) · [Prizes along an encoded block](DeterministicGame/BlockTurns.lean)

## Open proof obligations

The two implications from a larger game class to a smaller one are proved. The converse implications remain open in the Lean development. In particular, the two blocks of formal verification above have yet to be assembled into the expected-payoff equality across a whole block. [Proof map](PROOF.md)

1. Complete the expected-payoff correspondence between the original and prize games. In particular, match the laws at decision dates for an arbitrary profile and for every unilateral override. Use the uniform perturbation and compactness lemmas to pass from integer ticket allocations to real rewards.
2. Connect the finite-tree audit to the expected averages of the deterministic simulator. Then prove the adaptive transition extraction theorem. It requires robust independent-opponent minmax bounds at all histories, conditional occupation extraction, finite stopping certificates, and transport of their Bellman inequalities across history-dependent transition rules.

The review snapshot records the verified components and the exact target. A Palomar submission of the full result requires proved versions of both converse implications and a matching Challenge and Solution comparison.

## Local verification

Every included Lean module passed a serial warnings-as-errors replay. The reported theorems use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored stochastic-game definitions match [the frozen Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) and retain their [Apache-2.0 license](FormalConjecturesForMathlib/LICENSE). The license for new material is pending review.
