# Reducing uniform Nash equilibrium payoff existence in finite stochastic games to games with deterministic transitions and one unit prize per stage

Does every finite stochastic game with simultaneous moves and public monitoring admit a uniform Nash equilibrium payoff? The question asks whether one can choose a payoff vector and approximate it by Nash play with a single strategy profile per accuracy, valid at every sufficiently long finite horizon. General multiplayer existence remains open. [Neyman (2026), §3.6](https://arxiv.org/html/2611.01151v1#S3.SS6) · [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957)

We show that the uniform Nash equilibrium payoff existence problem for finite stochastic games with public monitoring reduces to a subclass with deterministic transitions and simple stage payoffs. Universal existence is equivalent even if, at each stage, one player receives 1 and all others receive 0. The first reduction also shows that any counterexample yields a deterministic-transition counterexample with exactly one additional strategic player.

**Working paper forthcoming.** OpenAI Codex helped formalize the result in Lean.

## Model and solution concept

There are finitely many players, states, and available actions at each state. At stage $`t`$, players observe the current state $`s_t`$ and simultaneously choose actions. The joint action $`a_t`$ and the state determine each player's stage payoff $`g_i(s_t,a_t)`$ and the distribution of the next state. Realized actions and states are public. Each player can condition their mixed action on the entire feasible public history. Randomization is independent across players conditional on that history.

For a strategy profile $`\sigma`$ and initial state $`s`$, let

```math
\gamma_i^N(s,\sigma)
=\mathbb{E}_{s,\sigma}\!\left[\frac{1}{N}\sum_{t=1}^{N}g_i(s_t,a_t)\right].
```

A vector $`v=(v_i(s))_{i,s}`$ is a **uniform Nash equilibrium payoff** if, for every $`\varepsilon>0`$, there are one behavioral profile $`\sigma^\varepsilon`$ and one integer $`N_\varepsilon\ge1`$ such that for every initial state $`s`$, player $`i`$, horizon $`N\ge N_\varepsilon`$, and unilateral behavioral deviation $`\tau_i`$,

```math
\left|\gamma_i^N(s,\sigma^\varepsilon)-v_i(s)\right|\le\varepsilon,
\qquad
\gamma_i^N(s,\tau_i,\sigma_{-i}^\varepsilon)
\le\gamma_i^N(s,\sigma^\varepsilon)+\varepsilon.
```

The vector is fixed before accuracy is chosen. The profile and threshold are fixed before the horizon and deviation are chosen. The Nash comparison is evaluated from each initial state and permits deviations on every feasible public history. [Lean model and payoff definition](FormalConjecturesForMathlib/GameTheory/StochasticGame/Equilibrium.lean)

## Reduction theorem

The following universal existence statements are equivalent.

1. Every finite stochastic game in this model has a uniform Nash equilibrium payoff.
2. Every such game with **deterministic transitions** has a uniform Nash equilibrium payoff. The current state and joint action determine the next state with probability one.
3. Every such game with deterministic transitions and **one unit prize per stage** has a uniform Nash equilibrium payoff. For every state and joint action, one player receives 1 and everyone else receives 0.

All three assertions use the full class of independently randomized behavioral strategies. The first reduction also gives a game-specific implication. If a finite stochastic game lacks a uniform Nash equilibrium payoff, a deterministic simulator of that game with exactly one additional strategic player also lacks one. [Precise statement](DeterministicGame/Target.lean) · [Reduction and counterexample transfer](DeterministicGame/DeterministicReduction.lean)

## Proof outline

1. **Simulate chance moves with a strategic player.** After the original players choose their actions, the added player names a legal successor. At the same time, the original players choose whether to challenge the successor distribution, before seeing the named state. Sampling from the prescribed distribution gives zero expected audit score. A biased distribution gives the original players a profitable challenge at sufficiently high audit stakes. Uniform equilibria in these simulators yield profiles with arbitrarily small unilateral gains at arbitrarily large horizons under slightly perturbed transition laws. At any given accuracy and perturbation tolerance, the profile and the perturbed law are fixed before the horizons are chosen. [Simulator and payoff comparison](DeterministicGame/AuditSimulation.lean)
2. **Transfer the existence implication to the original game.** The simulator witnesses give finite public stopping plans with arbitrarily small cost. The cost includes the probability of timing out and the gap between deviation payoff bounds and prescribed expected payoffs. Failure of uniform equilibrium payoff existence in the original game gives a positive lower bound on this cost. The proof preserves a positive lower bound at one fixed relative transition tolerance, even when the perturbed probabilities vary with the public history and the plans have arbitrary depth. The two bounds contradict each other. [Stopping costs](DeterministicGame/AdaptiveSmallTrees.lean) · [Positive lower bound under perturbations](DeterministicGame/TransportCertificate.lean)
3. **Encode stage rewards as a sequence of unit prizes.** Normalize the original rewards and approximate them by integer prize counts. Each block begins with an original decision and continues with forced moves. Every stage awards a unit prize, with any residual prizes going to a passive player. At complete-block horizons, the expected rewards reproduce the rounded payoffs, including under lifted unilateral deviations. Uniform approximation and compactness recover a single payoff vector for the original game. [Block payoff correspondence](DeterministicGame/BlockPayoffs.lean) · [Unit-prize equivalence](DeterministicGame/Rounding.lean)

## Lean formalization

The main declaration is `DeterministicGame.fullReduction`. The declaration `DeterministicGame.exists_deterministic_simulator_counterexample` gives the counterexample implication for an individual game. The detailed proof notes trace the dependencies, including the uniform minmax punishments, the monitored strategies for closed regions, and the fixed-tolerance estimates. [Lean theorems](DeterministicGame/DeterministicReduction.lean) · [Proof notes](PROOF.md)

The standalone statement defines expected finite-horizon payoffs by recursion on feasible public histories. The Solution proves that those payoffs agree with the trajectory-based definition and derives both the reduction and the counterexample implication. Comparator selects both declarations. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json)

All 173 Lean modules passed a serial replay on Lean 4.35.0 without warnings. Both Solution declarations use only `propext`, `Classical.choice`, and `Quot.sound` transitively. The project pins Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. To build from the project root with Elan installed, run

```sh
lake exe cache get
lake --wfail build Solution Challenge
```

This repository is released under Apache-2.0. The game definitions adapted from the frozen Formal Conjectures source and the Sturm–Tarski backport retain their original Apache-2.0 notices. [Repository license](LICENSE) · [Frozen Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) · [Vendored license](FormalConjecturesForMathlib/LICENSE) · [Sturm–Tarski provenance](SturmTarskiBackport/README.md)
