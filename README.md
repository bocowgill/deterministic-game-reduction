# Reducing the uniform Nash equilibrium question to deterministic games

**To settle uniform Nash equilibrium payoff existence for all finite stochastic games, it suffices to settle it for games with deterministic transitions and exactly one unit prize per stage.** Any counterexample gives a deterministic simulator that also lacks a uniform Nash equilibrium payoff and has one extra strategic player. The existence question remains open. [Main theorem](DeterministicGame/DeterministicReduction.lean) · [Proof notes](PROOF.md) · [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957)

**Working paper forthcoming.** OpenAI Codex helped formalize the result in Lean.

## The games and the result

At every stage, the players choose actions simultaneously and independently randomize conditional on the public history of states and actions. In a game with deterministic transitions, the current state and the chosen actions determine the next state. In the unit-prize class, at each stage one player receives 1 and every other player receives 0.

A uniform Nash equilibrium payoff is a single vector $`v`$ with a payoff $`v_i(s)`$ for each player and initial state. For every tolerance $`\varepsilon>0`$, one profile $`\sigma^\varepsilon`$ and one threshold $`H\ge 1`$ must satisfy the following inequalities for every initial state $`s`$, player $`i`$, horizon $`N\ge H`$, and unilateral behavioral deviation $`\tau_i`$. Here $`\gamma_i^N`$ is the expected average payoff over the first $`N`$ stages.

```math
\left|\gamma_i^N(s,\sigma^\varepsilon)-v_i(s)\right|\le\varepsilon,
\qquad
\gamma_i^N(s,\tau_i,\sigma_{-i}^\varepsilon)
\le\gamma_i^N(s,\sigma^\varepsilon)+\varepsilon.
```

The theorem preserves this definition for all three game classes and allows every unilateral behavioral deviation on feasible public histories. [Game and payoff definitions](FormalConjecturesForMathlib/GameTheory/StochasticGame/Equilibrium.lean) · [Lean statement](DeterministicGame/Target.lean)

## Proof outline

1. **Simulate the transitions.** An additional player names a successor after the original players choose their actions. The original players can challenge a biased successor distribution. Equilibria of these simulators yield, for each accuracy, one profile and one slightly perturbed transition rule with small unilateral gains at arbitrarily large horizons. [Simulator and comparison](DeterministicGame/AuditSimulation.lean)
2. **Recover the original transitions.** If the original game has no uniform Nash equilibrium payoff, a positive lower bound on the cost of finite stopping plans persists under sufficiently small relative transition changes, even when those changes depend on the public history. This contradicts the arbitrarily low costs implied by the simulator witnesses. [Fixed-tolerance estimate](DeterministicGame/TransportCertificate.lean) · [Adaptive transfer](DeterministicGame/DeterministicReduction.lean)
3. **Encode one prize per stage.** Replace each stage of a deterministic game with a block of unit prizes. At complete-block horizons, the encoded rewards agree with the rounded and rescaled original rewards. Uniform error bounds and compactness remove the rounding. [Block payoff correspondence](DeterministicGame/BlockPayoffs.lean) · [Unit-prize equivalence](DeterministicGame/Rounding.lean)

## Lean formalization

`DeterministicGame.fullReduction` proves that universal existence is equivalent across the unrestricted, deterministic-transition, and deterministic unit-prize classes. The separate theorem `DeterministicGame.exists_deterministic_simulator_counterexample` establishes the counterexample transfer with one extra strategic player. Both depend transitively only on `propext`, `Classical.choice`, and `Quot.sound`. [Theorems](DeterministicGame/DeterministicReduction.lean) · [Proof notes and dependencies](PROOF.md)

## Local verification

All 171 Lean modules passed a serial replay with warnings treated as errors. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run these commands from the project root with Elan installed.

```sh
lake exe cache get
lake --wfail build DeterministicGame
```

The vendored game definitions match the frozen Formal Conjectures source and retain Apache-2.0. The Sturm–Tarski backport retains its upstream Apache-2.0 license. The license for new material is pending review. [Frozen Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) · [Vendored license](FormalConjecturesForMathlib/LICENSE) · [Sturm–Tarski backport](SturmTarskiBackport/README.md)
