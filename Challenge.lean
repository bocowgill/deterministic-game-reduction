/-
Game and feasible-history definitions adapted from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Real.Basic

/-!
# Reducing uniform Nash equilibrium payoff existence in finite stochastic games to games with deterministic transitions and one unit prize per stage

The theorem compares the universal existence assertions for three classes of finite games.
The game-specific corollary adds one strategic player to obtain a deterministic counterexample.
-/

@[expose] public section

open scoped ENNReal

/- Game and feasible-history definitions adapted from the vendored Formal Conjectures
files from commit 326cddb8eee07ae19c82d4adee81af8288eac55b (Apache-2.0). -/
namespace StochasticGame

/-- A finite-state stochastic game. Each player has nonempty finite actions at each state. -/
structure Game (I S : Type) where
  Action : I → S → Type
  actionFintype : ∀ i s, Fintype (Action i s)
  actionNonempty : ∀ i s, Nonempty (Action i s)
  transition : ∀ s, (∀ i, Action i s) → PMF S
  reward : ∀ (_i : I) (s : S), (∀ j, Action j s) → ℝ

attribute [instance] Game.actionFintype Game.actionNonempty

variable {I S : Type}

namespace Game

variable (G : Game I S)

/-- A simultaneous action profile at a state. -/
abbrev JointAction (s : S) := ∀ i, G.Action i s

/-- A public state and the action profile chosen there. -/
abbrev Stage := Σ s : S, G.JointAction s

/-- A finite public pre-action record, before imposing transition feasibility. -/
structure RawHistory where
  past : List G.Stage
  current : S

namespace RawHistory

/-- The first public state, including histories of length zero. -/
def initialState (h : G.RawHistory) : S :=
  match h.past with
  | [] => h.current
  | x :: _ => x.1

/-- Transition feasibility of a public record; chosen actions are legal by their types. -/
def feasiblePast : List G.Stage → S → Prop
  | [], _ => True
  | x :: xs, s => G.transition x.1 x.2 (initialState G ⟨xs, s⟩) ≠ 0 ∧
      feasiblePast xs s

/-- Every recorded transition has positive probability in the game. -/
def Feasible (h : G.RawHistory) : Prop := feasiblePast G h.past h.current

@[simp]
lemma feasible_nil (s : S) : Feasible G ⟨[], s⟩ := trivial

private lemma initialState_append_singleton (xs : List G.Stage) (s s' : S)
    (a : G.JointAction s) :
    initialState G ⟨xs ++ [⟨s, a⟩], s'⟩ = initialState G ⟨xs, s⟩ := by
  cases xs <;> rfl

lemma feasiblePast_append_singleton {xs : List G.Stage} {s s' : S}
    (h : feasiblePast G xs s) (a : G.JointAction s) (hp : G.transition s a s' ≠ 0) :
    feasiblePast G (xs ++ [⟨s, a⟩]) s' := by
  induction xs with
  | nil => exact ⟨hp, trivial⟩
  | cons x xs ih =>
    change G.transition x.1 x.2 (initialState G ⟨xs ++ [⟨s, a⟩], s'⟩) ≠ 0 ∧ _
    rw [initialState_append_singleton]
    exact ⟨h.1, ih h.2⟩

end RawHistory

/-- A feasible public pre-action history. No strategy-probability restriction is imposed. -/
abbrev History := {h : G.RawHistory // h.Feasible G}

namespace History

variable {G}

/-- The publicly observed current state. -/
def current (h : G.History) : S := h.1.current

/-- The completed public state-action stages. -/
def past (h : G.History) : List G.Stage := h.1.past

/-- The history before the first stage, starting at `s`. -/
def initial (s : S) : G.History := ⟨⟨[], s⟩, trivial⟩

/-- Append the realized actions and a possible next state. -/
def extend (h : G.History) (a : G.JointAction h.current) (s' : S)
    (hp : G.transition h.current a s' ≠ 0) : G.History :=
  ⟨{past := h.past ++ [Sigma.mk h.current a], current := s'}, by
    exact RawHistory.feasiblePast_append_singleton G h.2 a hp⟩

end History

/-- A behavioral strategy uses only the public pre-action history. -/
abbrev Strategy (i : I) := (h : G.History) → PMF (G.Action i h.current)

/-- Independent behavioral strategies, one for each player. -/
abbrev Profile := ∀ i, G.Strategy i

/-- Change exactly one player's strategy. Deviations may use arbitrary public histories. -/
noncomputable def revise (σ : G.Profile) (i : I) (τ : G.Strategy i) : G.Profile :=
  by classical exact Function.update σ i τ

end Game

end StochasticGame

namespace PalomarReduction

open StochasticGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- Expected total reward over the next `n` stages from a feasible public history.
The action law is the product of the players' behavioral distributions. -/
def total (G : Game I S) (σ : G.Profile) (i : I) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => by
      classical
      exact ∑ a : G.JointAction h.current,
        (∏ j, σ j h (a j)).toReal * (G.reward i h.current a +
          ∑ t, (G.transition h.current a t).toReal *
            if ht : G.transition h.current a t ≠ 0 then total G σ i n (h.extend a t ht) else 0)

/-- Expected average reward from the public initial state. -/
def average (G : Game I S) (s : S) (σ : G.Profile) (i : I) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * total G σ i n (Game.History.initial s)

/-- One payoff vector works for all accuracies. For each accuracy one profile and
one threshold work for every initial state, longer horizon and unilateral deviation. -/
def HasUniformPayoff (G : Game I S) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε → ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧
    ∀ (s : S) (i : I) (N : ℕ), H ≤ N →
      |average G s σ i N - v i s| ≤ ε ∧
      ∀ τ : G.Strategy i, average G s (G.revise σ i τ) i N ≤ average G s σ i N + ε

/-- At every state and joint action the transition is a point mass. -/
def Deterministic (G : Game I S) : Prop :=
  ∀ s a, ∃ t, G.transition s a = PMF.pure t

/-- Each stage pays 1 to exactly one player and 0 to the others. -/
def UnitPrize (G : Game I S) : Prop := by
  classical
  exact ∀ s a, ∃ i, ∀ j, G.reward j s a = if j = i then 1 else 0

/-- Universal existence for arbitrary finite transition laws. -/
def UniversalFinite : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S), HasUniformPayoff G

/-- Universal existence with deterministic transitions and arbitrary stage rewards. -/
def UniversalDeterministic : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S), Deterministic G → HasUniformPayoff G

/-- Universal existence with deterministic transitions and one unit prize per stage. -/
def UniversalUnitPrize : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S),
    Deterministic G → UnitPrize G → HasUniformPayoff G

set_option warn.sorry false in
/-- The three universal uniform Nash equilibrium payoff existence assertions are equivalent. -/
theorem fullReduction :
    (UniversalFinite ↔ UniversalDeterministic) ∧
    (UniversalDeterministic ↔ UniversalUnitPrize) := by
  sorry

set_option warn.sorry false in
/-- A counterexample gives a deterministic counterexample with one extra player. -/
theorem deterministicCounterexample (G : Game I S) (h : ¬ HasUniformPayoff G) :
    ∃ (T : Type) (finite : Fintype T) (D : Game (Option I) T),
      Deterministic D ∧ ¬ @HasUniformPayoff (Option I) T _ finite D := by
  sorry

end
end PalomarReduction
