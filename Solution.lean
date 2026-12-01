module

public import DeterministicGame.DeterministicReduction

/-! # The payoff-recurrence bridge and the standalone reduction -/

@[expose] public section

open scoped ENNReal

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

private theorem total_eq (G : Game I S) (σ : G.Profile) (i : I)
    (n : ℕ) (h : G.History) :
    total G σ i n h =
      (DeterministicGame.RelativeRows.nominal G).historyTotal (by simp) σ i n h := by
  induction n generalizing h with
  | zero => simp [total]
  | succ n ih =>
    rw [DeterministicGame.RelativeRows.historyTotal_succ]
    simp only [total, DeterministicGame.RelativeRows.nominal, Game.jointPMF_apply,
      DeterministicGame.feasibleContinuation, ih]

private theorem average_eq (G : Game I S) (s : S) (σ : G.Profile) (i : I) (n : ℕ) :
    average G s σ i n = G.expectedAverage s σ i n := by
  rw [average, total_eq, Game.expectedAverage,
    ← DeterministicGame.RelativeRows.nominal_expectedAverageFrom,
    DeterministicGame.RelativeRows.expectedAverage_eq_historyTotal]

private theorem uniform_iff (G : Game I S) :
    HasUniformPayoff G ↔ G.HasUniformPayoffs (fun _ _ ↦ True) := by
  simp only [HasUniformPayoff, Game.HasUniformPayoffs, Game.UniformWitness, average_eq, true_and]

/-- The three universal uniform Nash equilibrium payoff existence assertions are equivalent. -/
theorem fullReduction :
    (UniversalFinite ↔ UniversalDeterministic) ∧
    (UniversalDeterministic ↔ UniversalUnitPrize) := by
  simpa only [UniversalFinite, UniversalDeterministic, UniversalUnitPrize, uniform_iff,
    DeterministicGame.FullReduction, DeterministicGame.UniversalFinite,
    DeterministicGame.UniversalDeterministic, DeterministicGame.UniversalUnitPrize,
    Deterministic, UnitPrize, DeterministicGame.HasDeterministicTransitions,
    DeterministicGame.HasUnitPrize]
    using DeterministicGame.fullReduction

/-- A counterexample gives a deterministic counterexample with one extra player. -/
theorem deterministicCounterexample (G : Game I S) (h : ¬ HasUniformPayoff G) :
    ∃ (T : Type) (finite : Fintype T) (D : Game (Option I) T),
      Deterministic D ∧ ¬ @HasUniformPayoff (Option I) T _ finite D := by
  obtain ⟨K,L,M,hD,hbad⟩ := DeterministicGame.exists_deterministic_simulator_counterexample
    G (fun hu ↦ h ((uniform_iff G).2 hu))
  exact ⟨_, inferInstance, _, hD, fun hu ↦ hbad ((uniform_iff _).1 hu)⟩

end
end PalomarReduction

#print axioms PalomarReduction.fullReduction
#print axioms PalomarReduction.deterministicCounterexample
