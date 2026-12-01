module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # Perturbations of normalized finite tree weights -/

@[expose] public section

namespace DeterministicGame

/-- A common relative perturbation of edge weights yields the corresponding
powers of the perturbation factors for each sum of tree weights. -/
theorem tree_weight_comparison {T A : Type*} (trees : Finset T)
    (edges : T → Finset A) (k : ℕ) (hcard : ∀ t ∈ trees, (edges t).card = k)
    (p q : A → ℝ) (L U : ℝ) (hL : 0 ≤ L)
    (nonneg : ∀ a, 0 ≤ p a)
    (lower : ∀ a, L * p a ≤ q a) (upper : ∀ a, q a ≤ U * p a) :
    L ^ k * (∑ t ∈ trees, ∏ a ∈ edges t, p a) ≤
        (∑ t ∈ trees, ∏ a ∈ edges t, q a) ∧
      (∑ t ∈ trees, ∏ a ∈ edges t, q a) ≤
        U ^ k * (∑ t ∈ trees, ∏ a ∈ edges t, p a) := by
  have qnonneg (a : A) : 0 ≤ q a := (mul_nonneg hL (nonneg a)).trans (lower a)
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum
  · intro t ht
    have h := Finset.prod_le_prod₀ (s := edges t)
      (fun a _ ↦ mul_nonneg hL (nonneg a)) (fun a _ ↦ lower a)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, hcard t ht] using h
  · intro t ht
    have h := Finset.prod_le_prod₀ (s := edges t) (fun a _ ↦ qnonneg a) (fun a _ ↦ upper a)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, hcard t ht] using h

/-- Normalizing the tree weights doubles the relative comparison, once for
the chosen weight and once for the sum of all weights. -/
theorem normalized_weight_comparison {S : Type*} (states : Finset S)
    (p q : S → ℝ) (L U : ℝ) (hL : 0 < L) (hU : 0 < U)
    (pnonneg : ∀ s ∈ states, 0 ≤ p s) (pSum : 0 < ∑ s ∈ states, p s)
    (lower : ∀ s ∈ states, L * p s ≤ q s) (upper : ∀ s ∈ states, q s ≤ U * p s)
    (i : S) (hi : i ∈ states) :
    (L / U) * (p i / ∑ s ∈ states, p s) ≤ q i / ∑ s ∈ states, q s ∧
      q i / ∑ s ∈ states, q s ≤ (U / L) * (p i / ∑ s ∈ states, p s) := by
  let P := ∑ s ∈ states, p s
  let Q := ∑ s ∈ states, q s
  change (L / U) * (p i / P) ≤ q i / Q ∧ q i / Q ≤ (U / L) * (p i / P)
  have pPos : 0 < P := pSum
  have qLo : L * P ≤ Q := by
    dsimp [P, Q]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum lower
  have qHi : Q ≤ U * P := by
    dsimp [P, Q]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum upper
  have qPos : 0 < Q := (mul_pos hL pPos).trans_le qLo
  constructor
  · calc
      (L / U) * (p i / P) = (L * p i) / (U * P) := by
        field_simp
      _ ≤ (L * p i) / Q :=
        div_le_div_of_nonneg_left (mul_nonneg hL.le (pnonneg i hi)) qPos qHi
      _ ≤ q i / Q := div_le_div_of_nonneg_right (lower i hi) qPos.le
  · calc
      q i / Q ≤ (U * p i) / Q := div_le_div_of_nonneg_right (upper i hi) qPos.le
      _ ≤ (U * p i) / (L * P) :=
        div_le_div_of_nonneg_left (mul_nonneg hU.le (pnonneg i hi)) (mul_pos hL pPos) qLo
      _ = (U / L) * (p i / P) := by
        field_simp

#print axioms tree_weight_comparison
#print axioms normalized_weight_comparison

end DeterministicGame
