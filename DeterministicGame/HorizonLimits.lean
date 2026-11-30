module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Finite-horizon convergence from a discounted curve with summable variation -/

@[expose] public section

open Filter
open scoped Topology

namespace DeterministicGame

/-- A waning contraction applied once per date tracks its fixed points when
their successive distances are summable. This is the comparison used for
normalized finite-horizon and discounted Bellman recursions. -/
theorem track_contracting_fixed_points {V : Type*} [PseudoMetricSpace V]
    (F : ℕ → V → V) (w v : ℕ → V)
    (iterate : ∀ n, w (n + 1) = F n (w n))
    (fixed : ∀ n, v (n + 1) = F n (v (n + 1)))
    (contract : ∀ n x y, dist (F n x) (F n y) ≤ (n : ℝ) / (n + 1) * dist x y)
    (variation : Summable (fun n ↦ dist (v n) (v (n + 1)))) :
    Tendsto (fun n ↦ dist (w n) (v n)) atTop (𝓝 0) := by
  let d (n : ℕ) := dist (v n) (v (n + 1))
  let e (n : ℕ) := dist (w n) (v n)
  let tail (n : ℕ) := (∑' j, d j) - ∑ j ∈ Finset.range n, d j
  have tail_nonneg (n : ℕ) : 0 ≤ tail n :=
    sub_nonneg.mpr (variation.sum_le_tsum _ (fun _ _ ↦ dist_nonneg))
  have tail_step (n : ℕ) : tail n = d n + tail (n + 1) := by
    simp only [tail, Finset.sum_range_succ]
    ring
  have tail_limit : Tendsto tail atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ ∑' j, d j) atTop (𝓝 (∑' j, d j)) :=
      tendsto_const_nhds
    simpa only [d, sub_self] using hconst.sub variation.hasSum.tendsto_sum_nat
  have prog (n : ℕ) : ((n : ℝ) + 1) * e (n + 1) ≤ n * (e n + d n) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have htri : dist (w n) (v (n + 1)) ≤ e n + d n := dist_triangle _ _ _
    have he : e (n + 1) ≤ n / (n + 1 : ℝ) * (e n + d n) := by
      dsimp only [e]
      conv_lhs => rw [iterate n, fixed n]
      exact (contract n _ _).trans (mul_le_mul_of_nonneg_left htri
        (div_nonneg (Nat.cast_nonneg n) hn.le))
    calc
      _ ≤ ((n : ℝ) + 1) * (n / (n + 1 : ℝ) * (e n + d n)) :=
        mul_le_mul_of_nonneg_left he hn.le
      _ = _ := by field_simp
  have partialBound (n : ℕ) : (n : ℝ) * (e n + tail n) ≤
      ∑ j ∈ Finset.range n, tail (j + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have ht := tail_step n
      nlinarith only [prog n, ih, congrArg (fun x ↦ (n : ℝ) * x) ht]
  have hces := (tail_limit.comp (tendsto_add_atTop_nat 1)).cesaro
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hces
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := (mul_le_mul_of_nonneg_left (partialBound n) (inv_nonneg.mpr hn'.le))
  rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at hh
  exact (le_add_of_nonneg_right (tail_nonneg n)).trans hh

/-- The two sequences have the same limit under summable variation. -/
theorem tendsto_of_tracking {V : Type*} [PseudoMetricSpace V]
    (w v : ℕ → V) (l : V) (hv : Tendsto v atTop (𝓝 l))
    (he : Tendsto (fun n ↦ dist (w n) (v n)) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 l) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := he.add (tendsto_iff_dist_tendsto_zero.mp hv)
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _)
  simpa only [add_zero] using h

#print axioms track_contracting_fixed_points

end DeterministicGame
