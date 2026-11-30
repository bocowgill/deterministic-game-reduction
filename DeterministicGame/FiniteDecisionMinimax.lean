module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sion

/-! # Statistical decision rules against a finite adversary -/

@[expose] public section

namespace DeterministicGame

/-- If every mixture of adversary choices has a pure decision with small
error, a single mixed decision has small error against every adversary
choice. This instantiates Sion's theorem on the two finite simplices. -/
theorem finite_decision_minimax {D J : Type*} [Fintype D] [Nonempty D] [Fintype J] [Nonempty J]
    (error : D → J → ℝ) (bound : ℝ)
    (reply : ∀ q ∈ stdSimplex ℝ J, ∃ d, (∑ j, q j * error d j) ≤ bound) :
    ∃ p ∈ stdSimplex ℝ D, ∀ j, (∑ d, p d * error d j) ≤ bound := by
  classical
  let X := stdSimplex ℝ D
  let Y := stdSimplex ℝ J
  let f (p : D → ℝ) (q : J → ℝ) := ∑ d, p d * ∑ j, q j * error d j
  have xne : X.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩
  have yne : Y.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩
  have cx : Convex ℝ X := convex_stdSimplex ℝ D
  have cy : Convex ℝ Y := convex_stdSimplex ℝ J
  have contL (q : J → ℝ) : Continuous (fun p ↦ f p q) := by
    dsimp only [f]
    fun_prop
  have contR (p : D → ℝ) : Continuous (f p) := by
    dsimp only [f]
    fun_prop
  have cvx (q : J → ℝ) : ConvexOn ℝ X (fun p ↦ f p q) := by
    refine ⟨cx, fun p _ r _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have ccv (p : D → ℝ) : ConcaveOn ℝ Y (f p) := by
    refine ⟨cy, fun q _ r _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨p, hp, q, hq, hs⟩ := Sion.exists_isSaddlePointOn
    (f := f) xne cx (isCompact_stdSimplex ℝ D)
    (fun q _ ↦ (contL q).lowerSemicontinuous.lowerSemicontinuousOn X)
    (fun q _ ↦ (cvx q).quasiconvexOn)
    cy yne (isCompact_stdSimplex ℝ J)
    (fun p _ ↦ (contR p).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun p _ ↦ (ccv p).quasiconcaveOn)
  obtain ⟨d, hd⟩ := reply q hq
  refine ⟨p, hp, fun j ↦ ?_⟩
  have he := hs (Pi.single d 1) (single_mem_stdSimplex ℝ d) (Pi.single j 1) (single_mem_stdSimplex ℝ j)
  simpa only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] using he.trans (by simpa [f, Pi.single_apply, Finset.sum_ite_eq'] using hd)

#print axioms finite_decision_minimax

end DeterministicGame
