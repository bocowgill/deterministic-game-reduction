module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Testing a publicly prescribed transition row

In the deterministic transition simulation in `adaptive-kernel-extraction.md`, the
selector draws a successor simultaneously with the players' audit decisions. This
file verifies the finite stopped-tree score and incidence calculations. The only
independence used at a node is between the reports and the selected successor.
-/

@[expose] public section

namespace DeterministicTransitionAudit

open scoped BigOperators
noncomputable section

structure Law (k : ℕ) where
  mass : Fin k → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

def Law.mean {k} (p : Law k) (f : Fin k → ℝ) : ℝ := ∑ j, p.mass j * f j

namespace Law

variable {k n : ℕ} (p : Law k)

theorem const_mean (v : ℝ) : p.mean (fun _ ↦ v) = v := by
  simp [mean, ← Finset.sum_mul, p.total]

theorem sub_mean (f g : Fin k → ℝ) :
    p.mean (fun j ↦ f j - g j) = p.mean f - p.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem scale_mean (v : ℝ) (f : Fin k → ℝ) :
    p.mean (fun j ↦ v * f j) = v * p.mean f := by
  simp [mean, Finset.mul_sum, mul_left_comm]

theorem sum_mean (f : Fin n → Fin k → ℝ) :
    p.mean (fun j ↦ ∑ i, f i j) = ∑ i, p.mean (f i) := by
  simpa only [mean, Finset.mul_sum] using
    (Finset.sum_comm (f := fun j i ↦ p.mass j * f i j))

theorem coord_mean (i : Fin k) : p.mean (fun j ↦ if j = i then 1 else 0) = p.mass i := by
  simp [mean, mul_ite]

theorem mean_mono {f g : Fin k → ℝ} (h : ∀ j, f j ≤ g j) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (p.nonneg j))

end Law

inductive Bet (k : ℕ) where
  | pass
  | higher (s : Fin k)
  | lower (s : Fin k)
  deriving DecidableEq

namespace Bet

def indicator {k} : Bet k → ℝ
  | .pass => 0
  | .higher _ | .lower _ => 1

def score {k} (p : Law k) (j : Fin k) : Bet k → ℝ
  | .pass => 0
  | .higher s => (if j = s then 1 else 0) - p.mass s
  | .lower s => p.mass s - (if j = s then 1 else 0)

theorem truthful {k} (p : Law k) (a : Bet k) : p.mean (fun j ↦ score p j a) = 0 := by
  cases a <;> simp [score, Law.sub_mean, Law.const_mean, Law.coord_mean]

/-- If one coordinate is biased, a single report clears the stated receipt with any
joint distribution of the other reports independent of the next draw. -/
theorem challenge {k r : ℕ} (p q : Law k) (other : Law r) (s : Fin k)
    (K L M δ : ℝ) (hK : 0 ≤ K) (hδ : δ ≤ |q.mass s - p.mass s|)
    (hscale : M ≤ K * δ - L) :
    ∃ a : Bet k, a.indicator = 1 ∧
      M ≤ other.mean (fun _ ↦ q.mean (fun j ↦ K * score p j a - L)) := by
  by_cases h : p.mass s ≤ q.mass s
  · refine ⟨.higher s, rfl, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hδ
    simpa [score, Law.const_mean, Law.sub_mean, Law.scale_mean, Law.coord_mean] using
      (hscale.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hδ hK) L))
  · refine ⟨.lower s, rfl, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), neg_sub] at hδ
    simpa [score, Law.const_mean, Law.sub_mean, Law.scale_mean, Law.coord_mean] using
      (hscale.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hδ hK) L))

end Bet

/-- With a good row a player passes. A concurrent call then awards the physical
upper bound. With a bad row the player makes its own signed bet. -/
def returnAfterReport {k : ℕ} (p : Law k) (K L M : ℝ) (own : Bet k)
    (otherCalls : Bool) (j : Fin k) (continuation : ℝ) : ℝ :=
  match own with
  | .pass => if otherCalls then M else continuation
  | .higher s => K * Bet.score p j (.higher s) - L
  | .lower s => K * Bet.score p j (.lower s) - L

/-- The one-step dominance needed for arbitrary physical deviations. There is no
bound on how often the deviating player reaches a bad row or a rival test. -/
theorem repaired_step {k r : ℕ} (p q : Law k) (other : Law r) (δ K L M : ℝ)
    (hK : 0 ≤ K) (hscale : M ≤ K * δ - L) (othersCall : Fin r → Bool)
    (physical : Fin k → ℝ) (simulated : Fin r → Fin k → ℝ)
    (hbound : ∀ j, physical j ≤ M)
    (hcont : ∀ a j, othersCall a = false → physical j ≤ simulated a j) :
    let bad := ∃ s, δ ≤ |q.mass s - p.mass s|
    ∃ own : Bet k, (if bad then p else q).mean physical ≤
      other.mean (fun a ↦ q.mean (fun j ↦
        returnAfterReport p K L M own (othersCall a) j (simulated a j))) := by
  classical
  by_cases h : ∃ s, δ ≤ |q.mass s - p.mass s|
  · obtain ⟨s, hs⟩ := h
    obtain ⟨a, ha, hgain⟩ := Bet.challenge p q other s K L M δ hK hs hscale
    have hphys : p.mean physical ≤ M := (p.mean_mono hbound).trans_eq (p.const_mean M)
    refine ⟨a, ?_⟩
    rw [ite_eq_left ⟨s, hs⟩]
    cases a <;> simp_all [Bet.indicator, returnAfterReport] <;> exact hphys.trans hgain
  · refine ⟨.pass, ?_⟩
    rw [ite_eq_right h, ← other.const_mean (q.mean physical)]
    apply other.mean_mono
    intro a
    apply q.mean_mono
    intro j
    cases ha : othersCall a <;> simp [returnAfterReport, ha, hbound, hcont a j]

abbrev Receipt (n : ℕ) := (Fin n → ℝ) → (Fin n → ℝ) → ℝ

/-- An audit node stores the nominal law, the selector's law and a law on joint
reports. The weight can be the fraction of the horizon left after this stage.
The child is reached only when everyone passes. -/
inductive Tree (n : ℕ) where
  | finish
  | node {k r : ℕ} (nominal selected : Law k) (reports : Law r)
      (action : Fin r → Fin n → Bet k) (weight : ℝ) (child : Fin r → Fin k → Tree n)

namespace Tree

variable {n : ℕ}

/-- The first caller ends the tree. A receipt takes the caller indicators and
their individual scores for the realized successor. -/
def eval (truth : Bool) (f : Receipt n) : Tree n → ℝ
  | .finish => 0
  | .node p q y act w child =>
    y.mean fun r ↦ (if truth then p else q).mean fun j ↦
      if ∀ i, act r i = .pass then (child r j).eval truth f
      else w * f (fun i ↦ (act r i).indicator) (fun i ↦ Bet.score p j (act r i))

/-- Independent truthful selection has zero total score, even with past-dependent
joint reports, signed bets, simultaneous callers and first-call stopping. -/
theorem truthful_total (t : Tree n) :
    t.eval true (fun _ scores ↦ ∑ i, scores i) = 0 := by
  induction t with
  | finish => rfl
  | node p q y act w child ih =>
    simp only [eval, ite_true]
    convert y.const_mean 0 using 2
    funext r
    by_cases h : ∀ i, act r i = .pass
    · simp [h, ih, Law.const_mean]
    · simp only [h, ite_false, Law.scale_mean, Law.sum_mean, Bet.truthful, Finset.sum_const_zero,
        mul_zero]

theorem eval_sub (t : Tree n) (truth : Bool) (f g : Receipt n) :
    t.eval truth (fun b s ↦ f b s - g b s) = t.eval truth f - t.eval truth g := by
  induction t with
  | finish => simp [eval]
  | node p q y act w child ih =>
    simp only [eval]
    rw [← y.sub_mean]
    apply congrArg y.mean
    funext r
    rw [← (if truth then p else q).sub_mean]
    apply congrArg (if truth then p else q).mean
    funext j
    split <;> simp_all [mul_sub]

theorem eval_scale (t : Tree n) (truth : Bool) (v : ℝ) (f : Receipt n) :
    t.eval truth (fun b s ↦ v * f b s) = v * t.eval truth f := by
  induction t with
  | finish => simp [eval]
  | node p q y act w child ih =>
    simp only [eval]
    rw [← y.scale_mean]
    apply congrArg y.mean
    funext r
    rw [← (if truth then p else q).scale_mean]
    apply congrArg (if truth then p else q).mean
    funext j
    split <;> simp_all [mul_left_comm]

theorem eval_sum {m} (t : Tree n) (truth : Bool) (f : Fin m → Receipt n) :
    t.eval truth (fun b s ↦ ∑ i, f i b s) = ∑ i, t.eval truth (f i) := by
  induction t with
  | finish => simp [eval]
  | node p q y act w child ih =>
    simp only [eval]
    rw [← y.sum_mean]
    apply congrArg y.mean
    funext r
    rw [← (if truth then p else q).sum_mean]
    apply congrArg (if truth then p else q).mean
    funext j
    split <;> simp_all [Finset.mul_sum]

/-- The deviation comparisons are in units of expected horizon-average payoff.
Suppressing one's first call gains at least its fee minus the physical loss and
the signed payment. The truthful-selector deviation reverses the total payment. -/
theorem weighted_caller_bound (t : Tree n) (K L M ε : ℝ)
    (hof : ∀ i : Fin n, t.eval false (fun b s ↦ (L-M) * b i - K * s i) ≤ ε)
    (hselector : t.eval false (fun _ s ↦ K * ∑ i, s i) ≤ ε) :
    (L-M) * t.eval false (fun b _ ↦ ∑ i, b i) ≤ (n+1) * ε := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hof i)
  simp only [eval_sub, eval_scale, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  rw [eval_scale, eval_sum] at hselector
  rw [eval_sum]
  linarith only [hsum, hselector]

def nonnegativeWeights : Tree n → Prop
  | .finish => True
  | .node _ _ _ _ w child => 0 ≤ w ∧ ∀ a j, (child a j).nonnegativeWeights

/-- With a nonnegative horizon weight, the first-call mass is bounded by the
weighted number of players calling at that same stopping time. -/
theorem incidence_le_caller_count (t : Tree n) (hweights : t.nonnegativeWeights) :
    t.eval false (fun _ _ ↦ 1) ≤ t.eval false (fun b _ ↦ ∑ i, b i) := by
  induction t with
  | finish => rfl
  | node p q y act w child ih =>
    obtain ⟨hw, hchild⟩ := hweights
    simp only [eval]
    apply y.mean_mono
    intro r
    apply q.mean_mono
    intro j
    by_cases h : ∀ i, act r i = .pass
    · simpa only [ite_eq_left h] using ih r j (hchild r j)
    · simp only [ite_eq_right h]
      apply mul_le_mul_of_nonneg_left _ hw
      obtain ⟨i, hi⟩ := Classical.not_forall.mp h
      have hn (k : Fin n) : 0 ≤ (act r k).indicator := by
        cases act r k <;> norm_num [Bet.indicator]
      have hc : (act r i).indicator = 1 := by
        cases he : act r i <;> simp_all [Bet.indicator]
      simpa only [hc] using
        (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hn k) (Finset.mem_univ i))

theorem weighted_test_bound (t : Tree n) (hw : t.nonnegativeWeights) (K L M ε : ℝ)
    (hLM : M ≤ L)
    (hof : ∀ i : Fin n, t.eval false (fun b s ↦ (L-M) * b i - K * s i) ≤ ε)
    (hselector : t.eval false (fun _ s ↦ K * ∑ i, s i) ≤ ε) :
    (L-M) * t.eval false (fun _ _ ↦ 1) ≤ (n+1) * ε :=
  (mul_le_mul_of_nonneg_left (t.incidence_le_caller_count hw) (sub_nonneg.mpr hLM)).trans
    (t.weighted_caller_bound K L M ε hof hselector)

end Tree

#print axioms Bet.challenge
#print axioms repaired_step
#print axioms Tree.truthful_total
#print axioms Tree.weighted_caller_bound
#print axioms Tree.weighted_test_bound

end
end DeterministicTransitionAudit
