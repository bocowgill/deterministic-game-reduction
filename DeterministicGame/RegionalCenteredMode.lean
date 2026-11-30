module

public import DeterministicGame.RegionalVisitClock
public import DeterministicGame.FiniteMarkovPotential

/-! # Bounded Poisson potentials for periodic state-visit prescriptions -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance regionalCenteredModeOutcomes (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

local instance regionalCenteredModeActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

def scheduledProfile [DecidableEq S] (L : S → ℕ) (x : ∀ (s : S), ℕ → StateProduct G s)
    (skip : ℕ) : G.Profile :=
  fun i h ↦ x h.current (visits h skip h.current % L h.current) i

def modeMass (x : ∀ (s : S), ℕ → StateProduct G s) (s : S) (k : ℕ) (a : G.JointAction s) : ℝ :=
  ∏ j, (x s k j (a j)).toReal

def modeReward (x : ∀ (s : S), ℕ → StateProduct G s) (i : I) (s : S) (k : ℕ) : ℝ :=
  ∑ a, modeMass x s k a * G.reward i s a

def modeKernel (x : ∀ (s : S), ℕ → StateProduct G s) (s : S) (k : ℕ) (t : S) : ℝ :=
  ∑ a, modeMass x s k a * (G.transition s a t).toReal

def periodMean (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range L, f k)/(L:ℝ)

/-- The proof applies to any finite deterministic visit schedule whose
averaged kernel is irreducible. It centers the actual stage reward on a
bounded public potential without introducing any lottery over modes. -/
theorem scheduledProfile_centered [DecidableEq S] (L : S → ℕ) (hL : ∀ s, 0 < L s)
    (x : ∀ (s : S), ℕ → StateProduct G s) (skip : ℕ) (i : I) (π : S → ℝ)
    (massπ : ∑ s, π s = 1)
    (cross : FiniteMarkov.CrossesCuts (fun s t ↦ periodMean (L s) (fun k ↦ modeKernel x s k t)))
    (inv : ∀ t, (∑ s, π s*periodMean (L s) (fun k ↦ modeKernel x s k t)) = π t) :
    let σ := scheduledProfile L x skip
    let b := ∑ s, π s*periodMean (L s) (fun k ↦ modeReward x i s k)
    ∃ (F : G.History → ℝ) (K : ℝ), (∀ h, |F h| ≤ K) ∧
      ∀ h : G.History, skip ≤ h.length →
        (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
          (G.reward i h.current o.1 + F (o.history G))) = b+F h := by
  classical
  intro σ b
  let P (s t : S) := periodMean (L s) (fun k ↦ modeKernel x s k t)
  let g (s : S) := periodMean (L s) (fun k ↦ modeReward x i s k)
  have hLp (s : S) : 0 < (L s:ℝ) := Nat.cast_pos.2 (hL s)
  have row (s : S) (a : G.JointAction s) : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal ((G.transition s a).tsum_coe)
  have legal (s : S) (k : ℕ) : ∑ a, modeMass x s k a = 1 := by
    unfold modeMass
    rw [← Fintype.prod_sum (fun j (a : G.Action j s) ↦ (x s k j a).toReal)]
    have e (j : I) : ∑ a, (x s k j a).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ ↦ (x s k j).apply_ne_top a)]
      simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (x s k j).tsum_coe
    simp only [e,Finset.prod_const_one]
  have mass (s : S) (k : ℕ) : ∑ t, modeKernel x s k t = 1 := by
    unfold modeKernel
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,row,mul_one,legal]
  have nonneg (s t : S) : 0 ≤ P s t := by
    dsimp only [P,periodMean,modeKernel,modeMass]
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (hLp s).le
  have stochastic (s : S) : ∑ t, P s t = 1 := by
    simp only [P,periodMean,← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [mass,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,div_self (hLp s).ne']
  have centered : ∑ s, π s*(g s-b) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,massπ,one_mul]
    exact sub_self b
  obtain ⟨φ,hφ⟩ := FiniteMarkov.exists_poisson P π (fun s ↦ g s-b) nonneg stochastic cross massπ inv centered
  let u (s : S) (k : ℕ) := modeReward x i s k + (∑ t, modeKernel x s k t*φ t)-φ s-b
  have zero (s : S) : ∑ k ∈ Finset.range (L s), u s k = 0 := by
    have equal : (∑ k ∈ Finset.range (L s), modeReward x i s k) = (L s:ℝ)*g s := by
      dsimp only [g,periodMean]
      field_simp [(hLp s).ne']
    have kφ : (∑ k ∈ Finset.range (L s), ∑ t, modeKernel x s k t*φ t) =
        (L s:ℝ)*(∑ t, P s t*φ t) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_mul]
      dsimp only [P,periodMean]
      field_simp [(hLp s).ne']
    simp only [u,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      equal,kφ,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have h := congrArg (fun y : ℝ ↦ (L s:ℝ)*y) (hφ s)
    linarith only [h]
  let W (h : G.History) := ∑ s, visitCorrection (L s) (u s) (visits h skip s)
  let F (h : G.History) := φ h.current+W h
  let B := (∑ s, |φ s|)+(∑ s, ∑ k ∈ Finset.range (L s), |u s k|)
  refine ⟨F,B,fun h ↦ (abs_add_le _ _).trans (add_le_add ?_ (visitPot_bound L hL u h skip)), ?_⟩
  · exact Finset.single_le_sum (fun s _ ↦ abs_nonneg (φ s)) (Finset.mem_univ h.current)
  intro h hh
  let s := h.current
  let k := visits h skip s % L s
  let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
  have next (o : PublicOutcome G h) : F (o.history G) = φ o.2.1+W h-u s k := by
    have cmp := visitPot_step L hL u zero h skip hh o.1 o.2.1 o.2.2
    change W (o.history G)-W h = -u s k at cmp
    change φ o.2.1 + W (o.history G) = _
    linarith only [cmp]
  have data :
      (∑ o : PublicOutcome G h, p o*(G.reward i h.current o.1 + φ o.2.1)) =
        modeReward x i s k + ∑ t, modeKernel x s k t*φ t := by
    rw [show (∑ o : PublicOutcome G h, p o*(G.reward i h.current o.1 + φ o.2.1)) = _ from
      nominal_outcomeMass_sum_eq G σ h (fun a t ↦ G.reward i h.current a + φ t)]
    have eq (a : G.JointAction h.current) : (G.jointPMF σ h a).toReal = modeMass x s k a := by
      simp only [Game.jointPMF_apply, ENNReal.toReal_prod, σ, scheduledProfile,s,k,modeMass]
    simp only [eq,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,row,one_mul,modeReward,modeKernel]
    congr 1
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun t _ ↦ by ring))
  have massP : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
  change (∑ o, p o*(G.reward i h.current o.1+F (o.history G))) = _
  simp only [next,show ∀ a t : ℝ, a+(t+W h-u s k) = (a+t)+(W h-u s k) by intros; ring,
    mul_add,Finset.sum_add_distrib,← Finset.sum_mul,massP,one_mul]
  have hm :
      (∑ o, p o*G.reward i h.current o.1) + (∑ o, p o*φ o.2.1) =
        modeReward x i s k + ∑ t, modeKernel x s k t*φ t := by
    simpa only [mul_add,Finset.sum_add_distrib] using data
  change _ = b + (φ s+W h)
  dsimp only [u]
  linarith only [hm]

#print axioms scheduledProfile_centered

end
end DeterministicGame.RegionalOccupation
