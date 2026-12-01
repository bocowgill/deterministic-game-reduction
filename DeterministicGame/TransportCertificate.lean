module

public import DeterministicGame.LocalPatchTransport

/-! # A positive certificate after uniform likelihood transport -/

@[expose] public section

open StochasticGame Set Metric
open scoped ENNReal ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

omit [Fintype S] in
private theorem in_transportBox (M δ : ℝ) (w z : I → ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hw : ∀ i, |w i| ≤ M) (hz : ∀ i, |z i| ≤ M) (t : ℝ) (ht : t ∈ Icc 0 2) :
    (fun i ↦ w i+δ) + t • (z-w) ∈ closedBall (0 : I → ℝ) (5*M+1) := by
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Real.norm_eq_abs,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have h₁ := (abs_add_le (w i) δ).trans
    (add_le_add (hw i) (show |δ| ≤ 1 by rw [abs_of_nonneg hδ.1]; exact hδ.2))
  have h₂ : |z i-w i| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hw i,hz i])
  have h₃ : |t * (z i-w i)| ≤ 2*(2*M) := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 h₂ (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₃])

omit [Fintype I] [Fintype S] in
private theorem shifted_orthant (m m₀ : I → S → ℝ) (ε δ : ℝ) (hεδ : ε ≤ δ)
    (floor : ∀ i s, |m i s-m₀ i s| ≤ ε) (M : ℝ)
    (s : S) (w : I → ℝ) (hw : feasibleCeiling M m s w) :
    (fun i ↦ w i+δ) ∈ orthant m₀ s := by
  intro i
  change m₀ i s ≤ w i + δ
  linarith only [(abs_le.1 (floor i s)).1,(hw i).2.1,hεδ]

private theorem transported_leaf_estimates {θ : ℝ≥0∞} (M M₀ ε δ : ℝ) (m m₀ : I → S → ℝ)
    (hεδ : ε ≤ δ) (floor : ∀ i s, |m i s-m₀ i s| ≤ ε)
    (menu : ∀ D : Finset S, ∀ z ∈ regionalMenu G θ.toReal M D m,
      ∃ z' ∈ regionalMenu G 0 M₀ D m₀,
        ∀ i, |z.1 i-z'.1 i| ≤ ε ∧ |z.2 i-z'.2 i| ≤ ε)
    (U : S → (I → ℝ) → ℝ)
    (timeout : ∀ s w, w ∈ orthant m₀ s → U s w ≤ 1+∑ i, (w i-m₀ i s))
    (good : ∀ s D, s ∈ D → ∀ z ∈ regionalMenu G 0 M₀ D m₀, ∀ w,
      w ∈ orthant m₀ s → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i-z.1 i)) :
    let V := fun s (w : I → ℝ) ↦ U s (fun i ↦ w i+δ)
    let c := (Fintype.card I : ℝ) * (δ+ε)
    (∀ s w, feasibleCeiling M m s w → V s w ≤ 1+∑ i, (w i-m i s)+c) ∧
    (∀ s D, s ∈ D → ∀ z ∈ regionalMenu G θ.toReal M D m, ∀ w,
      feasibleCeiling M m s w → (∀ i, z.2 i ≤ w i) → V s w ≤ (∑ i, (w i-z.1 i))+c) := by
  intro V c
  have charge (w b b' : I → ℝ) (h : ∀ i, |b i-b' i| ≤ ε) :
      ∑ i, (w i+δ-b' i) ≤ (∑ i, (w i-b i))+c := calc
    _ ≤ ∑ i, (w i-b i+(δ+ε)) := Finset.sum_le_sum fun i _ ↦ by
      linarith only [(abs_le.1 (h i)).2]
    _ = _ := by simp [c,Finset.sum_add_distrib,nsmul_eq_mul,mul_add]
  constructor
  · intro s w hw
    have h := timeout s _ (shifted_orthant m m₀ ε δ hεδ floor M s w hw)
    have hc := charge w (fun i ↦ m i s) (fun i ↦ m₀ i s) (fun i ↦ floor i s)
    change U s (fun i ↦ w i+δ) ≤ _
    linarith only [h,hc]
  · intro s D hs z hz w hw cap
    obtain ⟨z',hz',close⟩ := menu D z hz
    exact (good s D hs z' hz' _ (shifted_orthant m m₀ ε δ hεδ floor M s w hw)
      (fun i ↦ by linarith only [(abs_le.1 (close i).2).1,cap i,hεδ])).trans
      (charge w z.1 z'.1 (fun i ↦ (close i).1))

/-- A positive nominal root margin persists at a fixed positive tolerance
for every nearby floor and every uniformly approximable regional menu. -/
theorem exists_transportCertificate (M M₀ : ℝ) (hM : 0 ≤ M) (s₀ : S) (m₀ : I → S → ℝ)
    (gap : ℝ) (hgap : 0 < gap)
    (positive : ∀ w ∈ orthant m₀ s₀, gap ≤ nominalTreePrice G M₀ m₀ s₀ w) :
    ∃ ε > (0:ℝ), ∃ band > (0:ℝ), ∀ (θ : ℝ≥0∞), θ < 1 → θ.toReal ≤ band →
      ∀ m : I → S → ℝ, (∀ i s, |m i s-m₀ i s| ≤ ε) →
      (∀ D : Finset S, ∀ z ∈ regionalMenu G θ.toReal M D m,
        ∃ z' ∈ regionalMenu G 0 M₀ D m₀,
          ∀ i, |z.1 i-z'.1 i| ≤ ε ∧ |z.2 i-z'.2 i| ≤ ε) →
      ∃ (cert : RegionalLowerCertificate G θ M m) (e : ℝ),
        0 < e ∧ ∀ w, feasibleCeiling M m s₀ w → e ≤ cert.price s₀ w := by
  classical
  let d := (Fintype.card I : ℝ)
  have hd : 0 ≤ d := by positivity
  let η := gap / (6*(d+1))
  have hη : 0 < η := by positivity
  have shiftedMargin : gap/2 ≤ gap-3*η*d := by
    have he : η*(6*(d+1)) = gap := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hη]
  obtain ⟨U,smooth,margin,agree,timeout,good,bellman⟩ :=
    smooth_nominal_certificate M₀ m₀ s₀ gap η hη positive
  let X := closedBall (0 : I → ℝ) (5*M+1)
  have hX : IsCompact X := isCompact_closedBall _ _
  obtain ⟨K,C,hC,L,hL,Knonneg,Ksmooth,est⟩ :=
    exists_patchTransportEstimates M₀ m₀ X hX (convex_closedBall _ _) η hη U smooth agree bellman
  obtain ⟨R,hR,rankBound⟩ := uniform_abs_bound hX K (fun s ↦ (Ksmooth s).continuous)
  let δ := min 1 (gap / (16*(d+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  let ε := δ/2
  have hε : 0 < ε := by positivity
  let c := d*(δ+ε)
  have hc : 0 ≤ c := by positivity
  have cb : c ≤ gap/8 := by
    have he := (le_div_iff₀ (show 0 < 16*(d+1) by positivity)).1
      (min_le_right (1:ℝ) (gap / (16*(d+1))))
    change δ*(16*(d+1)) ≤ gap at he
    dsimp only [c,ε]
    nlinarith only [he,hδ,mul_nonneg hd hδ.le]
  let β := C / (1/4)
  let ν := C+β*C
  let α := β*C+2*M*ν
  let V := d*M^2
  have hβ : 0 ≤ β := by positivity
  have hν : 0 ≤ ν := by positivity
  have hα : 0 ≤ α := by positivity
  have hV : 0 ≤ V := by positivity
  let F := α*(gap/2)+β*R+ν*V
  have hF : 0 ≤ F := by positivity
  let band := min L (min (δ/(4*(M+1))) (min (1/(α+1)) ((gap/8)/(F+1))))
  have bandPos : 0 < band := lt_min hL
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε,hε,band,bandPos,?_⟩
  intro θ hθ hband m floor menu
  have hθr : 0 ≤ θ.toReal := ENNReal.toReal_nonneg
  have hbandL : θ.toReal ≤ L := hband.trans (min_le_left _ _)
  have hbδ : θ.toReal * (4*(M+1)) ≤ δ := (le_div_iff₀ (by positivity)).1
    (hband.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbα : θ.toReal * (α+1) ≤ 1 := (le_div_iff₀ (by positivity)).1
    (hband.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hbF : θ.toReal * (F+1) ≤ gap/8 := (le_div_iff₀ (by positivity)).1
    (hband.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have ds : ε + 2*M*θ.toReal ≤ δ := by
    dsimp only [ε]
    nlinarith only [hbδ,hθr]
  let a := θ.toReal*α
  let b := θ.toReal*β
  let k := θ.toReal*ν
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith only [hbα,hθr]
  obtain ⟨ha,_,hb,hk,hcor⟩ :=
    correction_coefficients hC.le hM (by norm_num : (0:ℝ) < 1/4) hθr ha1
  obtain ⟨hcut,hvariance,hslack⟩ := hcor θ.toReal hθr le_rfl
  let W (w : I → ℝ) : I → ℝ := fun i ↦ w i+δ
  obtain ⟨hleaf₀,hleaf₁⟩ := transported_leaf_estimates M M₀ ε δ m m₀
    (by dsimp [ε]; linarith only [hδ]) floor menu U timeout good
  let cert := regionalCertificate_of_local_transport hθ M m (fun s w ↦ U s (W w))
    (fun s w ↦ K s (W w)) (fun _ ↦ quadPotential M) ha ha1 hb hk hc (mul_nonneg hC.le hθr)
    hcut hvariance hslack (fun s w hw ↦ ⟨Knonneg s _,quadPotential_nonpos M m s w hw⟩)
    hleaf₀ hleaf₁ (by
      intro Q σ h w Z hw hZ dev
      let T (e : TreeOutcome G h.current) : I → ℝ :=
        if G.transition h.current e.1 e.2 = 0 then fun i ↦ m₀ i e.2
        else W w+rowRatio Q h e • (adaptiveChild h Z w e-w)
      have hT (e : TreeOutcome G h.current) : T e ∈ orthant m₀ e.2 := by
        by_cases ht : G.transition h.current e.1 e.2 = 0
        · simp [T,ht,orthant]
        · intro i
          have hh := hZ (h.extend e.1 e.2 ht) i
          rw [Game.History.current_extend] at hh
          have legal := legal_transported_ceiling Q hθ h e.1 e.2 ht M
            (M+δ+2*M*θ.toReal) ε δ (m₀ i e.2) (m i e.2) (w i) (Z (h.extend e.1 e.2 ht) i)
            ⟨(hw i).1,(hw i).2.2⟩ ⟨hh.1,hh.2.2⟩ hh.2.1
            (by linarith only [(abs_le.1 (floor i e.2)).1]) hε.le ds le_rfl
          have hl := legal.2.1
          simpa only [T,ite_eq_right ht,W,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
            rowRatio,adaptiveChild,dite_eq_left ht,adjustedCeiling] using hl
      have absw (i : I) : |w i| ≤ M := abs_le.2 ⟨(hw i).1,(hw i).2.2⟩
      have abz (e : TreeOutcome G h.current) (i : I) : |adaptiveChild h Z w e i| ≤ M := by
        unfold adaptiveChild
        split
        · exact abs_le.2 ⟨(hZ _ i).1,(hZ _ i).2.2⟩
        · exact absw i
      obtain ⟨H,hH,hU,hK⟩ := est hθ hbandL Q σ h w δ Z T
        (shifted_orthant m m₀ ε δ (by linarith only [hδ,show ε=δ/2 from rfl]) floor M _ _ hw)
        hT (fun e ht ↦ ite_eq_right ht)
        (fun e t ht ↦ in_transportBox M δ w (adaptiveChild h Z w e) hM ⟨hδ.le,hδ₁⟩ absw (abz e) t ht) dev
      obtain ⟨hB,hquad⟩ := adaptive_quad_drift Q hθ σ M h w Z (fun i ↦ (hw i).2.2) dev
      exact ⟨H,_,hH,hB,hU,by linarith only [hK],hquad⟩)
  refine ⟨cert,gap/4,by positivity,fun w hw ↦ ?_⟩
  have hW := shifted_orthant m m₀ ε δ (by linarith only [hδ,show ε=δ/2 from rfl]) floor M _ _ hw
  have Um := shiftedMargin.trans (margin (W w) hW)
  have Xw : W w ∈ X := by
    simpa only [zero_smul,add_zero] using in_transportBox M δ w w hM ⟨hδ.le,hδ₁⟩
      (fun i ↦ abs_le.2 ⟨(hw i).1,(hw i).2.2⟩) (fun i ↦ abs_le.2 ⟨(hw i).1,(hw i).2.2⟩)
      0 (by norm_num : (0:ℝ) ∈ Icc 0 2)
  have Kr := (le_abs_self _).trans (rankBound s₀ _ Xw)
  have Qlo : -V ≤ quadPotential M w := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ ↦
      show -(M^2) ≤ w i^2-M^2 by linarith only [sq_nonneg (w i)])
    simpa only [quadPotential,V,d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg] using h
  have loss : a*(gap/2)+b*R+k*V ≤ gap/8 := by
    have he : a*(gap/2)+b*R+k*V = θ.toReal*F := by dsimp only [a,b,k,F]; ring
    rw [he]
    nlinarith only [hbF,hθr]
  change gap/4 ≤ correctedPrice a b k c (U s₀ (W w)) (K s₀ (W w)) (quadPotential M w)
  unfold correctedPrice
  calc
    _ ≤ (1-a)*(gap/2)-b*R+k*(-V)-c := by nlinarith only [loss,cb]
    _ ≤ _ := sub_le_sub_right (add_le_add
      (sub_le_sub (mul_le_mul_of_nonneg_left Um (sub_nonneg.2 ha1))
        (mul_le_mul_of_nonneg_left Kr (show 0 ≤ b from hb)))
      (mul_le_mul_of_nonneg_left Qlo (show 0 ≤ k from hk))) c

#print axioms exists_transportCertificate

end
end DeterministicGame.RegionalOccupation
