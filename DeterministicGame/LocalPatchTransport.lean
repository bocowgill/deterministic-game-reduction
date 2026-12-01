module

public import DeterministicGame.BlendedPatch
public import DeterministicGame.SmoothNominalPrice

/-! # Uniform transport estimates for the actual smoothed nominal price -/

@[expose] public section

open StochasticGame Set ContinuousLinearMap
open scoped ContDiff ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance localTransportActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- The two Taylor estimates hold at the same tolerance for every history
and every admissible adaptive row after the constants have been selected. -/
def PatchTransportEstimates (G : Game I S) (m₀ : I → S → ℝ)
    (X : Set (I → ℝ)) (U K : S → (I → ℝ) → ℝ) (C band : ℝ) : Prop :=
  ∀ {θ : ℝ≥0∞}, θ < 1 → θ.toReal ≤ band →
  ∀ (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History)
    (w : I → ℝ) (δ : ℝ) (Z : G.History → I → ℝ)
    (T : TreeOutcome G h.current → I → ℝ),
    let W := fun i ↦ w i+δ
    let Δ := fun e ↦ adaptiveChild h Z w e-w
    W ∈ orthant m₀ h.current →
    (∀ e, T e ∈ orthant m₀ e.2) →
    (∀ e (_ht : G.transition h.current e.1 e.2 ≠ 0), T e = W+rowRatio Q h e • Δ e) →
    (∀ e t, t ∈ Icc (0:ℝ) 2 → W+t • Δ e ∈ X) →
    (∀ i, ceilingBellman Q σ i h (fun y ↦ Z y i) ≤ w i) →
    let l := ∑ i, (w i - honestBellman Q σ h (fun y ↦ Z y i))
    let B := honestBellman Q σ h (fun y ↦ ∑ i, (Z y i-w i)^2)
    ∃ H : ℝ, 0 ≤ H ∧
      U h.current W - honestBellman Q σ h (fun y ↦ U y.current (fun i ↦ Z y i+δ)) ≤
        l + C * θ.toReal * (H+B) ∧
      H/4 - C*(l+B) ≤
        K h.current W - honestBellman Q σ h (fun y ↦ K y.current (fun i ↦ Z y i+δ))

theorem exists_patchTransportEstimates (M₀ : ℝ) (m₀ : I → S → ℝ)
    (X : Set (I → ℝ)) (hX : IsCompact X) (cvX : Convex ℝ X)
    (η : ℝ) (hη : 0 < η) (U : S → (I → ℝ) → ℝ) (smooth : ∀ s, ContDiff ℝ 2 (U s))
    (agree : ∀ s t w, (∀ a : I → ℝ, (∀ i, η ≤ a i ∧ a i ≤ 3*η) →
      w+a ∈ orthant m₀ s ∧ w+a ∈ orthant m₀ t ∧
      rightNominalPrice (G := G) M₀ m₀ s (w+a) = rightNominalPrice (G := G) M₀ m₀ t (w+a)) →
      U s w = U t w)
    (bellman : ∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      w ∈ orthant m₀ s → (∀ a, Z a ∈ orthant m₀ a.2) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) :
    ∃ K : S → (I → ℝ) → ℝ, ∃ C > 0, ∃ band > 0,
      (∀ s x, 0 ≤ K s x) ∧ (∀ s, ContDiff ℝ 2 (K s)) ∧
      PatchTransportEstimates G m₀ X U K C band := by
  classical
  let ρ := η/5
  have hρ : 0 < ρ := by positivity
  obtain ⟨P⟩ := exists_squaredPatchPartition X hX hρ
  let _ : Fintype P.Index := P.finiteIndex
  let R (j : P.Index) := Classical.choice (exists_nominalPatch (G := G) m₀ (P.center j) ρ hρ)
  let K := blendRank P R
  obtain ⟨u,hu,uv⟩ := uniform_abs_bound hX U (fun s ↦ (smooth s).continuous)
  obtain ⟨d,hd,du⟩ := uniform_derivative_bounds U smooth X hX cvX
  obtain ⟨v,hv,droot⟩ := uniform_derivative_bounds P.weightRoot P.smooth X hX cvX
  obtain ⟨k,hk,dk⟩ := uniform_derivative_bounds K (blendRank_smooth P R) X hX cvX
  let b := 2*∑ j : P.Index, ∑ s, (R j).rank s
  have hb : 0 ≤ b := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ (R j).nonneg s)
  have br (j : P.Index) (s : S) : (R j).rank s ≤ b/2 := by
    dsimp only [b]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (Finset.single_le_sum (fun t _ ↦ (R j).nonneg t) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (fun c _ ↦ Finset.sum_nonneg fun t _ ↦ (R c).nonneg t)
        (Finset.mem_univ j))
  have rankDiff (j : P.Index) (s t : S) :
      |(R j).rank t-(R j).rank s| ≤ b*(R j).jump s t := by
    rcases (R j).binary s t with h | h
    · rw [(R j).rankEq s t h,h,sub_self,abs_zero,mul_zero]
    · rw [h,mul_one]
      exact abs_le.2 ⟨by linarith only [br j s,(R j).nonneg t,hb],
        by linarith only [br j t,(R j).nonneg s,hb]⟩
  let c := b+k+b*(2*v)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let C := 1 + 2*u + 4*d + c + k + 4*c^2*(Fintype.card P.Index : ℝ)
  have hC : 0 < C := by dsimp only [C]; positivity
  have Cprice : 2*u ≤ C ∧ 4*d ≤ C := by
    dsimp only [C]
    have hn : 0 ≤ 4*c^2*(Fintype.card P.Index : ℝ) := by positivity
    constructor <;> linarith only [hn,hu,hd,hc,hk]
  have Crank : c ≤ C ∧ k + 4*c^2*(Fintype.card P.Index : ℝ) ≤ C := by
    dsimp only [C]
    have hn : 0 ≤ 4*c^2*(Fintype.card P.Index : ℝ) := by positivity
    constructor <;> linarith only [hn,hu,hd,hc,hk]
  obtain ⟨band,hband,bandHalf,bandSize⟩ := exists_fixed_rank_band c hc
  refine ⟨K,C,hC,band,hband,blendRank_nonneg P R,blendRank_smooth P R,?_⟩
  intro θ hθ hθb Q σ h w δ Z T W Δ hW hT hTr segment dev l B
  let A := TreeOutcome G h.current
  let p : A → ℝ := outcomeNominalMass σ h
  let r : A → ℝ := rowRatio Q h
  let χ (j : P.Index) := patchWeight P j W
  let J (j : P.Index) (e : A) := (R j).jump h.current e.2
  let D (e : A) := √(∑ i, Δ e i^2)
  let H := ∑ e, p e * ∑ j, χ j*J j e
  have hp (e : A) : 0 ≤ p e := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have pMass : ∑ e, p e = 1 := outcomeNominalMass_sum σ h
  have hχ (j : P.Index) : 0 ≤ χ j := sq_nonneg _
  have hJ (j : P.Index) (e : A) : 0 ≤ J j e := by
    rcases (R j).binary h.current e.2 with hh | hh <;> simp [J,hh]
  have hH : 0 ≤ H := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hp e)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hχ j) (hJ j e))
  have hWh : W ∈ X := by
    by_cases hn : Nonempty A
    · simpa using segment (Classical.choice hn) 0 (by norm_num)
    · let _ : IsEmpty A := not_nonempty_iff.1 hn
      have hm := outcomeNominalMass_sum σ h
      change (∑ e : A, p e) = 1 at hm
      simp at hm
  have hbD (e : A) : ‖Δ e‖ ≤ D e := supNorm_le_square_sum _
  have hsD (e : A) : ‖Δ e‖^2 ≤ D e^2 := pow_le_pow_left₀ (norm_nonneg _) (hbD e) 2
  have ratio (e : A) : |r e-1| ≤ θ.toReal := rowRatio_close Q h hθ e
  have half := hθb.trans bandHalf
  have rmem (e : A) : r e ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith only [(abs_le.1 (ratio e)).1,half],
      by linarith only [(abs_le.1 (ratio e)).2,half]⟩
  have cmp (i : I) : nominalTreeCeiling G h.current (stateProductProfile (fun j ↦ σ j h))
      (fun e ↦ T e i) i ≤ W i := by
    rw [transportedRow_comparison Q σ h hθ w δ Z i T (fun a t ht ↦
      congrFun (hTr (a,t) ht) i)]
    exact add_le_add_left (dev i) δ
  have pzero (e : A) (hz : G.transition h.current e.1 e.2 = 0) : p e = 0 := by
    simp [p,outcomeNominalMass,hz]
  have ntCompare (i : I) :
      W i - nominalTreeMean G h.current (stateProductProfile (fun j ↦ σ j h)) (fun e ↦ T e i) =
      -(∑ e, p e*r e*Δ e i) := by
    rw [← outcomeNominalMass_mean σ h]
    have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl (fun e _ ↦
      show p e*T e i = p e*(W i+r e*Δ e i) by
        by_cases ht : G.transition h.current e.1 e.2 = 0
        · rw [pzero e ht,zero_mul,zero_mul]
        · rw [hTr e ht]; rfl)
    change W i - (∑ e, p e*T e i) = _
    rw [eq]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,pMass,one_mul,← mul_assoc]
    ring
  have adCompare (i : I) :
      (∑ e, p e*r e*Δ e i) = honestBellman Q σ h (fun y ↦ Z y i)-w i := by
    have he := transportedMean_eq Q σ h hθ (fun y ↦ Z y i-w i) (fun e ↦ Δ e i)
      (fun a t ht ↦ by simp [Δ,adaptiveChild,ht])
    rw [show (fun y ↦ Z y i-w i) = (fun y ↦ Z y i + -(w i)) by rfl] at he
    simpa only [honestBellman_add_const Q σ hθ,sub_eq_add_neg] using he
  have hslack (i : I) : (∑ e, p e*r e*Δ e i) ≤ 0 := by
    rw [adCompare]
    exact sub_nonpos.2 ((honestBellman_le_ceilingBellman Q σ i h _).trans (dev i))
  have hl : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ sub_nonneg.2
    ((honestBellman_le_ceilingBellman Q σ i h _).trans (dev i))
  have eqL : (∑ i, -(∑ e, p e*r e*Δ e i)) = l := by
    simp only [adCompare,neg_sub,l]
  have eqB : (∑ e, p e*r e*D e^2) = B := by
    simp only [D,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact transportedMean_eq Q σ h hθ _ _ (fun a t ht ↦ by simp [Δ,adaptiveChild,ht])
  have hBn : 0 ≤ B := by
    rw [← eqB]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (mul_nonneg (hp e) (rmem e).1) (sq_nonneg _)
  have nextMean (f : S → (I → ℝ) → ℝ) :
      (∑ e, p e*r e*f e.2 (W+Δ e)) =
        honestBellman Q σ h (fun y ↦ f y.current (fun i ↦ Z y i+δ)) := by
    apply transportedMean_eq Q σ h hθ
    intro a t ht
    rw [Game.History.current_extend]
    congr 1
    funext i
    simp only [W,Δ,Pi.add_apply,Pi.sub_apply,adaptiveChild,dite_eq_left ht]
    ring
  have hBase (e : A) : |U e.2 W-U h.current W| ≤ 2*u*∑ j, χ j*J j e := by
    apply patch_value_difference χ (fun j ↦ J j e) _ _ _ hχ (P.partition W hWh)
    intro j hj
    rcases (R j).binary h.current e.2 with h0 | h1
    · have eq : U h.current W = U e.2 W := by
        by_cases he : h.current = e.2
        · exact congrArg (fun t ↦ U t W) he
        · exact agree _ _ W (fun a ha ↦ (R j).priceEq M₀ _ _ he h0 _ (fun i ↦ by
            have hc := (abs_le.1 (patchWeight_local P hρ hj i)).1
            change P.center j i+4*ρ ≤ W i+a i
            linarith only [hc,(ha i).1,show η=5*ρ by dsimp [ρ]; ring]))
      simp [eq,J,h0]
    · simp only [J,h1,mul_one]
      exact (abs_sub _ _).trans (by linarith only [uv e.2 W hWh,uv h.current W hWh])
  have hRadial (e : A) :
      |U e.2 (W+r e • Δ e) - (r e*U e.2 (W+Δ e)+(1-r e)*U e.2 W)| ≤
        (2*d)*|r e-1| * D e^2 := by
    have he := smooth_radial_transport (U e.2) ((smooth e.2).differentiable (by norm_num))
      X d hd (fun x hx y hy ↦ (du e.2 x hx).2 y hy) W (Δ e) (segment e) (r e) (rmem e)
    exact he.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hsD e)
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd) (abs_nonneg _)))
  have priceEst := patch_price_transport p r D (fun e ↦ U e.2 W) (fun e ↦ U e.2 (W+Δ e))
    (fun e ↦ U e.2 (W+r e • Δ e)) χ J (U h.current W) (2*d) (2*u) θ.toReal
    ENNReal.toReal_nonneg half (by positivity) hp (outcomeNominalMass_sum σ h)
    (transportedMass_sum Q σ h hθ) ratio hBase hRadial
  dsimp only at priceEst
  change (∑ e, p e*U e.2 (W+r e • Δ e)) - _ ≤ θ.toReal*(2*u*H+(2*(2*d))*_) at priceEst
  rw [nextMean,eqB] at priceEst
  have oldBell := bellman h.current W (stateProductProfile (fun j ↦ σ j h)) T hW hT cmp
  simp_rw [ntCompare] at oldBell
  rw [eqL,← outcomeNominalMass_mean σ h] at oldBell
  have matchT : (∑ e, p e*U e.2 (T e)) = ∑ e, p e*U e.2 (W+r e • Δ e) :=
    Finset.sum_congr rfl (fun e _ ↦ by
      by_cases ht : G.transition h.current e.1 e.2 = 0
      · rw [pzero e ht,zero_mul,zero_mul]
      · rw [hTr e ht])
  change U h.current W ≤ l + ∑ e, p e*U e.2 (T e) at oldBell
  rw [matchT] at oldBell
  have scalePrice : θ.toReal*(2*u*H+2*(2*d)*B) ≤ C*θ.toReal*(H+B) := by
    have h₁ := mul_le_mul_of_nonneg_right Cprice.1 hH
    have h₂ := mul_le_mul_of_nonneg_right Cprice.2 hBn
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (ENNReal.toReal_nonneg (a := θ))
    linarith only [h₃,show θ.toReal*(C*H+C*B) = C*θ.toReal*(H+B) by ring]
  refine ⟨H,hH,by linarith only [priceEst,oldBell,scalePrice],?_⟩
  let grad (i : I) := fderiv ℝ (K h.current) W (Pi.single i 1)
  let g (e : A) := fderiv ℝ (K e.2) W (Δ e) - fderiv ℝ (K h.current) W (Δ e)
  have cutDrift (j : P.Index) (hj : 0 < χ j) :
      (1/2:ℝ)*(∑ e, p e*J j e) ≤ (R j).rank h.current-∑ e, p e*(R j).rank e.2 := by
    have near (i : I) := (abs_le.1 (patchWeight_local P hρ hj i)).2
    have hd := outcomeNominalMass_rank_drift σ h (R j) T W hT
      (fun i ↦ by linarith only [near i,hW i,hρ]) (fun i ↦ by linarith only [near i]) cmp
    have hn : 0 ≤ ∑ e, p e*J j e := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hp e) (hJ j e)
    change (∑ e, p e*J j e)+(∑ e, p e*(R j).rank e.2) ≤ _ at hd
    linarith only [hd,hn]
  have hgrad (i : I) : |grad i| ≤ c := by
    have he := ContinuousLinearMap.le_opNorm (fderiv ℝ (K h.current) W) (Pi.single i (1:ℝ))
    rw [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] at he
    exact (he.trans (dk h.current W hWh).1).trans (by
      dsimp only [c]
      linarith only [hb,mul_nonneg hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)])
  have hgradDiff (e : A) : |g e| ≤ c*(∑ j, √(χ j)*J j e)*|D e| := by
    apply (blendRank_gradient_difference P R h.current e.2 W (Δ e) b v hb
      (fun j ↦ rankDiff j h.current e.2) (fun j ↦ (droot j W hWh).1)).trans
    have hn : 0 ≤ ∑ j, √(χ j)*J j e :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hJ j e)
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hn) ((hbD e).trans (le_abs_self _))
      (norm_nonneg _) (mul_nonneg hc hn)
    dsimp only [c]
    linarith only [hb,hk]
  have hTaylor (e : A) : K e.2 (W+Δ e)-K e.2 W ≤
      (∑ i, grad i*Δ e i) + g e + k*D e^2 := by
    have ht := smooth_first_order_bound (K e.2) ((blendRank_smooth P R e.2).differentiable (by norm_num))
      X k hk (fun x hx y hy ↦ (dk e.2 x hx).2 y hy) W (Δ e)
      (fun t ht ↦ segment e t ⟨ht.1,ht.2.trans (by norm_num)⟩)
    have he : (∑ i, grad i*Δ e i) = fderiv ℝ (K h.current) W (Δ e) :=
      (directional_eq_sum _ _).symm
    rw [he]
    dsimp only [g]
    linarith only [ht,mul_le_mul_of_nonneg_left (hsD e) hk]
  have rk := patch_rank_taylor p r D (fun e ↦ K e.2 W) (fun e ↦ K e.2 (W+Δ e)) g χ
    (fun j ↦ (R j).rank h.current) (fun j e ↦ (R j).rank e.2) J Δ grad c k θ.toReal
    half ((mul_le_mul_of_nonneg_left hθb hc).trans bandSize) hp (outcomeNominalMass_sum σ h)
    (transportedMass_sum Q σ h hθ) ratio hχ (fun j e ↦ (R j).binary h.current e.2)
    (fun j e ↦ (rankDiff j h.current e.2).trans
      (mul_le_mul_of_nonneg_right (by
        dsimp only [c]
        linarith only [hk,mul_nonneg hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)]) (hJ j e)))
    cutDrift (fun _ ↦ rfl) hgradDiff hTaylor hgrad hslack
  dsimp only at rk
  change (1/4:ℝ)*H-c*(∑ i, -∑ e, p e*r e*Δ e i)-(k+4*c^2*(Fintype.card P.Index : ℝ))*
    (∑ e, p e*r e*D e^2) ≤ K h.current W - _ at rk
  rw [eqL,eqB,nextMean] at rk
  linarith only [rk,mul_le_mul_of_nonneg_right Crank.1 hl,
    mul_le_mul_of_nonneg_right Crank.2 hBn,show C*(l+B)=C*l+C*B by ring]

#print axioms exists_patchTransportEstimates

end
end DeterministicGame.RegionalOccupation
