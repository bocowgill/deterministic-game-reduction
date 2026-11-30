module

public import DeterministicGame.TransportCertificate
public import DeterministicGame.NominalRegionalController
public import DeterministicGame.UnaryElimination

/-! # Reduction to deterministic transitions and to one unit prize per date -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

open RegionalOccupation

private def tolerance (n : ℕ) : ℝ := ((n : ℝ)+4)⁻¹

private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  positivity

private theorem tolerance_lt_half (n : ℕ) : tolerance n < 1/2 := by
  unfold tolerance
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  exact (inv_lt_of_inv_lt₀ (by positivity)) (by norm_num; linarith only [hn])

private theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop (R := ℝ)))

private def rowTolerance (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (tolerance n)

private theorem rowTolerance_toReal (n : ℕ) : (rowTolerance n).toReal = tolerance n :=
  ENNReal.toReal_ofReal (tolerance_pos n).le

private theorem rowTolerance_lt_half (n : ℕ) : rowTolerance n < 1/2 := by
  have h : ENNReal.ofReal (tolerance n) < ENNReal.ofReal (1/2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/2)).2 (tolerance_lt_half n)
  simpa only [rowTolerance, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using h

private theorem rowTolerance_lt_one (n : ℕ) : rowTolerance n < 1 :=
  (rowTolerance_lt_half n).trans (by norm_num)

private theorem augmentedFloors_tendsto (m₀ : I → S → ℝ) (m : ℕ → I → S → ℝ)
    (nominal : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m₀ i)))
    (augmented : ∀ n i, Tendsto
      (discountSample (tableGame G (rowTolerance n) (rowTolerance_lt_one n).le) (some i))
      atTop (𝓝 (m n i))) :
    Tendsto m atTop (𝓝 m₀) := by
  let f (r : ℝ) := 2*G.rewardBound *
    ((1/(1-r))^ExitSystem.perturbationExponent (Fintype.card S)-1)
  have cont : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht := cont.tendsto.comp tolerance_tendsto
  have hz : f 0 = 0 := by simp [f]
  rw [hz] at ht
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro s
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ ht
  intro n
  have hb := table_limit_comparison G (rowTolerance n) (rowTolerance_lt_one n).le
    (rowTolerance_lt_one n) i (m₀ i) (m n i) (nominal i) (augmented n i) s
  rw [rowTolerance_toReal] at hb
  simpa only [Real.dist_eq,f,Function.comp_apply] using hb

/-- For a failed nominal uniform payoff, construct a positive lower
certificate at a strictly positive predictable relative row tolerance. -/
theorem robustCertificateExistence : RobustCertificateExistence G := by
  classical
  intro s failure
  by_cases empty : IsEmpty I
  · let _ : IsEmpty I := empty
    exfalso
    apply failure
    exact ⟨fun i ↦ isEmptyElim i,fun _ _ ↦
      ⟨fun i ↦ isEmptyElim i, 1, le_rfl, fun i ↦ isEmptyElim i⟩⟩
  let _ : Nonempty I := not_isEmpty_iff.1 empty
  let M := G.rewardBound+1
  let M₀ := M+1
  have hM : G.rewardBound < M := by dsimp [M]; linarith
  have hM₀ : M < M₀ := by dsimp [M₀]; linarith
  have hMpos : 0 ≤ M := G.rewardBound_nonneg.trans hM.le
  choose m₀ hnominal using fun i : I ↦ common_limit_of_variation G i
    (discountSample_variation_of_elimination G unaryPolynomialElimination i)
  have nominal (i : I) := (hnominal i).1
  have controllers := uniform_regionalControllers_of_sample_limits M₀ m₀ (hM.le.trans hM₀.le) nominal
  obtain ⟨gap,hgap,positive⟩ := positive_nominal_price_of_sample_limits G M₀ m₀ s
    (hM.le.trans hM₀.le) nominal controllers failure
  obtain ⟨ε,hε,band,hband,certs⟩ :=
    exists_transportCertificate M M₀ hMpos s m₀ gap hgap positive
  let E (n : ℕ) := tableGame G (rowTolerance n) (rowTolerance_lt_one n).le
  choose mRow hAug using fun (n : ℕ) (i : I) ↦ common_limit_of_variation (E n) (some i)
    (discountSample_variation_of_elimination (E n) unaryPolynomialElimination (some i))
  have hRow (n : ℕ) (i : I) := (hAug n i).1
  let m (n : ℕ) (i : I) := mRow n i
  have converge := augmentedFloors_tendsto G m₀ m nominal hRow
  have menus := regionalMenu_eventually_close_nominal (G := G) M M₀ hM₀ tolerance tolerance_tendsto
    (fun n ↦ (tolerance_pos n).le) (fun n ↦ (tolerance_lt_half n).trans (by norm_num))
    m m₀ converge ε hε
  have floors : ∀ᶠ n in atTop, ∀ i t, |m n i t - m₀ i t| ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.1 converge ε hε] with n hn i t
    have h := (dist_pi_lt_iff hε).1 ((dist_pi_lt_iff hε).1 hn i) t
    rw [Real.dist_eq] at h
    exact h.le
  have bands : ∀ᶠ n in atTop, tolerance n ≤ band := by
    filter_upwards [tolerance_tendsto.eventually_lt_const hband] with n hn
    exact hn.le
  obtain ⟨n,hn,hm,hb⟩ := (menus.and (floors.and bands)).exists
  refine ⟨rowTolerance n, ENNReal.ofReal_pos.2 (tolerance_pos n),rowTolerance_lt_half n,
    M,hM,?_⟩
  intro v limit
  have eq : v = m n := by
    funext i
    exact tendsto_nhds_unique (limit i) (hRow n i)
  subst v
  refine certs (rowTolerance n) (rowTolerance_lt_one n)
    (by rwa [rowTolerance_toReal]) _ hm ?_
  intro D z hz
  rw [rowTolerance_toReal] at hz
  obtain ⟨z',hz',hd⟩ := hn D z hz
  rw [Prod.dist_eq] at hd
  obtain ⟨h₁,h₂⟩ := max_lt_iff.1 hd
  refine ⟨z',hz',fun i ↦ ⟨?_,?_⟩⟩
  · have hh := (dist_pi_lt_iff hε).1 h₁ i
    rw [Real.dist_eq] at hh
    exact hh.le
  · have hh := (dist_pi_lt_iff hε).1 h₂ i
    rw [Real.dist_eq] at hh
    exact hh.le

/-- The actual adaptive row witnesses imply a nominal uniform payoff. -/
theorem adaptiveExtraction : AdaptiveExtraction G :=
  adaptiveExtraction_of_robust_certificates unaryPolynomialElimination
    (robustCertificateExistence G)

/-- A failure in this game yields a failure in a deterministic simulator
of the same game whose player type is `Option I`. -/
theorem exists_deterministic_simulator_counterexample
    (fail : ¬ G.HasUniformPayoffs (fun _ _ ↦ True)) :
    ∃ K L M : ℝ, HasDeterministicTransitions (TransitionSimulation.game G K L M) ∧
      ¬ (TransitionSimulation.game G K L M).HasUniformPayoffs (fun _ _ ↦ True) :=
  TransitionSimulation.simulator_counterexample G (adaptiveExtraction G) fail

/-- Arbitrary finite transitions, deterministic transitions, and
deterministic transitions with exactly one unit prize per date have
equivalent universal uniform Nash payoff existence assertions. -/
theorem fullReduction : FullReduction :=
  TransitionSimulation.fullReduction_of_extraction fun _ _ _ _ G ↦ adaptiveExtraction G

#print axioms robustCertificateExistence
#print axioms adaptiveExtraction
#print axioms exists_deterministic_simulator_counterexample
#print axioms fullReduction

end
end DeterministicGame
