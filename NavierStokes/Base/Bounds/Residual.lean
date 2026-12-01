/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Bounds.Residual.Stress

/-!
# Weighted inputs and the full residual of the summed slow base

The realized base field of Proposition 5.5 needs weighted bounds for the summed slow base of
Section 5.4: jets with polynomial losses at the two flat edges of the annular weight, the
weighted sum of the coefficient vector, the normalized two-slot stress tensor, the stress force
near the axis, and the flatness of the nonlinear error on compact similarity boxes that meet the
axis. The last section assembles these into the weighted input of Proposition 5.5.

## Main definitions

* `PolynomialEdgeJets`: jet bounds with polynomial losses in the two logarithmic edge distances.
* `weightedBundle`: a common bundle for the base fields and the higher stress quotients.
* `normalizedTensor`: the normalized two-slot stress tensor.

## Main results

* `normalizedTensor_weighted_bound`: the normalized tensor differs from its leading value by
  `O(q ^ h)`, by weighted summation of the full coefficient vector.
* `baseResidual_jetRate_axis`: the nonlinear error is flat in all physical jets on compact boxes,
  including the axis, where the finite physical error continues smoothly.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the flatness of `E_B` on compact profile ranges; the proof of Proposition 5.5,
  Step 3: the weighted stress estimate (5.43), using `T_n/ζ` for `n ≥ 2` and (5.22) for `n = 1`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BaseResidual

open SlowBorelBase

section EdgeJetTools

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Polynomial losses in the two logarithmic edge distances are allowed.
The estimate is on the full derivative tensor, including mixed derivatives. -/
def PolynomialEdgeJets (W : Set Inner) (zeta delta : Inner → ℝ) (f : Inner → V) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ w ∈ W,
    ‖iteratedFDeriv ℝ m f w‖ ≤ C * zeta w * (delta w)⁻¹ ^ N

/-- Polynomial edge jets give one weighted bound for all orders up to `M`. -/
private theorem PolynomialEdgeJets.finite {W : Set Inner} {zeta delta : Inner → ℝ} {f : Inner → V}
    (hf : PolynomialEdgeJets W zeta delta f) (hz : ∀ w ∈ W, 0 ≤ zeta w)
    (hd : ∀ w ∈ W, 0 < delta w ∧ delta w ≤ 1) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ w ∈ W, ∀ m ≤ M,
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * zeta w * (delta w)⁻¹ ^ N := by
  choose A _ N hAb using hf
  obtain ⟨C, hC, hAC⟩ := exists_pos_forall_le A M
  obtain ⟨J, hJ⟩ := ((Finset.range (M + 1)).image N).exists_le
  refine ⟨C, hC, J, fun w hw m hm ↦ ?_⟩
  have hNm : N m ≤ J := hJ _ (Finset.mem_image_of_mem N (Finset.mem_range.2 (by omega)))
  have hinv : 1 ≤ (delta w)⁻¹ := (one_le_inv₀ (hd w hw).1).mpr (hd w hw).2
  exact (hAb m w hw).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (hAC m hm) (hz w hw)) (pow_le_pow_right₀ hinv hNm)
    (by positivity) (mul_nonneg hC.le (hz w hw)))

/-- The blown-up jet of a function of `w` alone is bounded by its ordinary jet. -/
private theorem innerLift_blown_le {f : Inner → V} (hf : ContDiff ℝ ∞ f)
    (q : ℝ) (w : Inner) (m : ℕ) :
    ‖blownJet m (fun y : Chart ↦ f y.2) (q, w)‖ ≤ ‖iteratedFDeriv ℝ m f w‖ := by
  let L : Chart →L[ℝ] Inner := ContinuousLinearMap.snd ℝ ℝ Inner
  change ‖iteratedFDeriv ℝ m (f ∘ L) (1, w)‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf (1, w) (by simp)]
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖y.2‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using norm_snd_le y
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  change ‖iteratedFDeriv ℝ m f w‖ * (∏ _ : Fin m, ‖L‖) ≤ _
  simp only [Finset.prod_const, Finset.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Chart points with positive scale `q`. -/
noncomputable def positiveScale : Set Chart := {y | 0 < y.1}

/-- The positive-scale set is open. -/
private theorem positiveScale_isOpen :
    IsOpen positiveScale := isOpen_lt continuous_const continuous_fst

/-- The Leibniz bound for the blown-up jet of a scalar times a vector. -/
private theorem blown_product_bound {F : Chart → ℝ} {G : Chart → V}
    (hF : ContDiffOn ℝ ∞ F positiveScale) (hG : ContDiffOn ℝ ∞ G positiveScale)
    {q : ℝ} (hq : 0 < q) (w : Inner) (m : ℕ) {A B : ℝ}
    (hA : ∀ k ≤ m, ‖blownJet k F (q, w)‖ ≤ A)
    (hB : ∀ k ≤ m, ‖blownJet k G (q, w)‖ ≤ B) :
    ‖blownJet m (fun y ↦ F y • G y) (q, w)‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := V)‖ * 2 ^ m * A * B := by
  have hm : MapsTo (scaleMap q) positiveScale positiveScale :=
    fun y hy ↦ mul_pos hq hy
  have hFc := hF.comp (scaleMap q).contDiff.contDiffOn hm
  have hGc := hG.comp (scaleMap q).contDiff.contDiffOn hm
  have hx : (1, w) ∈ positiveScale := by norm_num [positiveScale]
  exact (ContinuousLinearMap.lsmul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear_of_bounds
    (hFc.contDiffAt (positiveScale_isOpen.mem_nhds hx))
    (hGc.contDiffAt (positiveScale_isOpen.mem_nhds hx)) (Core.natCast_le_infty m) le_rfl hA hB

/-- If the leading coefficient vanishes, every blown-up jet of the slow sum is `O(q ^ (2h))`. -/
private theorem slowSum_zero_leading_finite_bound {a : ℕ → ℕ} {h : ℝ}
    (hh : 0 < h) {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K : Set Inner} (hK : IsCompact K) (ha : AdmissibleScales h f K a)
    (hzero : f 0 = 0) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ K, ∀ m ≤ M,
      ‖blownJet m (slowSum a h f) (q, w)‖ ≤ C * q ^ (2 * h) := by
  have hb (m : ℕ) := normalized_correction_bound hh hf hK ha m
  simp only [hzero, Pi.zero_apply, sub_zero] at hb
  choose A _ hAb using hb
  obtain ⟨C, hC, hAC⟩ := exists_pos_forall_le A M
  exact ⟨C, hC, fun q hq hq1 w hw m hm ↦ (hAb m q hq hq1 w hw).trans
    (mul_le_mul_of_nonneg_right (hAC m hm) (Real.rpow_nonneg hq.le _))⟩

/-- The cutoff stage of the first coefficient. -/
noncomputable def firstCutoff (a : ℕ → ℕ) (h : ℝ) : Chart → ℝ :=
  powerStage (a 1) (2 * h) (fun _ ↦ 1)

/-- On a compact set, every blown-up jet of the first cutoff is `O(q ^ (2h))`. -/
private theorem firstCutoff_finite_bound (a : ℕ → ℕ) (h : ℝ) {K : Set Inner}
    (hK : IsCompact K) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ K, ∀ m ≤ M,
      ‖blownJet m (firstCutoff a h) (q, w)‖ ≤ C * q ^ (2 * h) := by
  have hb (m : ℕ) := exists_stage_blown_power_bound
    (f := fun _ (_ : Inner) ↦ (1 : ℝ)) (fun _ ↦ contDiff_const) hK a h 1 m
  simp only [slowStage_eq (by norm_num : (1 : ℕ) ≠ 0), Nat.cast_one, mul_one] at hb
  choose A _ hAb using hb
  obtain ⟨C, hC, hAC⟩ := exists_pos_forall_le A M
  exact ⟨C, hC, fun q hq w hw m hm ↦ (hAb m q hq w hw).trans
    (mul_le_mul_of_nonneg_right (hAC m hm) (Real.rpow_nonneg hq.le _))⟩

end EdgeJetTools

section WeightedSum

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- When the higher coefficients factor as `ζ g_j`, the slow sum minus its leading term
splits into the first stage and `ζ` times the slow sum of `g`. -/
private theorem slowSum_split_first {a : ℕ → ℕ} (ha : StrictMono a) (h : ℝ)
    (f g : ℕ → Inner → V) (zeta : Inner → ℝ) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {O : Set Inner} (hfg : ∀ j, 2 ≤ j → ∀ w ∈ O, f j w = zeta w • g j w)
    {q : ℝ} (hq : 0 < q) {w : Inner} (hw : w ∈ O) :
    slowSum a h f (q, w) - f 0 w =
      firstCutoff a h (q, w) • f 1 w + zeta w • slowSum a h g (q, w) := by
  have hsG : Summable (fun j ↦ slowStage a h g j (q, w)) :=
    SolenoidalDiagonal.summable_cutStage (SolenoidalDiagonal.realScales_tendsto ha)
      continuous_fst.continuousAt hq (positiveCoefficient h g)
  have hs1 : Summable (fun j : ℕ ↦ if j = 1 then firstCutoff a h (q, w) • f 1 w else 0) := by
    apply summable_of_ne_finset_zero (s := {1})
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [hj]
  have he (j : ℕ) : slowStage a h f j (q, w) =
      (if j = 1 then firstCutoff a h (q, w) • f 1 w else 0) +
        zeta w • slowStage a h g j (q, w) := by
    by_cases hj0 : j = 0
    · subst j
      simp
    by_cases hj1 : j = 1
    · subst j
      simp [slowStage_eq (by norm_num : (1 : ℕ) ≠ 0), hg1,
        firstCutoff, powerStage, powerCoefficient, smul_smul]
    · rw [slowStage_eq hj0, slowStage_eq hj0, ite_eq_right hj1, zero_add]
      simp only [powerStage, powerCoefficient, hfg j (by omega) w hw, smul_smul]
      congr 1
      ring
  change f 0 w + (∑' j, slowStage a h f j (q, w)) - f 0 w =
    firstCutoff a h (q, w) • f 1 w + zeta w •
      (g 0 w + ∑' j, slowStage a h g j (q, w))
  rw [hg0, Pi.zero_apply, zero_add, tsum_congr he, hs1.tsum_add (hsG.const_smul (zeta w)),
    hsG.tsum_const_smul]
  simp

/-- The blown-up jet of a sum is bounded by the sum of the jets. -/
private theorem blown_add_bound {F G : Chart → V}
    (hF : ContDiffOn ℝ ∞ F positiveScale) (hG : ContDiffOn ℝ ∞ G positiveScale)
    {q : ℝ} (hq : 0 < q) (w : Inner) (m : ℕ) :
    ‖blownJet m (fun y ↦ F y + G y) (q, w)‖ ≤
      ‖blownJet m F (q, w)‖ + ‖blownJet m G (q, w)‖ := by
  have hm : MapsTo (scaleMap q) positiveScale positiveScale := fun y hy ↦ mul_pos hq hy
  exact ResidualStability.norm_jet_add_le positiveScale_isOpen
    (hF.comp (scaleMap q).contDiff.contDiffOn hm) (hG.comp (scaleMap q).contDiff.contDiffOn hm)
    (show (1, w) ∈ positiveScale by norm_num [positiveScale]) m

/-- Weighted summation of the full coefficient vector. The first coefficient
uses polynomial edge bounds; higher coefficients use their smooth
quotients by the flat weight and the explicitly chosen cutoff schedule. -/
private theorem weighted_slowSum_bound {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
    {f g : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) {K W O : Set Inner}
    (hK : IsCompact K) (hWK : W ⊆ K) (hO : IsOpen O) (hWO : W ⊆ O)
    {zeta delta : Inner → ℝ} (hzs : ContDiff ℝ ∞ zeta)
    (hz : ∀ w ∈ W, 0 ≤ zeta w) (hd : ∀ w ∈ W, 0 < delta w ∧ delta w ≤ 1)
    (hfirst : PolynomialEdgeJets W zeta delta (f 1))
    (hweight : PolynomialEdgeJets W zeta delta zeta)
    (hfg : ∀ j, 2 ≤ j → ∀ w ∈ O, f j w = zeta w • g j w)
    (ha : AdmissibleScales h g K a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ W,
      ‖blownJet m (fun y ↦ slowSum a h f y - f 0 y.2) (q, w)‖ ≤
        C * q ^ h * zeta w * (delta w)⁻¹ ^ N := by
  -- The first two quotient coefficients do not enter the weighted tail.
  let g' : ℕ → Inner → V := fun j ↦ if j ≤ 1 then 0 else g j
  have hg' (j : ℕ) : ContDiff ℝ ∞ (g' j) := by
    by_cases hj : j ≤ 1
    · simpa only [g', ite_eq_left hj, Pi.zero_def] using
        (contDiff_const (c := (0 : V)) : ContDiff ℝ ∞ fun _ : Inner ↦ (0 : V))
    · simpa only [g', ite_eq_right hj] using hg j
  have hg0 : g' 0 = 0 := by simp [g']
  have hg1 : g' 1 = 0 := by simp [g']
  have hstage_one : slowStage a h g' 1 = 0 := by
    funext y
    simp [slowStage_eq (by norm_num : (1 : ℕ) ≠ 0), g', powerStage, powerCoefficient]
  have hstage (j : ℕ) (hj : 2 ≤ j) : slowStage a h g' j = slowStage a h g j := by
    rw [slowStage_eq (by omega : j ≠ 0), slowStage_eq (by omega : j ≠ 0)]
    simp only [g', ite_eq_right (show ¬j ≤ 1 by omega)]
  have ha' : AdmissibleScales h g' K a := by
    refine ⟨ha.positive, ha.doubling, ha.strictMono, ?_, ?_⟩
    · intro j hj k hk q hq hq1 w hw
      by_cases hj1 : j = 1
      · subst j
        simp only [hstage_one, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        positivity
      · rw [hstage j (by omega)]
        exact ha.ordinary j hj k hk q hq hq1 w hw
    · intro j hj k hk q hq hq1 w hw
      by_cases hj1 : j = 1
      · subst j
        simp only [hstage_one, blownJet, Function.comp_def, Pi.zero_apply,
          iteratedFDeriv_fun_zero, norm_zero]
        positivity
      · rw [hstage j (by omega)]
        exact ha.blown j hj k hk q hq hq1 w hw
  have hfg' (j : ℕ) (hj : 2 ≤ j) (w : Inner) (hw : w ∈ O) :
      f j w = zeta w • g' j w := by
    simpa only [g', ite_eq_right (show ¬j ≤ 1 by omega)] using hfg j hj w hw
  obtain ⟨Cs, hCs, hsb⟩ := firstCutoff_finite_bound a h hK m
  obtain ⟨Cg, hCg, hgb⟩ := slowSum_zero_leading_finite_bound hh hg' hK ha' hg0 m
  obtain ⟨C1, hC1, N1, h1b⟩ := hfirst.finite hz hd m
  obtain ⟨Cz, hCz, Nz, hzb⟩ := hweight.finite hz hd m
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := V)
  let B := ‖L‖ * 2 ^ m * (Cs * C1 + Cz * Cg)
  refine ⟨B + 1, by positivity, N1 + Nz, fun q hq hq1 w hw ↦ ?_⟩
  let D := (delta w)⁻¹ ^ (N1 + Nz)
  have hdw := hd w hw
  have hdp : 0 < delta w := hdw.1
  have hzw := hz w hw
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi : 1 ≤ (delta w)⁻¹ := (one_le_inv₀ (hd w hw).1).mpr (hd w hw).2
  have hN1 : (delta w)⁻¹ ^ N1 ≤ D := pow_le_pow_right₀ hi (Nat.le_add_right _ _)
  have hNz : (delta w)⁻¹ ^ Nz ≤ D := pow_le_pow_right₀ hi (Nat.le_add_left _ _)
  let F : Chart → V := fun y ↦ firstCutoff a h y • f 1 y.2
  let G : Chart → V := fun y ↦ zeta y.2 • slowSum a h g' y
  have hs : ContDiffOn ℝ ∞ (firstCutoff a h) positiveScale := by
    intro y hy
    exact (powerStage_smoothAt contDiff_const (a 1) (2 * h) hy).contDiffWithinAt
  have hF : ContDiffOn ℝ ∞ F positiveScale :=
    hs.smul ((hf 1).comp contDiff_snd).contDiffOn
  have hG : ContDiffOn ℝ ∞ G positiveScale :=
    (hzs.comp contDiff_snd).contDiffOn.smul (slowSum_smoothOn ha'.strictMono hg' h)
  have hFbound : ‖blownJet m F (q, w)‖ ≤ ‖L‖ * 2 ^ m * (Cs * q ^ (2 * h)) * (C1 * zeta w * D) := by
    apply blown_product_bound hs ((hf 1).comp contDiff_snd).contDiffOn hq w m
    · exact fun k hk ↦ hsb q hq w (hWK hw) k hk
    · intro k hk
      exact (innerLift_blown_le (hf 1) q w k).trans ((h1b w hw k hk).trans
        (mul_le_mul_of_nonneg_left hN1 (mul_nonneg hC1.le (hz w hw))))
  have hGbound : ‖blownJet m G (q, w)‖ ≤ ‖L‖ * 2 ^ m * (Cz * zeta w * D) * (Cg * q ^ (2 * h)) := by
    apply blown_product_bound (hzs.comp contDiff_snd).contDiffOn
        (slowSum_smoothOn ha'.strictMono hg' h) hq w m
    · intro k hk
      exact (innerLift_blown_le hzs q w k).trans ((hzb w hw k hk).trans
        (mul_le_mul_of_nonneg_left hNz (mul_nonneg hCz.le (hz w hw))))
    · exact fun k hk ↦ hgb q hq hq1 w (hWK hw) k hk
  have he : (fun y ↦ slowSum a h f y - f 0 y.2) =ᶠ[𝓝 (q, w)] (fun y ↦ F y + G y) := by
    filter_upwards [(positiveScale_isOpen.inter
      (hO.preimage continuous_snd)).mem_nhds ⟨hq, hWO hw⟩] with y hy
    exact slowSum_split_first ha'.strictMono h f g' zeta hg0 hg1 hfg' hy.1 hy.2
  have hmap : Tendsto (scaleMap q) (𝓝 (1, w)) (𝓝 (q, w)) := by
    simpa only [ContinuousAt, scaleMap_apply, mul_one] using
      (scaleMap q).continuous.continuousAt (x := (1, w))
  have hec := he.comp_tendsto hmap
  have hj : blownJet m (fun y ↦ slowSum a h f y - f 0 y.2) (q, w) =
      blownJet m (fun y ↦ F y + G y) (q, w) := by
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ
      (show ((fun y ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) =ᶠ[𝓝 (1, w)]
          ((fun y ↦ F y + G y) ∘ scaleMap q) from by omega) m).self_of_nhds
  rw [hj]
  have hpow : q ^ (2 * h) ≤ q ^ h :=
    Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
  calc
    _ ≤ ‖blownJet m F (q, w)‖ + ‖blownJet m G (q, w)‖ := blown_add_bound hF hG hq w m
    _ ≤ ‖L‖ * 2 ^ m * (Cs * q ^ (2 * h)) * (C1 * zeta w * D) +
        ‖L‖ * 2 ^ m * (Cz * zeta w * D) * (Cg * q ^ (2 * h)) := add_le_add hFbound hGbound
    _ = B * q ^ (2 * h) * zeta w * D := by dsimp [B]; ring
    _ ≤ (B + 1) * q ^ h * zeta w * D := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hpow
          (Real.rpow_nonneg hq.le _) (by positivity)) hzw) hD
    _ = _ := rfl

end WeightedSum

section WeightedTensor

/-- Both independent slots of the virtual tangential tensor. -/
noncomputable def stressPair (d : Coefficients) (j : ℕ) (w : Inner) : Inner :=
  (d.stressTheta j w, d.stressAxial j w)

/-- Each stress pair of smooth coefficients is smooth. -/
theorem stressPair_smooth {d : Coefficients} (hd : SmoothCoefficients d) (j : ℕ) :
    ContDiff ℝ ∞ (stressPair d j) := (hd.stressTheta j).prodMk (hd.stressAxial j)

/-- The higher stress pairs divided by the weight `ζ`; zero for `j ≤ 1`. -/
noncomputable def higherStressQuotient (d : Coefficients) (zeta : Inner → ℝ)
    (j : ℕ) (w : Inner) : Inner :=
  if j ≤ 1 then 0 else (zeta w)⁻¹ • stressPair d j w

/-- The zeroth weighted quotient is zero. -/
@[simp] private theorem higherStressQuotient_zero (d : Coefficients) (zeta : Inner → ℝ) :
    higherStressQuotient d zeta 0 = 0 := by funext w; simp [higherStressQuotient]

/-- The first weighted quotient is zero. -/
@[simp] private theorem higherStressQuotient_one (d : Coefficients) (zeta : Inner → ℝ) :
    higherStressQuotient d zeta 1 = 0 := by funext w; simp [higherStressQuotient]

/-- Where `ζ ≠ 0`, each higher stress pair is `ζ` times its quotient. -/
private theorem higherStressQuotient_factor (d : Coefficients) (zeta : Inner → ℝ)
    {j : ℕ} (hj : 2 ≤ j) {w : Inner} (hz : zeta w ≠ 0) :
    stressPair d j w = zeta w • higherStressQuotient d zeta j w := by
  simp [higherStressQuotient, show ¬j ≤ 1 by omega, smul_smul, hz]

/-- A common enlarged bundle controls the base fields and the
higher-order stress quotients by the same cutoff sequence. -/
noncomputable def weightedBundle (C : ℝ) (d : Coefficients) (zeta : Inner → ℝ)
    (j : ℕ) (w : Inner) : Bundle × Inner :=
  (coefficientBundle C d j w, higherStressQuotient d zeta j w)

/-- The weighted bundle is smooth when the quotients are. -/
theorem weightedBundle_smooth {d : Coefficients} (hd : SmoothCoefficients d)
    {zeta : Inner → ℝ} (hq : ∀ j, ContDiff ℝ ∞ (higherStressQuotient d zeta j))
    (C : ℝ) (j : ℕ) : ContDiff ℝ ∞ (weightedBundle C d zeta j) :=
  (coefficientBundle_smooth hd C j).prodMk (hq j)

/-- Scales admissible for the weighted bundle are admissible for the coefficient bundle. -/
theorem weightedBundle_base_scales {a : ℕ → ℕ} {h C : ℝ} {d : Coefficients}
    (hd : SmoothCoefficients d) {zeta : Inner → ℝ}
    (hq : ∀ j, ContDiff ℝ ∞ (higherStressQuotient d zeta j)) {K : Set Inner}
    (ha : AdmissibleScales h (weightedBundle C d zeta) K a) :
    AdmissibleScales h (coefficientBundle C d) K a := by
  exact ha.map (weightedBundle_smooth hd hq C) (ContinuousLinearMap.fst ℝ Bundle Inner)
    (ContinuousLinearMap.norm_fst_le _ _ _)

/-- Scales admissible for the weighted bundle are admissible for the quotients. -/
private theorem weightedBundle_quotient_scales {a : ℕ → ℕ} {h C : ℝ} {d : Coefficients}
    (hd : SmoothCoefficients d) {zeta : Inner → ℝ}
    (hq : ∀ j, ContDiff ℝ ∞ (higherStressQuotient d zeta j)) {K : Set Inner}
    (ha : AdmissibleScales h (weightedBundle C d zeta) K a) :
    AdmissibleScales h (higherStressQuotient d zeta) K a := by
  exact ha.map (weightedBundle_smooth hd hq C) (ContinuousLinearMap.snd ℝ Bundle Inner)
    (ContinuousLinearMap.norm_snd_le _ _ _)

/-- The normalized stress tensor, the slow sum of the stress pairs. -/
noncomputable def normalizedTensor (a : ℕ → ℕ) (h : ℝ) (d : Coefficients) : Chart → Inner :=
  slowSum a h (stressPair d)

/-- The normalized tensor is the pair of slow sums of the two stress components. -/
private theorem normalizedTensor_components {a : ℕ → ℕ} (ha : StrictMono a) (h : ℝ)
    (d : Coefficients) {y : Chart} (hy : 0 < y.1) :
    normalizedTensor a h d y = (slowSum a h d.stressTheta y, slowSum a h d.stressAxial y) := by
  apply Prod.ext
  · exact (slowSum_map (ContinuousLinearMap.fst ℝ ℝ ℝ) ha h (stressPair d) hy).symm
  · exact (slowSum_map (ContinuousLinearMap.snd ℝ ℝ ℝ) ha h (stressPair d) hy).symm

/-- Both physical stress slots carry the prefactor `q ^ (-A - 1/2)` times the
normalized tensor, the cut sum of the stress pairs. -/
theorem physicalTensor_eq_normalized {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ) (d : Coefficients)
    {p : Chart} (hp : p.1 < 1) :
    (baseStressTheta a h C d p, baseStressAxial a h C d p) =
      (physicalChart h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2) •
        normalizedTensor a h d (physicalChart h p) := by
  rw [normalizedTensor_components ha h d (physicalChart_positive hh hh1 hp)]
  rfl

/-- The full normalized two-slot tensor differs from its leading value by
O(q^h), with the allowed polynomial losses at both flat edges. -/
theorem normalizedTensor_weighted_bound {a : ℕ → ℕ} {h C : ℝ} (hh : 0 < h)
    {d : Coefficients} (hd : SmoothCoefficients d) {K W O : Set Inner}
    (hK : IsCompact K) (hWK : W ⊆ K) (hO : IsOpen O) (hWO : W ⊆ O)
    {zeta delta : Inner → ℝ} (hzs : ContDiff ℝ ∞ zeta)
    (hz : ∀ w ∈ O, 0 < zeta w) (hdelta : ∀ w ∈ W, 0 < delta w ∧ delta w ≤ 1)
    (hfirst : PolynomialEdgeJets W zeta delta (stressPair d 1))
    (hweight : PolynomialEdgeJets W zeta delta zeta)
    (hq : ∀ j, ContDiff ℝ ∞ (higherStressQuotient d zeta j))
    (ha : AdmissibleScales h (weightedBundle C d zeta) K a) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ W,
      ‖blownJet m (fun y ↦ normalizedTensor a h d y - stressPair d 0 y.2) (q, w)‖ ≤
        B * q ^ h * zeta w * (delta w)⁻¹ ^ N :=
  weighted_slowSum_bound hh (stressPair_smooth hd) hq hK hWK hO hWO hzs
    (fun w hw ↦ (hz w (hWO hw)).le) hdelta hfirst hweight
    (fun _j hj w hw ↦ higherStressQuotient_factor d zeta hj (hz w hw).ne')
    (weightedBundle_quotient_scales hd hq ha) m

end WeightedTensor

section ConcreteWeight

open ActiveAnnulusWeight

/-- The logarithmic weight as a function of the second coordinate. -/
noncomputable def logWeightProfile (c a b : ℝ) (w : Inner) : ℝ := weight c a b w.2

/-- The left edge factor of the logarithmic weight. -/
noncomputable def weightLeftFactor {a b c : ℝ} (hab : a < b) (_hc : 0 < c) (K : Set ℝ) :
    EdgeFactor K c (leftChart a (logWeightProfile c a b)) where
  coefficient := fun w ↦ FlatCutoff.edge 4 (b - a - w.2)
  order := 0
  width := b - a
  width_pos := sub_pos.mpr hab
  domain := univ
  domain_open := isOpen_univ
  boundary_mem := subset_univ _
  smooth := ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 4)).comp
    (contDiff_const.sub contDiff_snd)).contDiffOn
  boundary_ne_zero := by
    intro p _
    have hp : 0 < FlatCutoff.edge 4 (b - a - (0 : ℝ)) := by
      simpa using (FlatCutoff.edge_pos 4 (sub_pos.mpr hab))
    exact hp.ne'
  identity := by
    intro p hp x hx hxw
    simp only [leftChart, logWeightProfile, weight, pow_zero, div_one, smul_eq_mul]
    rw [show a + x - a = x by ring, show b - (a + x) = b - a - x by ring]

/-- The right edge factor of the logarithmic weight. -/
private noncomputable def weightRightFactor {a b c : ℝ} (hab : a < b) (hc : 0 < c) (K : Set ℝ) :
    EdgeFactor K 4 (rightChart b (logWeightProfile c a b)) where
  coefficient := fun w ↦ FlatCutoff.edge c (b - a - w.2)
  order := 0
  width := b - a
  width_pos := sub_pos.mpr hab
  domain := univ
  domain_open := isOpen_univ
  boundary_mem := subset_univ _
  smooth := ((FlatCutoff.edge_contDiff hc).comp (contDiff_const.sub contDiff_snd)).contDiffOn
  boundary_ne_zero := by
    intro p _
    have hp : 0 < FlatCutoff.edge c (b - a - (0 : ℝ)) := by
      simpa using (FlatCutoff.edge_pos c (sub_pos.mpr hab))
    exact hp.ne'
  identity := by
    intro p hp x hx hxw
    simp only [rightChart, logWeightProfile, weight, pow_zero, div_one, smul_eq_mul]
    rw [show b - x - a = b - a - x by ring, show b - (b - x) = x by ring]
    ring

/-- The isometry swapping the two coordinates of `Inner`. -/
noncomputable def swapInner : Inner ≃ₗᵢ[ℝ] Inner where
  toLinearEquiv := LinearEquiv.prodComm ℝ ℝ ℝ
  norm_map' := by intro w; exact max_comm _ _

/-- The active window `(e^a, e^b) × [-1, 1]`. -/
noncomputable def activeWindow (a b : ℝ) : Set Inner :=
  Ioo (Real.exp a) (Real.exp b) ×ˢ Icc (-1) 1

/-- The radial weight of the active window. -/
noncomputable def activeZeta (c a b : ℝ) (w : Inner) : ℝ := radialWeight c a b w.1

/-- The logarithmic distance to the edges of the active window. -/
noncomputable def activeDelta (a b : ℝ) (w : Inner) : ℝ := edgeDistance a b (Real.log w.1)

/-- The active weight is smooth. -/
theorem activeZeta_smooth {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ContDiff ℝ ∞ (activeZeta c a b) := (radialWeight_smooth hc a b).comp contDiff_fst

/-- On the active window the edge distance lies in `(0, 1]`. -/
theorem activeDelta_bounds {a b : ℝ} {w : Inner} (hw : w ∈ activeWindow a b) :
    0 < activeDelta a b w ∧ activeDelta a b w ≤ 1 := by
  have hX := (Real.exp_pos a).trans hw.1.1
  exact ⟨edgeDistance_pos ⟨(Real.lt_log_iff_exp_lt hX).mpr hw.1.1,
    (Real.log_lt_iff_lt_exp hX).mpr hw.1.2⟩, edgeDistance_le_one _ _ _⟩

/-- The two-edge Gaussian weight has the polynomial derivative
losses used in the summation theorem. This is derived from its edge factors. -/
theorem activeZeta_edgeJets {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    PolynomialEdgeJets (activeWindow a b) (activeZeta c a b) (activeDelta a b)
      (activeZeta c a b) := by
  intro m
  have hT : ContDiff ℝ ∞ (logWeightProfile c a b) := (weight_smooth hc a b).comp contDiff_snd
  obtain ⟨C, hC, N, hb⟩ := exists_radial_derivative_bound (E := ℝ) isCompact_Icc
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) hab hc isOpen_univ hT.contDiffOn
    (subset_univ _) (weightLeftFactor hab hc (Icc (-1) 1)) (weightRightFactor hab hc (Icc (-1) 1)) m
  refine ⟨C, hC, N, fun w hw ↦ ?_⟩
  have hX := (Real.exp_pos a).trans hw.1.1
  have he : activeZeta c a b =ᶠ[𝓝 w] (radialPullback (logWeightProfile c a b) ∘ swapInner) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with y hy
    simp [activeZeta, radialWeight, hy, radialPullback, logChart, logWeightProfile,
      swapInner]
    rfl
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).self_of_nhds,
    swapInner.norm_iteratedFDeriv_comp_right]
  have hbound := hb w.2 hw.2 w.1 hw.1
  simp only [activeZeta, activeDelta, div_eq_mul_inv, inv_pow] at hbound ⊢
  exact hbound

end ConcreteWeight

section AxisStress

open ProblemStatement DiagonalResidual

/-- A common inner zero region for every stress coefficient. -/
def StressZeroCore (d : Coefficients) (r : ℝ) : Prop :=
  ∀ j : ℕ, ∀ X ∈ Ico (0 : ℝ) r, ∀ eta ∈ Icc (-1 : ℝ) 1,
    d.stressTheta j (X, eta) = 0 ∧ d.stressAxial j (X, eta) = 0

/-- A slow sum of coefficients that all vanish at `w` vanishes. -/
theorem slowSum_zero_of_all {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℕ → ℕ) (h q : ℝ) {f : ℕ → Inner → V} {w : Inner}
    (hf : ∀ j, f j w = 0) : slowSum a h f (q, w) = 0 := by
  rw [slowSum_eq_leading_of_positive_zero a h q (fun j _ ↦ hf j), hf 0]

/-- A physical profile of coefficients that all vanish at the chart point vanishes. -/
theorem physicalProfile_zero_of_all {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℕ → ℕ) (h b : ℝ) {f : ℕ → Inner → V} {p : Chart}
    (hf : ∀ j, f j (physicalChart h p).2 = 0) : physicalProfile a h b f p = 0 := by
  unfold physicalProfile
  rw [show slowSum a h f (physicalChart h p) = 0 from slowSum_zero_of_all a h _ hf]
  exact smul_zero _

/-- An uncut physical prefix of coefficients that all vanish at the chart point vanishes. -/
private theorem physicalUncutPrefix_zero_of_all {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h b : ℝ) {f : ℕ → Inner → V} (J : ℕ) {p : Chart}
    (hf : ∀ j, f j (physicalChart h p).2 = 0) : physicalUncutPrefix h b f J p = 0 := by
  simp only [physicalChart_eq] at hf
  simp [physicalUncutPrefix, uncutPrefix_eq_sum, powerCoefficient, hf]

/-- If both stresses vanish on the core `(0, r)`, the stress force vanishes on a
neighborhood of each core point. -/
theorem stressForce_core_germ {h r : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {theta axial : Chart → ℝ}
    (hzero : ∀ p : Chart, p.1 < 1 → (physicalChart h p).2.1 ∈ Ioo 0 r → theta p = 0 ∧ axial p = 0)
    {z : SpaceTime} (ht : z.1 < 1) (hX : (cartesianChart h z).2.1 < r) :
    stressForce theta axial =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  have hO : IsOpen {w : Inner | w.1 < r} := isOpen_lt continuous_fst continuous_const
  filter_upwards [(chartedDomain_isOpen hh hh1 hO).mem_nhds ⟨ht, hX⟩] with z hz
  obtain ⟨ht, hX⟩ := hz
  by_cases hs : 0 < AxisymmetricFields.radialEnergy z.2
  · let p := AxisymmetricFields.profilePoint z.1 z.2
    let O : Set Inner := Ioo 0 r ×ˢ univ
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hp : p ∈ SimilarityProfile.physicalDomain h O :=
      ⟨ht, ⟨⟨LeadingStress.inner_X_pos (p := p) hh hh1 ht hs, hX⟩, mem_univ _⟩⟩
    have h0 : ∀ᶠ y in 𝓝 p, theta y = 0 ∧ axial y = 0 := by
      filter_upwards [(SimilarityProfile.isOpen_physicalDomain hh hh1 hO).mem_nhds hp] with y hy
      exact hzero y hy.1 hy.2.1
    have htheta0 : theta =ᶠ[𝓝 p] (fun _ ↦ 0) := h0.mono fun _ hy ↦ hy.1
    have haxial0 : axial =ᶠ[𝓝 p] (fun _ ↦ 0) := h0.mono fun _ hy ↦ hy.2
    have htd : SimilarityProfile.partialS theta p = 0 := by
      simp [SimilarityProfile.partialS, htheta0.fderiv_eq]
    have had : SimilarityProfile.partialS axial p = 0 := by
      simp [SimilarityProfile.partialS, haxial0.fderiv_eq]
    simp only [stressForce, SlowResidualMatching.tangentialStressForce,
        LeadingStress.radialDivergence]
    change AxisymmetricResidual.pack
      (_ * (Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS theta p + 2 * theta p / _))
      (_ * (Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS theta p + 2 * theta p / _))
      (-(Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS axial p + 1 * axial p / _)) = _
    simp [htheta0.self_of_nhds, haxial0.self_of_nhds, htd, had, AxisymmetricResidual.pack]
  · have hs0 := le_antisymm (le_of_not_gt hs) (AxisymmetricFields.radialEnergy_nonneg z.2)
    simp [stressForce, SlowResidualMatching.tangentialStressForce, LeadingStress.radialDivergence,
      AxisymmetricFields.profilePoint, hs0, AxisymmetricResidual.pack]

/-- The base stress force vanishes near each point of the stress-free core. -/
theorem baseStressForce_core_germ {h r C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (a : ℕ → ℕ) {d : Coefficients} (hc : StressZeroCore d r)
    {z : SpaceTime} (ht : z.1 < 1) (hX : (cartesianChart h z).2.1 < r) :
    baseStressForce a h C d =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  refine stressForce_core_germ hh hh1 (fun p hp hpx ↦ ?_) ht hX
  have he := (physicalChart_inner_mem hh hh1 hp ⟨hpx.1.le, hpx.2.le⟩).2
  exact ⟨physicalProfile_zero_of_all _ _ _ fun j ↦ (hc j _ ⟨hpx.1.le, hpx.2⟩ _ he).1,
    physicalProfile_zero_of_all _ _ _ fun j ↦ (hc j _ ⟨hpx.1.le, hpx.2⟩ _ he).2⟩

/-- The prefix stress force vanishes near each point of the stress-free core. -/
private theorem prefixStressForce_core_germ {h r C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (J : ℕ) {d : Coefficients} (hc : StressZeroCore d r)
    {z : SpaceTime} (ht : z.1 < 1) (hX : (cartesianChart h z).2.1 < r) :
    prefixStressForce J h C d =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  refine stressForce_core_germ hh hh1 (fun p hp hpx ↦ ?_) ht hX
  have he := (physicalChart_inner_mem hh hh1 hp ⟨hpx.1.le, hpx.2.le⟩).2
  exact ⟨physicalUncutPrefix_zero_of_all _ _ _ fun j ↦ (hc j _ ⟨hpx.1.le, hpx.2⟩ _ he).1,
    physicalUncutPrefix_zero_of_all _ _ _ fun j ↦ (hc j _ ⟨hpx.1.le, hpx.2⟩ _ he).2⟩

/-- A field that is smooth off the axis and vanishes near the stress-free core is smooth
before time `1`. -/
private theorem contDiffOn_past_of_core_germ {h r : ℝ} (hr : 0 < r) {F : SpaceTime → ℝ^3}
    (hF : ContDiffOn ℝ ∞ F annularPast)
    (hcore : ∀ z : SpaceTime, z.1 < 1 → (cartesianChart h z).2.1 < r → F =ᶠ[𝓝 z] fun _ ↦ 0) :
    ContDiffOn ℝ ∞ F past := by
  intro z hz
  by_cases hs : 0 < AxisymmetricFields.radialEnergy z.2
  · exact (hF.contDiffAt (annularPast_isOpen.mem_nhds ⟨hz.1, hs⟩)).contDiffWithinAt
  · have hs0 := le_antisymm (le_of_not_gt hs) (AxisymmetricFields.radialEnergy_nonneg z.2)
    have hx : (cartesianChart h z).2.1 < r := by
      change AxisymmetricFields.radialEnergy z.2 / _ < r
      simpa only [hs0, zero_div] using hr
    exact (contDiffAt_const.congr_of_eventuallyEq (hcore z hz.1 hx)).contDiffWithinAt

/-- The base stress force is smooth before time `1`. -/
theorem baseStressForce_smooth_past {a : ℕ → ℕ} (ha : StrictMono a) {h r C : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) {d : Coefficients}
    (hd : SmoothCoefficients d) (hc : StressZeroCore d r) :
    ContDiffOn ℝ ∞ (baseStressForce a h C d) past :=
  contDiffOn_past_of_core_germ hr (baseStressForce_smooth ha hh hh1 hd C)
    fun _ ht hx ↦ baseStressForce_core_germ hh hh1 a hc ht hx

/-- The prefix stress force is smooth before time `1`. -/
private theorem prefixStressForce_smooth_past {h r C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hr : 0 < r) {d : Coefficients} (hd : SmoothCoefficients d) (hc : StressZeroCore d r) (J : ℕ) :
    ContDiffOn ℝ ∞ (prefixStressForce J h C d) past :=
  contDiffOn_past_of_core_germ hr (prefixStressForce_smooth hh hh1 hd J C)
    fun _ ht hx ↦ prefixStressForce_core_germ hh hh1 J hc ht hx

end AxisStress

section AxisRateExtension

open ProblemStatement DiagonalResidual

/-- Admissibility passes to smaller sets. -/
theorem admissible_mono {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℕ → ℕ} {h : ℝ} {f : ℕ → Inner → V} {K K' : Set Inner}
    (ha : AdmissibleScales h f K a) (hK : K' ⊆ K) : AdmissibleScales h f K' a := by
  exact ⟨ha.positive, ha.doubling, ha.strictMono,
    fun j hj m hm q hq hq1 w hw ↦ ha.ordinary j hj m hm q hq hq1 w (hK hw),
    fun j hj m hm q hq hq1 w hw ↦ ha.blown j hj m hm q hq hq1 w (hK hw)⟩

/-- A finite jet rate on `S` extends to the whole filter when the field vanishes near
points outside `S`. -/
private theorem finiteRate_extend_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter SpaceTime} {q : SpaceTime → ℝ} {F : SpaceTime → V} {S : Set SpaceTime}
    {M : ℕ} {r : ℝ} (hF : FiniteJetRate (l ⊓ 𝓟 S) q F M r)
    (hq : ∀ᶠ z in l, 0 < q z)
    (hz : ∀ᶠ z in l, z ∉ S → F =ᶠ[𝓝 z] (fun _ ↦ 0)) : FiniteJetRate l q F M r := by
  obtain ⟨C, hC, hb⟩ := hF
  have hb' := Filter.eventually_inf_principal.mp hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [hq, hz, hb'] with z hqz hzz hbz
  intro m hm
  by_cases hs : z ∈ S
  · exact hbz hs m hm
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (hzz hs) m).self_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg hqz.le _)

/-- The stress-force tail estimate also holds on boxes meeting the axis:
the apparent reciprocal-radius singularities lie in a common zero region. -/
private theorem stress_prefix_rate_axis {l : Filter SpaceTime} {a : ℕ → ℕ} {h C hi r : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h 0 hi) (hr : 0 < r)
    {d : Coefficients} (hd : SmoothCoefficients d) (hc : StressZeroCore d r)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox 0 hi) a)
    (J M : ℕ) (hM : M + 1 ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseStressForce a h C d z - prefixStressForce J h C d z)
      M (h * (J + 1) - CoordinateAlgebra.A h - 1 / 2 - 3 * (M + 1)) := by
  let S : Set SpaceTime := {z | r / 2 ≤ (cartesianChart h z).2.1}
  have hlS : ∀ᶠ z in l ⊓ 𝓟 S, z ∈ S :=
    (Filter.eventually_principal.mpr (fun _ hz ↦ hz)).filter_mono inf_le_right
  let A' : PhysicalApproach (l ⊓ 𝓟 S) h (r / 2) hi := {
    carrier := A.carrier
    compact := A.compact
    in_carrier := A.in_carrier.filter_mono inf_le_left
    past := A.past.filter_mono inf_le_left
    radial := by
      filter_upwards [A.radial.filter_mono inf_le_left, hlS] with z hz hzs
      exact ⟨hzs, hz.2⟩
    scale := A.scale.mono_left inf_le_left }
  have ha' : AdmissibleScales h (coefficientBundle C d) (innerBox (r / 2) hi) a :=
    admissible_mono ha (fun w hw ↦ ⟨⟨(by linarith : (0 : ℝ) ≤ r / 2).trans hw.1.1, hw.1.2⟩, hw.2⟩)
  have hb := stress_prefix_rate hh hh1 A' (by positivity) hd ha' J M hM
  apply finiteRate_extend_zero hb ((A.positive_small hh hh1).mono (fun _ hz ↦ hz.1))
  filter_upwards [A.past] with z ht
  intro hz
  have hx : (cartesianChart h z).2.1 < r := by grind
  have hb0 := baseStressForce_core_germ (C := C) hh hh1 a hc ht hx
  have hj0 := prefixStressForce_core_germ (C := C) hh hh1 J hc ht hx
  filter_upwards [hb0, hj0] with y hy hy'
  simp only [hy, hy', sub_zero]

/-- Equality of continuous physical fields away from the symmetry axis
extends across it. The proof uses an explicit Cartesian perturbation. -/
private theorem eqOn_of_off_axis {V : Type} [NormedAddCommGroup V]
    {U : Set SpaceTime} (hU : IsOpen U) {F G : SpaceTime → V}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (he : ∀ z ∈ U, 0 < AxisymmetricFields.radialEnergy z.2 → F z = G z) : EqOn F G U := by
  intro z hz
  by_cases hs : 0 < AxisymmetricFields.radialEnergy z.2
  · exact he z hz hs
  have hs0 : AxisymmetricFields.radialEnergy z.2 = 0 :=
    le_antisymm (le_of_not_gt hs) (AxisymmetricFields.radialEnergy_nonneg z.2)
  unfold AxisymmetricFields.radialEnergy at hs0
  have hx0 : z.2 0 = 0 := by nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
  have hx1 : z.2 1 = 0 := by nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
  let gamma : ℝ → SpaceTime := fun t ↦ (z.1, z.2 + t • coordinateVector 0)
  have hgamma : Continuous gamma :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : gamma 0 = z := by simp [gamma]
  have hlim : Tendsto gamma (𝓝[>] 0) (𝓝 z) := by
    simpa only [← hg0] using (hgamma.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ t : ℝ, 0 < t → 0 < AxisymmetricFields.radialEnergy (gamma t).2 := by
    intro t ht
    simp only [gamma, AxisymmetricFields.radialEnergy, PiLp.add_apply, PiLp.smul_apply,
      coordinateVector, PiLp.single_apply, hx0, hx1, zero_add, smul_eq_mul]
    norm_num
    positivity
  have hevent : (F ∘ gamma) =ᶠ[𝓝[>] 0] (G ∘ gamma) := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (hU.mem_nhds hz)] with t ht htu
    exact he (gamma t) htu (hpos t ht)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hF.continuousAt (hU.mem_nhds hz)).tendsto.comp hlim)
    ((hG.continuousAt (hU.mem_nhds hz)).tendsto.comp hlim) hevent

end AxisRateExtension

section RegularFiniteTails

open ProblemStatement DiagonalResidual SlowExpansionResidual SlowResidualMatching AxisTailRegularity

/-- The regular descriptors are finite sums of physical monomials. -/
noncomputable def regularTransportField (N : ℕ) (h e α : ℝ)
    (beta u f : ℕ → Inner → ℝ) (z : SpaceTime) : ℝ :=
  ∑ i ∈ transportIndices N,
    cartesianMonomial h (transportPower N h e i) (regularTransportTerm N h e α beta u f i) z

/-- The regular radial field of the truncated residual. -/
noncomputable def regularRadialField (N : ℕ) (h C : ℝ)
    (phi u beta : ℕ → Inner → ℝ) (z : SpaceTime) : ℝ :=
  ∑ i ∈ pressureIndices N,
    cartesianMonomial h (pressurePower N h i - 1) (regularPressureTerm N h C phi u beta i) z

/-- The regular Cartesian form of the truncated residual. -/
noncomputable def regularTruncation (N : ℕ) (h C : ℝ)
    (phi u beta : ℕ → Inner → ℝ) : SpaceTime → ℝ^3 :=
  assembleComponents (regularRadialField N h C phi u beta)
    (fun z ↦ C⁻¹ * regularTransportField N h (angularExponent h) 1 beta u phi z)
    (regularTransportField N h (axialExponent h) 0 beta u u)

/-- Assembling three smooth components gives a smooth field. -/
private theorem assembleComponents_smooth {U : Set SpaceTime} {R A Z : SpaceTime → ℝ}
    (hR : ContDiffOn ℝ ∞ R U) (hA : ContDiffOn ℝ ∞ A U) (hZ : ContDiffOn ℝ ∞ Z U) :
    ContDiffOn ℝ ∞ (assembleComponents R A Z) U :=
  ((hR.smul radialVector_smooth.contDiffOn).add
    (hA.smul angularVector_smooth.contDiffOn)).add (hZ.smul contDiffOn_const)

/-- The regular transport field is smooth on the charted domain. -/
private theorem regularTransportField_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (e α : ℝ) (beta u f : ℕ → Inner → ℝ)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hf : ∀ j ≤ N, ContDiffOn ℝ ∞ (f j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffOn ℝ ∞ (regularTransportField N h e α beta u f) (chartedDomain h O) :=
  ContDiffOn.sum (fun _ hi ↦ monomial_smoothOn hh hh1 hO
    (regularTransportTerm_smoothOn hO N h e α beta u f hb hu hf hL hi))

/-- The regular radial field is smooth on the charted domain. -/
private theorem regularRadialField_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (C : ℝ) (phi u beta : ℕ → Inner → ℝ)
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffOn ℝ ∞ (regularRadialField N h C phi u beta) (chartedDomain h O) :=
  ContDiffOn.sum (fun _ hi ↦ monomial_smoothOn hh hh1 hO
    (regularPressureTerm_smoothOn hO N h C phi u beta hp hu hb hL hi))

/-- The regular truncation is smooth on the charted domain. -/
private theorem regularTruncation_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (C : ℝ) (phi u beta : ℕ → Inner → ℝ)
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffOn ℝ ∞ (regularTruncation N h C phi u beta) (chartedDomain h O) := by
  exact assembleComponents_smooth (regularRadialField_smooth hh hh1 hO N C phi u beta hp hu hb hL)
    (contDiffOn_const.mul (regularTransportField_smooth hh hh1 hO N _ _ beta u phi hb hu hp hL))
    (regularTransportField_smooth hh hh1 hO N _ _ beta u u hb hu hu hL)

/-- Cancellation of the radial factor loses no power of `q`, including
for all physical derivatives on compact sets meeting the axis. -/
private theorem regularTruncation_rate {l : Filter SpaceTime} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {O : Set Inner} (hO : IsOpen O) (hKO : innerBox lo hi ⊆ O)
    (N : ℕ) (C : ℝ) (phi u beta : ℕ → Inner → ℝ)
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0) (M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (regularTruncation N h C phi u beta) M (2 * (N : ℝ) * h - 2 - M) := by
  have hW := chartedDomain_isOpen hh hh1 hO
  have hlW := A.in_chartedDomain hh hh1 hKO
  have hq := A.positive_small hh hh1
  have hRs := regularRadialField_smooth hh hh1 hO N C phi u beta hp hu hb hL
  have hFs := regularTransportField_smooth hh hh1 hO N (angularExponent h) 1 beta u phi hb hu hp hL
  have hZs := regularTransportField_smooth hh hh1 hO N (axialExponent h) 0 beta u u hb hu hu hL
  have hR := finset_monomial_rate hh hh1 A hO hKO (pressureIndices N)
    (regularPressureTerm N h C phi u beta) (fun i ↦ pressurePower N h i - 1)
    (2 * (N : ℝ) * h - 2)
    (fun _ hi ↦ regularPressureTerm_smoothOn hO N h C phi u beta hp hu hb hL hi)
    (fun _ hi ↦ radial_power_lower hh.le N hi) M
  have hF := finset_monomial_rate hh hh1 A hO hKO (transportIndices N)
    (regularTransportTerm N h (angularExponent h) 1 beta u phi)
        (transportPower N h (angularExponent h))
    (2 * (N : ℝ) * h - 2)
    (fun _ hi ↦
        regularTransportTerm_smoothOn hO N h (angularExponent h) 1 beta u phi hb hu hp hL hi)
    (fun _ hi ↦ angular_power_lower hh.le N hi) M
  have hZ := finset_monomial_rate hh hh1 A hO hKO (transportIndices N)
    (regularTransportTerm N h (axialExponent h) 0 beta u u) (transportPower N h (axialExponent h))
    (2 * (N : ℝ) * h - 2)
    (fun _ hi ↦ regularTransportTerm_smoothOn hO N h (axialExponent h) 0 beta u u hb hu hu hL hi)
    (fun _ hi ↦ axial_power_lower hh.le N hi) M
  exact assembleComponents_rate hW hlW A.compact A.in_carrier
    (hq.mono (fun _ hz ↦ hz.1)) hRs (contDiffOn_const.mul hFs) hZs hR
    (scalarConst_rate hF hW hlW hFs C⁻¹) hZ

/-- Off the axis, the regular transport field equals the transport tail when `v_j = X β_j`. -/
private theorem regularTransportField_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (e α : ℝ)
    {v u f beta u' f' : ℕ → Inner → ℝ}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → v j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → u j w = u' j w)
    (hf : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f j w = f' j w)
    {z : SpaceTime} (hz : z ∈ chartedDomain h O) (hs : 0 < AxisymmetricFields.radialEnergy z.2) :
    regularTransportField N h e α beta u' f' z = transportTailField N h e α v u f z := by
  rw [transportTailField_eq]
  apply Finset.sum_congr rfl
  intro i hi
  change _ * _ = _ * _
  congr 1
  exact (transportTerm_eq_regular_on_nonnegative hO N h e α hv hu hf hz.2
    (LeadingStress.inner_X_pos (p := AxisymmetricFields.profilePoint z.1 z.2) hh hh1 hz.1 hs)
        hi).symm

/-- Off the axis, the regular radial field equals the radial part of the truncation residual. -/
private theorem regularRadialField_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (C : ℝ)
    {f : SlowProfiles} {phi u beta : ℕ → Inner → ℝ}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hp : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {z : SpaceTime} (hz : z ∈ chartedDomain h O) (hs : 0 < AxisymmetricFields.radialEnergy z.2) :
    regularRadialField N h C phi u beta z = radialTailField N h C f z := by
  rw [← radialTailExpression_eq hh hh1 N C f ⟨hz.1, hs⟩]
  apply Finset.sum_congr rfl
  intro i hi
  change _ * _ = _ * _
  congr 1
  exact (pressureTerm_eq_regular_on_nonnegative hO N h C hv hu hp hb hL hz.2
    (LeadingStress.inner_X_pos (p := AxisymmetricFields.profilePoint z.1 z.2) hh hh1 hz.1 hs)
        hi).symm

/-- Off the axis, the regular truncation equals the truncation residual. -/
private theorem regularTruncation_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {O : Set Inner} (hO : IsOpen O) (N : ℕ) (C : ℝ)
    {f : SlowProfiles} {phi u beta : ℕ → Inner → ℝ}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hp : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {z : SpaceTime} (hz : z ∈ chartedDomain h O) (hs : 0 < AxisymmetricFields.radialEnergy z.2) :
    regularTruncation N h C phi u beta z = truncationResidual N h C f z.1 z.2 := by
  rw [regularTruncation, assembleComponents_eq_pack,
    regularRadialField_eq hh hh1 hO N C hv hu hp hb hL hz hs,
    regularTransportField_eq hh hh1 hO N (angularExponent h) 1 hv hu hp hz hs,
    regularTransportField_eq hh hh1 hO N (axialExponent h) 0 hv hu hu hz hs]
  rfl

/-- The residual error of the truncated base fields. Along a physical approach `l`, for smooth
coefficients with the finite identities, the Navier–Stokes residual of the prefix fields of order
`N` minus their stress force has the finite jet rate `2 N h - 2 - M` up to the order `M`
(`FiniteJetRate`), in the similarity scale `q`. The error has a smooth continuation through the
axis, and its jet bounds follow from its regular monomials. -/
theorem finite_error_rate {l : Filter SpaceTime} {h C lo hi r : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi) (hr : 0 < r)
    {d : Coefficients} (hd : SmoothCoefficients d) (hc : StressZeroCore d r)
    (f : SlowProfiles) (hfinite : FiniteIdentities h C d f)
    {O : Set Inner} (hO : IsOpen O) (hKO : innerBox lo hi ⊆ O)
    (N : ℕ) (phi u beta : ℕ → Inner → ℝ)
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (heu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hep : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0) (M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ navierStokesResidual (prefixVelocity N h C d) (prefixPressure N h C d) z.1 z.2 -
        prefixStressForce N h C d z) M (2 * (N : ℝ) * h - 2 - M) := by
  have hW := chartedDomain_isOpen hh hh1 hO
  have hWP : chartedDomain h O ⊆ past := fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have hRs := regularTruncation_smooth hh hh1 hO N C phi u beta hp hu hb hL
  have hEs := ((ResidualRegularity.contDiffOn_residual past_isOpen
    (prefixVelocity_smooth hh hh1 hd N C) (prefixPressure_smooth hh hh1 hd N C)).sub
      (prefixStressForce_smooth_past (C := C) hh hh1 hr hd hc N)).mono hWP
  have he := eqOn_of_off_axis hW hRs.continuousOn hEs.continuousOn (fun z hz hs ↦ by
    rw [regularTruncation_eq hh hh1 hO N C hv heu hep hb hL hz hs, hfinite N z ⟨hz.1, hs⟩]
    abel)
  exact finiteRate_congr_on (regularTruncation_rate hh hh1 A hO hKO N C phi u beta hp hu hb hL M)
    hW (A.in_chartedDomain hh hh1 hKO) he

end RegularFiniteTails

section FullNonlinearAssembly

open ProblemStatement DiagonalResidual ResidualStability SlowExpansionResidual

/-- The nonlinear error is flat in all physical jets on compact
similarity boxes, including the symmetry axis. Smooth extensions are used
only for the coefficients; their positive-side values are specified here. -/
theorem baseResidual_jetRate_axis {l : Filter SpaceTime} {a : ℕ → ℕ} {h C hi r : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h 0 hi) (hr : 0 < r)
    {d : Coefficients} (hd : SmoothCoefficients d) (hc : StressZeroCore d r)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox 0 hi) a)
    (f : SlowProfiles) (hfinite : FiniteIdentities h C d f)
    {O : Set Inner} (hO : IsOpen O) (hKO : innerBox 0 hi ⊆ O)
    (phi u beta : ℕ → Inner → ℝ)
    (hp : ∀ j, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j, ContDiffOn ℝ ∞ (beta j) O)
    (hv : ∀ j, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (heu : ∀ j, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hep : ∀ j, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    (m : ℕ) (n : ℝ) (hn : 0 ≤ n) :
    JetRate l (fun z ↦ (cartesianChart h z).1) (baseResidual a h C d) m n := by
  let b : ℝ := CoordinateAlgebra.A h + m + 2
  have hA : 0 < CoordinateAlgebra.A h := by unfold CoordinateAlgebra.A; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((n + b + 2 * CoordinateAlgebra.A h + 6 * m + 12) / h)
  let J := max (m + 2) N
  have hJ : m + 2 ≤ J := le_max_left _ _
  have hJN : (N : ℝ) ≤ J := by exact_mod_cast le_max_right (m + 2) N
  have hgain : n + b + 2 * CoordinateAlgebra.A h + 6 * m + 12 ≤ h * ((J : ℝ) + 1) := by
    have hn' := (div_le_iff₀ hh).mp hN
    nlinarith
  have hq := A.positive_small hh hh1
  have hU := past_isOpen
  have hlU : ∀ᶠ z in l, z ∈ past := A.past.mono (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  have hus := baseVelocity_smooth ha.strictMono hh hh1 hd C
  have hps := basePressure_smooth ha.strictMono hh hh1 hd C
  have huJs := prefixVelocity_smooth hh hh1 hd J C
  have hpJs := prefixPressure_smooth hh hh1 hd J C
  have htS := baseStressForce_smooth_past (C := C) ha.strictMono hh hh1 hr hd hc
  have htJ := prefixStressForce_smooth_past (C := C) hh hh1 hr hd hc J
  have hbg : FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (prefixVelocity J h C d)
      (m + 1) (-b) := by
    convert! prefixVelocity_growth (C := C) hh hh1 A hd J (m + 1) using 1
    dsimp [b]
    push_cast
    ring
  have hvel : FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseVelocity a h C d z - prefixVelocity J h C d z) (m + 2) (n + b) := by
    apply finiteRate_weaken (velocity_prefix_rate hh hh1 A hd ha J (m + 2) (by omega)) hq
    push_cast
    nlinarith
  have hpres : FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ basePressure a h C d z - prefixPressure J h C d z) (m + 1) (n + b) := by
    apply finiteRate_weaken (pressure_prefix_rate hh hh1 A hd ha J (m + 1) (by omega)) hq
    push_cast
    nlinarith
  have hstress : JetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseStressForce a h C d z - prefixStressForce J h C d z) m n := by
    apply (finiteRate_at (stress_prefix_rate_axis hh hh1 A hr hd hc ha J m (by omega))
        le_rfl).weaken hq
    dsimp [b] at hgain
    nlinarith
  let EJ : SpaceTime → ℝ^3 := fun z ↦
    navierStokesResidual (prefixVelocity J h C d) (prefixPressure J h C d) z.1 z.2 -
      prefixStressForce J h C d z
  have hEJ : JetRate l (fun z ↦ (cartesianChart h z).1) EJ m n := by
    apply (finiteRate_at (finite_error_rate hh hh1 A hr hd hc f hfinite hO hKO J phi u beta
      (fun j _ ↦ hp j) (fun j _ ↦ hu j) (fun j _ ↦ hb j)
      (fun j _ ↦ hv j) (fun j _ ↦ heu j) (fun j _ ↦ hep j) hL m) le_rfl).weaken hq
    dsimp [b] at hgain
    nlinarith
  have hEJs : ContDiffOn ℝ ∞ EJ past :=
    (ResidualRegularity.contDiffOn_residual hU huJs hpJs).sub htJ
  let Df := residualDifference (prefixVelocity J h C d)
    (fun z ↦ baseVelocity a h C d z - prefixVelocity J h C d z)
    (prefixPressure J h C d) (fun z ↦ basePressure a h C d z - prefixPressure J h C d z)
  have hDf : JetRate l (fun z ↦ (cartesianChart h z).1) Df m n :=
    residualDifference_jetRate hU hlU hq huJs (hus.sub huJs) hpJs (hps.sub hpJs)
      m hb0 hn hbg hvel hpres
  have hDfs : ContDiffOn ℝ ∞ Df past :=
    (ResidualRegularity.contDiffOn_residual hU (huJs.add (hus.sub huJs))
      (hpJs.add (hps.sub hpJs))).sub (ResidualRegularity.contDiffOn_residual hU huJs hpJs)
  have hsum := (hEJ.add hDf hU hlU hEJs hDfs).add (jetRate_neg hstress) hU hlU
    (hEJs.add hDfs) (htS.sub htJ).neg
  have hvelsum : (fun z ↦ prefixVelocity J h C d z +
      (baseVelocity a h C d z - prefixVelocity J h C d z)) = baseVelocity a h C d := by norm_num
  have hpressum : (fun z ↦ prefixPressure J h C d z +
      (basePressure a h C d z - prefixPressure J h C d z)) = basePressure a h C d := by norm_num
  have heq : (fun z ↦ EJ z + Df z + -(baseStressForce a h C d z - prefixStressForce J h C d z)) =
      baseResidual a h C d := by
    funext z
    simp only [EJ, Df, residualDifference, hvelsum, hpressum, baseResidual]
    abel
  rwa [heq] at hsum

end FullNonlinearAssembly

section WeightedInputConstruction

open ActiveAnnulusWeight

/-- Higher-order support is strictly interior to the active annulus.
The interval and its distance from the edges may depend on the order. -/
def HigherInteriorSupport (d : Coefficients) (left right : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ a b : ℝ, Icc a b ⊆ Ioo (Real.exp left) (Real.exp right) ∧
    SlowStressSupport.RadialSupport univ a b (d.stressTheta j) ∧
    SlowStressSupport.RadialSupport univ a b (d.stressAxial j)

/-- Under interior support, every weighted quotient with the active weight is smooth. -/
theorem higherStressQuotient_smooth_of_support {d : Coefficients} (hd : SmoothCoefficients d)
    {c left right : ℝ} (hc : 0 < c) (hs : HigherInteriorSupport d left right) (j : ℕ) :
    ContDiff ℝ ∞ (higherStressQuotient d (activeZeta c left right) j) := by
  by_cases hj : j ≤ 1
  · unfold higherStressQuotient
    simp only [ite_eq_left hj]
    exact contDiff_const
  obtain ⟨a, b, hab, ht, hz⟩ := hs j (by omega)
  have hq (f : Inner → ℝ) (hf : ContDiff ℝ ∞ f)
      (hfS : SlowStressSupport.RadialSupport univ a b f) :
      ContDiff ℝ ∞ (fun w ↦ f w / activeZeta c left right w) := by
    have h := SlowStressSupport.interior_quotient_smooth isOpen_univ hf.contDiffOn hfS hab
      (radialWeight_smooth hc left right).contDiffOn
      (fun _ hx ↦ (radialWeight_pos hx).ne')
    simpa only [SlowStressSupport.Smooth, SlowStressSupport.region, univ_prod_univ,
      contDiffOn_univ, activeZeta] using h
  have htq := hq (d.stressTheta j) (hd.stressTheta j) ht
  have hzq := hq (d.stressAxial j) (hd.stressAxial j) hz
  unfold higherStressQuotient
  simp only [ite_eq_right hj]
  simpa only [stressPair, Prod.smul_mk, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using htq.prodMk hzq

/-- On a compact set where `ζ > 0`, every jet of a smooth function is bounded by a
multiple of `ζ`. -/
private theorem compact_weighted_jet_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Inner → V} (hf : ContDiff ℝ ∞ f) {zeta : Inner → ℝ} (hz : Continuous zeta)
    {K : Set Inner} (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < zeta w) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ K, ‖iteratedFDeriv ℝ m f w‖ ≤ C * zeta w := by
  have hj : Continuous (iteratedFDeriv ℝ m f) :=
    (hf.iteratedFDeriv_right (m := 0) (by simp)).continuous
  have hc : ContinuousOn (fun w ↦ ‖iteratedFDeriv ℝ m f w‖ / zeta w) K :=
    hj.norm.continuousOn.div hz.continuousOn (fun w hw ↦ (hp w hw).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0 + 1, by positivity, fun w hw ↦ ?_⟩
  have he : ‖iteratedFDeriv ℝ m f w‖ / zeta w ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hp w hw).le)]
      using hB w hw
  exact ((div_le_iff₀ (hp w hw)).mp he).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left B 0]) (hp w hw).le)

/-- The outer window `[cut, e^right) × [-1, 1]`. -/
noncomputable def outerWindow (cut right : ℝ) : Set Inner :=
  Ico cut (Real.exp right) ×ˢ Icc (-1) 1

/-- Compact middle-region bounds and zero germs at the inner edge
extend an outer collar estimate to the entire active annulus. -/
theorem edgeJets_of_outer_collar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Inner → V} (hf : ContDiff ℝ ∞ f) {c left right inner cut : ℝ}
    (hc : 0 < c) (hl : Real.exp left < inner) (hr : cut < Real.exp right)
    (hzero : ∀ w : Inner, w.1 < inner → f w = 0)
    (ho : PolynomialEdgeJets (outerWindow cut right) (activeZeta c left right)
      (activeDelta left right) f) :
    PolynomialEdgeJets (activeWindow left right) (activeZeta c left right)
      (activeDelta left right) f := by
  intro m
  let K : Set Inner := Icc inner cut ×ˢ Icc (-1) 1
  have hKW : K ⊆ activeWindow left right := fun _ hw ↦
    ⟨⟨hl.trans_le hw.1.1, hw.1.2.trans_lt hr⟩, hw.2⟩
  obtain ⟨A, hA, hAb⟩ := compact_weighted_jet_bound hf
    (activeZeta_smooth hc left right).continuous (isCompact_Icc.prod isCompact_Icc)
    (fun w (hw : w ∈ K) ↦ radialWeight_pos (hKW hw).1) m
  obtain ⟨B, hB, N, hBb⟩ := ho m
  refine ⟨A + B, add_pos hA hB, N, fun w hw ↦ ?_⟩
  have hz : 0 < activeZeta c left right w := radialWeight_pos hw.1
  have hdelta := activeDelta_bounds hw
  have hN : 1 ≤ (activeDelta left right w)⁻¹ ^ N :=
    one_le_pow₀ ((one_le_inv₀ hdelta.1).mpr hdelta.2)
  by_cases hwi : w.1 < inner
  · have he : f =ᶠ[𝓝 w] (fun _ ↦ 0) := by
      filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hwi)] with v hv
      exact hzero v hv
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).self_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  by_cases hwc : w.1 ≤ cut
  · have hb := hAb w ⟨⟨le_of_not_gt hwi, hwc⟩, hw.2⟩
    calc
      _ ≤ A * activeZeta c left right w := hb
      _ ≤ (A + B) * activeZeta c left right w :=
        mul_le_mul_of_nonneg_right (by linarith) hz.le
      _ ≤ (A + B) * activeZeta c left right w * (activeDelta left right w)⁻¹ ^ N :=
        le_mul_of_one_le_right (mul_nonneg (add_pos hA hB).le hz.le) hN
  · exact (hBb w ⟨⟨(lt_of_not_ge hwc).le, hw.1.2⟩, hw.2⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hz.le)
        (pow_nonneg (inv_nonneg.mpr hdelta.1.le) _))

/-- The first-order edge weight is the active weight with right end `y₀ + 3`. -/
private theorem terminal_zeta_eq {c left y0 : ℝ} {w : Inner} (hw : 0 < w.1) :
    SlowFirstOrderEdge.zeta c (Real.exp left) y0 w.1 = activeZeta c left (y0 + 3) w := by
  simp [SlowFirstOrderEdge.zeta, activeZeta, radialWeight, hw, weight,
    Real.log_div hw.ne' (Real.exp_ne_zero left), Real.log_exp]

/-- The first-order edge distance is the active distance with right end `y₀ + 3`. -/
private theorem terminal_delta_eq {left y0 : ℝ} {w : Inner} (hw : 0 < w.1) :
    SlowFirstOrderEdge.edgeDistance (Real.exp left) y0 w.1 = activeDelta left (y0 + 3) w := by
  simp [SlowFirstOrderEdge.edgeDistance, activeDelta, edgeDistance,
    Real.log_div hw.ne' (Real.exp_ne_zero left), Real.log_exp]

/-- The injection `x ↦ (x, 0)` into the first stress slot. -/
private noncomputable def stressSlotInjection : ℝ →L[ℝ] Inner :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

/-- The first-order collar bound is imported from the backward
viscous stress primitive. Only its equality with the coefficient is supplied. -/
theorem firstOrder_pair_outer_edgeJets (C : ℝ) (d : OutgoingTail.TailData)
    (y0 : ℝ) {c left width : ℝ} (hc : 0 < c) (hw : 0 < width)
    (hl : left < y0 + 3 - width) {F : Inner → Inner}
    (he : ∀ w ∈ outerWindow (Real.exp (y0 + 3 - width)) (y0 + 3),
      F =ᶠ[𝓝 w] (fun v ↦ (SlowFirstOrderEdge.stressX C d y0 v, 0))) :
    PolynomialEdgeJets (outerWindow (Real.exp (y0 + 3 - width)) (y0 + 3))
      (activeZeta c left (y0 + 3)) (activeDelta left (y0 + 3)) F := by
  intro m
  obtain ⟨B, hB, N, hBb⟩ := SlowFirstOrderEdge.stressX_weighted_jets C d y0 m hw
    (Real.exp_pos left) hc (Real.exp_lt_exp.mpr hl)
  refine ⟨(‖stressSlotInjection‖ + 1) * B, mul_pos (by positivity) hB, N, fun w hwW ↦ ?_⟩
  have hX : 0 < w.1 := (Real.exp_pos _).trans_le hwW.1.1
  have hb := hBb w.1 hwW.1 w.2 hwW.2
  rw [terminal_zeta_eq hX, terminal_delta_eq hX, div_eq_mul_inv, ← inv_pow] at hb
  have hs := SlowFirstOrderEdge.stressX_contDiffOn C d y0
  have hO : IsOpen {v : Inner | 0 < v.1} := isOpen_lt continuous_const continuous_fst
  have hj := ResidualStability.norm_jet_linear_map stressSlotInjection hO hs hX m
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (he w hwW) m).self_of_nhds]
  change ‖iteratedFDeriv ℝ m (fun v ↦ stressSlotInjection (SlowFirstOrderEdge.stressX C d y0 v))
      w‖ ≤ _
  have hz : 0 ≤ activeZeta c left (y0 + 3) w := by
    exact (radialWeight_pos ⟨(Real.exp_lt_exp.mpr hl).trans_le hwW.1.1, hwW.1.2⟩).le
  have hd : 0 ≤ (activeDelta left (y0 + 3) w)⁻¹ ^ N := by
    exact pow_nonneg (inv_nonneg.mpr (activeDelta_bounds
      ⟨⟨(Real.exp_lt_exp.mpr hl).trans_le hwW.1.1, hwW.1.2⟩, hwW.2⟩).1.le) _
  calc
    _ ≤ ‖stressSlotInjection‖ * ‖iteratedFDeriv ℝ m (SlowFirstOrderEdge.stressX C d y0) w‖ := hj
    _ ≤
        ‖stressSlotInjection‖ *
        (B * activeZeta c left (y0 + 3) w * (activeDelta left (y0 + 3) w)⁻¹ ^ N) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤
        (‖stressSlotInjection‖ + 1) *
        (B * activeZeta c left (y0 + 3) w * (activeDelta left (y0 + 3) w)⁻¹ ^ N) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hB.le hz) hd)
    _ = _ := by ring

end WeightedInputConstruction

end NavierStokes.BaseResidual
