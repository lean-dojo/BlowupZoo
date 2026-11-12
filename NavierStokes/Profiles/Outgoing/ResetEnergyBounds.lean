/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Uniform.AngularReset
public import NavierStokes.Profiles.Outgoing.Tail.EnergyBounds
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

/-!
# Energy cost of the scheduled angular reset

Appendix A.3 restores the angular moment by a relative change `E ↦ E(1 + c₁β₁ + c₂β₂)` at the
correction center, with coefficients `O(λ²⁸)` from Lemma A.2. The change in the energy
integral `∫ e^y E² dy` is `resetEnergy`, the integral of the compactly supported
`resetDensity = e^y(E_corr² - E²)` over the four units before release.
`resetEnergy` is smooth in `η`, and it and its `η`-derivative are bounded by `24Kλ²⁸` times the
energy density at the core endpoint. After normalization by the pulse energy and `λ` this gives
`|normalizedResetEnergy| ≤ 24Kλ²⁹` and `|∂_η normalizedResetEnergy| ≤ 72Kλ²⁹`.

## Main definitions

* `resetDensity`, `resetEnergy`: the reset energy density and its integral.
* `normalizedResetEnergy`: the reset energy normalized by the pulse energy and `λ`.

## Main results

* `resetEnergy_contDiff`, `resetEnergy_hasDerivAt`: smoothness of the reset energy in `η`.
* `resetEnergy_abs_le`, `resetEnergy_deriv_abs_le`: the bounds by `24Kλ²⁸`.
* `normalizedResetEnergy_abs_le`, `normalizedResetEnergy_deriv_abs_le`: the normalized bounds.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the angular correction behind (A.11) and its contribution to `S(∞)` in (A.19).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open NavierStokes.TailEnergyBounds

namespace NavierStokes.ResetEnergyBounds

/-- The relative correction is differentiable in its coefficients:
`∂_η relative(c(η)) = relative(c'(η))`. -/
theorem relative_coeff_hasDerivAt {c : ℝ → Coeff} {c' : Coeff} {eta : ℝ}
    (hc : HasDerivAt c c' eta) (u : ℝ) :
    HasDerivAt (fun q ↦ relative (c q) u) (relative c' u) eta :=
  ((hasDerivAt_pi.mp hc 0).mul_const (bump 0 u)).add
    ((hasDerivAt_pi.mp hc 1).mul_const (bump 1 u))

/-- The reset energy density `e^y(E_corr(y, η)² - E(y, η)²)`. -/
@[expose] noncomputable def resetDensity (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  Real.exp y * ((correctedAngular d c (y, eta)) ^ 2 - (finalAngular d (y, eta)) ^ 2)

/-- The reset energy density written with the reference profile `baseE` on the correction interval.
-/
private theorem resetDensity_reference (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    resetDensity d c eta y = Real.exp y * (baseE d.core.lam (referenceAmplitude d) y) ^ 2 *
      ((1 + relative (c eta) (y - correctionCenter d)) ^ 2 - 1) := by
  unfold resetDensity
  rw [corrected_pressure_reference]
  dsimp [modifiedE]
  ring

/-- The reset energy density vanishes outside the four units `(releaseStart - 4, releaseStart)`. -/
private theorem resetDensity_zero (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : y ∉ Ioo (d.releaseStart - 4) d.releaseStart) : resetDensity d c eta y = 0 := by
  simp [resetDensity, correctedAngular_unchanged d c eta hy]

/-- The reset energy density is continuous in `y`. -/
private theorem resetDensity_continuous (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    Continuous (resetDensity d c eta) := by
  have he : resetDensity d c eta = fun y ↦
      Real.exp y * (baseE d.core.lam (referenceAmplitude d) y) ^ 2 *
        ((1 + relative (c eta) (y - correctionCenter d)) ^ 2 - 1) :=
    funext (resetDensity_reference d c eta)
  rw [he]
  exact (Real.continuous_exp.mul ((baseE_contDiff _ _).continuous.pow 2)).mul
    (((continuous_const.add ((relative_contDiff _).continuous.comp
      (continuous_id.sub continuous_const))).pow 2).sub continuous_const)

/-- The reset energy density is integrable in `y`. -/
theorem resetDensity_integrable (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    Integrable (resetDensity d c eta) :=
  (resetDensity_continuous d c eta).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun y hy ↦ by
      by_contra hn
      exact hy (resetDensity_zero d c eta fun hm ↦ hn ⟨hm.1.le, hm.2.le⟩))

/-- The reset energy `∫ e^y(E_corr² - E²) dy`. -/
@[expose] noncomputable def resetEnergy (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  ∫ y, resetDensity d c eta y

/-- The reset energy is the integral over `[releaseStart - 4, releaseStart]`. -/
private theorem resetEnergy_eq_interval (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    resetEnergy d c eta = ∫ y in (d.releaseStart - 4)..d.releaseStart, resetDensity d c eta y := by
  rw [intervalIntegral.integral_of_le (by linarith : d.releaseStart - 4 ≤ d.releaseStart)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply resetDensity_zero d c eta
  exact fun hm ↦ hy ⟨hm.1, hm.2.le⟩

/-- For smooth coefficients the reset energy is smooth in `η`. -/
theorem resetEnergy_contDiff (d : TailData) {c : ℝ → Coeff} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (resetEnergy d c) := by
  rw [funext (resetEnergy_eq_interval d c)]
  exact PDE.Analysis.contDiff_intervalIntegral
    (contDiff_snd.exp.mul
      ((((correctedAngular_contDiff d c hc).comp (contDiff_snd.prodMk contDiff_fst)).pow 2).sub
        (((finalAngular_contDiff d).comp (contDiff_snd.prodMk contDiff_fst)).pow 2))) _ _

/-- The `η`-derivative of the reset energy density. -/
noncomputable def resetDensityEta (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  Real.exp y * (baseE d.core.lam (referenceAmplitude d) y) ^ 2 *
    (2 * (1 + relative (c eta) (y - correctionCenter d)) *
      relative (deriv c eta) (y - correctionCenter d))

/-- The `η`-derivative of the reset energy is the integral of `resetDensityEta`. -/
theorem resetEnergy_hasDerivAt (d : TailData) {c : ℝ → Coeff}
    (hc : ContDiff ℝ ∞ c) (eta : ℝ) :
    HasDerivAt (resetEnergy d c)
      (∫ y in (d.releaseStart - 4)..d.releaseStart, resetDensityEta d c eta y) eta := by
  have hH : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ resetDensity d c p.1 p.2) :=
    (contDiff_snd.exp.mul
      ((((correctedAngular_contDiff d c hc).comp (contDiff_snd.prodMk contDiff_fst)).pow 2).sub
        (((finalAngular_contDiff d).comp (contDiff_snd.prodMk contDiff_fst)).pow 2))).of_le
      (by simp)
  have hF (q y : ℝ) : HasDerivAt (fun q ↦ resetDensity d c q y) (resetDensityEta d c q y) q := by
    have hr := relative_coeff_hasDerivAt ((hc.differentiable (by simp) q).hasDerivAt)
      (y - correctionCenter d)
    have hd := (((hr.const_add 1).pow 2).sub_const 1).const_mul
      (Real.exp y * (baseE d.core.lam (referenceAmplitude d) y) ^ 2)
    have he : (fun q ↦ resetDensity d c q y) = (fun q ↦
        Real.exp y * (baseE d.core.lam (referenceAmplitude d) y) ^ 2 *
          ((1 + relative (c q) (y - correctionCenter d)) ^ 2 - 1)) :=
      funext (fun q ↦ resetDensity_reference d c q y)
    rw [he]
    convert! hd using 1
    simp [resetDensityEta]
  rw [funext (resetEnergy_eq_interval d c)]
  convert (PDE.Analysis.hasFDerivAt_intervalIntegral_of_contDiff hH
    (d.releaseStart - 4) d.releaseStart eta).hasDerivAt using 1
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((((hH.continuous_fderiv one_ne_zero).clm_comp continuous_const).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  have hd := ((hH.differentiable one_ne_zero) (eta, y)).hasFDerivAt.comp eta
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) eta y)
  exact (hF eta y).unique hd.hasDerivAt

section Bounds

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

include w in
/-- The coefficient scale `Kλ²⁸` is nonnegative. -/
theorem coefficient_scale_nonneg : 0 ≤ K * d.core.lam ^ (28 : ℕ) :=
  (norm_nonneg (w.coefficients 0)).trans (w.coefficient_bound 0)

/-- The `η`-derivative of the relative correction is bounded by `2Kλ²⁸`. -/
theorem relative_eta_bound (eta y : ℝ) :
    |relative (deriv w.coefficients eta) y| ≤ 2 * (K * d.core.lam ^ (28 : ℕ)) :=
  (relative_abs_le_two_norm _ _).trans
    (mul_le_mul_of_nonneg_left (w.eta_derivative_bound eta) (by norm_num))

omit w in
/-- For `η² ≤ 1`, a density `e^y E² q` with `|q| ≤ 6Kλ²⁸` on `[releaseStart - 4, releaseStart]`
integrates there to at most `24Kλ²⁸` times the energy density at the core endpoint. -/
private theorem integral_density_abs_le (eta : ℝ) (heta : eta ^ 2 ≤ 1) {q : ℝ → ℝ}
    (hq : ∀ y ∈ Icc (d.releaseStart - 4) d.releaseStart, |q y| ≤ 6 * (K * d.core.lam ^ (28 : ℕ))) :
    |∫ y in (d.releaseStart - 4)..d.releaseStart, energyDensity d eta y * q y| ≤
      24 * (K * d.core.lam ^ (28 : ℕ)) * energyDensity d eta d.core.endpoint := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y ↦ energyDensity d eta y * q y)
    (C := 6 * (K * d.core.lam ^ (28 : ℕ)) * energyDensity d eta d.core.endpoint)
    (fun y (hy : y ∈ uIoc (d.releaseStart - 4) d.releaseStart) ↦ by
      have hy' := uIoc_of_le (show d.releaseStart - 4 ≤ d.releaseStart by linarith) ▸ hy
      have hS : d.core.endpoint ≤ y :=
        (flattenEnd_gt_core d).le.trans ((last_four_after_flatten d).le.trans hy'.1.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (energyDensity_pos d eta y), mul_comm (6 * _)]
      exact mul_le_mul (energyDensity_prefix_le d eta heta hS hy'.2) (hq y ⟨hy'.1.le, hy'.2⟩)
        (abs_nonneg _) (energyDensity_pos d eta d.core.endpoint).le)
  rw [Real.norm_eq_abs, show d.releaseStart - (d.releaseStart - 4) = 4 by ring] at h
  norm_num at h
  linarith

/-- For `η² ≤ 1`, `|resetEnergy| ≤ 24Kλ²⁸` times the energy density at the core endpoint. -/
theorem resetEnergy_abs_le (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    |resetEnergy d w.coefficients eta| ≤
      24 * (K * d.core.lam ^ (28 : ℕ)) * energyDensity d eta d.core.endpoint := by
  have hq (r : ℝ) (hr : |r| ≤ 1 / 2) (hr' : |r| ≤ 2 * (K * d.core.lam ^ (28 : ℕ))) :
      |(1 + r) ^ 2 - 1| ≤ 6 * (K * d.core.lam ^ (28 : ℕ)) := by
    have h2 : |2 + r| ≤ 3 := by grind
    rw [show (1 + r) ^ 2 - 1 = r * (2 + r) by ring, abs_mul]
    have h := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
    nlinarith
  have he (y : ℝ) : resetDensity d w.coefficients eta y = energyDensity d eta y *
      ((1 + relative (w.coefficients eta) (y - correctionCenter d)) ^ 2 - 1) := by
    dsimp [resetDensity, correctedAngular, energyDensity]
    ring
  rw [resetEnergy_eq_interval]
  simp_rw [he]
  exact integral_density_abs_le eta heta fun y _ ↦ hq _ (w.small_jets eta _).1
    ((relative_abs_le_two_norm _ _).trans
      (mul_le_mul_of_nonneg_left (w.coefficient_bound eta) (by norm_num)))

/-- For `η² ≤ 1`, `|∂_η resetEnergy| ≤ 24Kλ²⁸` times the energy density at the core endpoint. -/
theorem resetEnergy_deriv_abs_le (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    |deriv (resetEnergy d w.coefficients) eta| ≤
      24 * (K * d.core.lam ^ (28 : ℕ)) * energyDensity d eta d.core.endpoint := by
  have hq (r r' : ℝ) (hr : |r| ≤ 1 / 2) (hr' : |r'| ≤ 2 * (K * d.core.lam ^ (28 : ℕ))) :
      |2 * (1 + r) * r'| ≤ 6 * (K * d.core.lam ^ (28 : ℕ)) := by
    have h1 : 2 * |1 + r| ≤ 3 := by grind
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right h1 (abs_nonneg r')
    nlinarith
  have he : (∫ y in (d.releaseStart - 4)..d.releaseStart, resetDensityEta d w.coefficients eta y) =
      ∫ y in (d.releaseStart - 4)..d.releaseStart, energyDensity d eta y *
        (2 * (1 + relative (w.coefficients eta) (y - correctionCenter d)) *
          relative (deriv w.coefficients eta) (y - correctionCenter d)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith : d.releaseStart - 4 ≤ d.releaseStart)] at hy
    dsimp [resetDensityEta, energyDensity]
    rw [original_matches_reference d eta hy]
  rw [(resetEnergy_hasDerivAt d w.smooth eta).deriv, he]
  exact integral_density_abs_le eta heta fun y _ ↦
    hq _ _ (w.small_jets eta _).1 (relative_eta_bound w eta _)

end Bounds

/-! ## Relation to the corrected post-pulse energy -/

/-- The post-pulse energy of the corrected profile is `postPulseEnergy + resetEnergy`. -/
theorem integral_corrected_energy (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    (∫ y in Ioi d.core.endpoint, Real.exp y * correctedAngular d c (y, eta) ^ 2) =
      postPulseEnergy d eta + resetEnergy d c eta := by
  have he : (fun y ↦ Real.exp y * correctedAngular d c (y, eta) ^ 2) =
      (fun y ↦ energyDensity d eta y + resetDensity d c eta y) := by
    funext y
    dsimp [energyDensity, resetDensity]
    ring
  rw [he, integral_add (energyDensity_integrable_postPulse d eta)
    (resetDensity_integrable d c eta).integrableOn]
  change postPulseEnergy d eta + _ = _
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply resetDensity_zero d c eta
  intro hw
  apply hy
  exact ((flattenEnd_gt_core d).trans (last_four_after_flatten d)).trans hw.1

/-! ## Full normalization, including its parameter derivative -/

/-- The pulse normalization `e^{y_p} Amp_p²` at the pulse start. -/
@[expose] noncomputable def pulseNormalization (d : TailData) : ℝ :=
  Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2

/-- The pulse normalization is positive. -/
theorem pulseNormalization_pos (d : TailData) : 0 < pulseNormalization d :=
  mul_pos (Real.exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core))

/-- The normalized reset energy `λ·resetEnergy/(pulseNormalization·f(η)²)`. -/
@[expose] noncomputable def normalizedResetEnergy (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  d.core.lam * resetEnergy d c eta / (pulseNormalization d * shape eta ^ 2)

/-- Since `f(η) = (1 + η²)⁻¹`, the normalized reset energy is
`(λ/pulseNormalization)·resetEnergy·(1 + η²)²`. -/
private theorem normalizedResetEnergy_eq (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    normalizedResetEnergy d c eta = (d.core.lam / pulseNormalization d) *
      resetEnergy d c eta * (1 + eta ^ 2) ^ 2 := by
  simp only [normalizedResetEnergy, shape]
  field_simp

/-- For smooth coefficients the normalized reset energy is smooth in `η`. -/
theorem normalizedResetEnergy_contDiff (d : TailData) {c : ℝ → Coeff}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (normalizedResetEnergy d c) := by
  have he : normalizedResetEnergy d c = (fun eta ↦ (d.core.lam / pulseNormalization d) *
      resetEnergy d c eta * (1 + eta ^ 2) ^ 2) :=
    funext (normalizedResetEnergy_eq d c)
  rw [he]
  exact (contDiff_const.mul (resetEnergy_contDiff d hc)).mul
    ((contDiff_const.add (contDiff_id.pow 2)).pow 2)

/-- The `η`-derivative of the normalized reset energy, by the product rule. -/
private theorem normalizedResetEnergy_hasDerivAt (d : TailData) {c : ℝ → Coeff}
    (hc : ContDiff ℝ ∞ c) (eta : ℝ) :
    HasDerivAt (normalizedResetEnergy d c)
      (d.core.lam * deriv (resetEnergy d c) eta / (pulseNormalization d * shape eta ^ 2) +
        (4 * eta / (1 + eta ^ 2)) * normalizedResetEnergy d c eta) eta := by
  have hE := ((resetEnergy_contDiff d hc).differentiable (by simp) eta).hasDerivAt
  have hp : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2) ^ 2) (4 * eta * (1 + eta ^ 2)) eta := by
    cas
  have hd := (hE.const_mul (d.core.lam / pulseNormalization d)).mul hp
  have he : normalizedResetEnergy d c = (fun eta ↦ (d.core.lam / pulseNormalization d) *
      resetEnergy d c eta * (1 + eta ^ 2) ^ 2) := funext (normalizedResetEnergy_eq d c)
  rw [he]
  convert! hd using 1
  simp only [shape]
  field_simp [(pulseNormalization_pos d).ne']

section NormalizedBounds

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

include w in
/-- Normalizing a quantity bounded by `24Kλ²⁸` times the core-endpoint energy density gives a
bound `24Kλ²⁹`. -/
private theorem normalized_le_of_abs_le (eta : ℝ) {x : ℝ}
    (hx : |x| ≤ 24 * (K * d.core.lam ^ (28 : ℕ)) * energyDensity d eta d.core.endpoint) :
    d.core.lam * |x| / (pulseNormalization d * shape eta ^ 2) ≤ 24 * K * d.core.lam ^ (29 : ℕ) := by
  apply (div_le_iff₀ (mul_pos (pulseNormalization_pos d) (sq_pos_of_pos (shape_pos eta)))).mpr
  have hb := hx.trans (mul_le_mul_of_nonneg_left (energyDensity_endpoint_le d eta)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (coefficient_scale_nonneg w)))
  have h := mul_le_mul_of_nonneg_left hb d.core.lam_pos.le
  dsimp [pulseNormalization]
  convert! h using 1
  ring

/-- For `η² ≤ 1`, `|normalizedResetEnergy| ≤ 24Kλ²⁹`. -/
theorem normalizedResetEnergy_abs_le (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    |normalizedResetEnergy d w.coefficients eta| ≤ 24 * K * d.core.lam ^ (29 : ℕ) := by
  rw [normalizedResetEnergy, abs_div, abs_mul, abs_of_pos d.core.lam_pos,
    abs_of_pos (mul_pos (pulseNormalization_pos d) (sq_pos_of_pos (shape_pos eta)))]
  exact normalized_le_of_abs_le w eta (resetEnergy_abs_le w eta heta)

/-- For `η² ≤ 1`, `|∂_η normalizedResetEnergy| ≤ 72Kλ²⁹`. -/
theorem normalizedResetEnergy_deriv_abs_le (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    |deriv (normalizedResetEnergy d w.coefficients) eta| ≤ 72 * K * d.core.lam ^ (29 : ℕ) := by
  have hden : 0 < pulseNormalization d * shape eta ^ 2 :=
    mul_pos (pulseNormalization_pos d) (sq_pos_of_pos (shape_pos eta))
  have hcoef : |4 * eta / (1 + eta ^ 2)| ≤ 2 := by
    rw [show 4 * eta / (1 + eta ^ 2) = 2 * (2 * eta / (1 + eta ^ 2)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [logShape_deriv_bound eta]
  have hfirst : |d.core.lam * deriv (resetEnergy d w.coefficients) eta /
      (pulseNormalization d * shape eta ^ 2)| ≤ 24 * K * d.core.lam ^ (29 : ℕ) := by
    simpa only [abs_div, abs_mul, abs_of_pos d.core.lam_pos, abs_of_pos hden] using
      normalized_le_of_abs_le w eta (resetEnergy_deriv_abs_le w eta heta)
  have hsecond : |(4 * eta / (1 + eta ^ 2)) * normalizedResetEnergy d w.coefficients eta| ≤
      2 * (24 * K * d.core.lam ^ (29 : ℕ)) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (normalizedResetEnergy_abs_le w eta heta) (by norm_num))
  rw [(normalizedResetEnergy_hasDerivAt d w.smooth eta).deriv]
  calc
    _ ≤ |d.core.lam * deriv (resetEnergy d w.coefficients) eta /
          (pulseNormalization d * shape eta ^ 2)| +
        |(4 * eta / (1 + eta ^ 2)) * normalizedResetEnergy d w.coefficients eta| := abs_add_le _ _
    _ ≤ (24 * K * d.core.lam ^ (29 : ℕ)) + 2 * (24 * K * d.core.lam ^ (29 : ℕ)) :=
      add_le_add hfirst hsecond
    _ = _ := by ring

end NormalizedBounds

end NavierStokes.ResetEnergyBounds
