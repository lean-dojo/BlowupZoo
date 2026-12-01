/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Pressure.Corrected

public import NavierStokes.Profiles.Outgoing.Tail.Release
public import NavierStokes.Profiles.Pulse.Cone

/-!
# The outgoing tail and its cone estimates

From the core endpoint to half a unit into the terminal interval, the corrected outgoing profile
has `U` with zero radial derivative, so `b_s = 0`, and its cone reduces to `2 < a ≤ 4`, a large
first stock and a small ratio `w = N_s / (E Q_s)`, as used after (A.17) in Section A.3. The
angular history of the reset witness is the controller of `ReleaseMoments`, so `Q_s` is the
normalized release lag and zero total energy (A.19) fixes the future energy term. The ratio
bounds never assume the amplitude small relative to `h`: the constant-slope hold with `l = -1`
supplies the factor `h^4`, weaker than the factor `h^6` of (A.17), and the scheduled wait
supplies the powers of `λ`. Finally `λ` is chosen small, uniformly in `h`, so that all scalar
conditions hold.

## Main results

* `corrected_tail_cone`: the cone conditions on the outgoing tail, with `|w| ≤ C λ^{10}` on the
  interpolation.
* `exists_tail_smallness_threshold`: for `λ` small every scalar tail condition holds.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, profile interpolation and exterior transition: the cone with `b_s = 0`.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open NavierStokes.TailEnergyBounds
open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.TailCone

/-! ## Identification with the global histories -/

/-- The angular history of the reset witness is the release controller history. -/
private theorem resetI_eq_releaseHistory {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    OutgoingHistories.I w (y, eta) = ReleaseMoments.history d w.coefficients eta y := by
  rw [OutgoingHistories.I_eq_integral, ReleaseMoments.ResetWitness.history_eq_integral w eta hy]
  rfl

/-- On the release `Q_s` is the normalized release lag. -/
private theorem resetQs_eq_normalizedLag {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ} (hy : d.releaseStart ≤ y) :
    OutgoingHistories.Qs w Amp (y, eta) = ReleaseMoments.normalizedLag d w.coefficients eta y := by
  have hyS := (endpoint_le_releaseStart d).trans hy
  have hy0 : 0 ≤ y := (UniformAngularReset.flattenEnd_pos d).le.trans
    ((releaseStart_gt_flattenEnd d).le.trans hy)
  have hI : OutgoingHistories.dEta (OutgoingHistories.I w) (y, eta) = 0 := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.I_smooth w),
      funext fun q ↦ resetI_eq_releaseHistory w q hy0]
    exact ReleaseMoments.ResetWitness.history_deriv_eta_zero w hy eta
  rw [OutgoingHistories.Qs_after_endpoint w ha eta hyS, hI,
    mul_zero, sub_zero, resetI_eq_releaseHistory w eta hy0]
  change -1 + (1 - d.h) * ReleaseMoments.history d w.coefficients eta y /
    (Real.exp (3 * y / 2) * correctedAngular d w.coefficients (y, eta)) = _
  rw [ReleaseMoments.corrected_eq_release d w.coefficients eta hy]
  unfold ReleaseMoments.normalizedLag ReleaseMoments.releaseWeight
  ring

/-- Zero total energy fixes the future energy term, including the reset. -/
private theorem resetS_backward {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y)
    (hz : CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp eta) eta = 0) :
    OutgoingHistories.S w Amp (y, eta) =
      (1 / 2 : ℝ) * ∫ t in Ioi y, Real.exp t * correctedAngular d w.coefficients (t, eta) ^ 2 := by
  have hS : OutgoingHistories.S w Amp (y, eta) =
      ∫ t in Iic y, CorrectedPulseAmplitude.energyIntegrand d w.coefficients (Amp eta) eta t := by
    rw [OutgoingHistories.S_eq_integral w ha]
    apply setIntegral_congr_fun measurableSet_Iic
    intro t _
    dsimp [OutgoingHistories.U, OutgoingHistories.E, CorrectedPulseAmplitude.energyIntegrand]
    rw [PulseAmplitude.axial_eq_of_amplitude_eq d.core Amp (fun _ ↦ Amp eta) eta t rfl]
  have hf :
      (∫ t in Ioi y, CorrectedPulseAmplitude.energyIntegrand d w.coefficients (Amp eta) eta t) =
      -(1 / 2 : ℝ) * ∫ t in Ioi y, Real.exp t * correctedAngular d w.coefficients (t, eta) ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold CorrectedPulseAmplitude.energyIntegrand
    rw [axial_after_pulse d.core (fun _ ↦ Amp eta) eta (hy.trans ht.le)]
    ring
  have hsplit := integral_add_compl measurableSet_Iic
    (CorrectedPulseAmplitude.energyIntegrand_integrable d w.coefficients (Amp eta) eta)
    (s := Iic y)
  rw [compl_Iic, ← hS, hf] at hsplit
  change _ = CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp eta) eta at hsplit
  rw [hz] at hsplit
  linarith

/-- On the release `S` is the future energy term. -/
private theorem resetS_uniform {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y)
    (hz : CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp eta) eta = 0) :
    OutgoingHistories.S w Amp (y, eta) =
      (Real.exp y / 2) * releaseFutureEnergy d y := by
  rw [resetS_backward w ha eta ((endpoint_le_releaseStart d).trans hy) hz]
  unfold releaseFutureEnergy
  have he : (∫ t in Ioi y, Real.exp t * correctedAngular d w.coefficients (t, eta) ^ 2) =
      Real.exp y * ∫ t in Ioi y, Real.exp (t - y) * finalAngular d (t, 0) ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [ReleaseMoments.corrected_eq_release d w.coefficients eta (hy.trans ht.le)]
    rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
  rw [he]
  ring

/-- The pressure of the reset witness is the corrected pressure. -/
private theorem resetPi_eq_correctedPi {d : TailData} {K : ℝ} (w : ResetWitness d K) (y eta : ℝ) :
    OutgoingHistories.Pi w (y, eta) = CorrectedPressureBounds.correctedPi w y eta := by
  rw [OutgoingHistories.Pi_eq_past_integral,
      CorrectedPressureBounds.correctedPi_eq_axisPressure_add]
  rw [integral_div]
  dsimp [OutgoingHistories.E]
  ring

/-- On the release the reset ratio `N_s / (E Q_s)` is the release ratio. -/
private theorem resetRatio_eq_releaseVelocityRatio {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y)
    (hz : ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0) :
    OutgoingHistories.Ns w Amp (y, eta) /
      (OutgoingHistories.E w (y, eta) * OutgoingHistories.Qs w Amp (y, eta)) =
        releaseVelocityRatio d w.coefficients eta y := by
  have hS : OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, eta) = 0 := by
    have he : (fun q ↦ OutgoingHistories.S w Amp (y, q)) =ᶠ[𝓝 eta]
        (fun _ ↦ (Real.exp y / 2) * releaseFutureEnergy d y) := by
      filter_upwards [hz] with q hq
      exact resetS_uniform w ha q hy hq
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.S_smooth w ha), he.deriv_eq]
    simp
  have hPi : OutgoingHistories.dEta (OutgoingHistories.Pi w) (y, eta) = 0 := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Pi_smooth w),
      funext (resetPi_eq_correctedPi w y)]
    exact CorrectedPressureBounds.correctedPi_deriv_eta_zero_after w hy eta
  have hN : OutgoingHistories.Ns w Amp (y, eta) = releaseNumerator d eta y := by
    rw [OutgoingHistories.Ns_after_endpoint w ha eta ((endpoint_le_releaseStart d).trans hy),
      resetS_uniform w ha eta hy hz.self_of_nhds, hS, hPi, resetPi_eq_correctedPi,
      CorrectedPressureBounds.correctedPi_eta_independent_after w hy eta 0,
      CorrectedPressureBounds.correctedPi_eq_after w hy]
    change _ + _ * (-(1 / 2 : ℝ) * releaseFutureMass d y) - _ = _
    dsimp [releaseNumerator, StressAlgebra.velocityExponent]
    field_simp; ring
  rw [hN, resetQs_eq_normalizedLag w ha eta hy]
  change releaseNumerator d eta y /
      (correctedAngular d w.coefficients (y, eta) *
          ReleaseMoments.normalizedLag d w.coefficients eta y) = _
  rw [ReleaseMoments.corrected_eq_release d w.coefficients eta hy]
  rfl

/-! ## Logarithmic derivatives through flattening and reset -/

/-- The relative size of the reset correction. -/
noncomputable def resetRelative {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta y : ℝ) : ℝ :=
  relative (w.coefficients eta) (y - correctionCenter d)

/-- Radial derivative of the reset correction. -/
noncomputable def resetRadialDerivative {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta y : ℝ) : ℝ := deriv (relative (w.coefficients eta)) (y - correctionCenter d)

/-- Parameter derivative of the reset correction. -/
noncomputable def resetEtaDerivative {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta y : ℝ) : ℝ := relative (deriv w.coefficients eta) (y - correctionCenter d)

/-- Log slope of the corrected interpolated profile. -/
noncomputable def correctedFlatSlope {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta y : ℝ) : ℝ :=
        flatteningSlope d y eta + resetRadialDerivative w eta y / (1 + resetRelative w eta y)

/-- Parameter log slope of the corrected profile. -/
noncomputable def correctedEtaSlope {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta y : ℝ) : ℝ := etaRate d eta y + resetEtaDerivative w eta y / (1 + resetRelative w eta y)

/-- The reset factor `1 + relative` is at least `1/2`. -/
private theorem resetFactor_ge_half {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta y : ℝ) :
    1 / 2 ≤ 1 + resetRelative w eta y := by
  have h := (abs_le.mp (w.small_jets eta (y - correctionCenter d)).1).1
  dsimp [resetRelative]
  linarith

/-- Radial derivative of the corrected profile on the interpolation. -/
private theorem correctedFlat_hasDerivAt {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y < d.releaseStart) :
    HasDerivAt (fun t ↦ OutgoingHistories.E w (t, eta))
      (OutgoingHistories.E w (y, eta) * (correctedFlatSlope w eta y - 1 / 2)) y := by
  have he : (fun t ↦ finalAngular d (t, eta)) =ᶠ[𝓝 y] (fun t ↦ flattened d (t, eta)) := by
    filter_upwards [gt_mem_nhds hy'] with t ht
    exact OutgoingTail.finalAngular_before_release d eta ht.le
  have hc : HasDerivAt (fun t ↦ finalAngular d (t, eta))
      (finalAngular d (y, eta) * (flatteningSlope d y eta - 1 / 2)) y := by
    rw [OutgoingTail.finalAngular_before_release d eta hy'.le]
    exact (flattened_hasDerivAt d eta hy).congr_of_eventuallyEq he
  have hr := (((relative_contDiff (w.coefficients eta)).differentiable (by simp)
    (y - correctionCenter d)).hasDerivAt).comp y ((hasDerivAt_id y).sub_const (correctionCenter d))
  have hd := hc.mul (hr.const_add 1)
  have hn : 1 + resetRelative w eta y ≠ 0 := by linarith [resetFactor_ge_half w eta y]
  convert! hd using 1
  dsimp [OutgoingHistories.E, correctedAngular, correctedFlatSlope, resetRelative,
      resetRadialDerivative] at *
  field_simp [hn]; ring

/-- Parameter derivative of the corrected profile. -/
private theorem correctedEta_hasDerivAt {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta y : ℝ) :
    HasDerivAt (fun q ↦ OutgoingHistories.E w (y, q))
      (OutgoingHistories.E w (y, eta) * correctedEtaSlope w eta y) eta := by
  have hc : HasDerivAt (fun q ↦ finalAngular d (y, q))
      (finalAngular d (y, eta) * etaRate d eta y) eta := by
    convert! finalAngular_hasDerivAt_eta d eta y using 1
    dsimp [etaRate]
    ring
  have hr := ResetEnergyBounds.relative_coeff_hasDerivAt
    ((w.smooth.differentiable (by simp) eta).hasDerivAt) (y - correctionCenter d)
  have hd := hc.mul (hr.const_add 1)
  have hn : 1 + resetRelative w eta y ≠ 0 := by linarith [resetFactor_ge_half w eta y]
  convert! hd using 1
  dsimp [OutgoingHistories.E, correctedAngular, correctedEtaSlope, resetRelative,
      resetEtaDerivative] at *
  field_simp [hn]

/-- On the interpolation `∂_y H = H` times the corrected slope. -/
private theorem correctedFlat_dY_H {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y < d.releaseStart) :
    OutgoingHistories.dY (OutgoingHistories.H w) (y, eta) =
      OutgoingHistories.H w (y, eta) * correctedFlatSlope w eta y := by
  have hh := (((hasDerivAt_id y).div_const 2).exp).mul (correctedFlat_hasDerivAt w eta hy hy')
  have he : HasDerivAt (fun t ↦ OutgoingHistories.H w (t, eta))
      (OutgoingHistories.H w (y, eta) * correctedFlatSlope w eta y) y := by
    convert! hh using 1
    dsimp [OutgoingHistories.H]
    ring
  exact (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.H_smooth w) (y, eta)).unique he

/-- The angular source `S_q` on the interpolation. -/
private theorem correctedFlat_Sq {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) (hy' : y < d.releaseStart) :
    OutgoingHistories.Sq w Amp (y, eta) = -correctedFlatSlope w eta y - d.h -
      StressAlgebra.axialExponent d.h * eta * correctedEtaSlope w eta y := by
  have hH : OutgoingHistories.dEta (OutgoingHistories.H w) (y, eta) =
      OutgoingHistories.H w (y, eta) * correctedEtaSlope w eta y := by
    refine (OutgoingHistories.dEta_hasDerivAt (OutgoingHistories.H_smooth w) (y, eta)).unique ?_
    convert! (correctedEta_hasDerivAt w eta y).const_mul (Real.exp (y / 2)) using 1
    dsimp [OutgoingHistories.H]
    ring
  unfold OutgoingHistories.Sq OutgoingHistories.angularSource
  rw [OutgoingHistories.W_after_endpoint d ha eta hy,
      OutgoingHistories.U_after_endpoint d Amp eta hy,
    correctedFlat_dY_H w eta hy hy', hH]
  dsimp only
  field_simp [(OutgoingHistories.H_pos w (y, eta)).ne']; ring

/-- A constant bounding the first radial jet of a reset correction. -/
noncomputable def resetJetConstant : ℝ := Classical.choose relative_first_jet_bound

/-- The reset jet constant is positive. -/
private theorem resetJetConstant_pos : 0 < resetJetConstant :=
    (Classical.choose_spec relative_first_jet_bound).1

/-- The source error `(2C + 2) K λ^{28}` from the reset correction. -/
noncomputable def resetSourceError (d : TailData) (K : ℝ) : ℝ :=
  (2 * resetJetConstant + 2) * (K * d.core.lam ^ (28 : ℕ))

/-- The radial reset ratio is `O(K λ^{28})`. -/
private theorem reset_radial_ratio_bound {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta y : ℝ) :
    |resetRadialDerivative w eta y / (1 + resetRelative w eta y)| ≤
      2 * resetJetConstant * (K * d.core.lam ^ (28 : ℕ)) := by
  have hden : 0 < 1 + resetRelative w eta y := by linarith [resetFactor_ge_half w eta y]
  have hr := ((Classical.choose_spec relative_first_jet_bound).2 (w.coefficients eta)
    (y - correctionCenter d)).2.trans
    (mul_le_mul_of_nonneg_left (w.coefficient_bound eta) resetJetConstant_pos.le)
  change |resetRadialDerivative w eta y| ≤ resetJetConstant * _ at hr
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  have hprod := mul_le_mul_of_nonneg_left (resetFactor_ge_half w eta y)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) resetJetConstant_pos.le)
      (ResetEnergyBounds.coefficient_scale_nonneg w))
  nlinarith

/-- The parameter reset ratio is `O(K λ^{28})`. -/
private theorem reset_eta_ratio_bound {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta y : ℝ) :
    |resetEtaDerivative w eta y / (1 + resetRelative w eta y)| ≤
        4 * (K * d.core.lam ^ (28 : ℕ)) := by
  have hden : 0 < 1 + resetRelative w eta y := by linarith [resetFactor_ge_half w eta y]
  have hr := ResetEnergyBounds.relative_eta_bound w eta (y - correctionCenter d)
  change |resetEtaDerivative w eta y| ≤ _ at hr
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  have hprod := mul_le_mul_of_nonneg_left (resetFactor_ge_half w eta y)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (ResetEnergyBounds.coefficient_scale_nonneg w))
  nlinarith

/-- On the interpolation `S_q ≥ λ/2` minus the reset error. -/
private theorem correctedFlat_source_lower {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) (heta : |eta| ≤ 1) {y : ℝ}
    (hy : d.core.endpoint ≤ y) (hy' : y < d.releaseStart) :
    d.core.lam / 2 - resetSourceError d K ≤ OutgoingHistories.Sq w Amp (y, eta) := by
  have heta2 : eta ^ 2 ≤ 1 := by have h := abs_le.mp heta; nlinarith
  have hf := flatteningSlope_bounds d y eta heta2
  have hr := abs_le.mp (reset_radial_ratio_bound w eta y)
  have hD : 0 ≤ StressAlgebra.axialExponent d.h := by
    dsimp [StressAlgebra.axialExponent]
    linarith [d.h_lt_half]
  have hD' : StressAlgebra.axialExponent d.h ≤ 1 / 2 := by
    dsimp [StressAlgebra.axialExponent]
    linarith [d.h_pos]
  have hrate : eta * etaRate d eta y ≤ 0 := by
    have hs := sigma_le_one ((y - d.core.endpoint) / flattenLength)
    rw [show eta * etaRate d eta y = (sigma ((y - d.core.endpoint) / flattenLength) - 1) *
      (2 * eta ^ 2 / (1 + eta ^ 2)) by dsimp [etaRate]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hbase := mul_nonpos_of_nonneg_of_nonpos hD hrate
  have hDEta : |StressAlgebra.axialExponent d.h * eta| ≤ 1 / 2 := by cega
  have he :=
      mul_le_mul hDEta (reset_eta_ratio_bound w eta y) (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← abs_mul] at he
  have he' := (le_abs_self _).trans he
  rw [correctedFlat_Sq w ha eta hy hy']
  dsimp [correctedFlatSlope, correctedEtaSlope, resetSourceError]
  nlinarith [d.h_small]

/-- On the interpolation `2 < a ≤ 4` and `1 + l ≤ 1` for small reset error. -/
private theorem correctedFlat_geometry {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hsmall : resetSourceError d K ≤ d.core.lam / 4) (eta y : ℝ) (heta : eta ^ 2 ≤ 1) :
    2 < 2 - 2 * correctedFlatSlope w eta y ∧ 2 - 2 * correctedFlatSlope w eta y ≤ 4 ∧
      1 + correctedFlatSlope w eta y ≤ 1 := by
  have h : -d.core.lam - 1 / 10 - resetSourceError d K ≤ correctedFlatSlope w eta y ∧
      correctedFlatSlope w eta y ≤ -d.core.lam + resetSourceError d K := by
    have hf := flatteningSlope_bounds d y eta heta
    have hr := abs_le.mp (reset_radial_ratio_bound w eta y)
    have hs := ResetEnergyBounds.coefficient_scale_nonneg w
    dsimp [correctedFlatSlope, resetSourceError]
    constructor <;> nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith [d.core.lam_pos, d.core.lam_lt]

/-- A barrier for `q' = b - a q`: if `a B ≤ b` then `q` stays above `B`. -/
private theorem ode_constant_barrier {q a b : ℝ → ℝ} (hq : Continuous q) (ha : Continuous a)
    {lo hi B : ℝ} (hlh : lo ≤ hi) (hinit : B ≤ q lo)
    (hODE : ∀ t ∈ Ioo lo hi, HasDerivAt q (b t - a t * q t) t)
    (hsource : ∀ t ∈ Ioo lo hi, a t * B ≤ b t) : B ≤ q hi := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (primitive a t) * (q t - B)
  have hp : Continuous (primitive a) := continuous_iff_continuousAt.mpr
    (fun t ↦ (hasDerivAt_primitive ha t).continuousAt)
  have hg : Continuous g := (Real.continuous_exp.comp hp).mul (hq.sub continuous_const)
  have hgd : ∀ t ∈ Ioo lo hi,
      HasDerivAt g (Real.exp (primitive a t) * (b t - a t * B)) t := by
    intro t ht
    have hd := ((hasDerivAt_primitive ha t).exp).mul ((hODE t ht).sub_const B)
    convert! hd using 1
    ring
  have hm : MonotoneOn g (Icc lo hi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi) hg.continuousOn
    · intro t ht
      have ht' : t ∈ Ioo lo hi := by simpa only [interior_Icc] using ht
      exact (hgd t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo lo hi := by simpa only [interior_Icc] using ht
      rw [(hgd t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hsource t ht'))
  have hg0 : 0 ≤ g lo := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)
  have hg1 : 0 ≤ g hi := hg0.trans (hm ⟨le_rfl, hlh⟩ ⟨hlh, le_rfl⟩ hlh)
  change 0 ≤ Real.exp (primitive a hi) * (q hi - B) at hg1
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hg1)

/-- If `Q_s ≥ λ/4` at the core endpoint then it stays so through the interpolation. -/
private theorem flatten_Qs_lower_of_endpoint {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp)
    (hsmall : resetSourceError d K ≤ d.core.lam / 4) (eta : ℝ) (heta : |eta| ≤ 1)
    (hinit : d.core.lam / 4 ≤ OutgoingHistories.Qs w Amp (d.core.endpoint, eta))
    {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    d.core.lam / 4 ≤ OutgoingHistories.Qs w Amp (y, eta) := by
  have heta2 : eta ^ 2 ≤ 1 := by have h := abs_le.mp heta; nlinarith
  let rate : ℝ → ℝ := fun t ↦ 1 + OutgoingHistories.dY (OutgoingHistories.H w) (t, eta) /
    OutgoingHistories.H w (t, eta)
  have hr : Continuous rate := by
    apply continuous_const.add
    exact ((OutgoingHistories.dY_smooth (OutgoingHistories.H_smooth w)).continuous.comp
      (continuous_id.prodMk continuous_const)).div
      ((OutgoingHistories.H_smooth w).continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (OutgoingHistories.H_pos w (t, eta)).ne')
  apply ode_constant_barrier (b := fun t ↦ OutgoingHistories.Sq w Amp (t, eta))
    ((OutgoingHistories.Qs_smooth w ha).continuous.comp (continuous_id.prodMk continuous_const)) hr
        hy hinit
  · intro t _
    exact OutgoingHistories.Qs_hasDerivAt w ha (t, eta)
  · intro t ht
    have htR : t < d.releaseStart := ht.2.trans_le hy'
    have hr_eq : rate t = 1 + correctedFlatSlope w eta t := by
      dsimp [rate]
      rw [correctedFlat_dY_H w eta ht.1.le htR]
      field_simp [(OutgoingHistories.H_pos w (t, eta)).ne']
    rw [hr_eq]
    have hrate := (correctedFlat_geometry w hsmall eta t heta2).2.2
    have hsource := correctedFlat_source_lower w ha eta heta ht.1.le htR
    have hm :=
        mul_le_mul_of_nonneg_right hrate (div_nonneg d.core.lam_pos.le (by norm_num : (0 : ℝ) ≤ 4))
    nlinarith

/-! ## Energy and its parameter derivative on the finite post-pulse interval -/

/-- On the interpolation `e^y E^2` is bounded by its core endpoint value. -/
private theorem corrected_density_prefix_le {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) (heta : eta ^ 2 ≤ 1) {y : ℝ} (hy : d.core.endpoint ≤ y)
    (hy' : y ≤ d.releaseStart) :
    Real.exp y * OutgoingHistories.E w (y, eta) ^ 2 ≤
      (9 / 4 : ℝ) * energyDensity d eta d.core.endpoint := by
  have hr := abs_le.mp (w.small_jets eta (y - correctionCenter d)).1
  have hr2 : (1 + relative (w.coefficients eta) (y - correctionCenter d)) ^ 2 ≤ 9 / 4 := by
    nlinarith
  have h := mul_le_mul_of_nonneg_left hr2 (energyDensity_pos d eta y).le
  have he := energyDensity_prefix_le d eta heta hy hy'
  change Real.exp y * (finalAngular d (y, eta) *
    (1 + relative (w.coefficients eta) (y - correctionCenter d))) ^ 2 ≤ _
  dsimp [energyDensity] at h he ⊢
  nlinarith

/-- At the core endpoint `S` is the corrected energy integral. -/
private theorem resetS_endpoint {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ)
    (hz : CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp eta) eta = 0) :
    OutgoingHistories.S w Amp (d.core.endpoint, eta) =
      (1 / 2 : ℝ) *
          (postPulseEnergy d eta + ResetEnergyBounds.resetEnergy d w.coefficients eta) := by
  rw [resetS_backward w ha eta le_rfl hz, ResetEnergyBounds.integral_corrected_energy]

/-- At the core endpoint `∂_η S` is the corrected energy derivative. -/
private theorem resetS_eta_endpoint {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ)
    (hz : ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0) :
    OutgoingHistories.dEta (OutgoingHistories.S w Amp) (d.core.endpoint, eta) =
      (1 / 2 : ℝ) * (deriv (postPulseEnergy d) eta +
        deriv (ResetEnergyBounds.resetEnergy d w.coefficients) eta) := by
  have he : (fun q ↦ OutgoingHistories.S w Amp (d.core.endpoint, q)) =ᶠ[𝓝 eta]
      (fun q ↦ (1 / 2 : ℝ) *
          (postPulseEnergy d q + ResetEnergyBounds.resetEnergy d w.coefficients q)) := by
    filter_upwards [hz] with q hq
    exact resetS_endpoint w ha q hq
  have hd := (((postPulseEnergy_contDiff d).differentiable (by simp) eta).hasDerivAt.fun_add
    (((ResetEnergyBounds.resetEnergy_contDiff d w.smooth).differentiable (by simp)
        eta).hasDerivAt)).const_mul
      (1 / 2 : ℝ)
  rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.S_smooth w ha), he.deriv_eq, hd.deriv]

/-- Mean value bound `|f(b) - f(a)| ≤ C (b - a)`. -/
private theorem abs_increment_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc a b, |f' t| ≤ C) : |f b - f a| ≤ C * (b - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hb t ⟨ht.1, ht.2.le⟩) b ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs] using h

/-- Budget for `S` and `∂_η S` on the interpolation. -/
noncomputable def finiteEnergyBudget (d : TailData) : ℝ :=
  flattenLength + releaseConstant + 40 + 20 * (d.releaseStart - d.core.endpoint)

/-- On the interpolation `S` and `∂_η S` are bounded by the budget times `E_end^2`. -/
private theorem resetS_finite_bounds {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp)
    (hsmall : K * d.core.lam ^ (28 : ℕ) ≤ 1) (eta : ℝ) (heta : eta ^ 2 ≤ 1)
    (hz : ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0)
    {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    |OutgoingHistories.S w Amp (y, eta)| ≤
        finiteEnergyBudget d * energyDensity d eta d.core.endpoint ∧
    |OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, eta)| ≤
      finiteEnergyBudget d * energyDensity d eta d.core.endpoint := by
  have hz0 : CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp eta) eta = 0 :=
    Filter.Eventually.self_of_nhds (x := eta)
      (p := fun q ↦ CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0) hz
  have hD := (energyDensity_pos d eta d.core.endpoint).le
  have hL : 0 ≤ d.releaseStart - d.core.endpoint := sub_nonneg.mpr (endpoint_le_releaseStart d)
  have hSI : |OutgoingHistories.S w Amp (d.core.endpoint, eta)| ≤
      ((d.releaseStart - d.core.endpoint + releaseConstant) / 2 + 12) *
          energyDensity d eta d.core.endpoint := by
    rw [resetS_endpoint w ha eta hz0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum :=
        abs_add_le (postPulseEnergy d eta) (ResetEnergyBounds.resetEnergy d w.coefficients eta)
    rw [abs_of_nonneg (postPulseEnergy_nonneg d eta)] at hsum
    have hR := ResetEnergyBounds.resetEnergy_abs_le w eta heta
    have hs := mul_le_mul_of_nonneg_right hsmall hD
    nlinarith [postPulseEnergy_le_length d eta heta]
  have hSEI : |OutgoingHistories.dEta (OutgoingHistories.S w Amp) (d.core.endpoint, eta)| ≤
      (flattenLength + 12) * energyDensity d eta d.core.endpoint := by
    rw [resetS_eta_endpoint w ha eta hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum := abs_add_le (deriv (postPulseEnergy d) eta)
      (deriv (ResetEnergyBounds.resetEnergy d w.coefficients) eta)
    have hs := mul_le_mul_of_nonneg_right hsmall hD
    nlinarith [abs_deriv_postPulseEnergy_le d eta heta,
        ResetEnergyBounds.resetEnergy_deriv_abs_le w eta heta]
  have hSD :=
      abs_increment_le hy (f' := fun t ↦ -(Real.exp t * OutgoingHistories.E w (t, eta) ^ 2) / 2)
    (fun t ht ↦ by
      have hd := OutgoingHistories.S_hasDerivAt w ha (t, eta)
      dsimp [OutgoingHistories.X, OutgoingHistories.energyDensity] at hd
      rw [OutgoingHistories.U_after_endpoint d Amp eta ht.1] at hd
      convert! hd using 1
      ring)
    (C := 2 * energyDensity d eta d.core.endpoint) (fun t ht ↦ by
      rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      norm_num
      have hd := corrected_density_prefix_le w eta heta ht.1 (ht.2.trans hy')
      nlinarith)
  have hSED := abs_increment_le hy
    (f' := fun t ↦ -(Real.exp t * OutgoingHistories.E w (t, eta) ^ 2) * correctedEtaSlope w eta t)
    (fun t ht ↦ by
      have hd := OutgoingHistories.dEta_S_hasDerivAt w ha (t, eta)
      rw [OutgoingHistories.U_after_endpoint d Amp eta ht.1,
        (OutgoingHistories.dEta_hasDerivAt (OutgoingHistories.E_smooth w) (t, eta)).unique
          (correctedEta_hasDerivAt w eta t)] at hd
      dsimp [OutgoingHistories.X] at hd
      convert! hd using 1
      ring)
    (C := 12 * energyDensity d eta d.core.endpoint) (fun t ht ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hd := corrected_density_prefix_le w eta heta ht.1 (ht.2.trans hy')
      have h5 : |correctedEtaSlope w eta t| ≤ 5 := (abs_add_le _ _).trans (by
        nlinarith [etaRate_bound d eta t, reset_eta_ratio_bound w eta t])
      have hs := mul_le_mul_of_nonneg_left h5
        (mul_nonneg (Real.exp_pos t).le (sq_nonneg (OutgoingHistories.E w (t, eta))))
      nlinarith)
  have hlen :=
      mul_le_mul_of_nonneg_right
        (show y - d.core.endpoint ≤ d.releaseStart - d.core.endpoint by linarith) hD
  have hS := abs_sub_le (OutgoingHistories.S w Amp (y, eta))
    (OutgoingHistories.S w Amp (d.core.endpoint, eta)) 0
  have hSE := abs_sub_le (OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, eta))
    (OutgoingHistories.dEta (OutgoingHistories.S w Amp) (d.core.endpoint, eta)) 0
  simp only [sub_zero] at hS hSE
  dsimp [finiteEnergyBudget]
  constructor <;>
      nlinarith [mul_nonneg flattenLength_pos.le hD, mul_nonneg releaseConstant_pos.le hD,
    mul_nonneg hL hD]

/-- Budget for `N_s` on the interpolation. -/
noncomputable def finiteNumeratorBudget (d : TailData) : ℝ :=
  5 * finiteEnergyBudget d + 12 * CorrectedPressureBounds.correctedConstant

/-- On the interpolation `|N_s|` is bounded by the budget times `E_end^2`. -/
private theorem resetNs_finite_bound {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp)
    (hsmall : K * d.core.lam ^ (28 : ℕ) ≤ 1) (eta : ℝ) (heta : |eta| ≤ 1)
    (hz : ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0)
    {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    |OutgoingHistories.Ns w Amp (y, eta)| ≤
      finiteNumeratorBudget d * finalAngular d (d.core.endpoint, eta) ^ 2 := by
  have heta2 : eta ^ 2 ≤ 1 := by have h := abs_le.mp heta; nlinarith
  have hS := resetS_finite_bounds w ha hsmall eta heta2 hz hy hy'
  have hB : 0 ≤ finiteEnergyBudget d := by
    dsimp [finiteEnergyBudget]
    linarith [flattenLength_pos, releaseConstant_pos, endpoint_le_releaseStart d]
  have hF := sq_nonneg (finalAngular d (d.core.endpoint, eta))
  have hdiv : ∀ z : ℝ, |z| ≤ finiteEnergyBudget d * energyDensity d eta d.core.endpoint →
      |z / Real.exp y| ≤ finiteEnergyBudget d * finalAngular d (d.core.endpoint, eta) ^ 2 := by
    intro z hz
    rw [abs_div, abs_of_pos (Real.exp_pos y)]
    apply (div_le_iff₀ (Real.exp_pos y)).mpr
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (mul_nonneg hB hF)
    dsimp [energyDensity] at hz
    nlinarith
  have hs0 := hdiv _ hS.1
  have hs1 := hdiv _ hS.2
  have hP := CorrectedPressureBounds.corrected_bounds_of_small w hsmall
    ((SchedulePressure.endpoint_pos d).le.trans hy) heta
  have hP0 : |OutgoingHistories.Pi w (y, eta)| ≤
      CorrectedPressureBounds.correctedConstant * OutgoingHistories.E w (y, eta) ^ 2 := by
    rw [resetPi_eq_correctedPi]
    exact hP.1
  have hP1 : |OutgoingHistories.dEta (OutgoingHistories.Pi w) (y, eta)| ≤
      CorrectedPressureBounds.correctedConstant * OutgoingHistories.E w (y, eta) ^ 2 := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Pi_smooth w)]
    have he : (fun q ↦ OutgoingHistories.Pi w (y, q)) = CorrectedPressureBounds.correctedPi w y :=
      funext (resetPi_eq_correctedPi w y)
    rw [he]
    exact hP.2
  have hsq : OutgoingHistories.E w (y, eta) ^ 2 ≤
      (9 / 4 : ℝ) * finalAngular d (d.core.endpoint, eta) ^ 2 := by
    have hd := corrected_density_prefix_le w eta heta2 hy hy'
    have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy)
      (sq_nonneg (OutgoingHistories.E w (y, eta)))
    dsimp [energyDensity] at hd
    nlinarith [Real.exp_pos d.core.endpoint]
  have hE := mul_le_mul_of_nonneg_left hsq CorrectedPressureBounds.correctedConstant_pos.le
  have hd : |StressAlgebra.coordinateFactor eta| ≤ 1 := by
    dsimp [StressAlgebra.coordinateFactor]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - eta ^ 2)]
    nlinarith [sq_nonneg eta]
  have hh : |4 * d.h * eta| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos d.h_pos]
    have hm := mul_le_mul_of_nonneg_left heta (show 0 ≤ 4 * d.h by linarith [d.h_pos])
    nlinarith [d.h_lt_half]
  have ha0 : 0 ≤ StressAlgebra.velocityExponent d.h := by
    dsimp [StressAlgebra.velocityExponent]; linarith [d.h_pos]
  have ha1 : StressAlgebra.velocityExponent d.h ≤ 1 := by
    dsimp [StressAlgebra.velocityExponent]; linarith [d.h_lt_half]
  have hav : |4 * StressAlgebra.velocityExponent d.h * eta| ≤ 4 := by cega
  have h1 := mul_le_mul hh hs0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul hd hs1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h3 := mul_le_mul hav (hP0.trans hE) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have h4 := mul_le_mul hd (hP1.trans hE) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← abs_mul] at h1 h2 h3 h4
  rw [OutgoingHistories.Ns_after_endpoint w ha eta hy]
  rw [show (4 * d.h * eta * OutgoingHistories.S w Amp (y, eta) -
      StressAlgebra.coordinateFactor eta *
          OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, eta)) /
      Real.exp y = 4 * d.h * eta * (OutgoingHistories.S w Amp (y, eta) / Real.exp y) -
      StressAlgebra.coordinateFactor eta *
          (OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, eta) /
        Real.exp y) by ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  dsimp [finiteNumeratorBudget]
  nlinarith [mul_nonneg hB hF, mul_nonneg CorrectedPressureBounds.correctedConstant_pos.le hF]

/-- `λ log(1/λ) ≤ 1`. -/
theorem lambda_log_bound (d : TailData) : d.core.lam * Real.log (1 / d.core.lam) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr d.core.lam_pos)
  have hm := mul_le_mul_of_nonneg_left h d.core.lam_pos.le
  have hid : d.core.lam * (1 / d.core.lam - 1) = 1 - d.core.lam := by
    field_simp [d.core.lam_pos.ne']
  rw [hid] at hm
  linarith [d.core.lam_pos]

/-- A `λ`-free bound for `λ` times the numerator budget. -/
noncomputable def finiteNumeratorConstant : ℝ :=
  5 * (flattenLength + releaseConstant + 40 + 20 * (flattenLength + 30)) +
    12 * CorrectedPressureBounds.correctedConstant

/-- The finite numerator constant is positive. -/
private theorem finiteNumeratorConstant_pos : 0 < finiteNumeratorConstant := by
  dsimp [finiteNumeratorConstant]
  have := flattenLength_pos
  have := releaseConstant_pos
  have := CorrectedPressureBounds.correctedConstant_pos
  positivity

/-- `λ` times the numerator budget is at most the finite numerator constant. -/
private theorem finiteNumeratorBudget_bound (d : TailData) :
    d.core.lam * finiteNumeratorBudget d ≤ finiteNumeratorConstant := by
  have hl : d.core.lam ≤ 1 := by linarith [d.core.lam_lt]
  have hbase := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ flattenLength + releaseConstant + 40 by
      linarith [flattenLength_pos, releaseConstant_pos])
  have hP := mul_le_mul_of_nonneg_right hl CorrectedPressureBounds.correctedConstant_pos.le
  have hlen : d.core.lam * (d.releaseStart - d.core.endpoint) ≤ flattenLength + 30 := by
    have hf := mul_le_mul_of_nonneg_right hl flattenLength_pos.le
    have hl := lambda_log_bound d
    dsimp [TailData.releaseStart, TailData.flattenEnd, TailData.uniformWait]
    nlinarith
  dsimp [finiteNumeratorBudget, finiteEnergyBudget, finiteNumeratorConstant]
  nlinarith

/-! ## A lower amplitude bound up to release

The finite waiting interval loses only eighteen powers of `lam`, whereas the
earlier scheduled wait has already supplied thirty powers.
-/

/-- The interpolation factor is at least `1/2`. -/
private theorem flattenFactor_ge_half (d : TailData) (eta y : ℝ) :
    1 / 2 ≤ flattenFactor d (y, eta) := by
  have hJ : 0 ≤ logShape eta := Real.log_nonneg (by nlinarith [sq_nonneg eta])
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (sigma_le_one ((y - d.core.endpoint) / flattenLength)) hlog
  have hp := mul_nonneg (sigma_nonneg ((y - d.core.endpoint) / flattenLength)) hJ
  have hh : -Real.log 2 ≤
      sigma ((y - d.core.endpoint) / flattenLength) * (logShape eta - Real.log 2) := by linarith
  have he := Real.exp_le_exp.mpr hh
  simp only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at he
  exact he

/-- The amplitude constant `e^{-(3/5) flattenLength} / 4`. -/
noncomputable def finiteAmplitudeConstant : ℝ := Real.exp (-(3 / 5 : ℝ) * flattenLength) / 4

/-- The amplitude constant is positive. -/
private theorem finiteAmplitudeConstant_pos : 0 < finiteAmplitudeConstant :=
    div_pos (Real.exp_pos _) (by norm_num)

/-- On the interpolation `E ≥ c E_end λ^{18}`. -/
private theorem corrected_amplitude_finite_lower {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    finiteAmplitudeConstant * finalAngular d (d.core.endpoint, eta) * d.core.lam ^ (18 : ℕ) ≤
      OutgoingHistories.E w (y, eta) := by
  have hE := finalAngular_pos d (d.core.endpoint, eta)
  have hr := radialAmplitude_hold d.core.dropLength_pos.le (coreEndpoint_ge_hold d) hy
    (P := d.core.P) (lam := d.core.lam)
  have hang : angular d.core.P d.core.dropLength d.core.lam (y, eta) =
      finalAngular d (d.core.endpoint, eta) *
          Real.exp (-(1 / 2 + d.core.lam) * (y - d.core.endpoint)) := by
    rw [finalAngular_before d eta le_rfl]
    dsimp [angular]
    rw [hr]
    ring
  have hpow : Real.exp (-(3 / 5 : ℝ) * (d.releaseStart - d.core.endpoint)) =
      Real.exp (-(3 / 5 : ℝ) * flattenLength) * d.core.lam ^ (18 : ℕ) := by
    have h18 : Real.exp (-(18 : ℝ) * Real.log (1 / d.core.lam)) = d.core.lam ^ (18 : ℕ) := by
      simpa using OutgoingPulseBounds.exp_log_inverse_nat d.core.lam_pos 18
    rw [show -(3 / 5 : ℝ) * (d.releaseStart - d.core.endpoint) =
      -(3 / 5 : ℝ) * flattenLength + -(18 : ℝ) * Real.log (1 / d.core.lam) by
        dsimp [TailData.releaseStart, TailData.flattenEnd, TailData.uniformWait]; ring,
      Real.exp_add, h18]
  have hrate : -(3 / 5 : ℝ) * (d.releaseStart - d.core.endpoint) ≤
      -(1 / 2 + d.core.lam) * (y - d.core.endpoint) := by
    have hm :=
        mul_le_mul_of_nonneg_right
          (show 1 / 2 + d.core.lam ≤ (3 / 5 : ℝ) by linarith [d.core.lam_lt])
      (sub_nonneg.mpr hy)
    linarith
  have he := Real.exp_le_exp.mpr hrate
  rw [hpow] at he
  have hflat := flattenFactor_ge_half d eta y
  have hrel := resetFactor_ge_half w eta y
  have he1 := mul_le_mul_of_nonneg_left he hE.le
  have he2 := mul_le_mul he1 hflat (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (mul_nonneg hE.le (Real.exp_pos _).le)
  have he3 := mul_le_mul he2 hrel (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (mul_nonneg (mul_nonneg hE.le (Real.exp_pos _).le) (by linarith : 0 ≤ flattenFactor d (y, eta)))
  change _ ≤ finalAngular d (y, eta) * (1 + resetRelative w eta y)
  rw [OutgoingTail.finalAngular_before_release d eta hy']
  dsimp only [flattened]
  rw [hang]
  dsimp [finiteAmplitudeConstant]
  nlinarith

/-- The core endpoint amplitude is at most the pulse amplitude. -/
private theorem endpointAmplitude_le_pulse (d : TailData) (eta : ℝ) :
    finalAngular d (d.core.endpoint, eta) ≤ pulseAmplitude d.core := by
  have hy : d.core.pulseStart ≤ d.core.endpoint := by
    dsimp [OutgoingSchedule.Parameters.endpoint]
    linarith [d.core.pulseLength_pos]
  have hr := radialAmplitude_hold d.core.dropLength_pos.le d.core.pulseStart_ge_hold hy
    (P := d.core.P) (lam := d.core.lam)
  rw [finalAngular_before d eta le_rfl]
  dsimp [angular]
  rw [hr]
  change pulseAmplitude d.core *
      Real.exp (-(1 / 2 + d.core.lam) * (d.core.endpoint - d.core.pulseStart)) *
    shape eta ≤ pulseAmplitude d.core
  have he : Real.exp (-(1 / 2 + d.core.lam) * (d.core.endpoint - d.core.pulseStart)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [d.core.lam_pos])
  have hm := mul_le_mul he (shape_le_one eta) (shape_pos eta).le (by norm_num : (0 : ℝ) ≤ 1)
  have hp := mul_le_mul_of_nonneg_left hm (pulseAmplitude_pos d.core).le
  nlinarith

/-- Ratio constant on the interpolation. -/
noncomputable def finiteConeConstant (P m : ℝ) : ℝ :=
  (4 * finiteNumeratorConstant / finiteAmplitudeConstant) * (P * Real.exp (Real.exp m + 12))

/-- On the interpolation `|w| ≤ C λ^{10}`. -/
private theorem reset_finite_ratio_bound {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : K * d.core.lam ^ (28 : ℕ) ≤ 1) (eta : ℝ) (heta : |eta| ≤ 1)
    (hz : ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients (Amp q) q = 0)
    {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart)
    (hQ : d.core.lam / 4 ≤ OutgoingHistories.Qs w Amp (y, eta)) :
    |OutgoingHistories.Ns w Amp (y, eta) /
      (OutgoingHistories.E w (y, eta) * OutgoingHistories.Qs w Amp (y, eta))| ≤
      finiteConeConstant d.core.P d.core.m * d.core.lam ^ (10 : ℕ) := by
  have he := corrected_amplitude_finite_lower w eta hy hy'
  have hq : 0 < OutgoingHistories.Qs w Amp (y, eta) :=
      lt_of_lt_of_le (by linarith [d.core.lam_pos]) hQ
  have hden := mul_pos (OutgoingHistories.E_pos w (y, eta)) hq
  have hnum := resetNs_finite_bound w ha hsmall eta heta hz hy hy'
  have hbud : finiteNumeratorBudget d ≤ finiteNumeratorConstant / d.core.lam :=
    (le_div_iff₀ d.core.lam_pos).mpr (by nlinarith [finiteNumeratorBudget_bound d])
  have hend :=
      (endpointAmplitude_le_pulse d eta).trans
        (OutgoingPulseBounds.pulseAmplitude_small d.core hwait)
  have hE := finalAngular_pos d (d.core.endpoint, eta)
  have he0 : 0 <
      finiteAmplitudeConstant * finalAngular d (d.core.endpoint, eta) * d.core.lam ^ (18 : ℕ) :=
    mul_pos (mul_pos finiteAmplitudeConstant_pos hE) (pow_pos d.core.lam_pos _)
  have hdl := mul_le_mul he hQ (by linarith [d.core.lam_pos] : (0 : ℝ) ≤ d.core.lam / 4)
    (OutgoingHistories.E_pos w (y, eta)).le
  have hdl0 : 0 < finiteAmplitudeConstant * finalAngular d (d.core.endpoint, eta) *
      d.core.lam ^ (18 : ℕ) * (d.core.lam / 4) := mul_pos he0 (by linarith [d.core.lam_pos])
  rw [abs_div, abs_of_pos hden]
  calc
    _ ≤ (finiteNumeratorConstant / d.core.lam * finalAngular d (d.core.endpoint, eta) ^ 2) /
        (finiteAmplitudeConstant * finalAngular d (d.core.endpoint, eta) * d.core.lam ^ (18 : ℕ) *
            (d.core.lam / 4)) :=
      div_le_div₀
          (mul_nonneg (div_nonneg finiteNumeratorConstant_pos.le d.core.lam_pos.le) (sq_nonneg _))
        (hnum.trans (mul_le_mul_of_nonneg_right hbud (sq_nonneg _))) hdl0 hdl
    _ = (4 * finiteNumeratorConstant / finiteAmplitudeConstant) *
        (finalAngular d (d.core.endpoint, eta) / d.core.lam ^ (20 : ℕ)) := by
      field_simp [d.core.lam_pos.ne', hE.ne', finiteAmplitudeConstant_pos.ne']
    _ ≤ (4 * finiteNumeratorConstant / finiteAmplitudeConstant) *
        ((d.core.P * Real.exp (Real.exp d.core.m + 12)) * d.core.lam ^ (30 : ℕ) /
            d.core.lam ^ (20 : ℕ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hend (pow_pos d.core.lam_pos _).le)
        (div_nonneg (mul_nonneg (by norm_num) finiteNumeratorConstant_pos.le)
            finiteAmplitudeConstant_pos.le)
    _ = _ := by
      dsimp [finiteConeConstant]
      field_simp [d.core.lam_pos.ne']

/-! ## Cone quantities of the corrected profile -/

/-- The angular shear `a = 1 - 2 ∂_y log E` of the reset witness. -/
@[expose] noncomputable def resetA {d : TailData} {K : ℝ} (w : ResetWitness d K) (y eta : ℝ) : ℝ :=
  1 - 2 * deriv (fun t ↦ Real.log (OutgoingHistories.E w (t, eta))) y

/-- The axial shear `b_s = 2 ∂_y U / E` of the reset witness. -/
@[expose] noncomputable def resetBs {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (Amp : ℝ → ℝ) (y eta : ℝ) : ℝ :=
  2 * deriv (fun t ↦ OutgoingHistories.U d Amp (t, eta)) y / OutgoingHistories.E w (y, eta)

/-- On the interpolation `a = 2 - 2 l` with `l` the corrected slope. -/
private theorem resetA_finite {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) (hy' : y < d.releaseStart) :
    resetA w y eta = 2 - 2 * correctedFlatSlope w eta y := by
  have hd := (correctedFlat_hasDerivAt w eta hy hy').log (OutgoingHistories.E_pos w (y, eta)).ne'
  unfold resetA
  rw [hd.deriv]
  change 1 - 2 * (OutgoingHistories.E w (y, eta) * (correctedFlatSlope w eta y - 1 / 2) /
    OutgoingHistories.E w (y, eta)) = _
  field_simp [(OutgoingHistories.E_pos w (y, eta)).ne']; ring

/-- After the core endpoint `b_s = 0`. -/
private theorem resetBs_zero {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) :
    resetBs w Amp y eta = 0 := by
  have hf : Differentiable ℝ (fun t ↦ OutgoingHistories.U d Amp (t, eta)) :=
    ((OutgoingHistories.U_smooth d ha).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)
  have hz : HasDerivWithinAt (fun t ↦ OutgoingHistories.U d Amp (t, eta)) 0 (Ici y) y := by
    apply (hasDerivWithinAt_const y (Ici y) (0 : ℝ)).congr
    · intro t ht
      exact OutgoingHistories.U_after_endpoint d Amp eta (hy.trans ht)
    · exact OutgoingHistories.U_after_endpoint d Amp eta hy
  have hd : deriv (fun t ↦ OutgoingHistories.U d Amp (t, eta)) y = 0 :=
    (uniqueDiffOn_Ici y y (show y ∈ Ici y from le_refl y)).eq_deriv _
        (hf y).hasDerivAt.hasDerivWithinAt hz
  simp [resetBs, hd]

/-- `p_2 = p_1 w`. -/
theorem resetP2_eq {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (Amp : ℝ → ℝ) (XR eta y : ℝ) (heta : eta ^ 2 ≤ 1)
    (hQ : 0 < OutgoingHistories.Qs w Amp (y, eta)) :
    OutgoingHistories.p2 XR w Amp (y, eta) = OutgoingHistories.p1 XR w Amp (y, eta) *
      (OutgoingHistories.Ns w Amp (y, eta) /
        (OutgoingHistories.E w (y, eta) * OutgoingHistories.Qs w Amp (y, eta))) := by
  have hL := CoordinateAlgebra.L_pos d.h_pos.le d.h_lt_half heta
  change 0 < 1 - 2 * d.h * eta ^ 2 at hL
  dsimp [OutgoingHistories.p1, OutgoingHistories.p2]
  field_simp [hL.ne', hQ.ne', (OutgoingHistories.E_pos w (y, eta)).ne']

/-- Radius above which the first stock on the interpolation exceeds `16`. -/
noncomputable def finiteRadiusThreshold (d : TailData) : ℝ :=
  16 / (Real.exp d.core.endpoint * (d.core.lam / 4))

/-- Above the finite radius threshold the first stock exceeds `16`. -/
private theorem resetP1_finite_large {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (Amp : ℝ → ℝ) {XR eta y : ℝ} (hXR : finiteRadiusThreshold d < XR) (heta : eta ^ 2 ≤ 1)
    (hy : d.core.endpoint ≤ y) (hQ : d.core.lam / 4 ≤ OutgoingHistories.Qs w Amp (y, eta)) :
    16 < OutgoingHistories.p1 XR w Amp (y, eta) := by
  have hL := CoordinateAlgebra.L_pos d.h_pos.le d.h_lt_half heta
  have hL1 : CoordinateAlgebra.L d.h eta ≤ 1 := by
    dsimp [CoordinateAlgebra.L]
    nlinarith [mul_nonneg d.h_pos.le (sq_nonneg eta)]
  have hXR0 := (div_pos (by norm_num) (mul_pos (Real.exp_pos _)
    (div_pos d.core.lam_pos (by norm_num))) : 0 < finiteRadiusThreshold d).trans hXR
  have hscale : 16 < XR * (Real.exp d.core.endpoint * (d.core.lam / 4)) :=
    (div_lt_iff₀ (mul_pos (Real.exp_pos _) (div_pos d.core.lam_pos (by norm_num)))).mp hXR
  have hprod := mul_le_mul (Real.exp_le_exp.mpr hy) hQ
    (div_nonneg d.core.lam_pos.le (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_pos y).le
  have hp := mul_le_mul_of_nonneg_left hprod hXR0.le
  change 16 < XR * Real.exp y * OutgoingHistories.Qs w Amp (y, eta) / CoordinateAlgebra.L d.h eta
  apply (lt_div_iff₀ hL).mpr
  nlinarith

/-- Under the smallness hypotheses the corrected amplitude has zero total energy near every `η`. -/
private theorem corrected_amplitude_energy_zero_germ {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hK : 0 < K) (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 120) (hscale : CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000)
    (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    ∀ᶠ q in 𝓝 eta, CorrectedPulseAmplitude.totalEnergy d w.coefficients
      (CorrectedPulseAmplitude.amplitude d w.coefficients q) q = 0 := by
  have h := CorrectedPulseAmplitude.numerical_coefficient_bounds d w.coefficients eta
    (CorrectedPulseAmplitude.combinedScale d K) heta
    (CorrectedPulseAmplitude.uncorrected_error_bounds d K hK hsmall hwait eta heta)
    (CorrectedPulseAmplitude.energyShift_bounds w eta heta).1 hscale
  have hc : ContinuousAt (CorrectedPulseAmplitude.constantTerm d w.coefficients) eta :=
    (CorrectedPulseAmplitude.constantTerm_contDiff d w.smooth).continuous.continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds (by linarith [h.2.2.2.2] :
    CorrectedPulseAmplitude.constantTerm d w.coefficients eta < -(1 / 5)))] with q hq
  exact CorrectedPulseAmplitude.amplitude_totalEnergy_zero d w.coefficients q hq.le

/-- The larger of the interpolation and release radius thresholds. -/
noncomputable def tailRadiusThreshold (d : TailData) : ℝ :=
  max (finiteRadiusThreshold d) (releaseRadiusThreshold d)

/-- The cone on the outgoing tail: from the core endpoint to half a unit past `tailStart`, the
corrected profile has `Q_s > 0`, `b_s = 0`, `2 < a ≤ 4`, `p₁ > 2` and `a < U(p₁, p₂)`. All
quantities are those of the corrected profile and its integral histories, and the scalar
smallness hypotheses are supplied by `exists_tail_smallness_threshold`. -/
theorem corrected_tail_cone {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hK : 0 < K) (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 120) (hscale : CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000)
    (hpulse : PulseCone.sourceConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) ≤ 1 / 8)
    (hh1 : d.h ≤ 1 / 100) (hhT : d.h ≤ Real.exp (-(d.core.holdStart + 3 / 5)) / 8)
    (hreset : resetSourceError d K ≤ d.core.lam / 4)
    (hfinite : finiteConeConstant d.core.P d.core.m * d.core.lam ^ (10 : ℕ) ≤ 1 / 2)
    (hrelease : releaseConeConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) ≤ 1 / 2)
    {XR eta y : ℝ} (hXR : tailRadiusThreshold d < XR) (heta : |eta| ≤ 1)
    (hy : d.core.endpoint ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    0 < OutgoingHistories.Qs w (CorrectedPulseAmplitude.amplitude d w.coefficients) (y, eta) ∧
    resetBs w (CorrectedPulseAmplitude.amplitude d w.coefficients) y eta = 0 ∧
    2 < resetA w y eta ∧ resetA w y eta ≤ 4 ∧
    2 < OutgoingHistories.p1 XR w (CorrectedPulseAmplitude.amplitude d w.coefficients) (y, eta) ∧
    resetA w y eta < ConeAlgebra.coneBound
      (OutgoingHistories.p1 XR w (CorrectedPulseAmplitude.amplitude d w.coefficients) (y, eta))
      (OutgoingHistories.p2 XR w (CorrectedPulseAmplitude.amplitude d w.coefficients)
          (y, eta)) := by
  let Amp := CorrectedPulseAmplitude.amplitude d w.coefficients
  have ha : ContDiff ℝ ∞ Amp := CorrectedPulseAmplitude.amplitude_contDiff d w.smooth
  have heta2 : eta ^ 2 ≤ 1 := by have h := abs_le.mp heta; nlinarith
  have hz := corrected_amplitude_energy_zero_germ w hK hwait hsmall hscale eta heta2
  have hK28 : K * d.core.lam ^ (28 : ℕ) ≤ 1 := by
    have hp := mul_nonneg resetJetConstant_pos.le (ResetEnergyBounds.coefficient_scale_nonneg w)
    dsimp [resetSourceError] at hreset
    nlinarith [d.core.lam_lt]
  obtain ⟨hQ, ha2, ha4, hratio, hp⟩ : 0 < OutgoingHistories.Qs w Amp (y, eta) ∧
      2 < resetA w y eta ∧ resetA w y eta ≤ 4 ∧
      |OutgoingHistories.Ns w Amp (y, eta) /
        (OutgoingHistories.E w (y, eta) * OutgoingHistories.Qs w Amp (y, eta))| ≤ 1 / 2 ∧
      16 < OutgoingHistories.p1 XR w Amp (y, eta) := by
    by_cases hyr : y < d.releaseStart
    · have hQ := flatten_Qs_lower_of_endpoint w ha hreset eta heta
        (PulseCone.corrected_Qs_endpoint_lower w hK hwait hsmall hscale hpulse hh1 hhT heta)
        hy hyr.le
      have har := correctedFlat_geometry w hreset eta y heta2
      rw [resetA_finite w eta hy hyr]
      exact ⟨lt_of_lt_of_le (by linarith [d.core.lam_pos]) hQ, har.1, har.2.1,
        (reset_finite_ratio_bound w ha hwait hK28 eta heta hz hy hyr.le
          hQ).trans hfinite,
        resetP1_finite_large w Amp ((le_max_left _ _).trans_lt hXR) heta2 hy hQ⟩
    · have hR : d.releaseStart ≤ y := le_of_not_gt hyr
      have har := releaseA_bounds d y
      have hA : resetA w y eta = releaseA d y := corrected_releaseA d w.coefficients eta hR
      rw [hA, resetRatio_eq_releaseVelocityRatio w ha eta hR hz]
      refine ⟨?_, har.1, har.2, (releaseVelocityRatio_uniform w hwait heta hR hy').trans hrelease,
          ?_⟩
      · rw [resetQs_eq_normalizedLag w ha eta hR]
        exact normalizedLag_pos w eta hR hy'
      · change 16 < XR * Real.exp y * OutgoingHistories.Qs w Amp (y, eta) /
          CoordinateAlgebra.L d.h eta
        rw [resetQs_eq_normalizedLag w ha eta hR]
        exact releaseP1_large w ((le_max_right _ _).trans_lt hXR) heta2 hR hy'
  have hc := cone_of_zero_bs ha2 ha4 hratio hp
  refine ⟨hQ, resetBs_zero w ha eta hy, hc.2.1, ha4, hc.1, ?_⟩
  rw [resetP2_eq w Amp XR eta y heta2 hQ]
  exact hc.2.2

/-! ## Simultaneous parameter choice, uniform in the terminal parameter -/

/-- `λ^{n+1} ≤ λ`. -/
private theorem lambda_power_le_self (d : TailData) (n : ℕ) :
    d.core.lam ^ (n + 1) ≤ d.core.lam := by
  have hp :=
      pow_le_one₀ d.core.lam_pos.le (show d.core.lam ≤ 1 by linarith [d.core.lam_lt]) (n := n)
  rw [pow_succ]
  nlinarith [d.core.lam_pos]

/-- For `λ` small the interpolation ratio bound is below `1/2`. -/
private theorem exists_finite_cone_threshold (P m : ℝ) (hP : 0 < P) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ d : TailData, d.core.P = P → d.core.m = m →
      d.core.lam < lam0 → finiteConeConstant d.core.P d.core.m * d.core.lam ^ (10 : ℕ) < 1 / 2 := by
  have hC : 0 < finiteConeConstant P m :=
    mul_pos
        (div_pos (mul_pos (by norm_num) finiteNumeratorConstant_pos) finiteAmplitudeConstant_pos)
      (mul_pos hP (Real.exp_pos _))
  refine ⟨(1 / 2) / finiteConeConstant P m, div_pos (by norm_num) hC, ?_⟩
  intro d hdP hdm hlam
  rw [hdP, hdm]
  have hpow : d.core.lam ^ (10 : ℕ) ≤ d.core.lam := lambda_power_le_self d 9
  have hsmall := (lt_div_iff₀ hC).mp hlam
  have hp := mul_le_mul_of_nonneg_left hpow hC.le
  nlinarith

/-- For `λ` small the reset error is at most `λ/4`. -/
private theorem exists_reset_source_threshold (K : ℝ) (hK : 0 < K) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ d : TailData, d.core.lam < lam0 →
      resetSourceError d K ≤ d.core.lam / 4 := by
  let C : ℝ := (2 * resetJetConstant + 2) * K
  have hC : 0 < C := mul_pos (by linarith [resetJetConstant_pos]) hK
  refine ⟨(1 / 4) / C, div_pos (by norm_num) hC, ?_⟩
  intro d hlam
  have hpow : d.core.lam ^ (27 : ℕ) ≤ d.core.lam := lambda_power_le_self d 26
  have hc := (lt_div_iff₀ hC).mp hlam
  have hp := mul_le_mul_of_nonneg_left hpow hC.le
  have hb : C * d.core.lam ^ (27 : ℕ) ≤ 1 / 4 := by nlinarith
  calc
    resetSourceError d K = d.core.lam * (C * d.core.lam ^ (27 : ℕ)) := by
      dsimp [resetSourceError, C]; ring
    _ ≤ d.core.lam * (1 / 4) := mul_le_mul_of_nonneg_left hb d.core.lam_pos.le
    _ = _ := by ring

/-- For `λ` small every scalar tail condition holds. -/
theorem exists_tail_smallness_threshold (P m K : ℝ) (hP : 0 < P) (hK : 0 < K) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ d : TailData, d.core.P = P → d.core.m = m → d.core.lam < lam0 →
      d.core.lam ≤ 1 / 120 ∧ CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000 ∧
      PulseCone.sourceConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) ≤ 1 / 8 ∧
      d.h ≤ 1 / 100 ∧ d.h ≤ Real.exp (-(d.core.holdStart + 3 / 5)) / 8 ∧
      resetSourceError d K ≤ d.core.lam / 4 ∧
      finiteConeConstant d.core.P d.core.m * d.core.lam ^ (10 : ℕ) ≤ 1 / 2 ∧
      releaseConeConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) ≤ 1 / 2 := by
  obtain ⟨rate, hrate, Hrate⟩ :=
      PulseAmplitude.exists_rate_threshold (CorrectedPulseAmplitude.combinedConstant P m K)
  obtain ⟨finite, hfinite, Hfinite⟩ := exists_finite_cone_threshold P m hP
  obtain ⟨release, hrelease, Hrelease⟩ := exists_release_cone_threshold P m hP
  obtain ⟨reset, hreset, Hreset⟩ := exists_reset_source_threshold K hK
  let source : ℝ := (1 / 8) / PulseCone.sourceConstant P m
  let incoming : ℝ := Real.exp (-(Real.exp m + 12 + 3 / 5)) / 4
  have hsource : 0 < source := div_pos (by norm_num) (PulseCone.sourceConstant_pos hP m)
  have hincoming : 0 < incoming := div_pos (Real.exp_pos _) (by norm_num)
  refine ⟨min rate (min finite (min release (min reset (min source (min (1 / 120) incoming))))),
    lt_min hrate
        (lt_min hfinite
          (lt_min hrelease (lt_min hreset (lt_min hsource (lt_min (by norm_num) hincoming))))), ?_⟩
  intro d hdP hdm hlam
  rcases lt_min_iff.mp hlam with ⟨hlrate, hlam⟩
  rcases lt_min_iff.mp hlam with ⟨hlfinite, hlam⟩
  rcases lt_min_iff.mp hlam with ⟨hlrelease, hlam⟩
  rcases lt_min_iff.mp hlam with ⟨hlreset, hlam⟩
  rcases lt_min_iff.mp hlam with ⟨hlsource, hlam⟩
  rcases lt_min_iff.mp hlam with ⟨hlnum, hlincoming⟩
  refine ⟨hlnum.le, ?_, ?_, ?_, ?_, Hreset d hlreset, (Hfinite d hdP hdm hlfinite).le,
    (Hrelease d hdP hdm hlrelease).le⟩
  · unfold CorrectedPulseAmplitude.combinedScale
    rw [hdP, hdm]
    exact Hrate _ d.core.lam_pos hlrate
  · rw [hdP, hdm]
    have hs : d.core.lam * PulseCone.sourceConstant P m < 1 / 8 :=
      (lt_div_iff₀ (PulseCone.sourceConstant_pos hP m)).mp hlsource
    have hp : d.core.lam ^ (29 : ℕ) ≤ d.core.lam := lambda_power_le_self d 28
    have hm := mul_le_mul_of_nonneg_left hp (PulseCone.sourceConstant_pos hP m).le
    nlinarith
  · linarith [d.h_small]
  · have hhold : d.core.holdStart = Real.exp m + 12 := by
      dsimp [OutgoingSchedule.Parameters.holdStart, OutgoingSchedule.Parameters.dropLength]
      rw [hdm]
      ring
    rw [hhold]
    dsimp [incoming] at hlincoming
    linarith [d.h_small]

end NavierStokes.TailCone
