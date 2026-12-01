/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Moments.ReleaseMoments
import NavierStokes.Profiles.Pressure.Future
public import NavierStokes.Profiles.Uniform.Cone
public import NavierStokes.Profiles.Similarity.CoordinateAlgebra
import CAS.CEGA
import NavierStokes.Profiles.Outgoing.PulseBounds
import NavierStokes.Profiles.Outgoing.Tail.EnergyBounds

/-!
# The release lag and the ratio bound on the release

From the core endpoint to half a unit into the terminal interval of Section A.3, the release
lag starts from `(λ - h)/(1 - λ)` and stays above a uniform multiple of `λ` through the
transitions and of `h` after the hold. The final profile has slope `-1 ≤ l ≤ -3h/4`, so
`2 < a ≤ 4`, and the hold of length `4 log(1/h)` suppresses it by `h^4`, weaker than the factor
`h^6` of (A.17). Future energy integrals on the release are bounded by `E(y)^2/h`, the numerator
of `N_s` by `E(y, 0)^2`, and with the wait `60 log(1/λ)` of (A.9) the ratio `w = N_s/(E Q_s)` is
`O(λ^{29})` uniformly in `h`. With `b_s = 0` the stress cone reduces to `2 < a ≤ 4`, `|w| ≤ 1/2`
and a first stock above `16`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the exterior transition: the lower bounds for `Q_s`, the bound for `N_s` and the
  small ratio `w`.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open NavierStokes.TailEnergyBounds
open PDE.Analysis (primitive)

namespace NavierStokes.TailCone

/-- The release lag stays above `e^{-2} λ/2` through the transitions. -/
private theorem releaseLag_lower_all (d : TailData) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ d.rampEnd) :
    Real.exp (-2) * (d.core.lam / 2) ≤ releaseLag d t := by
  have hsource : 0 ≤ primitive
      (fun s ↦ Real.exp (primitive (releaseRate d) s) * releaseSource d s) t :=
    intervalIntegral.integral_nonneg ht
      (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (release_source_nonneg d s))
  have hi : primitive (releaseRate d) t ≤ 2 := by
    have hc := (releaseRate_contDiff d).continuous
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t d.rampEnd)
    have hn : 0 ≤ ∫ s in t..d.rampEnd, releaseRate d s :=
      intervalIntegral.integral_nonneg ht' (fun s _ ↦ (release_rate_bounds d s).1)
    have hb := release_rate_integral_bound d
    unfold primitive at hb ⊢
    linarith
  have he : Real.exp (-2) ≤ Real.exp (-primitive (releaseRate d) t) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq : d.core.lam / 2 ≤ initialLag d := by
    have hd : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
    apply (le_div_iff₀ hd).mpr
    nlinarith [d.h_small, sq_nonneg d.core.lam]
  have hq0 : 0 ≤ initialLag d := d.h_pos.le.trans (initialLag_gt_h d).le
  unfold releaseLag linearLag
  have h1 := mul_le_mul_of_nonneg_right he hq0
  have h2 := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-2)).le
  nlinarith [mul_nonneg (Real.exp_pos (-primitive (releaseRate d) t)).le hsource]

/-- The terminal debt is at least `c h` with `c` the taper coefficient. -/
private theorem tailDebt_ge_coefficient (d : TailData) : tailCoefficient * d.h ≤ tailDebt d := by
  have hd : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
  have h : d.rho ≤ d.rho / (1 - d.rho) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg d.rho]
  exact h.trans (tailDebt_bounds d).1

/-- The hold lag stays above `c h` through the decay hold. -/
private theorem holdLag_lower (d : TailData) {t : ℝ} (ht : t ≤ decayHold d) :
    tailCoefficient * d.h ≤ holdLag d t := by
  have hq : 0 ≤ releaseLag d d.rampEnd :=
    (tailDebt_pos d).le.trans (releaseLag_gt_tailDebt d).le
  have he : Real.exp (-(1 - d.h) * decayHold d) ≤ Real.exp (-(1 - d.h) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [d.one_sub_h_pos])
  have h := mul_le_mul_of_nonneg_left he hq
  rw [decayHold_hits_target] at h
  exact (tailDebt_ge_coefficient d).trans h

/-- On the first half unit of the terminal interval the lag is at least `e^{-1} c h`. -/
private theorem tailLag_first_half_lower (d : TailData) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    Real.exp (-1) * tailCoefficient * d.h ≤ tailLag d t := by
  have hi : primitive (weightedTailDerivative d) t = 0 := by
    unfold primitive
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' := uIcc_of_le ht ▸ hs
        have harg : (s - 1) / 2 < 0 := by linarith [hs'.2]
        simp [weightedTailDerivative, tailShapeDeriv, sigma_deriv_zero_left harg]
      _ = 0 := by simp
  have hl : tailLag d t = tailDebt d * Real.exp (-(1 - d.h) * t) := by
    unfold tailLag tailNumerator
    rw [hi, sub_zero, tailShape_early d (show t ≤ 1 by linarith)]
    unfold tailDebt primitive weightedTailDerivative
    ring
  rw [hl]
  have he : Real.exp (-1) ≤ Real.exp (-(1 - d.h) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [d.h_pos])
  have h := mul_le_mul (tailDebt_ge_coefficient d) he (Real.exp_pos (-1)).le (tailDebt_pos d).le
  nlinarith

/-- Uniform lower constant `min (e^{-2}, e^{-1} c)` for the release lag relative to `λ` and `h`. -/
noncomputable def releaseLowerConstant : ℝ := min (Real.exp (-2)) (Real.exp (-1) * tailCoefficient)

/-- The release lower constant is positive. -/
private theorem releaseLowerConstant_pos : 0 < releaseLowerConstant :=
  lt_min (Real.exp_pos _) (mul_pos (Real.exp_pos _) tailCoefficient_pos)

/-- Through the transitions the normalized lag is at least `e^{-2} λ/2`. -/
private theorem normalizedLag_release_lower {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.releaseStart ≤ y) (hy' : y ≤ d.releaseStart + d.rampEnd) :
    Real.exp (-2) * (d.core.lam / 2) ≤ ReleaseMoments.normalizedLag d w.coefficients eta y := by
  rw [ReleaseMoments.ResetWitness.normalizedLag_release w eta hy hy']
  exact releaseLag_lower_all d (by linarith) (by linarith)

/-- Positivity of the angular-history lag through the first half tail unit. -/
private theorem normalizedLag_lower {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.releaseStart ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    releaseLowerConstant * d.h ≤ ReleaseMoments.normalizedLag d w.coefficients eta y := by
  by_cases h1 : y ≤ d.releaseStart + d.rampEnd
  · have h := normalizedLag_release_lower w eta hy h1
    have hc : releaseLowerConstant ≤ Real.exp (-2) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hc d.h_pos.le
    nlinarith [mul_le_mul_of_nonneg_left d.h_small.le (Real.exp_pos (-2)).le]
  · by_cases h2 : y ≤ tailStart d
    · rw [ReleaseMoments.ResetWitness.normalizedLag_hold w eta (le_of_not_ge h1) h2]
      have ht : y - (d.releaseStart + d.rampEnd) ≤ decayHold d := by
        dsimp [tailStart] at h2
        linarith
      have h := holdLag_lower d ht
      have he : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hc : releaseLowerConstant ≤ tailCoefficient :=
        (min_le_right _ _).trans (by nlinarith [tailCoefficient_pos])
      exact (mul_le_mul_of_nonneg_right hc d.h_pos.le).trans h
    · rw [ReleaseMoments.ResetWitness.normalizedLag_tail w eta (le_of_not_ge h2)]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) d.h_pos.le).trans
        (tailLag_first_half_lower d (by linarith) (by linarith))

/-- The normalized lag is positive through the first half terminal unit. -/
theorem normalizedLag_pos {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (eta : ℝ) {y : ℝ} (hy : d.releaseStart ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    0 < ReleaseMoments.normalizedLag d w.coefficients eta y :=
  (mul_pos releaseLowerConstant_pos d.h_pos).trans_le (normalizedLag_lower w eta hy hy')

/-! ## The designed suppression of the field -/

/-- On the exterior transition the final profile is its release value times the released slope
factor and the taper. -/
private theorem finalAngular_release_formula (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    finalAngular d (y, eta) = finalAngular d (d.releaseStart, eta) *
      Real.exp (releasePrimitive d (y - d.releaseStart) - (y - d.releaseStart) / 2) *
      (tailShape d (y - tailStart d) / (1 - d.rho)) := by
  have hR : d.core.holdStart ≤ d.releaseStart := by
    linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have hrad := radialAmplitude_hold d.core.dropLength_pos.le hR hy
    (P := d.core.P) (lam := d.core.lam)
  rw [finalAngular_uniform d eta ((releaseStart_gt_flattenEnd d).le.trans hy),
    finalAngular_uniform_wait d eta (releaseStart_gt_flattenEnd d).le le_rfl,
    carrier, hrad, releaseAdjustment_eq]
  have hex : Real.exp (-(1 / 2 + d.core.lam) * (y - d.releaseStart)) *
      Real.exp (releasePrimitive d (y - d.releaseStart) + d.core.lam * (y - d.releaseStart)) =
      Real.exp (releasePrimitive d (y - d.releaseStart) - (y - d.releaseStart) / 2) := by cas
  rw [← hex]
  ring

/-- After the hold the final profile is at most `2 h^4` times its release value. -/
theorem finalAngular_suppressed (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart + d.secondRampStart ≤ y) :
    finalAngular d (y, eta) ≤ 2 * finalAngular d (d.releaseStart, eta) * d.h ^ 4 := by
  have ht : d.secondRampStart ≤ y - d.releaseStart := by linarith
  have h0 : 0 ≤ y - d.releaseStart := by
    dsimp [TailData.secondRampStart] at ht
    linarith [d.longHold_pos]
  have hp := releasePrimitive_late_le d ht
  have hex : Real.exp (releasePrimitive d (y - d.releaseStart) - (y - d.releaseStart) / 2) ≤
      d.h ^ 4 := by
    rw [show d.h ^ 4 = Real.exp (-d.longHold) by
      simpa [TailData.longHold] using (OutgoingPulseBounds.exp_log_inverse_nat d.h_pos 4).symm]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg d.h_pos.le (sub_nonneg.mpr ht)]
  have hratio0 : 0 ≤ tailShape d (y - tailStart d) / (1 - d.rho) :=
    div_nonneg (tailShape_pos d _).le (by linarith [d.rho_lt_half])
  rw [finalAngular_release_formula d eta (by linarith)]
  have hr2 : tailShape d (y - tailStart d) / (1 - d.rho) ≤ 2 := by
    apply (div_le_iff₀ (show 0 < 1 - d.rho by linarith [d.rho_lt_half])).mpr
    linarith [(tailShape_bounds d (y - tailStart d)).2, d.rho_lt_half]
  have h := mul_le_mul hex hr2 hratio0
    (pow_nonneg d.h_pos.le 4)
  have h' := mul_le_mul_of_nonneg_left h (finalAngular_pos d (d.releaseStart, eta)).le
  nlinarith

/-- `-1 ≤ l ≤ -3h/4` for the profile slope. -/
private theorem profileSlope_bounds (d : TailData) (y : ℝ) :
    -1 ≤ profileSlope d y ∧ profileSlope d y ≤ -(3 * d.h / 4) := by
  have hs := releaseSlope_bounds d (y - d.releaseStart)
  have ht := tail_taper_log_derivative d (y - tailStart d)
  dsimp [profileSlope]
  constructor <;> linarith

/-- The angular shear `a = 2 - 2 l` on the exterior transition. -/
noncomputable def releaseA (d : TailData) (y : ℝ) : ℝ := 2 - 2 * profileSlope d y

/-- `2 < a ≤ 4` on the exterior transition. -/
theorem releaseA_bounds (d : TailData) (y : ℝ) : 2 < releaseA d y ∧ releaseA d y ≤ 4 := by
  have h := profileSlope_bounds d y
  dsimp [releaseA]
  constructor <;> linarith [d.h_pos]

/-- On the exterior transition `E` decays at least like `e^{-(1/2 + 3h/4)(t - y)}`. -/
private theorem finalAngular_release_decay (d : TailData) (eta : ℝ) {y t : ℝ}
    (hy : d.releaseStart ≤ y) (hyt : y ≤ t) :
    finalAngular d (t, eta) ≤ finalAngular d (y, eta) *
      Real.exp (-(1 / 2 + 3 * d.h / 4) * (t - y)) := by
  have hf : ContDiff ℝ ∞ (fun s ↦ Real.log (finalAngular d (s, eta))) :=
    ((finalAngular_contDiff d).comp (contDiff_id.prodMk contDiff_const)).log
      (fun s ↦ (finalAngular_pos d (s, eta)).ne')
  have hi := (convex_Ici d.releaseStart).image_sub_le_mul_sub_of_deriv_le
    hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
    (fun z hz ↦ show deriv (fun s ↦ Real.log (finalAngular d (s, eta))) z ≤
        -(1 / 2 + 3 * d.h / 4) by
      rw [(finalAngular_log_hasDerivAt_on_release d eta (interior_subset hz)).deriv]
      linarith [(profileSlope_bounds d z).2]) y hy t (hy.trans hyt) hyt
  have he := Real.exp_le_exp.mpr hi
  rw [Real.exp_sub, Real.exp_log (finalAngular_pos d _), Real.exp_log (finalAngular_pos d _)] at he
  have he' := (div_le_iff₀ (finalAngular_pos d (y, eta))).mp he
  simpa only [mul_comm] using he'

/-- The weighted square `e^{t-y} E^2` decays like `e^{-(3h/2)(t - y)}`. -/
private theorem weighted_square_release_decay (d : TailData) (eta : ℝ) {y t : ℝ}
    (hy : d.releaseStart ≤ y) (hyt : y ≤ t) :
    Real.exp (t - y) * finalAngular d (t, eta) ^ 2 ≤
      finalAngular d (y, eta) ^ 2 * Real.exp (-(3 * d.h / 2) * (t - y)) := by
  have he := finalAngular_release_decay d eta hy hyt
  have hs := pow_le_pow_left₀ (finalAngular_pos d (t, eta)).le he 2
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos (t - y)).le).trans_eq ?_
  have hex : Real.exp (t - y) * Real.exp (-(1 / 2 + 3 * d.h / 4) * (t - y)) ^ 2 =
      Real.exp (-(3 * d.h / 2) * (t - y)) := by cas
  rw [← hex]
  ring

/-- The weighted square is integrable on the future of any release clock. -/
private theorem weighted_square_release_integrable (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    IntegrableOn (fun t ↦ Real.exp (t - y) * finalAngular d (t, eta) ^ 2) (Ioi y) := by
  have ha : 0 < 3 * d.h / 2 := div_pos (mul_pos (by norm_num) d.h_pos) (by norm_num)
  have hm := (integrableOn_shift_exp ha y).const_mul (finalAngular d (y, eta) ^ 2)
  have hc : Continuous (fun t ↦ Real.exp (t - y) * finalAngular d (t, eta) ^ 2) :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      (((finalAngular_contDiff d).continuous.comp (continuous_id.prodMk continuous_const)).pow 2)
  apply hm.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact weighted_square_release_decay d eta hy ht.le

/-- `h ∫_y^∞ e^{t-y} E^2 dt ≤ E(y)^2`. -/
private theorem weighted_square_release_integral_le (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    d.h * (∫ t in Ioi y, Real.exp (t - y) * finalAngular d (t, eta) ^ 2) ≤
      finalAngular d (y, eta) ^ 2 := by
  have ha : 0 < 3 * d.h / 2 := div_pos (mul_pos (by norm_num) d.h_pos) (by norm_num)
  have hm := (integrableOn_shift_exp ha y).const_mul (finalAngular d (y, eta) ^ 2)
  have hi := setIntegral_mono_on (weighted_square_release_integrable d eta hy) hm
    measurableSet_Ioi (fun t ht ↦ weighted_square_release_decay d eta hy ht.le)
  rw [integral_const_mul, integral_shift_exp ha] at hi
  have h := mul_le_mul_of_nonneg_left hi d.h_pos.le
  have heq : d.h * (finalAngular d (y, eta) ^ 2 * (1 / (3 * d.h / 2))) =
      (2 / 3) * finalAngular d (y, eta) ^ 2 := by field_simp [d.h_pos.ne']
  rw [heq] at h
  nlinarith [sq_nonneg (finalAngular d (y, eta))]

/-- The future energy `∫_y^∞ e^{t-y} E^2` on the release. -/
@[expose] noncomputable def releaseFutureEnergy (d : TailData) (y : ℝ) : ℝ :=
  ∫ t in Ioi y, Real.exp (t - y) * finalAngular d (t, 0) ^ 2

/-- The future mass `∫_y^∞ E^2` on the release. -/
@[expose] noncomputable def releaseFutureMass (d : TailData) (y : ℝ) : ℝ :=
  ∫ t in Ioi y, finalAngular d (t, 0) ^ 2

/-- The backward-energy numerator in the uniform region. Its identification
with the source primitive uses zero total energy. -/
@[expose] noncomputable def releaseNumerator (d : TailData) (eta y : ℝ) : ℝ :=
  2 * eta * (d.h * releaseFutureEnergy d y - (1 / 2 + d.h) * releaseFutureMass d y)

/-- The constant `2 (1 + C_env)` bounding the release numerator. -/
noncomputable def numeratorConstant : ℝ := 2 * (1 + FuturePressureBounds.envelopeConstant)

/-- The numerator constant is positive. -/
private theorem numeratorConstant_pos : 0 < numeratorConstant := by
  dsimp [numeratorConstant]
  linarith [FuturePressureBounds.envelopeConstant_pos]

/-- `|N_s| ≤ C E(y, 0)^2` on the release. -/
private theorem releaseNumerator_abs_le (d : TailData) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hy : d.releaseStart ≤ y) :
    |releaseNumerator d eta y| ≤ numeratorConstant * finalAngular d (y, 0) ^ 2 := by
  have he0 : 0 ≤ releaseFutureEnergy d y := integral_nonneg (fun t ↦ by positivity)
  have hm0 : 0 ≤ releaseFutureMass d y := integral_nonneg (fun t ↦ sq_nonneg _)
  have he : d.h * releaseFutureEnergy d y ≤ finalAngular d (y, 0) ^ 2 :=
    weighted_square_release_integral_le d 0 hy
  have hy0 : 0 ≤ y := (UniformAngularReset.flattenEnd_pos d).le.trans
    ((releaseStart_gt_flattenEnd d).le.trans hy)
  have hm : releaseFutureMass d y ≤
      FuturePressureBounds.envelopeConstant * finalAngular d (y, 0) ^ 2 :=
    FuturePressureBounds.future_square_integral_le d hy0 (by norm_num)
  have hA : 0 ≤ 1 / 2 + d.h := by linarith [d.h_pos]
  have hA' : 1 / 2 + d.h ≤ 1 := by linarith [d.h_lt_half]
  have hmass := mul_le_mul_of_nonneg_right hA' hm0
  have hs : |d.h * releaseFutureEnergy d y - (1 / 2 + d.h) * releaseFutureMass d y| ≤
      (1 + FuturePressureBounds.envelopeConstant) * finalAngular d (y, 0) ^ 2 := by
    have h := abs_sub_le (d.h * releaseFutureEnergy d y) 0 ((1 / 2 + d.h) * releaseFutureMass d y)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg d.h_pos.le he0),
      abs_of_nonneg (mul_nonneg hA hm0)] at h
    nlinarith
  dsimp [releaseNumerator, numeratorConstant]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left heta (by norm_num : (0 : ℝ) ≤ 2)) hs
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)
  nlinarith

/-! ## Uniform smallness after dividing by the controller -/

/-- The release amplitude is at most the pulse amplitude. -/
private theorem releaseAmplitude_le_pulse (d : TailData) (eta : ℝ) :
    finalAngular d (d.releaseStart, eta) ≤ pulseAmplitude d.core := by
  have hy : d.core.pulseStart ≤ d.releaseStart := by
    have hs := endpoint_le_releaseStart d
    dsimp [OutgoingSchedule.Parameters.endpoint] at hs
    linarith [d.core.pulseLength_pos]
  have hr := radialAmplitude_hold d.core.dropLength_pos.le d.core.pulseStart_ge_hold hy
    (P := d.core.P) (lam := d.core.lam)
  rw [finalAngular_uniform_wait d eta (releaseStart_gt_flattenEnd d).le le_rfl, hr]
  change pulseAmplitude d.core * Real.exp (-(1 / 2 + d.core.lam) *
    (d.releaseStart - d.core.pulseStart)) / 2 ≤ pulseAmplitude d.core
  have he : Real.exp (-(1 / 2 + d.core.lam) * (d.releaseStart - d.core.pulseStart)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [d.core.lam_pos])
  nlinarith [pulseAmplitude_pos d.core]

/-- With the wait `60 log(1/λ)` of (A.9) the release amplitude is `O(λ^{30})`. -/
private theorem releaseAmplitude_small (d : TailData)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (eta : ℝ) :
    finalAngular d (d.releaseStart, eta) ≤
      (d.core.P * Real.exp (Real.exp d.core.m + 12)) * d.core.lam ^ (30 : ℕ) :=
  (releaseAmplitude_le_pulse d eta).trans (OutgoingPulseBounds.pulseAmplitude_small d.core hwait)

/-- On the release the final profile is at most its release value. -/
private theorem finalAngular_le_releaseAmplitude (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) : finalAngular d (y, eta) ≤ finalAngular d (d.releaseStart, eta) := by
  have he := finalAngular_release_decay d eta le_rfl hy
  have hex : Real.exp (-(1 / 2 + 3 * d.h / 4) * (y - d.releaseStart)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [d.h_pos])
  nlinarith [finalAngular_pos d (d.releaseStart, eta)]

/-- The ratio `w = N_s / (E Q_s)` on the release. -/
@[expose] noncomputable def releaseVelocityRatio (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  releaseNumerator d eta y / (finalAngular d (y, 0) * ReleaseMoments.normalizedLag d c eta y)

/-- `|w| ≤ C E(y, 0) / Q_s` on the release. -/
private theorem releaseVelocityRatio_abs_le {d : TailData} {K : ℝ} (w : ResetWitness d K)
    {eta y : ℝ} (heta : |eta| ≤ 1) (hy : d.releaseStart ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    |releaseVelocityRatio d w.coefficients eta y| ≤
      numeratorConstant * finalAngular d (y, 0) /
          ReleaseMoments.normalizedLag d w.coefficients eta y := by
  have hQ := normalizedLag_pos w eta hy hy'
  have hden := mul_pos (finalAngular_pos d (y, 0)) hQ
  rw [releaseVelocityRatio, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ numeratorConstant * finalAngular d (y, 0) ^ 2 := releaseNumerator_abs_le d heta hy
    _ = _ := by field_simp [hQ.ne']

/-- Ratio constant for the transitions, where `Q_s ≥ e^{-2} λ/2`. -/
noncomputable def earlyRatioConstant : ℝ := 2 * numeratorConstant / Real.exp (-2)
/-- Ratio constant after the hold, where `Q_s` is of order `h`. -/
noncomputable def lateRatioConstant : ℝ := 2 * numeratorConstant / releaseLowerConstant

/-- The early ratio constant is positive. -/
private theorem earlyRatioConstant_pos : 0 < earlyRatioConstant :=
  div_pos (mul_pos (by norm_num) numeratorConstant_pos) (Real.exp_pos _)

/-- The late ratio constant is positive. -/
private theorem lateRatioConstant_pos : 0 < lateRatioConstant :=
  div_pos (mul_pos (by norm_num) numeratorConstant_pos) releaseLowerConstant_pos

/-- On the transitions `|w| = O(λ^{29})`. -/
private theorem releaseVelocityRatio_early {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    {eta y : ℝ} (heta : |eta| ≤ 1) (hy : d.releaseStart ≤ y)
    (hy' : y ≤ d.releaseStart + d.rampEnd) :
    |releaseVelocityRatio d w.coefficients eta y| ≤
      earlyRatioConstant * (d.core.P * Real.exp (Real.exp d.core.m + 12)) *
          d.core.lam ^ (29 : ℕ) := by
  have hyend : y ≤ tailStart d + 1 / 2 := by
    dsimp [tailStart]
    linarith [decayHold_pos d]
  have hQ := normalizedLag_pos w eta hy hyend
  have hQl := normalizedLag_release_lower w eta hy hy'
  have hcl : 0 < Real.exp (-2) * (d.core.lam / 2) :=
    mul_pos (Real.exp_pos _) (div_pos d.core.lam_pos (by norm_num))
  calc
    _ ≤
        numeratorConstant * finalAngular d (y, 0) /
        ReleaseMoments.normalizedLag d w.coefficients eta y :=
      releaseVelocityRatio_abs_le w heta hy hyend
    _ ≤ numeratorConstant * finalAngular d (d.releaseStart, 0) /
        ReleaseMoments.normalizedLag d w.coefficients eta y :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (finalAngular_le_releaseAmplitude d 0 hy)
            numeratorConstant_pos.le) hQ.le
    _ ≤
        numeratorConstant * finalAngular d (d.releaseStart, 0) /
        (Real.exp (-2) * (d.core.lam / 2)) :=
      div_le_div_of_nonneg_left (mul_nonneg numeratorConstant_pos.le (finalAngular_pos d _).le) hcl
          hQl
    _ ≤
        numeratorConstant *
        ((d.core.P * Real.exp (Real.exp d.core.m + 12)) * d.core.lam ^ (30 : ℕ)) /
        (Real.exp (-2) * (d.core.lam / 2)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (releaseAmplitude_small d hwait 0) numeratorConstant_pos.le)
            hcl.le
    _ = _ := by
      dsimp [earlyRatioConstant]
      field_simp [d.core.lam_pos.ne']

/-- After the hold `|w| = O(λ^{29})`, the factor `h^4` absorbing the lag of order `h`. -/
private theorem releaseVelocityRatio_late {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    {eta y : ℝ} (heta : |eta| ≤ 1) (hy : d.releaseStart + d.secondRampStart ≤ y)
    (hy' : y ≤ tailStart d + 1 / 2) :
    |releaseVelocityRatio d w.coefficients eta y| ≤
      lateRatioConstant * (d.core.P * Real.exp (Real.exp d.core.m + 12)) *
          d.core.lam ^ (29 : ℕ) := by
  have hyR : d.releaseStart ≤ y := by
    dsimp [TailData.secondRampStart] at hy
    linarith [d.longHold_pos]
  have hQ := normalizedLag_pos w eta hyR hy'
  have hQl := normalizedLag_lower w eta hyR hy'
  have hcl := mul_pos releaseLowerConstant_pos d.h_pos
  have hh : d.h ^ (3 : ℕ) ≤ 1 := pow_le_one₀ d.h_pos.le (by linarith [d.h_lt_half])
  have hlam : d.core.lam ^ (30 : ℕ) ≤ d.core.lam ^ (29 : ℕ) :=
    pow_le_pow_of_le_one d.core.lam_pos.le (by linarith [d.core.lam_lt]) (by norm_num)
  calc
    _ ≤
        numeratorConstant * finalAngular d (y, 0) /
        ReleaseMoments.normalizedLag d w.coefficients eta y :=
      releaseVelocityRatio_abs_le w heta hyR hy'
    _ ≤ numeratorConstant * (2 * finalAngular d (d.releaseStart, 0) * d.h ^ 4) /
        ReleaseMoments.normalizedLag d w.coefficients eta y :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (finalAngular_suppressed d 0 hy) numeratorConstant_pos.le) hQ.le
    _ ≤ numeratorConstant * (2 * finalAngular d (d.releaseStart, 0) * d.h ^ 4) /
        (releaseLowerConstant * d.h) :=
      div_le_div_of_nonneg_left (mul_nonneg numeratorConstant_pos.le
        (mul_nonneg (mul_nonneg (by norm_num) (finalAngular_pos d _).le) (pow_nonneg d.h_pos.le 4)))
            hcl hQl
    _ = lateRatioConstant * finalAngular d (d.releaseStart, 0) * d.h ^ 3 := by
      dsimp [lateRatioConstant]
      field_simp [d.h_pos.ne', releaseLowerConstant_pos.ne']
    _ ≤ lateRatioConstant * finalAngular d (d.releaseStart, 0) := by
      exact mul_le_of_le_one_right (mul_nonneg lateRatioConstant_pos.le (finalAngular_pos d _).le)
          hh
    _ ≤ lateRatioConstant *
        ((d.core.P * Real.exp (Real.exp d.core.m + 12)) * d.core.lam ^ (30 : ℕ)) :=
      mul_le_mul_of_nonneg_left (releaseAmplitude_small d hwait 0) lateRatioConstant_pos.le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hlam
        (mul_nonneg lateRatioConstant_pos.le
          (mul_nonneg d.core.P_pos.le (Real.exp_pos (Real.exp d.core.m + 12)).le))
      simpa only [mul_assoc] using h

/-- The combined ratio constant `(C_early + C_late) P e^{e^m + 12}`. -/
noncomputable def releaseConeConstant (P m : ℝ) : ℝ :=
  (earlyRatioConstant + lateRatioConstant) * (P * Real.exp (Real.exp m + 12))

/-- On the whole release `|w| ≤ C λ^{29}`. -/
theorem releaseVelocityRatio_uniform {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    {eta y : ℝ} (heta : |eta| ≤ 1) (hy : d.releaseStart ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    |releaseVelocityRatio d w.coefficients eta y| ≤
      releaseConeConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) := by
  have hP : 0 ≤ (d.core.P * Real.exp (Real.exp d.core.m + 12)) * d.core.lam ^ (29 : ℕ) :=
    mul_nonneg (mul_nonneg d.core.P_pos.le (Real.exp_pos _).le) (pow_nonneg d.core.lam_pos.le _)
  dsimp [releaseConeConstant]
  by_cases h1 : y ≤ d.releaseStart + d.rampEnd
  · have h := releaseVelocityRatio_early w hwait heta hy h1
    nlinarith [mul_nonneg lateRatioConstant_pos.le hP]
  · have hb : d.releaseStart + d.secondRampStart ≤ y := by
      dsimp [TailData.rampEnd] at h1
      linarith
    have h := releaseVelocityRatio_late w hwait heta hb hy'
    nlinarith [mul_nonneg earlyRatioConstant_pos.le hP]

/-! ## Slopes and the finite stress cone -/

/-- On the release the corrected angular shear is `a` of the final profile. -/
theorem corrected_releaseA (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    1 - 2 * deriv (fun t ↦ Real.log (correctedAngular d c (t, eta))) y = releaseA d y := by
  have hcut : correctionCenter d + 43 / 20 < y := by
    dsimp [correctionCenter]
    linarith
  have he : (fun t ↦ correctedAngular d c (t, eta)) =ᶠ[𝓝 y] (fun t ↦ finalAngular d (t,
      eta)) := by
    filter_upwards [lt_mem_nhds hcut] with t ht
    have hr : relative (c eta) (t - correctionCenter d) = 0 := by
      by_contra hn
      have h := relative_support (c eta) hn
      linarith [h.2]
    simp [correctedAngular, hr]
  have he := he.fun_comp Real.log
  dsimp only [Function.comp_def] at he
  rw [he.deriv_eq, (finalAngular_log_hasDerivAt_on_release d eta hy).deriv]
  dsimp [releaseA]
  ring

/-- With `b_s = 0`, `2 < a ≤ 4`, `|w| ≤ 1/2` and `p > 16` the stress cone holds. -/
theorem cone_of_zero_bs {a r p : ℝ} (ha : 2 < a) (ha' : a ≤ 4)
    (hr : |r| ≤ 1 / 2) (hp : 16 < p) :
    2 < p ∧ 2 < a ∧ a < ConeAlgebra.coneBound p (p * r) := by
  have hr2 : r ^ 2 ≤ 1 / 4 := by cega
  have hmargin : 3 / 2 ≤ 2 - (a - 2) * r ^ 2 := by nlinarith
  refine ⟨by linarith, ha, ?_⟩
  have h := ConeAlgebra.finite_amplitude_cone (c := 1) (j := r) (v := a) (p := p)
    (by linarith) (by nlinarith) (by nlinarith) ?_
  · simpa using h
  · have hmul := mul_le_mul_of_nonneg_left hmargin (show 0 ≤ p by linarith)
    nlinarith

/-- The first stock `X_R e^y Q_s / L` on the release. -/
@[expose] noncomputable def releaseP1 (d : TailData) (c : ℝ → Coeff) (XR eta y : ℝ) : ℝ :=
  XR * Real.exp y * ReleaseMoments.normalizedLag d c eta y / CoordinateAlgebra.L d.h eta

/-- Radius above which the first stock on the release exceeds `16`. -/
noncomputable def releaseRadiusThreshold (d : TailData) : ℝ :=
  16 / (Real.exp d.releaseStart * (releaseLowerConstant * d.h))

/-- Above the release radius threshold the first stock exceeds `16`. -/
theorem releaseP1_large {d : TailData} {K : ℝ} (w : ResetWitness d K) {XR eta y : ℝ}
    (hXR : releaseRadiusThreshold d < XR) (heta : eta ^ 2 ≤ 1)
    (hy : d.releaseStart ≤ y) (hy' : y ≤ tailStart d + 1 / 2) :
    16 < releaseP1 d w.coefficients XR eta y := by
  have hL := CoordinateAlgebra.L_pos d.h_pos.le d.h_lt_half heta
  have hL1 : CoordinateAlgebra.L d.h eta ≤ 1 := by
    dsimp [CoordinateAlgebra.L]
    nlinarith [mul_nonneg d.h_pos.le (sq_nonneg eta)]
  have hXR0 := (div_pos (by norm_num : (0 : ℝ) < 16)
    (mul_pos (Real.exp_pos _) (mul_pos releaseLowerConstant_pos d.h_pos))).trans hXR
  have hscale : 16 < XR * (Real.exp d.releaseStart * (releaseLowerConstant * d.h)) := by
    exact (div_lt_iff₀ (mul_pos (Real.exp_pos _) (mul_pos releaseLowerConstant_pos d.h_pos))).mp hXR
  have he := Real.exp_le_exp.mpr hy
  have hq := normalizedLag_lower w eta hy hy'
  have hprod := mul_le_mul he hq (mul_pos releaseLowerConstant_pos d.h_pos).le (Real.exp_pos y).le
  have hprod' := mul_le_mul_of_nonneg_left hprod hXR0.le
  unfold releaseP1
  apply (lt_div_iff₀ hL).mpr
  nlinarith

/-- For `λ` small the release ratio bound is below `1/2`, uniformly in `h`. -/
theorem exists_release_cone_threshold (P m : ℝ) (hP : 0 < P) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ d : TailData, d.core.P = P → d.core.m = m →
      d.core.lam < lam0 → releaseConeConstant d.core.P d.core.m * d.core.lam ^ (29 : ℕ) <
          1 / 2 := by
  have hC : 0 < releaseConeConstant P m :=
    mul_pos (add_pos earlyRatioConstant_pos lateRatioConstant_pos) (mul_pos hP (Real.exp_pos _))
  refine ⟨(1 / 2) / releaseConeConstant P m, div_pos (by norm_num) hC, ?_⟩
  intro d hdP hdm hd
  rw [hdP, hdm]
  have hp : d.core.lam ^ (29 : ℕ) ≤ d.core.lam :=
    pow_le_of_le_one d.core.lam_pos.le (by linarith [d.core.lam_lt]) (by norm_num)
  have hsmall := (lt_div_iff₀ hC).mp hd
  have h := mul_le_mul_of_nonneg_left hp hC.le
  nlinarith

end NavierStokes.TailCone
