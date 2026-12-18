/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Tail.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
public import CAS.IntegrationTactic

/-!
# Energy of the constructed outgoing tail

The energy `S(∞)` contributed by the outgoing tail after the axial pulse is bounded as in
(A.17) to (A.19) of Section A.3. The integrand is `e^y E(y, η)^2` for the constructed profile
`OutgoingTail.finalAngular`. The release primitive decreases with slope `-1` on the hold and slope
at most `-h` afterwards, so the hold suppresses the density by the factor `h^8` of (A.17). The
estimates keep the long hold: bounding the release only by its terminal slope `-h` would lose
uniformity in `h`. Together with the flattening interval and the uniform wait `30 log(1/λ)`, this
gives the bound `C (1 + log(1/λ))` times the endpoint density, with `C = tailConstant` independent
of every parameter. The last sections prove smoothness in `η`, bound the first `η` derivative,
and normalize by the pulse scale `X_p e_b^2 f^2` of (A.19).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the release bound (A.18) and the tail part of the energy in (A.19).
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open PDE.Analysis (primitive)

namespace NavierStokes.TailEnergyBounds

/-- The energy density `e^y E(y, η)^2` of the outgoing tail in logarithmic radius `y`. -/
@[expose] noncomputable def energyDensity (d : TailData) (eta y : ℝ) : ℝ :=
  Real.exp y * finalAngular d (y, eta) ^ 2

/-- The energy density is positive. -/
theorem energyDensity_pos (d : TailData) (eta y : ℝ) :
    0 < energyDensity d eta y :=
  mul_pos (Real.exp_pos _) (sq_pos_of_pos (finalAngular_pos d _))

/-- The energy density is continuous in `y`. -/
private theorem energyDensity_continuous (d : TailData) (eta : ℝ) :
    Continuous (energyDensity d eta) :=
  Real.continuous_exp.mul
    (((finalAngular_contDiff d).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2)

/-- The release primitive, the integral of the release slope from the release start. -/
@[expose] noncomputable def releasePrimitive (d : TailData) : ℝ → ℝ :=
  primitive (releaseSlope d)

/-- The release adjustment is the release primitive plus `λ t`. -/
theorem releaseAdjustment_eq (d : TailData) (t : ℝ) :
    releaseAdjustment d t = releasePrimitive d t + d.core.lam * t := by
  unfold releaseAdjustment releasePrimitive primitive
  rw [intervalIntegral.integral_add
    ((releaseSlope_contDiff d).continuous.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t)]
  simp [mul_comm]

/-- The release primitive decreases at rate at least `h`. -/
private theorem releasePrimitive_increment_le (d : TailData) {a b : ℝ} (hab : a ≤ b) :
    releasePrimitive d b ≤ releasePrimitive d a - d.h * (b - a) := by
  have hg := (releaseSlope_contDiff d).continuous
  have hi : (∫ t in a..b, releaseSlope d t) ≤ ∫ _t in a..b, -d.h :=
    intervalIntegral.integral_mono_on hab (hg.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (fun t _ ↦ (releaseSlope_bounds d t).2)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold releasePrimitive primitive
  linarith

/-- On the first ramp and the hold the release primitive is at most `1 - t`. -/
private theorem releasePrimitive_plateau_le (d : TailData) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ d.secondRampStart) :
    releasePrimitive d t ≤ 1 - t := by
  have h0 : ∀ t, 0 ≤ t → releasePrimitive d t ≤ 0 := fun t ht ↦ by
    have h := releasePrimitive_increment_le d ht
    have hz : releasePrimitive d 0 = 0 := by simp [releasePrimitive, primitive]
    rw [hz, sub_zero, zero_sub] at h
    exact h.trans (neg_nonpos.mpr (mul_nonneg d.h_pos.le ht))
  by_cases h1 : t ≤ 1
  · exact (h0 t ht).trans (sub_nonneg.mpr h1)
  · have h1' : 1 ≤ t := le_of_not_ge h1
    have hinc := primitive_increment (releaseSlope_contDiff d).continuous 1 t (-1)
      (fun v hv ↦ releaseSlope_plateau d (uIcc_of_le h1' ▸ hv).1
        ((uIcc_of_le h1' ▸ hv).2.trans ht'))
    change releasePrimitive d t = releasePrimitive d 1 + (t - 1) * (-1) at hinc
    linarith [h0 1 zero_le_one]

/-- After the hold the release primitive is at most `-longHold - h (t - secondRampStart)`. -/
theorem releasePrimitive_late_le (d : TailData) {t : ℝ}
    (ht : d.secondRampStart ≤ t) :
    releasePrimitive d t ≤ -d.longHold - d.h * (t - d.secondRampStart) := by
  have hb : 0 ≤ d.secondRampStart := by
    dsimp [TailData.secondRampStart]
    linarith [d.longHold_pos]
  have hp := releasePrimitive_plateau_le d hb le_rfl
  have hi := releasePrimitive_increment_le d ht
  have hb' : 1 - d.secondRampStart = -d.longHold := by
    dsimp [TailData.secondRampStart]
    ring
  rw [hb'] at hp
  linarith

/-- The squared release factor is bounded by a fast `e^{-2t}` term plus an `h^8 e^{-2ht}` term. -/
private theorem release_exp_bound (d : TailData) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (2 * releasePrimitive d t) ≤
      Real.exp 2 * Real.exp (-2 * t) +
        d.h ^ 8 * Real.exp 8 * Real.exp (-(2 * d.h) * t) := by
  by_cases hb : t ≤ d.secondRampStart
  · have hp := Real.exp_le_exp.mpr (show 2 * releasePrimitive d t ≤ 2 + -2 * t by
      linarith [releasePrimitive_plateau_le d ht hb])
    rw [Real.exp_add] at hp
    exact hp.trans (le_add_of_nonneg_right (by positivity))
  · -- The hold ends before logarithmic time `4/h`.
    have hsec : d.h * d.secondRampStart ≤ 4 := by
      have hi := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (one_div_pos.mpr d.h_pos)) d.h_pos.le
      have hid : d.h * (1 / d.h - 1) = 1 - d.h := by field_simp [d.h_pos.ne']
      rw [hid] at hi
      dsimp [TailData.secondRampStart, TailData.longHold]
      nlinarith [d.h_pos]
    have hp := Real.exp_le_exp.mpr (show 2 * releasePrimitive d t ≤
        (-2 * d.longHold) + 2 * (d.h * d.secondRampStart) + -(2 * d.h) * t by
      nlinarith [releasePrimitive_late_le d (le_of_not_ge hb)])
    -- The hold of length `4 log(1/h)` suppresses the squared profile by `h^8`, as in (A.17).
    have hsup : Real.exp (-2 * d.longHold) = d.h ^ 8 := by
      rw [show -2 * d.longHold = (8 : ℕ) * Real.log d.h by
        simp only [TailData.longHold, one_div, Real.log_inv]; ring,
        Real.exp_natCast_mul, Real.exp_log d.h_pos]
    rw [Real.exp_add, Real.exp_add, hsup] at hp
    have he : Real.exp (2 * (d.h * d.secondRampStart)) ≤ Real.exp 8 :=
      Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (pow_nonneg d.h_pos.le 8))
      (Real.exp_pos (-(2 * d.h) * t)).le
    exact (hp.trans hm).trans (le_add_of_nonneg_left (by positivity))

/-- Past the release start the energy density is its release-start value times the squared release
factor and the squared normalized terminal shape. -/
private theorem energyDensity_release_eq (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    energyDensity d eta y = energyDensity d eta d.releaseStart *
      Real.exp (2 * releasePrimitive d (y - d.releaseStart)) *
      (tailShape d (y - tailStart d) / (1 - d.rho)) ^ 2 := by
  have hR : d.core.holdStart ≤ d.releaseStart := by
    linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have hrad := radialAmplitude_hold d.core.dropLength_pos.le hR hy
    (P := d.core.P) (lam := d.core.lam)
  have hf : d.flattenEnd ≤ y := (releaseStart_gt_flattenEnd d).le.trans hy
  unfold energyDensity
  rw [finalAngular_uniform d eta hf,
    finalAngular_uniform_wait d eta (releaseStart_gt_flattenEnd d).le le_rfl,
    carrier, hrad, releaseAdjustment_eq]
  cas

/-- Past the release start the energy density is at most four times its release-start value times
the release envelope. -/
private theorem energyDensity_release_bound (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    energyDensity d eta y ≤ 4 * energyDensity d eta d.releaseStart *
      (Real.exp 2 * Real.exp (-2 * (y - d.releaseStart)) +
        d.h ^ 8 * Real.exp 8 * Real.exp (-(2 * d.h) * (y - d.releaseStart))) := by
  have hts : (tailShape d (y - tailStart d) / (1 - d.rho)) ^ 2 ≤ 4 := by
    have hden : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
    have hlo := div_nonneg (tailShape_pos d (y - tailStart d)).le hden.le
    have hup : tailShape d (y - tailStart d) / (1 - d.rho) ≤ 2 := by
      apply (div_le_iff₀ hden).mpr
      linarith [(tailShape_bounds d (y - tailStart d)).2, d.rho_lt_half]
    nlinarith
  rw [energyDensity_release_eq d eta hy]
  have hE := (energyDensity_pos d eta d.releaseStart).le
  have h1 := mul_le_mul_of_nonneg_left hts
    (mul_nonneg hE (Real.exp_pos (2 * releasePrimitive d (y - d.releaseStart))).le)
  have h2 := mul_le_mul_of_nonneg_left
    (release_exp_bound d (sub_nonneg.mpr hy)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hE)
  nlinarith

/-! ## The improper release integral -/

/-- The shifted exponential `e^{-a(y-R)}` is integrable on `y > R` for `a > 0`. -/
theorem integrableOn_shift_exp {a : ℝ} (ha : 0 < a) (R : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-a * (y - R))) (Ioi R) := by
  have he : (fun y : ℝ ↦ Real.exp (-a * (y - R))) =
      (fun y ↦ Real.exp (a * R) * Real.exp (-a * y)) := by
    funext y
    cas
  rw [he]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) R).const_mul _

/-- The integral of `e^{-a(y-R)}` over `y > R` is `1/a`. -/
theorem integral_shift_exp {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (∫ y in Ioi R, Real.exp (-a * (y - R))) = 1 / a := by
  simp_rw [mul_sub]
  cas using ha

/-- The release envelope `e^2 e^{-2(y-y_rel)} + h^8 e^8 e^{-2h(y-y_rel)}`. -/
noncomputable def releaseEnvelope (d : TailData) (y : ℝ) : ℝ :=
  Real.exp 2 * Real.exp (-2 * (y - d.releaseStart)) +
    d.h ^ 8 * Real.exp 8 * Real.exp (-(2 * d.h) * (y - d.releaseStart))

/-- The release envelope is integrable past the release start. -/
private theorem releaseEnvelope_integrable (d : TailData) :
    IntegrableOn (releaseEnvelope d) (Ioi d.releaseStart) :=
  ((integrableOn_shift_exp (by norm_num : (0 : ℝ) < 2) d.releaseStart).const_mul _).add
    ((integrableOn_shift_exp (mul_pos (by norm_num) d.h_pos) d.releaseStart).const_mul _)

/-- The release constant `2 (e^2 + e^8)`, which bounds the release integral (A.18) uniformly in `h`.
-/
noncomputable def releaseConstant : ℝ := 2 * (Real.exp 2 + Real.exp 8)

/-- The release constant is positive. -/
theorem releaseConstant_pos : 0 < releaseConstant := by cas

/-- The energy density is integrable past the release start. -/
private theorem energyDensity_integrable_release (d : TailData) (eta : ℝ) :
    IntegrableOn (energyDensity d eta) (Ioi d.releaseStart) := by
  have hm := (releaseEnvelope_integrable d).const_mul (4 * energyDensity d eta d.releaseStart)
  refine hm.mono' (energyDensity_continuous d eta).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (energyDensity_pos d eta y)]
  exact energyDensity_release_bound d eta hy.le

/-- The release integral is at most the release constant times the release-start density, uniformly
in `h` and `λ`. -/
private theorem integral_energyDensity_release_le (d : TailData) (eta : ℝ) :
    (∫ y in Ioi d.releaseStart, energyDensity d eta y) ≤
      releaseConstant * energyDensity d eta d.releaseStart := by
  have hI : (∫ y in Ioi d.releaseStart, releaseEnvelope d y) =
      Real.exp 2 / 2 + d.h ^ 7 * Real.exp 8 / 2 := by
    unfold releaseEnvelope
    rw [integral_add
      ((integrableOn_shift_exp (by norm_num : (0 : ℝ) < 2) d.releaseStart).const_mul _)
      ((integrableOn_shift_exp (mul_pos (by norm_num) d.h_pos) d.releaseStart).const_mul _)]
    rw [integral_const_mul, integral_const_mul,
      integral_shift_exp (by norm_num : (0 : ℝ) < 2),
      integral_shift_exp (mul_pos (by norm_num) d.h_pos)]
    field_simp [d.h_pos.ne']
  have hm := (releaseEnvelope_integrable d).const_mul (4 * energyDensity d eta d.releaseStart)
  have h := setIntegral_mono_on (energyDensity_integrable_release d eta) hm
    measurableSet_Ioi (fun y hy ↦ energyDensity_release_bound d eta hy.le)
  rw [integral_const_mul, hI] at h
  have hp : d.h ^ 7 ≤ 1 := pow_le_one₀ d.h_pos.le (by linarith [d.h_lt_half])
  have hE := (energyDensity_pos d eta d.releaseStart).le
  have he := (Real.exp_pos (8 : ℝ)).le
  have hp' := mul_le_mul_of_nonneg_right hp he
  have hp'' := mul_le_mul_of_nonneg_left hp' hE
  dsimp [releaseConstant]
  nlinarith

/-! ## Flattening and the uniform wait -/

/-- Between the pulse endpoint and the release start the energy density is at most its endpoint
value. -/
theorem energyDensity_prefix_le (d : TailData) (eta : ℝ) (heta : eta ^ 2 ≤ 1)
    {y : ℝ} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    energyDensity d eta y ≤ energyDensity d eta d.core.endpoint := by
  have hf0 : 0 ≤ flattenFactor d (y, eta) := (Real.exp_pos _).le
  have hf1 : flattenFactor d (y, eta) ≤ 1 := by
    have hlog : logShape eta ≤ Real.log 2 := Real.log_le_log (by positivity) (by nlinarith)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sigma_nonneg _) (sub_nonpos.mpr hlog))
  have hf2 : flattenFactor d (y, eta) ^ 2 ≤ 1 := by nlinarith
  have he0 := (Real.exp_pos (-2 * d.core.lam * (y - d.core.endpoint))).le
  have he1 : Real.exp (-2 * d.core.lam * (y - d.core.endpoint)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [d.core.lam_pos, sub_nonneg.mpr hy]
  have hE := (energyDensity_pos d eta d.core.endpoint).le
  have hid : energyDensity d eta y = energyDensity d eta d.core.endpoint *
      Real.exp (-2 * d.core.lam * (y - d.core.endpoint)) * flattenFactor d (y, eta) ^ 2 := by
    -- On the post-pulse hold the core density decays like `e^{-2λ(y - y_end)}`.
    have hcore : Real.exp y * angular d.core.P d.core.dropLength d.core.lam (y, eta) ^ 2 =
        energyDensity d eta d.core.endpoint *
          Real.exp (-2 * d.core.lam * (y - d.core.endpoint)) := by
      have hr := radialAmplitude_hold d.core.dropLength_pos.le (coreEndpoint_ge_hold d) hy
        (P := d.core.P) (lam := d.core.lam)
      unfold energyDensity
      rw [finalAngular_before d eta le_rfl]
      simp only [angular]
      rw [hr]
      cas
    change Real.exp y * finalAngular d (y, eta) ^ 2 = _
    rw [finalAngular_before_release d eta hy']
    dsimp only [flattened]
    rw [mul_pow, ← mul_assoc, hcore]
  rw [hid]
  calc
    _ ≤
        energyDensity d eta d.core.endpoint *
        Real.exp (-2 * d.core.lam * (y - d.core.endpoint)) := by
      nlinarith [mul_nonneg hE he0]
    _ ≤ energyDensity d eta d.core.endpoint := by nlinarith

/-- The pulse endpoint precedes the release start. -/
theorem endpoint_le_releaseStart (d : TailData) : d.core.endpoint ≤ d.releaseStart :=
  (flattenEnd_gt_core d).le.trans (releaseStart_gt_flattenEnd d).le

/-- The energy density is integrable past the pulse endpoint. -/
theorem energyDensity_integrable_postPulse (d : TailData) (eta : ℝ) :
    IntegrableOn (energyDensity d eta) (Ioi d.core.endpoint) := by
  rw [← Ioc_union_Ioi_eq_Ioi (endpoint_le_releaseStart d)]
  exact integrableOn_union.mpr
    ⟨(energyDensity_continuous d eta).integrableOn_Ioc, energyDensity_integrable_release d eta⟩

/-- The post-pulse energy, the integral of the energy density past the pulse endpoint. -/
@[expose] noncomputable def postPulseEnergy (d : TailData) (eta : ℝ) : ℝ :=
  ∫ y in Ioi d.core.endpoint, energyDensity d eta y

/-- The post-pulse energy is nonnegative. -/
theorem postPulseEnergy_nonneg (d : TailData) (eta : ℝ) : 0 ≤ postPulseEnergy d eta :=
  integral_nonneg (fun y ↦ (energyDensity_pos d eta y).le)

/-- The post-pulse energy splits at any point past the pulse endpoint. -/
private theorem postPulseEnergy_split (d : TailData) (eta : ℝ) {a : ℝ}
    (ha : d.core.endpoint ≤ a) :
    postPulseEnergy d eta = (∫ y in d.core.endpoint..a, energyDensity d eta y) +
      ∫ y in Ioi a, energyDensity d eta y := by
  have hdis : Disjoint (Ioc d.core.endpoint a) (Ioi a) := by norm_num
  have hint := (energyDensity_integrable_postPulse d eta).mono_set
    (show Ioi a ⊆ Ioi d.core.endpoint from fun y hy ↦ lt_of_le_of_lt ha hy)
  rw [postPulseEnergy, ← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union hdis measurableSet_Ioi (energyDensity_continuous d eta).integrableOn_Ioc hint,
    intervalIntegral.integral_of_le ha]

/-- The post-pulse energy is at most the length up to the release start plus the release constant,
times the endpoint density. -/
theorem postPulseEnergy_le_length (d : TailData) (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    postPulseEnergy d eta ≤
      (d.releaseStart - d.core.endpoint + releaseConstant) *
          energyDensity d eta d.core.endpoint := by
  have hle := endpoint_le_releaseStart d
  have hp := intervalIntegral.integral_mono_on (μ := volume) hle
    ((energyDensity_continuous d eta).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
    (fun y hy ↦ energyDensity_prefix_le d eta heta hy.1 hy.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hp
  have hr := integral_energyDensity_release_le d eta
  have hR := mul_le_mul_of_nonneg_left (energyDensity_prefix_le d eta heta hle le_rfl)
    releaseConstant_pos.le
  rw [postPulseEnergy_split d eta hle]
  nlinarith

/-- The tail constant `flattenLength + 30 + releaseConstant`, which absorbs the uniform wait
`30 log(1/λ)`. -/
noncomputable def tailConstant : ℝ := flattenLength + 30 + releaseConstant

/-- The tail constant is positive. -/
theorem tailConstant_pos : 0 < tailConstant := by
  unfold tailConstant
  linarith [flattenLength_pos, releaseConstant_pos]

/-! ## Parameter regularity and derivative bounds -/

/-- The energy density is jointly smooth in `(η, y)`. -/
private theorem energyDensity_contDiff (d : TailData) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ energyDensity d p.1 p.2) :=
  contDiff_snd.exp.mul
    (((finalAngular_contDiff d).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)

/-- Past the flattening end the energy density does not depend on `η`, so the post-pulse energy is a
compact integral plus an `η`-independent tail. -/
private theorem postPulseEnergy_split_flattenEnd (d : TailData) (eta : ℝ) :
    postPulseEnergy d eta =
      (∫ y in d.core.endpoint..d.flattenEnd, energyDensity d eta y) +
        ∫ y in Ioi d.flattenEnd, energyDensity d 0 y := by
  rw [postPulseEnergy_split d eta (flattenEnd_gt_core d).le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold energyDensity
  rw [finalAngular_eta_independent d eta 0 hy.le]

/-- The post-pulse energy is smooth in `η`. -/
theorem postPulseEnergy_contDiff (d : TailData) : ContDiff ℝ ∞ (postPulseEnergy d) := by
  rw [funext (postPulseEnergy_split_flattenEnd d)]
  exact (PDE.Analysis.contDiff_intervalIntegral (energyDensity_contDiff d) _ _).add contDiff_const

/-- The logarithmic `η` derivative `-4 (1 - σ) η / (1 + η^2)` of the energy density. -/
noncomputable def etaCoefficient (d : TailData) (eta y : ℝ) : ℝ :=
  -(4 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * eta / (1 + eta ^ 2))

/-- The `η` derivative of the tail profile through the flattening factor. -/
theorem finalAngular_hasDerivAt_eta (d : TailData) (eta y : ℝ) :
    HasDerivAt (fun q ↦ finalAngular d (y, q))
      (-(2 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * eta / (1 + eta ^ 2)) *
        finalAngular d (y, eta)) eta := by
  dsimp only [finalAngular, flattened, angular, shape, flattenFactor, logShape]
  cas

/-- The `η` derivative of the post-pulse energy is an integral over the flattening interval only,
by differentiation under the integral sign. -/
theorem postPulseEnergy_hasDerivAt (d : TailData) (eta : ℝ) :
    HasDerivAt (postPulseEnergy d)
      (∫ y in d.core.endpoint..d.flattenEnd,
        etaCoefficient d eta y * energyDensity d eta y) eta := by
  have hq : ∀ q t, HasDerivAt (fun q ↦ energyDensity d q t)
      (etaCoefficient d q t * energyDensity d q t) q := fun q t ↦ by
    convert! ((finalAngular_hasDerivAt_eta d q t).pow 2).const_mul (Real.exp t) using 1
    dsimp [etaCoefficient, energyDensity]
    ring
  have hH : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ energyDensity d p.1 p.2) :=
    (energyDensity_contDiff d).of_le (by simp)
  rw [funext (postPulseEnergy_split_flattenEnd d)]
  apply HasDerivAt.add_const
  convert (PDE.Analysis.hasFDerivAt_intervalIntegral_of_contDiff hH
    d.core.endpoint d.flattenEnd eta).hasDerivAt using 1
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((((hH.continuous_fderiv one_ne_zero).clm_comp continuous_const).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  have hd := ((hH.differentiable one_ne_zero) (eta, y)).hasFDerivAt.comp eta
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) eta y)
  exact (hq eta y).unique hd.hasDerivAt

/-- The first `η` derivative of the post-pulse energy is at most `2 · flattenLength` times the
endpoint density, since the density depends on `η` only on the flattening interval. -/
theorem abs_deriv_postPulseEnergy_le (d : TailData) (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    |deriv (postPulseEnergy d) eta| ≤
      2 * flattenLength * energyDensity d eta d.core.endpoint := by
  rw [(postPulseEnergy_hasDerivAt d eta).deriv]
  have hbound : ∀ y ∈ uIoc d.core.endpoint d.flattenEnd,
      ‖etaCoefficient d eta y * energyDensity d eta y‖ ≤
        2 * energyDensity d eta d.core.endpoint := by
    intro y hy
    -- The logarithmic coefficient is bounded by two.
    have hc : |etaCoefficient d eta y| ≤ 2 := by
      have hs1 := sigma_le_one ((y - d.core.endpoint) / flattenLength)
      have hp : 0 < 1 + eta ^ 2 := by positivity
      have h2 : 2 * |eta| ≤ 1 + eta ^ 2 := by
        nlinarith [sq_nonneg (|eta| - 1), sq_abs eta]
      have hprod : 4 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * |eta| ≤
          4 * |eta| := by
        nlinarith [abs_nonneg eta, sigma_nonneg ((y - d.core.endpoint) / flattenLength)]
      dsimp [etaCoefficient]
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr (by linarith)
    have hy' := uIoc_of_le (flattenEnd_gt_core d).le ▸ hy
    have hE := energyDensity_prefix_le d eta heta hy'.1.le
      (hy'.2.trans (releaseStart_gt_flattenEnd d).le)
    have hb : |etaCoefficient d eta y * energyDensity d eta y| ≤ 2 * energyDensity d eta y := by
      rw [abs_mul, abs_of_pos (energyDensity_pos d eta y)]
      exact mul_le_mul_of_nonneg_right hc (energyDensity_pos d eta y).le
    simpa only [Real.norm_eq_abs] using hb.trans
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (flattenEnd_gt_core d).le)] at h
  have hlen : d.flattenEnd - d.core.endpoint = flattenLength := by
    dsimp [TailData.flattenEnd]
    ring
  rw [hlen] at h
  nlinarith

/-! ## Relation to the pulse normalization -/

/-- The endpoint density is at most the pulse scale `X_p e_b^2 f^2`. -/
theorem energyDensity_endpoint_le (d : TailData) (eta : ℝ) :
    energyDensity d eta d.core.endpoint ≤
      Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 := by
  have heq : energyDensity d eta d.core.endpoint = (Real.exp d.core.pulseStart *
      pulseAmplitude d.core ^ 2 * shape eta ^ 2) * Real.exp (-26) := by
    unfold energyDensity
    rw [finalAngular_before d eta le_rfl, angular_pulse d.core eta d.core.pulseStart_lt_endpoint.le]
    have he : Real.exp d.core.endpoint *
        Real.exp (-((1 / 2 + d.core.lam) * (d.core.endpoint - d.core.pulseStart))) ^ 2 =
        Real.exp d.core.pulseStart * Real.exp (-26) := by
      simp only [pow_two, ← Real.exp_add]
      congr 1
      unfold OutgoingSchedule.Parameters.endpoint OutgoingSchedule.Parameters.pulseLength
      cas using d.core.lam_pos
    cas using he
  rw [heq]
  have he : Real.exp (-26 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hp : 0 ≤ Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 := by
    positivity
  nlinarith

/-- After normalization by the pulse scale, `λ` times the post-pulse energy is at most
`tailConstant λ (1 + log(1/λ))`. -/
theorem normalized_postPulseEnergy_le (d : TailData) (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    d.core.lam * postPulseEnergy d eta /
      (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) ≤
      tailConstant * d.core.lam * (1 + Real.log (1 / d.core.lam)) := by
  have hpos : 0 < Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 :=
    mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core)))
      (sq_pos_of_pos (shape_pos eta))
  apply (div_le_iff₀ hpos).mpr
  have hlog : 0 ≤ Real.log (1 / d.core.lam) := by
    have := d.uniformWait_pos
    dsimp [TailData.uniformWait] at this
    linarith
  -- The constant absorbs the uniform wait `30 log(1/λ)`.
  have hc : d.releaseStart - d.core.endpoint + releaseConstant ≤
      tailConstant * (1 + Real.log (1 / d.core.lam)) := by
    dsimp [TailData.releaseStart, TailData.flattenEnd, TailData.uniformWait, tailConstant]
    nlinarith [mul_nonneg (add_nonneg flattenLength_pos.le releaseConstant_pos.le) hlog]
  have hbase := ((postPulseEnergy_le_length d eta heta).trans
    (mul_le_mul_of_nonneg_right hc (energyDensity_pos d eta d.core.endpoint).le)).trans
    (mul_le_mul_of_nonneg_left (energyDensity_endpoint_le d eta)
      (mul_nonneg tailConstant_pos.le (by linarith)))
  have h := mul_le_mul_of_nonneg_left hbase d.core.lam_pos.le
  nlinarith

/-! ## Differentiating the fully normalized quotient -/

/-- The normalized post-pulse energy `λ S_tail / (X_p e_b^2 f^2)` that enters (A.19). -/
@[expose] noncomputable def normalizedPostPulseEnergy (d : TailData) (eta : ℝ) : ℝ :=
  d.core.lam * postPulseEnergy d eta /
    (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)

/-- The normalized post-pulse energy with the shape factor `f^2 = (1 + η^2)^{-2}` cleared. -/
private theorem normalizedPostPulseEnergy_eq (d : TailData) (eta : ℝ) :
    normalizedPostPulseEnergy d eta =
      (d.core.lam / (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) *
        postPulseEnergy d eta * (1 + eta ^ 2) ^ 2 := by
  simp only [normalizedPostPulseEnergy, shape]
  field_simp

/-- The normalized post-pulse energy is smooth in `η`. -/
theorem normalizedPostPulseEnergy_contDiff (d : TailData) :
    ContDiff ℝ ∞ (normalizedPostPulseEnergy d) := by
  have he : normalizedPostPulseEnergy d = (fun eta ↦
      (d.core.lam / (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) *
        postPulseEnergy d eta * (1 + eta ^ 2) ^ 2) :=
    funext (normalizedPostPulseEnergy_eq d)
  rw [he]
  exact (contDiff_const.mul (postPulseEnergy_contDiff d)).mul
    ((contDiff_const.add (contDiff_id.pow 2)).pow 2)

/-- The derivative of the normalized post-pulse energy, shape factor included, obeys the bound of
the normalized energy up to a fixed multiple. -/
theorem abs_deriv_normalizedPostPulseEnergy_le (d : TailData) (eta : ℝ)
    (heta : eta ^ 2 ≤ 1) :
    |deriv (normalizedPostPulseEnergy d) eta| ≤
      (2 * flattenLength + 4 * tailConstant) * d.core.lam *
        (1 + Real.log (1 / d.core.lam)) := by
  have hden : 0 < Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 :=
    mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core)))
      (sq_pos_of_pos (shape_pos eta))
  have hEd : d.core.lam * |deriv (postPulseEnergy d) eta| /
      (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) ≤
      2 * flattenLength * d.core.lam := by
    apply (div_le_iff₀ hden).mpr
    have hbase := (abs_deriv_postPulseEnergy_le d eta heta).trans
      (mul_le_mul_of_nonneg_left (energyDensity_endpoint_le d eta)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) flattenLength_pos.le))
    have h := mul_le_mul_of_nonneg_left hbase d.core.lam_pos.le
    nlinarith
  -- The derivative of the quotient includes the derivative of the shape factor.
  have hD : HasDerivAt (normalizedPostPulseEnergy d)
      (d.core.lam * deriv (postPulseEnergy d) eta /
          (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) +
        (4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta) eta := by
    have hE := ((postPulseEnergy_contDiff d).differentiable (by simp) eta).hasDerivAt
    have hp : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2) ^ 2) (4 * eta * (1 + eta ^ 2)) eta := by
      cas
    have hd := (hE.const_mul
      (d.core.lam / (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2))).fun_mul hp
    have he : normalizedPostPulseEnergy d = (fun eta ↦
        (d.core.lam / (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) *
          postPulseEnergy d eta * (1 + eta ^ 2) ^ 2) :=
      funext (normalizedPostPulseEnergy_eq d)
    rw [he]
    convert! hd using 1
    simp only [shape]
    field_simp [(pulseAmplitude_pos d.core).ne']
  have hp : 0 < 1 + eta ^ 2 := by positivity
  have habs : |eta| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (eta + 1), sq_nonneg (eta - 1)]
  have hcoef : |4 * eta / (1 + eta ^ 2)| ≤ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    nlinarith [sq_nonneg eta]
  have hE0 : 0 ≤ normalizedPostPulseEnergy d eta :=
    div_nonneg (mul_nonneg d.core.lam_pos.le (postPulseEnergy_nonneg d eta)) (by positivity)
  have hE := normalized_postPulseEnergy_le d eta heta
  change normalizedPostPulseEnergy d eta ≤ _ at hE
  have hfirst :
      |d.core.lam * deriv (postPulseEnergy d) eta /
        (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)| ≤
        2 * flattenLength * d.core.lam := by
    simpa only [abs_div, abs_mul, abs_of_pos d.core.lam_pos, abs_of_pos hden] using hEd
  have hsecond : |(4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta| ≤
      4 * (tailConstant * d.core.lam * (1 + Real.log (1 / d.core.lam))) := by
    rw [abs_mul, abs_of_nonneg hE0]
    exact (mul_le_mul_of_nonneg_right hcoef hE0).trans
      (mul_le_mul_of_nonneg_left hE (by norm_num))
  have hlog : 1 ≤ 1 + Real.log (1 / d.core.lam) := by
    have := d.uniformWait_pos
    dsimp [TailData.uniformWait] at this
    linarith
  have hpad := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) flattenLength_pos.le) d.core.lam_pos.le)
  rw [hD.deriv]
  calc
    _ ≤ |d.core.lam * deriv (postPulseEnergy d) eta /
          (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)| +
        |(4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta| := abs_add_le _ _
    _ ≤ 2 * flattenLength * d.core.lam +
        4 * (tailConstant * d.core.lam * (1 + Real.log (1 / d.core.lam))) :=
      add_le_add hfirst hsecond
    _ ≤ _ := by nlinarith

end NavierStokes.TailEnergyBounds
