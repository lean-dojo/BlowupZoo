/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PDE.Analysis.Evolution.ODE.Linear.Scalar

public import NavierStokes.Profiles.Uniform.AngularReset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Angular history through the release and terminal tail

Appendix A of the paper follows the angular moment `I` through the
exterior transition. There `I` is independent of the angle, the lag
`Qs = -1 + (1 - h) I / (XH)` solves the linear equation from (4.16), and on
the terminal interval it is given by (A.16) and vanishes at the endpoint.
Beyond the tail `I = XH/(1 - h)` and `∫ (H - Hpow) dX = 0`. These
statements are proved in the logarithmic variable `y = log X`. The corrected angular
field has the initial moment required by the release controller, and matching
derivatives and initial values identifies its history with each constructed
lag solution on the release, hold and tail intervals. The terminal identity
then gives the vanishing renormalized angular moment, first in `y` and then in
`X` by the change of variables `X = e^y`.

## Main definitions

* `correctedWeight`, `releaseWeight`, `powerWeight`: the `X H` densities in `y`.
* `history`: the angular moment history.
* `normalizedLag`: the normalized lag `Qs` of the history.

## Main results

* `history_release`, `history_hold`, `history_tail`: the history on each interval.
* `normalizedLag_release`, `normalizedLag_hold`, `normalizedLag_tail`: the lag
  on each interval.
* `renormalized_angular_moment`: `∫ (H - Hpow) dX = 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the angular moment through the exterior transition, equation (A.16) and
  `∫ (H - Hpow) dX = 0`.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.ReleaseMoments

/-- The integrand `e^(3y/2)` times the corrected angular profile, the `X H` density in
`y = log X`. -/
@[expose] noncomputable def correctedWeight (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  Real.exp (3 * y / 2) * correctedAngular d c (y, eta)

/-- The angular moment history: the initial pulse moment `(5/8) P shape η` plus the primitive of the
corrected weight. -/
noncomputable def history (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta + primitive (correctedWeight d c eta) y

/-- The weight `e^(3y/2)` times the final angular profile on the axis, the `X H` of the release. -/
@[expose] noncomputable def releaseWeight (d : TailData) (y : ℝ) : ℝ :=
  Real.exp (3 * y / 2) * finalAngular d (y, 0)

private theorem releaseWeight_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseWeight d) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((finalAngular_contDiff d).comp (contDiff_id.prodMk contDiff_const))

private theorem correctedWeight_contDiff (d : TailData) (c : ℝ → Coeff)
    (hc : ContDiff ℝ ∞ c) (eta : ℝ) : ContDiff ℝ ∞ (correctedWeight d c eta) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((correctedAngular_contDiff d c hc).comp (contDiff_id.prodMk contDiff_const))

/-- From the release start on, the corrected angular profile is the final one on the axis. -/
theorem corrected_eq_release (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) : correctedAngular d c (y, eta) = finalAngular d (y, 0) := by
  have hout : y ∉ Ioo (d.releaseStart - 4) d.releaseStart := by grind
  rw [correctedAngular_unchanged d c eta hout]
  exact finalAngular_eta_independent d eta 0 ((releaseStart_gt_flattenEnd d).le.trans hy)

private theorem correctedWeight_eq_release (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) : correctedWeight d c eta y = releaseWeight d y := by
  unfold correctedWeight releaseWeight
  rw [corrected_eq_release d c eta hy]

/-- For `y ≤ 0` the corrected weight is the ideal pulse weight `P shape η e^(8y/5)`. -/
theorem correctedWeight_ideal (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : y ≤ 0) : correctedWeight d c eta y =
      (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * y) := by
  have hout : y ∉ Ioo (d.releaseStart - 4) d.releaseStart := by
    intro hw
    linarith [flattenEnd_pos d, last_four_after_flatten d, hw.1]
  unfold correctedWeight
  rw [correctedAngular_unchanged d c eta hout]
  exact full_weight_ideal d eta hy

/-- The moment `(1 + q) XH / (1 - h)` determined by a lag `q`. -/
noncomputable def momentCandidate (d : TailData) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 + q y) * releaseWeight d y / (1 - d.h)

/-- The lag equation turns the candidate into a primitive of the release weight, whose
logarithmic derivative is `1 + profileSlope`. This gives the uniqueness in
`history_eq_candidate`. -/
private theorem momentCandidate_hasDerivAt (d : TailData) (q : ℝ → ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y)
    (hq : HasDerivAt q (-profileSlope d y - d.h - (1 + profileSlope d y) * q y) y) :
    HasDerivAt (momentCandidate d q) (releaseWeight d y) y := by
  have hw : HasDerivAt (releaseWeight d) (releaseWeight d y * (1 + profileSlope d y)) y := by
    have hp := (((hasDerivAt_id y).const_mul 3).div_const 2).exp.mul
      (finalAngular_hasDerivAt_on_release d 0 hy)
    convert! hp using 1
    dsimp [releaseWeight]
    ring
  have hp := ((hq.const_add 1).mul hw).div_const (1 - d.h)
  convert! hp using 1
  field_simp [d.one_sub_h_pos.ne'] ; ring

private theorem profileSlope_before_tail (d : TailData) {y : ℝ} (hy : y ≤ tailStart d) :
    profileSlope d y = releaseSlope d (y - d.releaseStart) := by
  have h : tailShapeDeriv d (y - tailStart d) = 0 := by
    rw [tailShapeDeriv, sigma_deriv_zero_left (by linarith : (y - tailStart d - 1) / 2 < 0),
      mul_zero]
  simp [profileSlope, h]

/-- The tail lag vanishes from `t = 3` on, as the solution (A.16) does after the endpoint. -/
private theorem tailLag_zero_late (d : TailData) {t : ℝ} (ht : 3 ≤ t) : tailLag d t = 0 := by
  have hz {u : ℝ} (hu : 3 ≤ u) : tailShapeDeriv d u = 0 := by
    have hm : IsLocalMax (tailShape d) u := by
      filter_upwards [] with v
      rw [tailShape_late d hu]
      exact (tailShape_bounds d v).2
    exact hm.hasDerivAt_eq_zero (tailShape_hasDerivAt d u)
  have hp := primitive_increment (g := weightedTailDerivative d)
    (weightedTailDerivative_contDiff d).continuous 3 t 0 (by
      intro u hu
      simp [weightedTailDerivative, hz (uIcc_of_le ht ▸ hu).1])
  have he : primitive (weightedTailDerivative d) t = primitive (weightedTailDerivative d) 3 := by
    linarith
  simp [tailLag, tailNumerator, he]

/-- The normalized lag `Qs = (1 - h) I / (XH) - 1` of the history. -/
@[expose] noncomputable def normalizedLag (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  (1 - d.h) * history d c eta y / releaseWeight d y - 1

/-- The power-law weight `c e^((1 - h) y)` of the exterior. -/
noncomputable def powerWeight (d : TailData) (y : ℝ) : ℝ :=
  powerConstant d * Real.exp ((1 - d.h) * y)

/-- The exterior power profile times `e^(3y/2)` is the power weight. -/
private theorem weighted_power (d : TailData) (y : ℝ) :
    Real.exp (3 * y / 2) * (powerConstant d * Real.exp (-(1 / 2 + d.h) * y)) = powerWeight d y := by
  cas

/-- Beyond the tail end the release weight is the power weight. -/
private theorem releaseWeight_eq_power (d : TailData) {y : ℝ} (hy : tailEnd d ≤ y) :
    releaseWeight d y = powerWeight d y := by
  unfold releaseWeight
  rw [finalAngular_eventual_power d 0 hy]
  exact weighted_power d y

/-- Beyond the tail end the corrected weight is the power weight. -/
private theorem correctedWeight_eq_power (d : TailData) (c : ℝ → Coeff) (eta : ℝ)
    {y : ℝ} (hy : tailEnd d ≤ y) : correctedWeight d c eta y = powerWeight d y := by
  have hR : d.releaseStart ≤ y := by
    have ht := tailStart_gt_release d
    dsimp [tailEnd] at hy
    linarith
  rw [correctedWeight_eq_release d c eta hR, releaseWeight_eq_power d hy]

/-- The tail end is positive. -/
private theorem tailEnd_pos (d : TailData) : 0 < tailEnd d := by
  have hR : 0 < d.releaseStart := (flattenEnd_pos d).trans (releaseStart_gt_flattenEnd d)
  have ht := tailStart_gt_release d
  dsimp [tailEnd]
  linarith

private theorem powerWeight_integrable (d : TailData) (y : ℝ) :
    IntegrableOn (powerWeight d) (Iic y) :=
  (integrableOn_exp_mul_Iic d.one_sub_h_pos y).const_mul (powerConstant d)

/-- The angular profile `H(X, η)` in the radial variable `X`. -/
@[expose] noncomputable def radialH (d : TailData) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  Real.sqrt (2 * X) * correctedAngular d c (Real.log X, eta)

/-- The exterior power profile `Hpow(X)`. -/
@[expose] noncomputable def radialPowerH (d : TailData) (X : ℝ) : ℝ :=
  Real.sqrt (2 * X) * (powerConstant d * X ^ (-(1 / 2 + d.h)))

/-- The Jacobian identity `e^y √(2 e^y) = √2 e^(3y/2)`. -/
theorem exponential_radial_weight (y : ℝ) :
    Real.exp y * Real.sqrt (2 * Real.exp y) = Real.sqrt 2 * Real.exp (3 * y / 2) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_half]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Change of variables `X = e^y` for the angular profile. -/
private theorem radialH_comp_exp (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    |Real.exp y| • radialH d c eta (Real.exp y) = Real.sqrt 2 * correctedWeight d c eta y := by
  rw [abs_of_pos (Real.exp_pos y), smul_eq_mul]
  unfold radialH correctedWeight
  rw [Real.log_exp, ← mul_assoc, exponential_radial_weight]
  ring

private theorem radial_difference_comp_exp (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    |Real.exp y| • (radialH d c eta (Real.exp y) - radialPowerH d (Real.exp y)) =
      Real.sqrt 2 * (correctedWeight d c eta y - powerWeight d y) := by
  have hp : |Real.exp y| • radialPowerH d (Real.exp y) = Real.sqrt 2 * powerWeight d y := by
    rw [abs_of_pos (Real.exp_pos y), smul_eq_mul]
    unfold radialPowerH
    rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, ← mul_assoc,
      exponential_radial_weight]
    have he : Real.exp (y * (-(1 / 2 + d.h))) = Real.exp (-(1 / 2 + d.h) * y) := by grind
    rw [he, mul_assoc, weighted_power]
  rw [smul_sub, radialH_comp_exp, hp, mul_sub]

namespace ResetWitness

variable {d : TailData} {K : ℝ} (w : UniformAngularReset.ResetWitness d K)

/-- The corrected weight is integrable on `(-∞, y]`. -/
private theorem history_integrable (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (correctedWeight d w.coefficients eta) (Iic y) :=
  (history_from_ideal_prefix d eta _
    (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous
    (fun _ ht ↦ correctedWeight_ideal d w.coefficients eta ht) hy).1

/-- The history is the integral of the corrected weight from `-∞`. -/
theorem history_eq_integral (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    history d w.coefficients eta y = ∫ t in Iic y, correctedWeight d w.coefficients eta t :=
  (history_from_ideal_prefix d eta _
    (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous
    (fun _ ht ↦ correctedWeight_ideal d w.coefficients eta ht) hy).2.symm

/-- At the release start the history is `XH / (1 - λ)`. -/
private theorem history_at_release (eta : ℝ) :
    history d w.coefficients eta d.releaseStart =
        releaseWeight d d.releaseStart / (1 - d.core.lam) := by
  change correctedHistory d w.coefficients eta = _
  rw [w.exact_endpoint eta]
  unfold releaseWeight baseWeight
  rw [finalAngular_uniform_wait d 0 (releaseStart_gt_flattenEnd d).le le_rfl]
  field_simp [show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]]

private theorem history_hasDerivAt_release (eta : ℝ) {y : ℝ} (hy : d.releaseStart ≤ y) :
    HasDerivAt (history d w.coefficients eta) (releaseWeight d y) y := by
  rw [← correctedWeight_eq_release d w.coefficients eta hy]
  exact (hasDerivAt_primitive
    (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous y).const_add _

/-- From the release start on, the history does not depend on the angle, so its angular
derivative vanishes. -/
theorem history_deriv_eta_zero {y : ℝ} (hy : d.releaseStart ≤ y) (eta : ℝ) :
    deriv (fun p ↦ history d w.coefficients p y) eta = 0 := by
  have hI (p : ℝ) : history d w.coefficients p y = history d w.coefficients 0 y := by
    have hi (q : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ ht ↦ history_hasDerivAt_release w q ((uIcc_of_le hy ▸ ht).1))
      ((releaseWeight_contDiff d).continuous.intervalIntegrable d.releaseStart y)
    have hp := hi p
    have h0 := hi 0
    rw [history_at_release w p] at hp
    rw [history_at_release w 0] at h0
    linarith
  rw [funext hI, deriv_const]

/-- A lag solving the lag equation on `[a, y]` and matching the history at `a` matches it at `y`. -/
private theorem history_eq_candidate (eta : ℝ) (q : ℝ → ℝ) {a y : ℝ}
    (ha : d.releaseStart ≤ a) (hay : a ≤ y)
    (hq : ∀ t ∈ Icc a y,
      HasDerivAt q (-profileSlope d t - d.h - (1 + profileSlope d t) * q t) t)
    (hinit : history d w.coefficients eta a = momentCandidate d q a) :
    history d w.coefficients eta y = momentCandidate d q y := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ history_hasDerivAt_release w eta (ha.trans (uIcc_of_le hay ▸ ht).1))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable a y)
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ momentCandidate_hasDerivAt d q (ha.trans (uIcc_of_le hay ▸ ht).1)
      (hq t (uIcc_of_le hay ▸ ht)))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable a y)
  rw [hinit] at hi
  linarith

/-- On the release interval the history is the candidate of the release lag. -/
private theorem history_release (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) (hy' : y ≤ d.releaseStart + d.rampEnd) :
    history d w.coefficients eta y =
      momentCandidate d (fun t ↦ releaseLag d (t - d.releaseStart)) y := by
  apply history_eq_candidate w eta _ le_rfl hy
  · intro t ht
    have hr : HasDerivAt (releaseLag d) (-releaseSlope d (t - d.releaseStart) - d.h -
        (1 + releaseSlope d (t - d.releaseStart)) * releaseLag d (t - d.releaseStart))
        (t - d.releaseStart) :=
      PDE.Analysis.Evolution.hasDerivAt_scalarLinearSolution (releaseRate_contDiff d).continuous
        (releaseSource_contDiff d).continuous 0 (initialLag d) _
    have hd := hr.comp t ((hasDerivAt_id t).sub_const d.releaseStart)
    have ht' : t ≤ tailStart d := by dsimp [tailStart]; linarith [ht.2, decayHold_pos d]
    simpa only [profileSlope_before_tail d ht', Function.comp_def, id_eq, mul_one] using hd
  · rw [history_at_release w eta]
    unfold momentCandidate
    dsimp only
    rw [sub_self, releaseLag_initial]
    unfold initialLag
    field_simp [d.one_sub_h_pos.ne', show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]] ; ring

/-- On the hold interval the history is the candidate of the hold lag. -/
private theorem history_hold (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart + d.rampEnd ≤ y) (hy' : y ≤ tailStart d) :
    history d w.coefficients eta y =
      momentCandidate d (fun t ↦ holdLag d (t - (d.releaseStart + d.rampEnd))) y := by
  apply history_eq_candidate w eta _ (by linarith [d.rampEnd_pos]) hy
  · intro t ht
    have hp : profileSlope d t = -d.h := by
      rw [profileSlope_before_tail d (ht.2.trans hy')]
      exact releaseSlope_late d (by linarith [ht.1])
    have hh := (holdLag_hasDerivAt d (t - (d.releaseStart + d.rampEnd))).comp t
      ((hasDerivAt_id t).sub_const (d.releaseStart + d.rampEnd))
    convert! hh using 1
    rw [hp]
    ring
  · rw [history_release w eta (by linarith [d.rampEnd_pos]) le_rfl]
    unfold momentCandidate
    dsimp only
    rw [sub_self, (holdLag_matches d).1]
    congr 2
    congr 1
    ring_nf

/-- On the tail interval the history is the candidate of the tail lag. -/
private theorem history_tail (eta : ℝ) {y : ℝ} (hy : tailStart d ≤ y) :
    history d w.coefficients eta y =
      momentCandidate d (fun t ↦ tailLag d (t - tailStart d)) y := by
  apply history_eq_candidate w eta _ (tailStart_gt_release d).le hy
  · intro t ht
    have hh := (tailLag_hasDerivAt d (t - tailStart d)).comp t
      ((hasDerivAt_id t).sub_const (tailStart d))
    convert! hh using 1
    rw [profileSlope_tail d ht.1]
    unfold tailRate tailLogSlope
    ring
  · rw [history_hold w eta (by dsimp [tailStart]; linarith [decayHold_pos d]) le_rfl]
    unfold momentCandidate
    dsimp only
    have he : tailStart d - (d.releaseStart + d.rampEnd) = decayHold d := by
      dsimp [tailStart]
      ring
    rw [he, sub_self, (holdLag_matches d).2]

/-- The normalized lag of a history given by a candidate is the candidate lag. -/
private theorem normalizedLag_eq_of_history (eta : ℝ) (q : ℝ → ℝ) (y : ℝ)
    (heq : history d w.coefficients eta y = momentCandidate d q y) :
    normalizedLag d w.coefficients eta y = q y := by
  unfold normalizedLag
  rw [heq]
  unfold momentCandidate
  have hw : releaseWeight d y ≠ 0 := (mul_pos (Real.exp_pos _) (finalAngular_pos d _)).ne'
  field_simp [hw, d.one_sub_h_pos.ne'] ; ring

/-- On the release `[releaseStart, releaseStart + rampEnd]`, the normalized lag is the release
lag. -/
theorem normalizedLag_release (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) (hy' : y ≤ d.releaseStart + d.rampEnd) :
    normalizedLag d w.coefficients eta y = releaseLag d (y - d.releaseStart) :=
  normalizedLag_eq_of_history w eta _ y (history_release w eta hy hy')

/-- On the hold `[releaseStart + rampEnd, tailStart]`, the normalized lag is the hold lag. -/
theorem normalizedLag_hold (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart + d.rampEnd ≤ y) (hy' : y ≤ tailStart d) :
    normalizedLag d w.coefficients eta y = holdLag d (y - (d.releaseStart + d.rampEnd)) :=
  normalizedLag_eq_of_history w eta _ y (history_hold w eta hy hy')

/-- From `tailStart` on, the normalized lag is the terminal lag. -/
theorem normalizedLag_tail (eta : ℝ) {y : ℝ} (hy : tailStart d ≤ y) :
    normalizedLag d w.coefficients eta y = tailLag d (y - tailStart d) :=
  normalizedLag_eq_of_history w eta _ y (history_tail w eta hy)

/-- The angular profile is integrable on `(0, e^y]`. -/
theorem radial_history_integrable (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (radialH d w.coefficients eta) (Ioc 0 (Real.exp y)) := by
  rw [← Real.image_exp_Iic]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iic
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn _).mpr
  simp_rw [radialH_comp_exp]
  exact (history_integrable w eta hy).const_mul (Real.sqrt 2)

/-- `H - Hpow` is integrable on the positive half-line, since the corrected weight minus the
power weight is integrable in `y`. -/
theorem renormalized_radial_integrable (eta : ℝ) :
    IntegrableOn (fun X ↦ radialH d w.coefficients eta X - radialPowerH d X) (Ioi 0) := by
  rw [← Real.range_exp, ← image_univ]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn _).mpr
  simp_rw [radial_difference_comp_exp]
  have hi : Integrable (fun y ↦ correctedWeight d w.coefficients eta y - powerWeight d y) := by
    have hi : IntegrableOn (fun y ↦ correctedWeight d w.coefficients eta y - powerWeight d y)
        (Iic (tailEnd d)) :=
      (history_integrable w eta (tailEnd_pos d).le).sub (powerWeight_integrable d _)
    apply hi.integrable_of_forall_notMem_eq_zero
    intro y hy
    rw [correctedWeight_eq_power d w.coefficients eta (le_of_lt (not_le.mp hy)), sub_self]
  exact (hi.const_mul (Real.sqrt 2)).integrableOn

/-- The renormalized angular moment `∫ (H - Hpow) dX = 0` of Appendix A, for the corrected field
and the eventual power coefficient. In `y` the corrected weight minus the power weight
integrates to zero. -/
theorem renormalized_angular_moment (eta : ℝ) :
    (∫ X in Ioi 0, radialH d w.coefficients eta X - radialPowerH d X) = 0 := by
  rw [← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [radial_difference_comp_exp]
  have hz : (∫ y, correctedWeight d w.coefficients eta y - powerWeight d y) = 0 := by
    have hrestrict : (∫ y in Iic (tailEnd d),
        correctedWeight d w.coefficients eta y - powerWeight d y) =
        ∫ y, correctedWeight d w.coefficients eta y - powerWeight d y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [correctedWeight_eq_power d w.coefficients eta (le_of_lt (not_le.mp hy)), sub_self]
    rw [← hrestrict, integral_sub (history_integrable w eta (tailEnd_pos d).le)
        (powerWeight_integrable d _),
      ← history_eq_integral w eta (tailEnd_pos d).le, history_tail w eta
        (by dsimp [tailEnd]; linarith)]
    unfold powerWeight
    rw [integral_const_mul, integral_exp_mul_Iic d.one_sub_h_pos]
    simp [momentCandidate, tailLag_zero_late d (by dsimp [tailEnd]; linarith : 3 ≤
        tailEnd d - tailStart d),
      releaseWeight_eq_power d le_rfl, powerWeight]
    ring
  rw [setIntegral_univ, integral_const_mul, hz, mul_zero]

end ResetWitness

end NavierStokes.ReleaseMoments
