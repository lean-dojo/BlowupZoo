/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Pressure.Future

/-!
# Pressure through the angular reset

Pressure estimates for the stress cone inequalities of Section A.5 in the proof of
Proposition A.4, after the angular reset of the outgoing schedule. The corrected pressure
`correctedPi w y η = -(1/2) ∫_{t > y} E_w(t, η)^2` of the corrected angular field agrees with the
clean pressure `futurePressure` outside the release window (`correctedPi_eq_after`), and for
`0 ≤ y`, `|η| ≤ 1` and reset size `K λ^28 ≤ 1` both `|correctedPi|` and `|∂_η correctedPi|` are
at most `correctedConstant * E_w(y, η)^2` (`corrected_bounds_of_small`). Inside the window the
difference is half the integral of the edit density `E_w^2 - E^2`, differentiated under the
integral sign. Only the first angular coefficient jet of the reset witness is used.

## Main definitions

* `correctedPi`: the future pressure of the corrected angular field.
* `pressureChange`: the corrected pressure minus the clean one.
* `correctedConstant`: the constant of the corrected bounds.

## Main results

* `correctedPi_eq_after`: after the release window the two pressures agree.
* `pressureChange_hasDerivAt_eta`: the `η`-derivative of the pressure change.
* `corrected_bounds_of_small`: the bounds on `|correctedPi|` and `|∂_η correctedPi|`.
* `correctedPi_eq_axisPressure_add`: the corrected pressure written with the whole-axis datum.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5: the bound `|Π| + |Π_η| ≤ C E²`, including the angular edit.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open NavierStokes.FuturePressureBounds

namespace NavierStokes.CorrectedPressureBounds

/-- The future pressure `-(1/2) ∫_{t > y}` of the corrected angular field. -/
noncomputable def correctedPi {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ t in Ioi y, correctedAngular d w.coefficients (t, eta) ^ 2

/-- The change in the squared angular field made by the reset. -/
noncomputable def editDensity {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (p : ℝ × ℝ) : ℝ :=
  correctedAngular d w.coefficients p ^ 2 - finalAngular d p ^ 2

/-- The squared angular field on the axis at the start of the release. -/
noncomputable def releaseSquare (d : TailData) : ℝ :=
  finalAngular d (d.releaseStart, 0) ^ 2

/-- The reset size `K λ ^ 28`. -/
@[expose] noncomputable def editSize (d : TailData) (K : ℝ) : ℝ := K * d.core.lam ^ (28 : ℕ)

/-- `releaseSquare` is positive. -/
private theorem releaseSquare_pos (d : TailData) : 0 < releaseSquare d :=
  sq_pos_of_pos (finalAngular_pos d _)

/-- `editSize` is nonnegative for a reset witness. -/
private theorem editSize_nonneg {d : TailData} {K : ℝ} (w : ResetWitness d K) :
    0 ≤ editSize d K :=
  (norm_nonneg (w.coefficients 0)).trans (w.coefficient_bound 0)

/-- The squared corrected field lies between `1/4` and `9/4` times the clean one. -/
private theorem corrected_square_comparison {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (p : ℝ × ℝ) :
    (1 / 4) * finalAngular d p ^ 2 ≤ correctedAngular d w.coefficients p ^ 2 ∧
      correctedAngular d w.coefficients p ^ 2 ≤ (9 / 4) * finalAngular d p ^ 2 := by
  have hr := abs_le.mp (w.small_jets p.2 (p.1 - correctionCenter d)).1
  have hsq : (1 / 4 : ℝ) ≤ (1 + relative (w.coefficients p.2)
      (p.1 - correctionCenter d)) ^ 2 ∧
      (1 + relative (w.coefficients p.2) (p.1 - correctionCenter d)) ^ 2 ≤ 9 / 4 := by cega
  simp only [correctedAngular, mul_pow]
  constructor
  · simpa only [mul_comm (1 / 4 : ℝ)] using
      mul_le_mul_of_nonneg_left hsq.1 (sq_nonneg (finalAngular d p))
  · simpa only [mul_comm (9 / 4 : ℝ)] using
      mul_le_mul_of_nonneg_left hsq.2 (sq_nonneg (finalAngular d p))

/-- The squared clean field is at most four times the squared corrected field. -/
private theorem clean_square_le_corrected {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (p : ℝ × ℝ) :
    finalAngular d p ^ 2 ≤ 4 * correctedAngular d w.coefficients p ^ 2 := by
  linarith [(corrected_square_comparison w p).1]

/-- On the release window the squared field is between `releaseSquare` and
`exp 5 * releaseSquare`. -/
private theorem window_square_bounds (d : TailData) {t : ℝ}
    (ht : t ∈ Icc (d.releaseStart - 4) d.releaseStart) (eta : ℝ) :
    releaseSquare d ≤ finalAngular d (t, eta) ^ 2 ∧
      finalAngular d (t, eta) ^ 2 ≤ Real.exp 5 * releaseSquare d := by
  have hdt : 0 ≤ d.releaseStart - t := sub_nonneg.mpr ht.2
  have h0 : 0 ≤ (1 + 2 * d.core.lam) * (d.releaseStart - t) :=
    mul_nonneg (by linarith [d.core.lam_pos]) hdt
  have h5 : (1 + 2 * d.core.lam) * (d.releaseStart - t) ≤ 5 := by
    have hm := mul_le_mul (show 1 + 2 * d.core.lam ≤ (6 / 5 : ℝ) by linarith [d.core.lam_lt])
      (show d.releaseStart - t ≤ 4 by linarith [ht.1]) hdt (by norm_num)
    linarith
  have hratio : baseE d.core.lam (referenceAmplitude d) t ^ 2 =
      baseE d.core.lam (referenceAmplitude d) d.releaseStart ^ 2 *
        Real.exp ((1 + 2 * d.core.lam) * (d.releaseStart - t)) := by
    simp only [baseE, mul_pow, ← Real.exp_natCast_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hR : releaseSquare d = baseE d.core.lam (referenceAmplitude d) d.releaseStart ^ 2 := by
    rw [releaseSquare, original_matches_reference d 0 ⟨by linarith, le_rfl⟩]
  rw [original_matches_reference d eta ht, hratio, ← hR]
  constructor
  · exact le_mul_of_one_le_right (releaseSquare_pos d).le (Real.one_le_exp_iff.mpr h0)
  · simpa only [mul_comm (Real.exp 5)] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5) (releaseSquare_pos d).le

/-- The `η`-derivative of the edit density. -/
noncomputable def editDensityEta {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (p : ℝ × ℝ) : ℝ :=
  2 * baseE d.core.lam (referenceAmplitude d) p.1 ^ 2 *
    (1 + relative (w.coefficients p.2) (p.1 - correctionCenter d)) *
    relative (deriv w.coefficients p.2) (p.1 - correctionCenter d)

/-- The edit density has `η`-derivative `editDensityEta`. -/
private theorem editDensity_hasDerivAt_eta {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (t eta : ℝ) :
    HasDerivAt (fun q ↦ editDensity w (t, q)) (editDensityEta w (t, eta)) eta := by
  have heq : (fun q ↦ editDensity w (t, q)) = fun q ↦
      baseE d.core.lam (referenceAmplitude d) t ^ 2 *
        ((1 + relative (w.coefficients q) (t - correctionCenter d)) ^ 2 - 1) := by
    funext q
    rw [editDensity, corrected_pressure_reference]
    unfold modifiedE
    ring
  have hc := (w.smooth.differentiable (by simp) eta).hasDerivAt
  have hrel : HasDerivAt (fun q ↦ relative (w.coefficients q) (t - correctionCenter d))
      (relative (deriv w.coefficients eta) (t - correctionCenter d)) eta := by
    simpa only [relative] using
      ((hasDerivAt_pi.mp hc 0).mul_const (bump 0 (t - correctionCenter d))).fun_add
        ((hasDerivAt_pi.mp hc 1).mul_const (bump 1 (t - correctionCenter d)))
  rw [heq]
  convert! (((hrel.const_add 1).pow 2).sub_const 1).const_mul
    (baseE d.core.lam (referenceAmplitude d) t ^ 2) using 1
  dsimp [editDensityEta]
  ring

/-- Uniform bound for `editDensityEta`. -/
private theorem editDensityEta_abs_le {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (t eta : ℝ) :
    |editDensityEta w (t, eta)| ≤ 6 * editSize d K * Real.exp 5 * releaseSquare d := by
  have hR := releaseSquare_pos d
  have hsize := editSize_nonneg w
  by_cases ht : t ∈ Ioo (d.releaseStart - 4) d.releaseStart
  · have hs := (w.small_jets eta (t - correctionCenter d)).1
    have hr : |relative (deriv w.coefficients eta) (t - correctionCenter d)| ≤
        2 * editSize d K :=
      (relative_abs_le_two_norm _ _).trans
        (mul_le_mul_of_nonneg_left (w.eta_derivative_bound eta) (by norm_num))
    have ha : |1 + relative (w.coefficients eta) (t - correctionCenter d)| ≤ 3 / 2 := by grind
    have hbase : baseE d.core.lam (referenceAmplitude d) t ^ 2 ≤ Real.exp 5 * releaseSquare d := by
      rw [← original_matches_reference d eta ⟨ht.1.le, ht.2.le⟩]
      exact (window_square_bounds d ⟨ht.1.le, ht.2.le⟩ eta).2
    rw [editDensityEta, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (baseE d.core.lam (referenceAmplitude d) t))]
    norm_num
    have h1 := mul_le_mul_of_nonneg_left hbase (show (0 : ℝ) ≤ 2 by norm_num)
    have h2 :=
      mul_le_mul h1 ha (abs_nonneg _) (by positivity : 0 ≤ 2 * (Real.exp 5 * releaseSquare d))
    have h3 := mul_le_mul h2 hr (abs_nonneg _)
      (by positivity : 0 ≤ 2 * (Real.exp 5 * releaseSquare d) * (3 / 2))
    nlinarith
  · simp only [editDensityEta, relative_zero_outside d _ ht, mul_zero, abs_zero]
    positivity

/-- After the release window the corrected and clean pressures agree. -/
theorem correctedPi_eq_after {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y : ℝ} (hy : d.releaseStart ≤ y) (eta : ℝ) :
    correctedPi w y eta = futurePressure d y eta := by
  unfold correctedPi futurePressure
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [correctedAngular_unchanged d w.coefficients eta]
  intro hmem
  exact (not_lt_of_ge (hy.trans ht.le)) hmem.2

/-- The difference between the corrected and the clean pressure. -/
noncomputable def pressureChange {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) : ℝ := correctedPi w y eta - futurePressure d y eta

/-- The pressure change is half the edit integral from the start of the window. -/
private theorem pressureChange_eq_partial {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) :
    pressureChange w y eta = (1 / 2) * ∫ t in (d.releaseStart - 4)..y, editDensity w (t, eta) := by
  have hf := corrected_square_integrable w eta
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := d.releaseStart - 4)
    hf.integrableOn hf.integrableOn
  have hy := intervalIntegral.integral_Iic_add_Ioi (b := y) hf.integrableOn hf.integrableOn
  have hd := intervalIntegral.integral_Iic_sub_Iic (a := d.releaseStart - 4) (b := y)
    hf.integrableOn hf.integrableOn
  have h0 := corrected_future_pressure_eq w le_rfl eta
  rw [pressureChange, futurePressure_increment d (d.releaseStart - 4) y eta, ← h0]
  simp only [editDensity, correctedPi]
  rw [intervalIntegral.integral_sub hf.intervalIntegrable
    (SchedulePressure.angular_square_integrable d eta).intervalIntegrable]
  linarith

/-- Outside the release window the `η`-derivative of the pressure change vanishes. -/
private theorem pressureChange_deriv_eq_zero {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y : ℝ} (hy : y ≤ d.releaseStart - 4 ∨ d.releaseStart ≤ y)
    (eta : ℝ) : deriv (pressureChange w y) eta = 0 := by
  have heq : pressureChange w y = fun _ ↦ 0 := funext fun q ↦
    sub_eq_zero.mpr (hy.elim (corrected_future_pressure_eq w · q) (correctedPi_eq_after w · q))
  rw [heq]
  simp

/-- `η`-derivative of the pressure change, by differentiation under the integral. -/
private theorem pressureChange_hasDerivAt_eta {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) :
    HasDerivAt (pressureChange w y)
      ((1 / 2) * ∫ t in (d.releaseStart - 4)..y, editDensityEta w (t, eta)) eta := by
  have hc (q : ℝ) : Continuous (fun t ↦ editDensity w (t, q)) :=
    (((correctedAngular_contDiff d w.coefficients w.smooth).pow 2).sub
      ((finalAngular_contDiff d).pow 2)).continuous.comp (continuous_id.prodMk continuous_const)
  have hct : Continuous (fun t ↦ editDensityEta w (t, eta)) :=
    ((continuous_const.mul ((baseE_contDiff _ _).continuous.pow 2)).mul
      (continuous_const.add ((relative_contDiff (w.coefficients eta)).continuous.comp
        (continuous_id.sub continuous_const)))).mul
      ((relative_contDiff (deriv w.coefficients eta)).continuous.comp
        (continuous_id.sub continuous_const))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun q t ↦ editDensity w (t, q)) (F' := fun q t ↦ editDensityEta w (t, q))
    (x₀ := eta) (μ := volume) (a := d.releaseStart - 4) (b := y)
    (bound := fun _ ↦ 6 * editSize d K * Real.exp 5 * releaseSquare d)
    (Metric.ball_mem_nhds eta (show (0 : ℝ) < 1 by norm_num))
    (Eventually.of_forall fun q ↦ (hc q).aestronglyMeasurable)
    ((hc eta).intervalIntegrable _ _) hct.aestronglyMeasurable
    (Eventually.of_forall fun t _ q _ ↦ by
      simpa only [Real.norm_eq_abs] using editDensityEta_abs_le w t q)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ q _ ↦ editDensity_hasDerivAt_eta w t q)
  rw [show pressureChange w y = fun q ↦
      (1 / 2) * ∫ t in (d.releaseStart - 4)..y, editDensity w (t, q) from
    funext (pressureChange_eq_partial w y)]
  exact h.2.const_mul (1 / 2)

/-- The `η`-derivative of the pressure change is controlled by the local corrected field. -/
private theorem pressureChange_deriv_abs_le {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) :
    |deriv (pressureChange w y) eta| ≤
      (48 * Real.exp 5 * editSize d K) * correctedAngular d w.coefficients (y, eta) ^ 2 := by
  have hsize := editSize_nonneg w
  by_cases hy : y ≤ d.releaseStart - 4 ∨ d.releaseStart ≤ y
  · rw [pressureChange_deriv_eq_zero w hy, abs_zero]
    positivity
  push Not at hy
  have hR : releaseSquare d ≤ 4 * correctedAngular d w.coefficients (y, eta) ^ 2 :=
    ((window_square_bounds d ⟨hy.1.le, hy.2.le⟩ eta).1).trans (clean_square_le_corrected w _)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := d.releaseStart - 4) (b := y) (f := fun t ↦ editDensityEta w (t, eta))
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using editDensityEta_abs_le w t eta)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ y - (d.releaseStart - 4) by linarith)] at hi
  rw [(pressureChange_hasDerivAt_eta w y eta).deriv, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hB : 0 ≤ 6 * editSize d K * Real.exp 5 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hR hB, releaseSquare_pos d,
    mul_le_mul_of_nonneg_left (show y - (d.releaseStart - 4) ≤ 4 by linarith)
      (mul_nonneg hB (releaseSquare_pos d).le)]

/-- After the release the corrected pressure does not depend on `η`. -/
theorem correctedPi_eta_independent_after {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y : ℝ} (hy : d.releaseStart ≤ y) (eta eta' : ℝ) :
    correctedPi w y eta = correctedPi w y eta' := by
  rw [correctedPi_eq_after w hy, correctedPi_eq_after w hy]
  unfold futurePressure
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [finalAngular_eta_independent d eta eta'
    (((releaseStart_gt_flattenEnd d).le.trans hy).trans ht.le)]

/-- After the release the `η`-derivative of the corrected pressure vanishes. -/
theorem correctedPi_deriv_eta_zero_after {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y : ℝ} (hy : d.releaseStart ≤ y) (eta : ℝ) :
    deriv (correctedPi w y) eta = 0 := by
  have heq : correctedPi w y = fun _ ↦ correctedPi w y 0 :=
    funext (fun q ↦ correctedPi_eta_independent_after w hy q 0)
  rw [heq]
  simp

/-- The corrected pressure is bounded by the squared corrected field. -/
private theorem correctedPi_abs_le {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y eta : ℝ} (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |correctedPi w y eta| ≤ ((9 / 2) * envelopeConstant) *
      correctedAngular d w.coefficients (y, eta) ^ 2 := by
  have hi : (∫ t in Ioi y, correctedAngular d w.coefficients (t, eta) ^ 2) ≤
      (9 / 4) * ∫ t in Ioi y, finalAngular d (t, eta) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (corrected_square_integrable w eta).integrableOn
      ((SchedulePressure.angular_square_integrable d eta).const_mul (9 / 4)).integrableOn
      measurableSet_Ioi (fun t _ ↦ (corrected_square_comparison w (t, eta)).2)
  have hI := hi.trans (mul_le_mul_of_nonneg_left (future_square_integral_le d hy heta)
    (show (0 : ℝ) ≤ 9 / 4 by norm_num))
  have he := mul_le_mul_of_nonneg_left (clean_square_le_corrected w (y, eta))
    envelopeConstant_pos.le
  rw [correctedPi, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ sq_nonneg _))]
  linarith

/-- The `η`-derivative of the corrected pressure is bounded by the squared corrected field. -/
private theorem correctedPi_deriv_abs_le {d : TailData} {K : ℝ}
    (w : ResetWitness d K) {y eta : ℝ} (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |deriv (correctedPi w y) eta| ≤
      (8 * envelopeConstant * |eta| + 48 * Real.exp 5 * editSize d K) *
        correctedAngular d w.coefficients (y, eta) ^ 2 := by
  have hc := mul_le_mul_of_nonneg_left (clean_square_le_corrected w (y, eta))
    (show 0 ≤ (2 * envelopeConstant) * |eta| by positivity [envelopeConstant_pos])
  have heq : correctedPi w y = fun q ↦ futurePressure d y q + pressureChange w y q := by cas
  rw [heq, deriv_fun_add ((futurePressure_contDiff_eta d y).differentiable (by simp) eta)
    (pressureChange_hasDerivAt_eta w y eta).differentiableAt]
  linarith [abs_add_le (deriv (futurePressure d y) eta) (deriv (pressureChange w y) eta),
    futurePressure_deriv_abs_le d hy heta, pressureChange_deriv_abs_le w y eta]

/-- The constant in the corrected pressure bounds. -/
noncomputable def correctedConstant : ℝ := 13 * envelopeConstant + 48 * Real.exp 5

/-- `correctedConstant` is positive. -/
theorem correctedConstant_pos : 0 < correctedConstant := by
  have h := envelopeConstant_pos
  unfold correctedConstant
  positivity

/-- For `editSize ≤ 1`, the corrected bounds hold with the constant `correctedConstant`. -/
theorem corrected_bounds_of_small {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (hsmall : editSize d K ≤ 1) {y eta : ℝ}
    (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |correctedPi w y eta| ≤ correctedConstant * correctedAngular d w.coefficients (y, eta) ^ 2 ∧
    |deriv (correctedPi w y) eta| ≤
      correctedConstant * correctedAngular d w.coefficients (y, eta) ^ 2 := by
  have hM := envelopeConstant_pos
  have he := Real.exp_pos (5 : ℝ)
  have hfirst : (9 / 2 : ℝ) * envelopeConstant ≤ correctedConstant := by cas
  have hderiv : 8 * envelopeConstant * |eta| + 48 * Real.exp 5 * editSize d K ≤
      correctedConstant := by
    have hη := mul_le_mul_of_nonneg_left heta (show 0 ≤ 8 * envelopeConstant by positivity)
    have hs := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 48 * Real.exp 5 by positivity)
    unfold correctedConstant
    nlinarith
  exact ⟨(correctedPi_abs_le w hy heta).trans
      (mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)),
    (correctedPi_deriv_abs_le w hy heta).trans
      (mul_le_mul_of_nonneg_right hderiv (sq_nonneg _))⟩

/-- Canonical forward pressure with the unchanged whole-axis pressure datum. -/
theorem correctedPi_eq_axisPressure_add {d : TailData} {K : ℝ}
    (w : ResetWitness d K) (y eta : ℝ) :
    correctedPi w y eta = SchedulePressure.axisPressure d eta + (1 / 2) *
      ∫ t in Iic y, correctedAngular d w.coefficients (t, eta) ^ 2 := by
  have hi := corrected_square_integrable w eta
  have hz := w.pressure_neutral eta
  rw [integral_sub hi (SchedulePressure.angular_square_integrable d eta)] at hz
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := y) hi.integrableOn hi.integrableOn
  unfold correctedPi SchedulePressure.axisPressure
  linarith

end NavierStokes.CorrectedPressureBounds
