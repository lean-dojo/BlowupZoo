/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Outgoing.Tail.EnergyBounds

public import NavierStokes.Profiles.Outgoing.Schedule.Pressure
public import NavierStokes.Profiles.Uniform.AngularReset
import CAS.ExactTactic
import CAS.CEGA

/-!
# Uniform future-pressure bounds for the outgoing schedule

Pressure estimates for the stress cone inequalities of Section A.5 in the proof of
Proposition A.4. For the final angular profile `E = OutgoingTail.finalAngular` of the outgoing
schedule, the future pressure `futurePressure d y η = -(1/2) ∫_{t > y} E(t, η)^2` satisfies, for
`0 ≤ y` and `|η| ≤ 1`, bounds by a numerical constant times `E(y, η)^2` on `|futurePressure|`,
`|∂_η futurePressure| / |η|` and `|∂_η^2 futurePressure|` (`uniform_pressure_bounds`). The clock
decay behind them comes from the prescribed slopes (`logClock_future`), and the `η`-derivatives
are derivatives of the improper integral. `futurePressure_eq_radial_history` links
`futurePressure` to the ramp/drop pressure history.

## Main definitions

* `logClock`, `clockSlope`: the logarithmic clock factor and its slope.
* `futurePressure`: the future pressure of the clean outgoing field.
* `futureMass`: the future moments that express the `η`-derivatives of `futurePressure`.

## Main results

* `clock_future_bound`: the exponential decay of the clock weight.
* `future_square_integral_le`: the future integral of `E^2` is at most a constant times `E^2`.
* `futurePressure_hasDerivAt_eta`, `futurePressure_second_hasDerivAt_eta`: the first two
  `η`-derivatives of `futurePressure`.
* `futurePressure_eq_radial_history`: `futurePressure` in terms of the ramp/drop pressure history.
* `uniform_pressure_bounds`: the three uniform pressure bounds.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5: the pressure bounds `Π, Π_η = O(E²)`, without the angular edit.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.SchedulePressure
open PDE.Analysis (hasDerivAt_primitive)

namespace NavierStokes.FuturePressureBounds

/-- The logarithm of the clock factor, omitting its positive constant prefactor. -/
noncomputable def logClock (d : TailData) (y : ℝ) : ℝ :=
  logAmplitude d.core.dropLength d.core.lam y -
    sigma ((y - d.core.endpoint) / flattenLength) * Real.log 2 +
    releaseAdjustment d (y - d.releaseStart) +
    Real.log (tailShape d (y - tailStart d))

/-- The derivative of `logClock`. -/
noncomputable def clockSlope (d : TailData) (y : ℝ) : ℝ :=
  slope d.core.dropLength d.core.lam y - 1 / 2 -
    deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength * Real.log 2 +
    (releaseSlope d (y - d.releaseStart) + d.core.lam) +
    tailShapeDeriv d (y - tailStart d) / tailShape d (y - tailStart d)

/-- `logClock` has derivative `clockSlope`. -/
private theorem logClock_hasDerivAt (d : TailData) (y : ℝ) :
    HasDerivAt (logClock d) (clockSlope d y) y := by
  have hp := hasDerivAt_primitive
    (f := fun t ↦ OutgoingSchedule.slope d.core.dropLength d.core.lam t - 1 / 2)
    ((slope_contDiff d.core.dropLength d.core.lam).continuous.sub continuous_const) y
  have hs := ((sigma_contDiff.differentiable (by simp)
    ((y - d.core.endpoint) / flattenLength)).hasDerivAt).comp y
      (((hasDerivAt_id y).sub_const d.core.endpoint).div_const flattenLength)
  have hr := (hasDerivAt_primitive
    (f := fun t ↦ releaseSlope d t + d.core.lam)
    ((releaseSlope_contDiff d).continuous.add continuous_const)
      (y - d.releaseStart)).comp y ((hasDerivAt_id y).sub_const d.releaseStart)
  have ht0 : HasDerivAt (fun t ↦ tailShape d (t - tailStart d))
      (tailShapeDeriv d (y - tailStart d)) y := by
    convert! (tailShape_hasDerivAt d (y - tailStart d)).comp y
      ((hasDerivAt_id y).sub_const (tailStart d)) using 1
    simp
  have ht := ht0.log (tailShape_pos d (y - tailStart d)).ne'
  convert! ((hp.sub (hs.mul_const (Real.log 2))).add hr).add ht using 1
  dsimp [logClock, clockSlope, logAmplitude, releaseAdjustment]
  ring

/-- The logarithmic clock rises by at most `3/5` over the first unit ramp and decays at rate
`2/5` afterwards: its slope is at most `1/5`, and at most `-2/5` after `y = 1`. -/
private theorem logClock_future (d : TailData) {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) :
    logClock d t - logClock d y ≤ 3 / 5 - (2 / 5) * (t - y) := by
  have hD : Differentiable ℝ (logClock d) := fun z ↦ (logClock_hasDerivAt d z).differentiableAt
  have hslope (z : ℝ) : clockSlope d z ≤ 1 / 5 ∧ (1 ≤ z → clockSlope d z ≤ -(2 / 5)) := by
    have hf : 0 ≤ deriv sigma ((z - d.core.endpoint) / flattenLength) /
        flattenLength * Real.log 2 := mul_nonneg
      (div_nonneg (sigma_derivative_nonneg _) flattenLength_pos.le)
      (Real.log_nonneg (by norm_num))
    have hr := (releaseSlope_bounds d (z - d.releaseStart)).2
    have ht := (tail_taper_log_derivative d (z - tailStart d)).2
    refine ⟨?_, fun hz ↦ ?_⟩
    · have hs : slope d.core.dropLength d.core.lam z ≤ 3 / 5 := by
        have h0 := sigma_nonneg z
        have h1 := mul_nonneg d.core.lam_pos.le
          (sigma_nonneg (z - (d.core.dropLength + 1)))
        dsimp [OutgoingSchedule.slope]
        linarith
      dsimp [clockSlope]
      linarith [d.core.lam_lt, d.h_pos]
    · have hs : slope d.core.dropLength d.core.lam z ≤ 0 := by
        simp only [OutgoingSchedule.slope, sigma_one hz, sub_self, mul_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg d.core.lam_pos.le (sigma_nonneg _))
      dsimp [clockSlope]
      linarith [d.core.lam_lt, d.h_pos]
  have hinc {a b : ℝ} (hab : a ≤ b) : logClock d b - logClock d a ≤ (1 / 5) * (b - a) :=
    image_sub_le_mul_sub_of_deriv_le hD
      (fun z ↦ by rw [(logClock_hasDerivAt d z).deriv]; exact (hslope z).1) hab
  have hdec {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      logClock d b - logClock d a ≤ -(2 / 5) * (b - a) :=
    (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le hD.continuous.continuousOn
      hD.differentiableOn (fun z hz ↦ by
        rw [(logClock_hasDerivAt d z).deriv]; exact (hslope z).2 (interior_subset hz))
      a ha b (ha.trans hab) hab
  rcases le_total 1 y with hy1 | hy1
  · linarith [hdec hy1 hyt]
  rcases le_total t 1 with ht1 | ht1
  · linarith [hinc hyt]
  · linarith [hinc hy1, hdec le_rfl ht1]

/-- For `0 ≤ y ≤ t`, the clock weight decays like `exp (6/5) exp (-(4/5) (t - y))`. On the axis
the final angular field is a constant times `exp (logClock d y)`. -/
private theorem clock_future_bound (d : TailData) {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) :
    clockWeight d t ≤ clockWeight d y * Real.exp (6 / 5) *
      Real.exp (-(4 / 5) * (t - y)) := by
  have hclock (y : ℝ) : finalAngular d (y, 0) =
      (d.core.P / (1 - d.rho)) * Real.exp (logClock d y) := by
    have he : Real.exp (logClock d y) =
        Real.exp (logAmplitude d.core.dropLength d.core.lam y) *
        Real.exp (sigma ((y - d.core.endpoint) / flattenLength) * (0 - Real.log 2)) *
        Real.exp (releaseAdjustment d (y - d.releaseStart)) *
        tailShape d (y - tailStart d) := by
      simp only [logClock, sub_eq_add_neg, Real.exp_add,
        Real.exp_log (tailShape_pos d _), zero_add, mul_neg]
    rw [he]
    simp only [finalAngular, flattened, angular, radialAmplitude, shape, flattenFactor,
      logShape, zero_pow (by norm_num : 2 ≠ 0), add_zero, inv_one, mul_one,
      Real.log_one]
    ring
  have hratio : finalAngular d (t, 0) = finalAngular d (y, 0) *
      Real.exp (logClock d t - logClock d y) := by
    rw [hclock t, hclock y, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have he := Real.exp_le_exp.mpr (show
    2 * (logClock d t - logClock d y) ≤ 6 / 5 - (4 / 5) * (t - y) by
      linarith [logClock_future d hy hyt])
  calc
    clockWeight d t = clockWeight d y * Real.exp (2 * (logClock d t - logClock d y)) := by
      rw [clockWeight, hratio, mul_pow, clockWeight]
      rw [show 2 * (logClock d t - logClock d y) =
        (logClock d t - logClock d y) + (logClock d t - logClock d y) by ring,
        Real.exp_add, pow_two]
      ring
    _ ≤ clockWeight d y * Real.exp (6 / 5 - (4 / 5) * (t - y)) :=
      mul_le_mul_of_nonneg_left he (clockWeight_pos d y).le
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf

/-- The future integral of the clock weight is at most `(5/4) exp (6/5)` times its value at `y`. -/
private theorem future_clock_integral_le (d : TailData) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in Ioi y, clockWeight d t) ≤
      (5 / 4) * Real.exp (6 / 5) * clockWeight d y := by
  have hi := (TailEnergyBounds.integrableOn_shift_exp
    (by norm_num : (0 : ℝ) < 4 / 5) y).const_mul
      (clockWeight d y * Real.exp (6 / 5))
  have hb := setIntegral_mono_on (clockWeight_integrable d).integrableOn hi
    measurableSet_Ioi (fun t ht ↦ clock_future_bound d hy ht.le)
  rw [integral_const_mul, TailEnergyBounds.integral_shift_exp
    (by norm_num : (0 : ℝ) < 4 / 5) y] at hb
  convert! hb using 1
  ring

/-- A single numerical constant, independent of every schedule parameter. -/
@[expose] noncomputable def envelopeConstant : ℝ := 5 * Real.exp (6 / 5)

/-- `envelopeConstant` is positive. -/
theorem envelopeConstant_pos : 0 < envelopeConstant := by cas

/-- The future integral of the squared angular field is at most `envelopeConstant` times its
value at `y`. -/
theorem future_square_integral_le (d : TailData) {y eta : ℝ}
    (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    (∫ t in Ioi y, finalAngular d (t, eta) ^ 2) ≤
      envelopeConstant * finalAngular d (y, eta) ^ 2 := by
  have hfour : clockWeight d y ≤ 4 * finalAngular d (y, eta) ^ 2 := by
    have hs : eta ^ 2 ≤ 1 := by nlinarith [sq_abs eta, abs_nonneg eta]
    have hk : (1 / 4 : ℝ) ≤ PressureDatum.kernel (shapeExponent d y) eta := by
      apply le_trans _ (PressureDatum.kernel_antitone (shapeExponent_bounds d y).2 eta)
      rw [PressureDatum.kernel_one]
      have hi : (1 / 2 : ℝ) ≤ (1 + eta ^ 2)⁻¹ := by cega
      nlinarith [sq_nonneg ((1 + eta ^ 2)⁻¹ - 1 / 2)]
    rw [angular_square_factorization]
    nlinarith [mul_le_mul_of_nonneg_left hk (clockWeight_pos d y).le]
  calc
    _ ≤ ∫ t in Ioi y, clockWeight d t := setIntegral_mono_on
      (angular_square_integrable d eta).integrableOn
      (clockWeight_integrable d).integrableOn measurableSet_Ioi
      (fun t _ ↦ by
        rw [angular_square_factorization]
        exact mul_le_of_le_one_right (clockWeight_pos d t).le
          (PressureDatum.kernel_le_one (shapeExponent_bounds d t).1 eta))
    _ ≤ (5 / 4) * Real.exp (6 / 5) * clockWeight d y := future_clock_integral_le d hy
    _ ≤ envelopeConstant * finalAngular d (y, eta) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hfour
        (show 0 ≤ (5 / 4 : ℝ) * Real.exp (6 / 5) by positivity)
      convert! h using 1
      unfold envelopeConstant
      ring

/-- The canonical pressure from the future of the clean outgoing field. -/
@[expose] noncomputable def futurePressure (d : TailData) (y eta : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ t in Ioi y, finalAngular d (t, eta) ^ 2

/-- The moment indexed by the nonnegative shape exponent. -/
noncomputable def futureMass (d : TailData) (y : ℝ) (n : ℕ) (eta : ℝ) : ℝ :=
  ∫ t in Ioi y, shapeExponent d t ^ n * finalAngular d (t, eta) ^ 2

/-- The clock weight on `(y, ∞)`, multiplied by the `n`-th power of the shape exponent. -/
noncomputable def futureWeight (d : TailData) (y : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Ioi y).indicator (clockWeight d) t * shapeExponent d t ^ n

/-- `futureWeight` is an admissible pressure weight. -/
private theorem futureWeight_admissible (d : TailData) (y : ℝ) (n : ℕ) :
    PressureDatum.Admissible (futureWeight d y n) (shapeExponent d) 1 := by
  induction n with
  | zero =>
    have h : PressureDatum.Admissible ((Ioi y).indicator (clockWeight d))
        (shapeExponent d) 1 := {
      cap_nonneg := by norm_num
      integrable := (clockWeight_integrable d).indicator measurableSet_Ioi
      nonneg := fun t ↦ indicator_nonneg (fun t _ ↦ (clockWeight_pos d t).le) t
      measurable := (shapeExponent_contDiff d).continuous.measurable
      exponent_nonneg := fun t ↦ (shapeExponent_bounds d t).1
      exponent_le := fun t ↦ (shapeExponent_bounds d t).2 }
    convert! h using 1
    funext t
    simp only [futureWeight, pow_zero, mul_one]
  | succ n hn =>
    convert! PressureDatum.exponent_weight_admissible hn using 1
    funext t
    simp only [futureWeight, pow_succ, mul_assoc]

/-- `futureMass` as an integral of `futureWeight` against the pressure kernel. -/
private theorem futureMass_eq (d : TailData) (y : ℝ) (n : ℕ) (eta : ℝ) :
    futureMass d y n eta =
      ∫ t, futureWeight d y n t * PressureDatum.kernel (shapeExponent d t) eta := by
  rw [futureMass, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioi y
  · simp only [futureWeight, indicator_of_mem ht, angular_square_factorization]
    ring
  · simp only [futureWeight, indicator_of_notMem ht, zero_mul]

/-- `futurePressure` is the pressure of the zeroth future weight. -/
private theorem futurePressure_eq_pressure (d : TailData) (y : ℝ) :
    futurePressure d y = PressureDatum.pressure (futureWeight d y 0) (shapeExponent d) := by
  funext eta
  have h := futureMass_eq d y 0 eta
  simp only [futureMass, pow_zero, one_mul] at h
  rw [futurePressure, h]
  rfl

/-- `futurePressure d y` is smooth in `η`. -/
theorem futurePressure_contDiff_eta (d : TailData) (y : ℝ) : ContDiff ℝ ∞ (futurePressure d y) := by
  rw [futurePressure_eq_pressure]
  exact PressureDatum.pressure_contDiff (futureWeight_admissible d y 0)

/-- Future masses are nonnegative. -/
private theorem futureMass_nonneg (d : TailData) (y : ℝ) (n : ℕ) (eta : ℝ) :
    0 ≤ futureMass d y n eta := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (pow_nonneg (shapeExponent_bounds d t).1 n) (sq_nonneg _)

/-- Each future mass is at most the zeroth one. -/
private theorem futureMass_le_futureMass_zero (d : TailData) (y : ℝ) (n : ℕ) (eta : ℝ) :
    futureMass d y n eta ≤ futureMass d y 0 eta := by
  rw [futureMass_eq, futureMass_eq]
  apply integral_mono
    (PressureDatum.integrable_kernel (futureWeight_admissible d y n) eta)
    (PressureDatum.integrable_kernel (futureWeight_admissible d y 0) eta)
  intro t
  have ha := pow_le_one₀ (n := n) (shapeExponent_bounds d t).1 (shapeExponent_bounds d t).2
  have hi : 0 ≤ (Ioi y).indicator (clockWeight d) t :=
    indicator_nonneg (fun t _ ↦ (clockWeight_pos d t).le) t
  simp only [futureWeight, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hi ha)
    (PressureDatum.kernel_pos _ _).le

/-- `|futurePressure| = futureMass / 2`. -/
private theorem futurePressure_abs_eq (d : TailData) (y eta : ℝ) :
    |futurePressure d y eta| = (1 / 2) * futureMass d y 0 eta := by cas

/-- `|futurePressure|` is at most `envelopeConstant / 2` times the squared angular field. -/
private theorem futurePressure_abs_le (d : TailData) {y eta : ℝ} (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |futurePressure d y eta| ≤ (envelopeConstant / 2) * finalAngular d (y, eta) ^ 2 := by
  rw [futurePressure_abs_eq]
  have h := mul_le_mul_of_nonneg_left (future_square_integral_le d hy heta)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  simp only [futureMass, pow_zero, one_mul]
  convert! h using 1
  ring

/-- The `η`-derivative of the `n`-th future mass is expressed by the next one. -/
private theorem futureMass_hasDerivAt (d : TailData) (y : ℝ) (n : ℕ) (eta : ℝ) :
    HasDerivAt (futureMass d y n)
      ((-4 * eta / (1 + eta ^ 2)) * futureMass d y (n + 1) eta) eta := by
  have hI : (∫ t, futureWeight d y n t * shapeExponent d t *
      PressureDatum.kernel (shapeExponent d t) eta) = futureMass d y (n + 1) eta := by
    rw [futureMass_eq]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [futureWeight, pow_succ]
    ring
  rw [show futureMass d y n = fun eta ↦
      -2 * PressureDatum.pressure (futureWeight d y n) (shapeExponent d) eta from
    funext fun eta ↦ by rw [futureMass_eq]; unfold PressureDatum.pressure; ring]
  convert! (PressureDatum.hasDerivAt_pressure (futureWeight_admissible d y n) eta).const_mul
    (-2) using 1
  rw [hI]
  ring

/-- The `η`-derivative of `futurePressure` in terms of the first future mass. -/
private theorem futurePressure_hasDerivAt_eta (d : TailData) (y eta : ℝ) :
    HasDerivAt (futurePressure d y)
      ((2 * eta / (1 + eta ^ 2)) * futureMass d y 1 eta) eta := by
  rw [futurePressure_eq_pressure]
  convert! PressureDatum.hasDerivAt_pressure (futureWeight_admissible d y 0) eta using 1
  congr 1
  rw [futureMass_eq]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [futureWeight, pow_zero, pow_one, mul_one]

/-- The second `η`-derivative of `futurePressure` in terms of the first two future masses. -/
private theorem futurePressure_second_hasDerivAt_eta (d : TailData) (y eta : ℝ) :
    HasDerivAt (deriv (futurePressure d y))
      ((2 * (1 - eta ^ 2) / (1 + eta ^ 2) ^ 2) * futureMass d y 1 eta -
        (8 * eta ^ 2 / (1 + eta ^ 2) ^ 2) * futureMass d y 2 eta) eta := by
  have hden : 1 + eta ^ 2 ≠ 0 := by positivity
  have hk : HasDerivAt (fun q : ℝ ↦ 2 * q / (1 + q ^ 2))
      (2 * (1 - eta ^ 2) / (1 + eta ^ 2) ^ 2) eta := by
    cas
  have hfun : deriv (futurePressure d y) = fun q ↦
      (2 * q / (1 + q ^ 2)) * futureMass d y 1 q := funext fun q ↦
          (futurePressure_hasDerivAt_eta d y q).deriv
  rw [hfun]
  convert! hk.fun_mul (futureMass_hasDerivAt d y 1 eta) using 1
  norm_num
  field_simp ; ring

/-- Bound for the first `η`-derivative of `futurePressure`. -/
theorem futurePressure_deriv_abs_le (d : TailData) {y eta : ℝ}
    (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |deriv (futurePressure d y) eta| ≤
      (2 * envelopeConstant) * |eta| * finalAngular d (y, eta) ^ 2 := by
  have hP : |deriv (futurePressure d y) eta| ≤ 4 * |eta| * |futurePressure d y eta| := by
    have hden : 0 < 1 + eta ^ 2 := by positivity
    have hc : |2 * eta / (1 + eta ^ 2)| ≤ 2 * |eta| := by
      rw [abs_div, abs_mul, abs_of_pos hden]
      norm_num
      apply (div_le_iff₀ hden).mpr
      nlinarith [sq_nonneg eta, abs_nonneg eta,
        mul_nonneg (sq_nonneg eta) (abs_nonneg eta)]
    rw [(futurePressure_hasDerivAt_eta d y eta).deriv, abs_mul,
        abs_of_nonneg (futureMass_nonneg d y 1 eta),
        futurePressure_abs_eq]
    calc
      _ ≤ (2 * |eta|) * futureMass d y 0 eta :=
        mul_le_mul hc (futureMass_le_futureMass_zero d y 1 eta)
          (futureMass_nonneg d y 1 eta) (by positivity)
      _ = _ := by ring
  apply hP.trans
  have h := mul_le_mul_of_nonneg_left (futurePressure_abs_le d hy heta)
    (show 0 ≤ 4 * |eta| by positivity)
  convert! h using 1
  ring

/-- Bound for the second `η`-derivative of `futurePressure`. -/
private theorem futurePressure_second_deriv_abs_le (d : TailData) {y eta : ℝ}
    (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |deriv (deriv (futurePressure d y)) eta| ≤
      (10 * envelopeConstant) * finalAngular d (y, eta) ^ 2 := by
  have hP : |deriv (deriv (futurePressure d y)) eta| ≤ 20 * |futurePressure d y eta| := by
    have hs : eta ^ 2 ≤ 1 := by nlinarith [sq_abs eta, abs_nonneg eta]
    have hsq : (1 : ℝ) ≤ (1 + eta ^ 2) ^ 2 := by nlinarith [sq_nonneg eta]
    have hpos : 0 < (1 + eta ^ 2) ^ 2 := by positivity
    have h1 : |2 * (1 - eta ^ 2) / (1 + eta ^ 2) ^ 2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - eta ^ 2) / (1 + eta ^ 2) ^ 2)]
      apply (div_le_iff₀ hpos).mpr
      nlinarith [sq_nonneg eta]
    have h2 : |8 * eta ^ 2 / (1 + eta ^ 2) ^ 2| ≤ 8 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 8 * eta ^ 2 / (1 + eta ^ 2) ^ 2)]
      apply (div_le_iff₀ hpos).mpr
      nlinarith
    rw [(futurePressure_second_hasDerivAt_eta d y eta).deriv]
    calc
      _ ≤ |(2 * (1 - eta ^ 2) / (1 + eta ^ 2) ^ 2) * futureMass d y 1 eta| +
          |(8 * eta ^ 2 / (1 + eta ^ 2) ^ 2) * futureMass d y 2 eta| := abs_sub _ _
      _ ≤ 2 * futureMass d y 0 eta + 8 * futureMass d y 0 eta := by
        rw [abs_mul, abs_mul, abs_of_nonneg (futureMass_nonneg d y 1 eta),
          abs_of_nonneg (futureMass_nonneg d y 2 eta)]
        exact add_le_add
          (mul_le_mul h1 (futureMass_le_futureMass_zero d y 1 eta) (futureMass_nonneg d y 1 eta)
              (by norm_num))
          (mul_le_mul h2 (futureMass_le_futureMass_zero d y 2 eta) (futureMass_nonneg d y 2 eta)
              (by norm_num))
      _ = _ := by rw [futurePressure_abs_eq]; ring
  apply hP.trans
  have h := mul_le_mul_of_nonneg_left (futurePressure_abs_le d hy heta)
      (show (0 : ℝ) ≤ 20 by norm_num)
  convert! h using 1
  ring

/-- An exact finite-history expression, valid even when the endpoint is negative. -/
theorem futurePressure_increment (d : TailData) (a y eta : ℝ) :
    futurePressure d y eta = futurePressure d a eta + (1 / 2) * ∫ t in a..y,
        finalAngular d (t, eta) ^ 2 := by
  have hi := angular_square_integrable d eta
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := a) hi.integrableOn hi.integrableOn
  have hy := intervalIntegral.integral_Iic_add_Ioi (b := y) hi.integrableOn hi.integrableOn
  have hd := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := y)
    hi.integrableOn hi.integrableOn
  unfold futurePressure
  linarith

/-- The future pressure at time `0`: the axis pressure plus half the past integral
`5 P ^ 2 shape ^ 2` of the squared angular field. -/
private theorem futurePressure_zero (d : TailData) (eta : ℝ) :
    futurePressure d 0 eta = axisPressure d eta + (5 / 2) * d.core.P ^ 2 * shape eta ^ 2 := by
  have hi := angular_square_integrable d eta
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  have hleft : (∫ t in Iic (0 : ℝ), finalAngular d (t, eta) ^ 2) =
      5 * d.core.P ^ 2 * shape eta ^ 2 := by
    calc
      _ = ∫ t in Iic (0 : ℝ),
          (d.core.P ^ 2 * Real.exp ((1 / 5 : ℝ) * t)) * shape eta ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        rw [angular_square_factorization, clockWeight_ideal d ht,
          shapeExponent_ideal d ht, PressureDatum.kernel_one]
        rfl
      _ = _ := by rw [integral_mul_const, PressureDatum.ideal_prefix_mass]
  unfold futurePressure axisPressure
  linarith

/-- The exact bridge to the initial ramp/drop pressure history. -/
theorem futurePressure_eq_radial_history (d : TailData) {y : ℝ}
    (hy : 0 ≤ y) (hyend : y ≤ d.core.endpoint) (eta : ℝ) :
    futurePressure d y eta = axisPressure d eta + shape eta ^ 2 *
      ((5 / 2) * d.core.P ^ 2 + (1 / 2) *
        ∫ t in (0 : ℝ)..y, radialAmplitude d.core.P d.core.dropLength d.core.lam t ^ 2) := by
  have hint : (∫ t in (0 : ℝ)..y, finalAngular d (t, eta) ^ 2) =
      (∫ t in (0 : ℝ)..y,
        radialAmplitude d.core.P d.core.dropLength d.core.lam t ^ 2) * shape eta ^ 2 := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    have htend : t ≤ d.core.endpoint := ((uIcc_of_le hy ▸ ht).2).trans hyend
    dsimp only
    rw [finalAngular_before d eta htend]
    simp only [angular, mul_pow]
  rw [futurePressure_increment d 0 y eta, futurePressure_zero, hint]
  ring

/-- The squared corrected angular field is integrable in time. -/
theorem corrected_square_integrable {d : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness d K) (eta : ℝ) :
    Integrable (fun t ↦ UniformAngularReset.correctedAngular d w.coefficients (t, eta) ^ 2) := by
  have hc : Continuous (fun t ↦
      UniformAngularReset.correctedAngular d w.coefficients (t, eta) ^ 2) :=
    (((UniformAngularReset.correctedAngular_contDiff d w.coefficients w.smooth).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2)
  apply ((angular_square_integrable d eta).const_mul (9 / 4 : ℝ)).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hb := abs_le.mp (w.small_jets eta (t - UniformAngularReset.correctionCenter d)).1
  have hr : (1 + AngularMomentReset.relative (w.coefficients eta)
      (t - UniformAngularReset.correctionCenter d)) ^ 2 ≤ 9 / 4 := by nlinarith
  simp only [UniformAngularReset.correctedAngular, mul_pow]
  exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- Before the release window, the corrected field has the same future pressure `futurePressure`. -/
theorem corrected_future_pressure_eq {d : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness d K) {y : ℝ}
    (hy : y ≤ d.releaseStart - 4) (eta : ℝ) :
    -(1 / 2 : ℝ) *
      (∫ t in Ioi y, UniformAngularReset.correctedAngular d w.coefficients (t, eta) ^ 2) =
      futurePressure d y eta := by
  have hf := corrected_square_integrable w eta
  have hg := angular_square_integrable d eta
  have hz : (∫ t in Ioi y, (UniformAngularReset.correctedAngular d w.coefficients (t, eta) ^ 2 -
      finalAngular d (t, eta) ^ 2)) = 0 := by
    rw [← integral_indicator measurableSet_Ioi, ← w.pressure_neutral eta]
    congr 1
    funext t
    by_cases ht : t ∈ Ioi y
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, UniformAngularReset.correctedAngular_unchanged d w.coefficients
        eta fun hmem ↦ not_lt_of_ge ((le_of_not_gt ht).trans hy) hmem.1, sub_self]
  rw [integral_sub hf.integrableOn hg.integrableOn, sub_eq_zero] at hz
  rw [hz]
  rfl

/-- All three estimates use numerical constants uniform in `lambda`, `h`, and
the other choices in the constructed schedule. -/
theorem uniform_pressure_bounds (d : TailData) {y eta : ℝ}
    (hy : 0 ≤ y) (heta : |eta| ≤ 1) :
    |futurePressure d y eta| ≤ (envelopeConstant / 2) * finalAngular d (y, eta) ^ 2 ∧
    |deriv (futurePressure d y) eta| ≤
      (2 * envelopeConstant) * |eta| * finalAngular d (y, eta) ^ 2 ∧
    |deriv (deriv (futurePressure d y)) eta| ≤
      (10 * envelopeConstant) * finalAngular d (y, eta) ^ 2 :=
  ⟨futurePressure_abs_le d hy heta, futurePressure_deriv_abs_le d hy heta,
      futurePressure_second_deriv_abs_le d hy heta⟩

end NavierStokes.FuturePressureBounds
