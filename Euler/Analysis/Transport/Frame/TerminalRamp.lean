/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Initial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CAS.CEGA
import CAS.Calculus.Antiderivative
-- Bare `cas` in `exp_kernel_integral_le` needs the checked interval integration route.
import CAS.IntegrationTactic -- shake: keep
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# A smooth terminal ramp

The profile `ramp T L t = (e^{L(t−T)} − e^{−LT})/(1 − e^{−LT})` rises from `0` at `t = 0` to `1` at
`t = T`. When `L·T ≥ 1`, its squared value and squared derivative have integrals over `[0,T]` at
most `2/L` and `2L`. The terminal-layer trial frames of the activation argument multiply a
projection path by this ramp and use these two energy bounds. The denominator vanishes when
`L·T = 0`, in which case `ramp` and `rampDerivative` take Lean's junk value `x/0 = 0`;
`ramp_hasDerivAt` still holds there, and every quantitative statement assumes `1 ≤ L·T`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TerminalLayerRamp

open Set MeasureTheory

/-- The terminal ramp `(e^{L(t−T)} − e^{−LT})/(1 − e^{−LT})`. -/
@[expose] def ramp (T L t : ℝ) : ℝ :=
  (Real.exp (L * (t - T)) - Real.exp (-L * T)) / (1 - Real.exp (-L * T))

/-- The derivative `L e^{L(t−T)}/(1 − e^{−LT})` of the ramp. -/
@[expose] def rampDerivative (T L t : ℝ) : ℝ :=
  L * Real.exp (L * (t - T)) / (1 - Real.exp (-L * T))

/-- For `L·T ≥ 1` the denominator `1 − e^{−LT}` is at least `1/2`. -/
private theorem denominator_lower {T L : ℝ} (hLT : 1 ≤ L * T) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-L * T) := by
  have he (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) (-1)) : Real.exp x ≤ (1 / 2 : ℝ) := by
    cega [enclose x in [-1, -1]] (Real.exp x)
  have hm := Real.exp_le_exp.mpr (show -L * T ≤ -1 by nlinarith only [hLT])
  linarith only [hm, he (-1) ⟨le_rfl, le_rfl⟩]

/-- For `L·T ≥ 1` the denominator is positive. -/
private theorem denominator_pos {T L : ℝ} (hLT : 1 ≤ L * T) :
    0 < 1 - Real.exp (-L * T) := lt_of_lt_of_le (by norm_num) (denominator_lower hLT)

/-- The ramp starts at `0`. -/
@[simp] theorem ramp_initial (T L : ℝ) : ramp T L 0 = 0 := by
  simp [ramp, mul_neg]

/-- For `L·T ≥ 1` the ramp equals one at `t = T`. -/
theorem ramp_terminal {T L : ℝ} (hLT : 1 ≤ L * T) : ramp T L T = 1 := by
  simp only [ramp, sub_self, mul_zero, Real.exp_zero]
  exact div_self (denominator_pos hLT).ne'

/-- The ramp has derivative `rampDerivative`. -/
theorem ramp_hasDerivAt (T L t : ℝ) : HasDerivAt (ramp T L) (rampDerivative T L t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (L * (s - T)) - Real.exp (-L * T))
      (L * Real.exp (L * (t - T))) t := by
    cas
  exact h.div_const (1 - Real.exp (-L * T))

/-- The ramp is continuous. -/
theorem ramp_continuous (T L : ℝ) : Continuous (ramp T L) :=
  continuous_iff_continuousAt.2 fun t ↦ (ramp_hasDerivAt T L t).continuousAt

/-- The ramp derivative is continuous. -/
theorem rampDerivative_continuous (T L : ℝ) : Continuous (rampDerivative T L) := by
  unfold rampDerivative
  fun_prop

/-- The ramp is nonnegative for `t ≥ 0`. -/
private theorem ramp_nonneg {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T)
    (ht : 0 ≤ t) : 0 ≤ ramp T L t := by
  apply div_nonneg _ (denominator_pos hLT).le
  apply sub_nonneg.mpr (Real.exp_le_exp.mpr _)
  nlinarith only [mul_nonneg hL ht]

/-- The ramp is at most `2e^{L(t−T)}`. -/
private theorem ramp_le_exp {T L t : ℝ} (hLT : 1 ≤ L * T) :
    ramp T L t ≤ 2 * Real.exp (L * (t - T)) := by
  apply (div_le_iff₀ (denominator_pos hLT)).2
  have hm := mul_le_mul_of_nonneg_right (denominator_lower hLT)
    (Real.exp_nonneg (L * (t - T)))
  nlinarith only [hm, Real.exp_nonneg (-L * T)]

/-- The ramp derivative is nonnegative. -/
private theorem rampDerivative_nonneg {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) :
    0 ≤ rampDerivative T L t :=
  div_nonneg (mul_nonneg hL (Real.exp_nonneg _)) (denominator_pos hLT).le

/-- The ramp derivative is at most `2L e^{L(t−T)}`. -/
private theorem rampDerivative_le_exp {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) :
    rampDerivative T L t ≤ 2 * L * Real.exp (L * (t - T)) := by
  apply (div_le_iff₀ (denominator_pos hLT)).2
  have hm := mul_le_mul_of_nonneg_right (denominator_lower hLT)
    (mul_nonneg hL (Real.exp_nonneg (L * (t - T))))
  nlinarith only [hm]

/-- The squared ramp is at most `4e^{2L(t−T)}`. -/
private theorem ramp_sq_le {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) (ht : 0 ≤ t) :
    ramp T L t ^ 2 ≤ 4 * Real.exp (2 * L * (t - T)) := by
  have hp := pow_le_pow_left₀ (ramp_nonneg hL hLT ht) (ramp_le_exp (t := t) hLT) 2
  have he : Real.exp (L * (t - T)) ^ 2 = Real.exp (2 * L * (t - T)) := by
    cas
  simpa only [mul_pow, he, show (2 : ℝ) ^ 2 = 4 by norm_num] using hp

/-- The squared ramp derivative is at most `4L² e^{2L(t−T)}`. -/
private theorem rampDerivative_sq_le {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) :
    rampDerivative T L t ^ 2 ≤ (4 * L ^ 2) * Real.exp (2 * L * (t - T)) := by
  have hp := pow_le_pow_left₀ (rampDerivative_nonneg (t := t) hL hLT)
    (rampDerivative_le_exp (t := t) hL hLT) 2
  have he : Real.exp (L * (t - T)) ^ 2 = Real.exp (2 * L * (t - T)) := by cas
  simpa only [mul_pow, he, show (2 : ℝ) ^ 2 = 4 by norm_num] using hp

/-- `∫₀ᵀ e^{2L(t−T)} dt ≤ 1/(2L)`. -/
private theorem exp_kernel_integral_le {T L : ℝ} (hL : 0 < L) :
    (∫ t in 0..T, Real.exp (2 * L * (t - T))) ≤ 1 / (2 * L) := by
  calc
    (∫ t in 0..T, Real.exp (2 * L * (t - T))) =
        (1 - Real.exp (2 * L * (0 - T))) / (2 * L) := by
      cas using hL
    _ ≤ 1 / (2 * L) := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.exp_nonneg _)) (by positivity)

/-- For `L·T ≥ 1`, `∫₀ᵀ ramp² ≤ 2/L`. -/
theorem ramp_energy {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hLT : 1 ≤ L * T) :
    (∫ t in 0..T, ramp T L t ^ 2) ≤ 2 / L := by
  have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * L * (t - T))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((ramp_continuous T L).pow 2).intervalIntegrable 0 T)
    ((continuous_const.mul hc).intervalIntegrable (a := 0) (b := T))
    (fun t ht ↦ ramp_sq_le hL.le hLT ht.1)
  change (∫ t in 0..T, ramp T L t ^ 2) ≤
    ∫ t in 0..T, 4 * Real.exp (2 * L * (t - T)) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    (∫ t in 0..T, ramp T L t ^ 2) ≤ 4 * (∫ t in 0..T, Real.exp (2 * L * (t - T))) := hi
    _ ≤ 4 * (1 / (2 * L)) := mul_le_mul_of_nonneg_left (exp_kernel_integral_le hL) (by norm_num)
    _ = 2 / L := by ring

/-- For `L·T ≥ 1`, `∫₀ᵀ ramp′² ≤ 2L`. -/
theorem rampDerivative_energy {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (hLT : 1 ≤ L * T) :
    (∫ t in 0..T, rampDerivative T L t ^ 2) ≤ 2 * L := by
  have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * L * (t - T))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((rampDerivative_continuous T L).pow 2).intervalIntegrable 0 T)
    ((continuous_const.mul hc).intervalIntegrable (a := 0) (b := T))
    (fun t _ ↦ rampDerivative_sq_le (t := t) hL.le hLT)
  change (∫ t in 0..T, rampDerivative T L t ^ 2) ≤
    ∫ t in 0..T, (4 * L ^ 2) * Real.exp (2 * L * (t - T)) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    (∫ t in 0..T, rampDerivative T L t ^ 2) ≤
        (4 * L ^ 2) * (∫ t in 0..T, Real.exp (2 * L * (t - T))) := hi
    _ ≤ (4 * L ^ 2) * (1 / (2 * L)) :=
      mul_le_mul_of_nonneg_left (exp_kernel_integral_le hL) (by positivity)
    _ = 2 * L := by cas using hL

end Euler.TerminalLayerRamp
