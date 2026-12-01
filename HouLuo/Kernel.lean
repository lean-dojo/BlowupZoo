/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CAS.ExactTactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The kernel of the Hou–Luo velocity

For a vorticity `ω` of period `L` that is odd at `0`, Lemma 4.1 of Choi, Hou, Kiselev, Luo, Šverák
and Yao writes the velocity (4.1) on `[0, L / 2]` as

`u (x) cot (μ x) = -(1 / π) ∫₀^{L/2} K (x, y) ω (y) cot (μ y) dy`, `μ = π / L`,

which is (4.2), with the kernel (4.3)

`K (x, y) = s log |(s + 1) / (s - 1)|`, `s = tan (μ y) / tan (μ x)`.

This file studies the kernel as a function `HouLuo.kernel` of `s` and proves the properties (a),
(b) and (c) of Lemma 4.1 in this variable. The paper expands `K` in powers of `s` or of `s⁻¹`.
Here the bounds come from the two estimates of `log ((1 + s) / (1 - s))` by its series in
Mathlib, `Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`.

At `s = 1` Lean's value is `kernel 1 = 0`, because `log |2 / 0| = log 0 = 0`. The paper excludes
this point, where `K` is infinite.

## Main results

* `HouLuo.kernel_nonneg`: `kernel s ≥ 0` for `s ≥ 0`. Lemma 4.1 (a).
* `HouLuo.two_le_kernel`: `kernel s ≥ 2` for `s > 1`. First half of Lemma 4.1 (b).
* `HouLuo.antitoneOn_kernel`: `kernel` is nonincreasing on `(1, ∞)`. Since `s` decreases in `x`,
  this is `K_x ≥ 0` for `x < y`, the second half of Lemma 4.1 (b).
* `HouLuo.two_mul_sq_le_kernel`: `kernel s ≥ 2 s²` for `0 ≤ s < 1`. First half of Lemma 4.1 (c).
* `HouLuo.monotoneOn_kernel`: `kernel` is nondecreasing on `[0, 1)`. Since `s` decreases in `x`,
  this is `K_x ≤ 0` for `y < x`, the second half of Lemma 4.1 (c).
* `HouLuo.two_mul_div_le_log`: `log |(s + 1) / (s - 1)| ≥ 2 s / (s² + 1)` for `s > 0`, `s ≠ 1`,
  the inequality that the proof of Lemma 4.2 takes from (b) and (c).
* `HouLuo.hasDerivAt_kernel`: the derivative `log |(s + 1) / (s - 1)| - 2 s / (s² - 1)` of the
  kernel for `s ≠ ±1`, the bracket in the formula for `K_x` in the proof of Lemma 4.2.

The symmetry `HouLuo.kernel_inv`, the bounds `HouLuo.two_le_kernel_add_kernel_inv` and
`HouLuo.kernel_le`, and `HouLuo.measurable_kernel` are used in `HouLuo.Convolution`.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, Lemma 4.1, (4.2),
  (4.3) and the proof of Lemma 4.2. <https://doi.org/10.1002/cpa.21697>
  <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open Set Real

namespace HouLuo

/-- The kernel `s log |(s + 1) / (s - 1)|` of (4.3), as a function of
`s = tan (μ y) / tan (μ x)`. -/
def kernel (s : ℝ) : ℝ := s * log |(s + 1) / (s - 1)|

/-- `kernel 1 = 0`, by Lean's values `2 / 0 = 0` and `log 0 = 0`. -/
@[simp]
theorem kernel_one : kernel 1 = 0 := by simp [kernel]

/-- For `0 ≤ s < 1` the logarithm in the kernel is `log ((1 + s) / (1 - s))`. -/
theorem log_abs_div_of_lt_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    log |(s + 1) / (s - 1)| = log ((1 + s) / (1 - s)) := by
  rw [abs_div, abs_of_nonneg (by cas : (0 : ℝ) ≤ s + 1),
    abs_of_neg (by cas : s - 1 < 0), neg_sub, add_comm s 1]

/-- The logarithm in the kernel does not change under `s ↦ s⁻¹`. -/
theorem log_abs_div_inv (s : ℝ) :
    log |(s⁻¹ + 1) / (s⁻¹ - 1)| = log |(s + 1) / (s - 1)| := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [inv_zero]
  · have h : (s⁻¹ + 1) / (s⁻¹ - 1) = -((s + 1) / (s - 1)) := by cas using [hs]
    rw [h, abs_neg]

/-- `log |(s + 1) / (s - 1)| ≥ 2 s` for `0 ≤ s < 1`: the first term of the series of
`log ((1 + s) / (1 - s))`. -/
theorem two_mul_le_log_abs_div {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    2 * s ≤ log |(s + 1) / (s - 1)| := by
  have h : s ≤ 1 / 2 * log ((1 + s) / (1 - s)) := by
    simpa using sum_range_le_log_div hs hs1 1
  rw [log_abs_div_of_lt_one hs hs1]
  cas

/-- `log |(s + 1) / (s - 1)| ≤ 2 s / (1 - s²)` for `0 ≤ s < 1`: the series of
`log ((1 + s) / (1 - s))` is dominated by a geometric series. -/
theorem log_abs_div_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    log |(s + 1) / (s - 1)| ≤ 2 * s / (1 - s ^ 2) := by
  have h : 1 / 2 * log ((1 + s) / (1 - s)) ≤ s / (1 - s ^ 2) := by
    simpa using log_div_le_sum_range_add hs hs1 0
  rw [log_abs_div_of_lt_one hs hs1, mul_div_assoc]
  cas

/-- **Lemma 4.1 (c), first half.** `kernel s ≥ 2 s²` for `0 ≤ s < 1`. -/
theorem two_mul_sq_le_kernel {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) : 2 * s ^ 2 ≤ kernel s :=
  calc 2 * s ^ 2 = s * (2 * s) := by cas
    _ ≤ kernel s := mul_le_mul_of_nonneg_left (two_mul_le_log_abs_div hs hs1) hs

/-- **Lemma 4.1 (b), first half.** `kernel s ≥ 2` for `s > 1`. -/
theorem two_le_kernel {s : ℝ} (hs : 1 < s) : 2 ≤ kernel s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have h := two_mul_le_log_abs_div (inv_nonneg.mpr hs0.le) (inv_lt_one_of_one_lt₀ hs)
  rw [log_abs_div_inv] at h
  calc (2 : ℝ) = s * (2 * s⁻¹) := by cas using [hs0.ne']
    _ ≤ kernel s := mul_le_mul_of_nonneg_left h hs0.le

/-- **Lemma 4.1 (a).** `kernel s ≥ 0` for `s ≥ 0`. At `s = 1` this holds by Lean's value
`kernel 1 = 0`; the paper excludes `x = y`. -/
theorem kernel_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ kernel s := by
  rcases lt_trichotomy s 1 with h | rfl | h
  · exact (mul_nonneg zero_le_two (sq_nonneg s)).trans (two_mul_sq_le_kernel hs h)
  · exact kernel_one.ge
  · exact zero_le_two.trans (two_le_kernel h)

/-- **Lemma 4.1 (c), second half**, in the variable `s`. The kernel is nondecreasing on
`[0, 1)`. Since `s` decreases in `x`, this is `K_x ≤ 0` for `y < x`. -/
theorem monotoneOn_kernel : MonotoneOn kernel (Ico 0 1) := by
  intro a ha b hb hab
  have hL : log |(a + 1) / (a - 1)| ≤ log |(b + 1) / (b - 1)| := by
    rw [log_abs_div_of_lt_one ha.1 ha.2, log_abs_div_of_lt_one hb.1 hb.2]
    refine log_le_log (div_pos (by cas using [ha.1]) (by cas using [ha.2])) ?_
    rw [div_le_div_iff₀ (by cas using [ha.2] : (0 : ℝ) < 1 - a)
      (by cas using [hb.2] : (0 : ℝ) < 1 - b)]
    cas using [hab]
  exact mul_le_mul hab hL
    ((mul_nonneg zero_le_two ha.1).trans (two_mul_le_log_abs_div ha.1 ha.2)) hb.1

/-- `log |(s + 1) / (s - 1)| ≥ 2 s / (s² + 1)` for `s > 0`, `s ≠ 1`: the inequality used in the
proof of Lemma 4.2. -/
theorem two_mul_div_le_log {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    2 * s / (s ^ 2 + 1) ≤ log |(s + 1) / (s - 1)| := by
  rcases hs1.lt_or_gt with h | h
  · exact (div_le_self (mul_nonneg zero_le_two hs.le)
      (le_add_of_nonneg_left (sq_nonneg s))).trans (two_mul_le_log_abs_div hs.le h)
  · have h2 := two_mul_le_log_abs_div (inv_nonneg.mpr hs.le) (inv_lt_one_of_one_lt₀ h)
    rw [log_abs_div_inv] at h2
    refine le_trans ?_ h2
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * s⁻¹ * (s ^ 2 + 1) = 2 * s + 2 * s⁻¹ := by cas using [hs.ne']
    rw [e]
    cas using [inv_pos.mpr hs]

/-- The kernel at `s⁻¹`: `kernel s⁻¹ = kernel s / s²`. -/
theorem kernel_inv (s : ℝ) : kernel s⁻¹ = kernel s / s ^ 2 := by
  unfold kernel
  rw [log_abs_div_inv]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · generalize log |(s + 1) / (s - 1)| = L
    cas using [hs]

/-- `kernel s + kernel s⁻¹ ≥ 2` for `s > 0`, `s ≠ 1`. -/
theorem two_le_kernel_add_kernel_inv {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    2 ≤ kernel s + kernel s⁻¹ := by
  have h := two_mul_div_le_log hs hs1
  rw [div_le_iff₀ (by positivity)] at h
  have hp := mul_nonneg (sub_nonneg.mpr h) (inv_pos.mpr hs).le
  have hT : kernel s + kernel s⁻¹ - 2 =
      (log |(s + 1) / (s - 1)| * (s ^ 2 + 1) - 2 * s) * s⁻¹ := by
    rw [kernel_inv, kernel]
    generalize log |(s + 1) / (s - 1)| = L
    cas using [hs.ne']
  cas

/-- `kernel s ≤ 2 s / (s - 1)` for `s > 1`. -/
theorem kernel_le {s : ℝ} (hs : 1 < s) : kernel s ≤ 2 * s / (s - 1) := by
  have h0 : 0 < s - 1 := sub_pos.mpr hs
  have hq : 0 < (s + 1) / (s - 1) := div_pos (by cas) h0
  have e : s * ((s + 1) / (s - 1) - 1) = 2 * s / (s - 1) := by cas using [h0.ne']
  rw [kernel, abs_of_pos hq, ← e]
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hq) (by cas)

/-- The kernel is measurable. -/
@[fun_prop]
theorem measurable_kernel : Measurable kernel := by
  change Measurable fun s : ℝ ↦ s * log |(s + 1) / (s - 1)|
  fun_prop

/-- For `s ≠ 1` and `s ≠ -1` the kernel has the derivative
`log |(s + 1) / (s - 1)| - 2 s / (s² - 1)`. -/
theorem hasDerivAt_kernel {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) :
    HasDerivAt kernel (log |(s + 1) / (s - 1)| - 2 * s / (s ^ 2 - 1)) s := by
  have hm : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hp : s + 1 ≠ 0 := fun h ↦ h2 (by cas)
  have hd : HasDerivAt (fun t : ℝ ↦ (t + 1) / (t - 1))
      ((1 * (s - 1) - (s + 1) * 1) / (s - 1) ^ 2) s :=
    ((hasDerivAt_id' s).add_const 1).fun_div ((hasDerivAt_id' s).sub_const 1) hm
  have h := (hasDerivAt_id' s).fun_mul (hd.log (div_ne_zero hp hm))
  have hk : kernel = fun t ↦ t * log ((t + 1) / (t - 1)) := by
    funext t
    rw [kernel, log_abs]
  have hsq : s ^ 2 - 1 ≠ 0 := fun h ↦ mul_ne_zero hm hp (by cas using [h])
  rw [hk, log_abs]
  refine h.congr_deriv ?_
  generalize log ((s + 1) / (s - 1)) = L
  cas using [hm, hp, hsq]

/-- **Lemma 4.1 (b), second half**, in the variable `s`. The kernel is nonincreasing on
`(1, ∞)`. Since `s` decreases in `x`, this is `K_x ≥ 0` for `x < y`. -/
theorem antitoneOn_kernel : AntitoneOn kernel (Ioi 1) := by
  have hd : ∀ s ∈ Ioi (1 : ℝ), HasDerivAt kernel
      (log |(s + 1) / (s - 1)| - 2 * s / (s ^ 2 - 1)) s := fun s hs ↦
    hasDerivAt_kernel (show (1 : ℝ) < s from hs).ne'
      (by cas using [show (1 : ℝ) < s from hs] : (-1 : ℝ) < s).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Ioi] at hs
  have hs1 : (1 : ℝ) < s := hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  rw [(hd s hs).deriv, sub_nonpos]
  have h := log_abs_div_le (inv_nonneg.mpr hs0.le) (inv_lt_one_of_one_lt₀ hs1)
  rw [log_abs_div_inv] at h
  refine h.trans (le_of_eq ?_)
  have h4 : s ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hs1 two_ne_zero)).ne'
  cas using [hs0.ne', h4]

end HouLuo
