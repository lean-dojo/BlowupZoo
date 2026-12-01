/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Quadrature.LogTranslation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CAS.ExactTactic

/-!
# The reflected logarithmic kernel at the origin

The even reflection cancels the first-order far-field kernel. Its absolute
integral grows at most linearly with the target coordinate, without an additional
logarithmic factor. This estimate applies to the constant third spline jets.
-/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Subtract the origin value after adding the two reflected logarithms. -/
def evenLogOriginKernel (x y : ℝ) : ℝ :=
  Real.log (y - x) + Real.log (y + x) - 2 * Real.log y

/-- All three logarithms are integrable, including at the moving singularity. -/
theorem intervalIntegrable_evenLogOriginKernel (x a b : ℝ) :
    IntervalIntegrable (evenLogOriginKernel x) volume a b := by
  have hm : IntervalIntegrable (fun y ↦ Real.log (y - x)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log' (a := a - x) (b := b - x)).comp_sub_right x
  have hp : IntervalIntegrable (fun y ↦ Real.log (y + x)) volume a b := by
    simpa only [sub_neg_eq_add, add_neg_cancel_right] using
      (intervalIntegrable_log' (a := a + x) (b := b + x)).comp_sub_right (-x)
  exact (hm.add hp).sub (intervalIntegrable_log'.const_mul 2)

/-- The signed integral is a second difference of the convex function `y log y`. -/
private theorem integral_evenLogOriginKernel (x R : ℝ) :
    (∫ y in (0 : ℝ)..R, evenLogOriginKernel x y) =
      (R - x) * Real.log (R - x) + (R + x) * Real.log (R + x) -
        2 * R * Real.log R := by
  have he (y : ℝ) : evenLogOriginKernel x y =
      (Real.log (y - x) - Real.log y) +
        (Real.log (y - -x) - Real.log y) := by
    unfold evenLogOriginKernel
    simp only [sub_neg_eq_add]
    cas
  simp_rw [he]
  have hd (d : ℝ) : IntervalIntegrable (fun y ↦ Real.log (y - d) - Real.log y)
      volume (0 : ℝ) R := by
    have h : IntervalIntegrable (fun y ↦ Real.log (y - d)) volume (0 : ℝ) R := by
      simpa only [sub_add_cancel] using
        (intervalIntegrable_log' (a := 0 - d) (b := R - d)).comp_sub_right d
    exact h.sub intervalIntegrable_log'
  rw [intervalIntegral.integral_add (hd x) (hd (-x)), integral_log_translation_signed,
    integral_log_translation_signed]
  simp only [zero_sub, Real.log_neg_eq_log, zero_mul, add_zero,
    sub_neg_eq_add]
  cas

/-- The signed reflected displacement has nonnegative integral beyond its target. -/
private theorem integral_evenLogOriginKernel_nonneg {x R : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    0 ≤ ∫ y in (0 : ℝ)..R, evenLogOriginKernel x y := by
  rw [integral_evenLogOriginKernel]
  have h := Real.convexOn_mul_log.2
    (show R - x ∈ Ici (0 : ℝ) from sub_nonneg.mpr hxR)
    (show R + x ∈ Ici (0 : ℝ) by change 0 ≤ R + x; linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (R - x) + (1 / 2) * (R + x) = R by cas] at h
  linarith

/-- Before the target, only the positive part of the kernel needs an upper bound. -/
private theorem abs_evenLogOriginKernel_le_before {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    |evenLogOriginKernel x y| ≤
      4 * (Real.log x - Real.log y) - evenLogOriginKernel x y := by
  have hx : 0 < x := hy.trans hyx
  have hm : 0 < x - y := sub_pos.mpr hyx
  have hp : 0 < y + x := by linarith
  have hlog := Real.log_le_log (mul_pos hm hp)
    (show (x - y) * (y + x) ≤ x ^ 2 by nlinarith [sq_nonneg y])
  rw [Real.log_mul hm.ne' hp.ne', Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have he : Real.log (y - x) = Real.log (x - y) := by
    rw [show y - x = -(x - y) by cas, Real.log_neg_eq_log]
  have hnonneg : 0 ≤ Real.log x - Real.log y :=
    sub_nonneg.mpr (Real.log_le_log hy hyx.le)
  unfold evenLogOriginKernel
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith

/-- Past the target the reflected logarithmic displacement is nonpositive. -/
private theorem evenLogOriginKernel_nonpos_after {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    evenLogOriginKernel x y ≤ 0 := by
  have hm : 0 < y - x := sub_pos.mpr hxy
  have hp : 0 < y + x := by linarith
  have hlog := Real.log_le_log (mul_pos hm hp)
    (show (y - x) * (y + x) ≤ y ^ 2 by nlinarith [sq_nonneg x])
  rw [Real.log_mul hm.ne' hp.ne', Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold evenLogOriginKernel
  linarith

/-- Even reflection removes the logarithmic loss in the origin translation modulus. -/
theorem integral_abs_evenLogOriginKernel_le {x R : ℝ} (hx : 0 < x) (hxR : x ≤ R) :
    (∫ y in (0 : ℝ)..R, |evenLogOriginKernel x y|) ≤ 4 * x := by
  have hleft : (∫ y in (0 : ℝ)..x, |evenLogOriginKernel x y|) ≤
      4 * x - ∫ y in (0 : ℝ)..x, evenLogOriginKernel x y := by
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hx.le
      (intervalIntegrable_evenLogOriginKernel x 0 x).abs
      (((intervalIntegrable_const.sub intervalIntegrable_log').const_mul 4).sub
        (intervalIntegrable_evenLogOriginKernel x 0 x))
      (fun y hy ↦ abs_evenLogOriginKernel_le_before hy.1 hy.2)
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_const.sub intervalIntegrable_log').const_mul 4)
        (intervalIntegrable_evenLogOriginKernel x 0 x),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
      intervalIntegral.integral_const, integral_log] at hb
    simp only [sub_zero, smul_eq_mul, Real.log_zero, zero_mul] at hb
    linarith
  have hright : (∫ y in x..R, |evenLogOriginKernel x y|) =
      -(∫ y in x..R, evenLogOriginKernel x y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hxR] at hy
    exact abs_of_nonpos (evenLogOriginKernel_nonpos_after hx.le hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_evenLogOriginKernel x 0 x).abs
    (intervalIntegrable_evenLogOriginKernel x x R).abs, hright]
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_evenLogOriginKernel x 0 x)
    (intervalIntegrable_evenLogOriginKernel x x R)
  have hn := integral_evenLogOriginKernel_nonneg hx.le hxR
  linarith

/-- Past the target, the squared distance gap controls the reflected logarithm. -/
theorem abs_evenLogOriginKernel_le_div {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    |evenLogOriginKernel x y| ≤ x ^ 2 / (y ^ 2 - x ^ 2) := by
  have hy0 : 0 < y := hx.trans_lt hxy
  have hm : 0 < y - x := sub_pos.mpr hxy
  have hp : 0 < y + x := by linarith
  have hd0 : 0 < y ^ 2 - x ^ 2 := by nlinarith [mul_pos hm hp]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hy0) hd0)
  rw [Real.log_div (ne_of_gt (sq_pos_of_pos hy0)) hd0.ne',
    show y ^ 2 - x ^ 2 = (y - x) * (y + x) by cas,
    Real.log_mul hm.ne' hp.ne', Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have he : y ^ 2 / ((y - x) * (y + x)) - 1 = x ^ 2 / (y ^ 2 - x ^ 2) := by
    cas using hm.ne' hp.ne' hd0.ne'
  rw [he] at hlog
  rw [abs_of_nonpos (evenLogOriginKernel_nonpos_after hx hxy)]
  unfold evenLogOriginKernel
  linarith

/-- Beyond source coordinate two, the reflected displacement has a quadratic bound. -/
theorem abs_evenLogOriginKernel_le_far {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : 2 ≤ y) :
    |evenLogOriginKernel x y| ≤ x ^ 2 / 3 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hd : 3 ≤ y ^ 2 - x ^ 2 := by nlinarith
  exact (abs_evenLogOriginKernel_le_div hx.1 (by linarith [hx.2])).trans
    (div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hd)

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
