/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.JumpPrimitive
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Integrated divided-velocity jump error after the first cell

The knot-logarithm energy controls both terms of the divided third
velocity derivative. The weighted primitive gains five powers before division,
so its square costs only an integrable inverse cube away from the first cell.
No pointwise logarithm enclosure at an interior knot is required.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The weighted logarithmic primitive is continuous, including all interior knots. -/
private theorem continuousOn_candidateThirdBoundaryError_moment :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y)
      (Icc (0 : ℝ) 1) := by
  have he : IntervalIntegrable candidateThirdBoundaryError volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
      ((memLp_candidateThirdBoundaryError_origin
        (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 10)).integrable (by norm_num))
  have h := intervalIntegral.continuousOn_primitive_interval'
    (he.continuousOn_mul (continuous_id.pow 2).continuousOn) left_mem_uIcc
  simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Pi.pow_apply, id_eq] using h

/-- The explicit third divided jump contribution belongs to L² after the first cell. -/
theorem memLp_candidateDividedThirdJump_interior :
    MemLp candidateDividedThirdJump 2
      (volume.restrict (Ioc (1 / 800 : ℝ) 1)) := by
  have he := memLp_candidateThirdBoundaryError.mono_measure
    (Measure.restrict_mono
      (Ioc_subset_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 800) (by norm_num : (1 : ℝ) ≤ 10))
      le_rfl)
  have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc (1 / 800 : ℝ) 1) :=
    continuousOn_id.inv₀ fun x hx ↦ by
      change x ≠ 0
      linarith [hx.1]
  have hinv : MemLp (fun x : ℝ ↦ x⁻¹) ∞
      (volume.restrict (Ioc (1 / 800 : ℝ) 1)) :=
    hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hq : MemLp (fun x ↦ candidateThirdBoundaryError x / x) 2
      (volume.restrict (Ioc (1 / 800 : ℝ) 1)) := by
    simpa only [Pi.mul_def, div_eq_mul_inv] using he.mul hinv
  have hm : ContinuousOn (fun x ↦
      3 / x ^ 4 * ∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y)
      (Icc (1 / 800 : ℝ) 1) :=
    (continuousOn_const.div (continuousOn_id.pow 4)
      (fun x hx ↦ pow_ne_zero 4 (by
        change x ≠ 0
        linarith [hx.1]))).mul
        (continuousOn_candidateThirdBoundaryError_moment.mono
          (Icc_subset_Icc (by norm_num) le_rfl))
  unfold candidateDividedThirdJump
  simpa only [Pi.sub_apply, div_eq_mul_inv] using
    (hq.sub (hm.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self)).mul_const Real.pi⁻¹

/-- A complete continuum envelope for the squared divided jump error. -/
private theorem candidateDividedThirdJump_sq_le {x : ℝ}
    (hx : x ∈ Icc (1 / 800 : ℝ) 1) :
    candidateDividedThirdJump x ^ 2 ≤
      1280000 * candidateThirdBoundaryError x ^ 2 +
        18 / (5 * 10 ^ 13 * x ^ 3) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hπ : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have he : (candidateThirdBoundaryError x / x) ^ 2 ≤
      640000 * candidateThirdBoundaryError x ^ 2 := by
    rw [div_pow]
    have hlow : (1 / 640000 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
    have h := div_le_div_of_nonneg_left (sq_nonneg (candidateThirdBoundaryError x))
      (by norm_num : (0 : ℝ) < 1 / 640000) hlow
    convert h using 1
    ring
  have hm : ((∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / x ^ 4) ^ 2 ≤
      1 / (5 * 10 ^ 13 * x ^ 3) := by
    rw [div_pow]
    have h := div_le_div_of_nonneg_right
      (integral_candidateThirdBoundaryError_moment_sq_le ⟨hx0.le, by linarith [hx.2]⟩)
      (sq_nonneg (x ^ 4))
    convert h using 1
    cas using hx0.ne'
  unfold candidateDividedThirdJump
  rw [div_pow]
  calc
    _ ≤ (candidateThirdBoundaryError x / x -
        3 / x ^ 4 * ∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) ^ 2 :=
      div_le_self (sq_nonneg _) hπ
    _ ≤ 2 * (candidateThirdBoundaryError x / x) ^ 2 +
        18 * ((∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / x ^ 4) ^ 2 := by
      generalize candidateThirdBoundaryError x = e
      generalize (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) = a
      have h : 3 / x ^ 4 * a = 3 * (a / x ^ 4) := by cas
      rw [h]
      nlinarith [sq_nonneg (e / x + 3 * (a / x ^ 4))]
    _ ≤ _ := by
      rw [show 18 / (5 * 10 ^ 13 * x ^ 3) =
        18 * (1 / (5 * 10 ^ 13 * x ^ 3)) by cas]
      linarith

/-- The divided jump error has square integral at most `10⁻⁶` on all remaining cells. -/
theorem integral_candidateDividedThirdJump_sq_interior_le :
    (∫ x in (1 / 800 : ℝ)..1, candidateDividedThirdJump x ^ 2) ≤ 1 / 10 ^ 6 := by
  have he : IntervalIntegrable (fun x ↦ candidateThirdBoundaryError x ^ 2) volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      memLp_candidateThirdBoundaryError.integrable_sq
  have he' : IntervalIntegrable (fun x ↦ candidateThirdBoundaryError x ^ 2)
      volume (1 / 800) 1 := he.mono_set (by
        rw [uIcc_of_le (by norm_num : (1 / 800 : ℝ) ≤ 1),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
        exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hr : IntervalIntegrable (fun x : ℝ ↦ 18 / (5 * 10 ^ 13 * x ^ 3))
      volume (1 / 800) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1 / 800 : ℝ) ≤ 1)]
    apply continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.pow 3))
    intro x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (by
      change x ≠ 0
      linarith [hx.1]))
  have hj : IntervalIntegrable (fun x ↦ candidateDividedThirdJump x ^ 2)
      volume (1 / 800) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 800 : ℝ) ≤ 1)).2
      memLp_candidateDividedThirdJump_interior.integrable_sq
  have h := intervalIntegral.integral_mono_on (by norm_num : (1 / 800 : ℝ) ≤ 1)
    hj ((he'.const_mul 1280000).add hr) (fun x hx ↦ candidateDividedThirdJump_sq_le hx)
  rw [intervalIntegral.integral_add (he'.const_mul _) hr,
    intervalIntegral.integral_const_mul] at h
  have heBound := (intervalIntegral.integral_mono_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 800) (by norm_num : (1 / 800 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 10) (Filter.Eventually.of_forall fun x ↦ sq_nonneg
      (candidateThirdBoundaryError x)) he).trans integral_candidateThirdBoundaryError_sq_le
  have hi : (∫ x in (1 / 800 : ℝ)..1, 18 / (5 * 10 ^ 13 * x ^ 3)) =
      5759991 / 50000000000000 := by
    simp_rw [show ∀ x : ℝ, 18 / (5 * 10 ^ 13 * x ^ 3) =
      (18 / (5 * 10 ^ 13)) * (1 / x ^ 3) by intro x; cas]
    rw [intervalIntegral.integral_const_mul]
    have h : (∫ x in (1 / 800 : ℝ)..1, 1 / x ^ 3) = 639999 / 2 := by
      cas
    rw [h]
    norm_num
  rw [hi] at h
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
