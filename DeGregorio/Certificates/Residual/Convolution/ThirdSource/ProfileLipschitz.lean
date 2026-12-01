/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.JetVariation

/-!
# The sharp profile modulus on the reflected support

The checked first jet gives the same Lipschitz constant on both halves of the
support. Across the origin, the zero value joins the two estimates without
doubling the constant. This modulus is used to move a target profile factor
inside the third-source logarithmic integral.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

private theorem abs_profile_sub_le_nonneg {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) (hy : y ∈ Icc (0 : ℝ) 10) :
    |interpolatedProfile GlobalReplay.candidateSlopes x -
      interpolatedProfile GlobalReplay.candidateSlopes y| ≤
        (501 / 500) * |x - y| := by
  have he (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 10) :
      interpolatedProfile GlobalReplay.candidateSlopes z =
        (referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh z :=
    (referenceInput GlobalReplay.candidateSlopes).compactOddProfile_eq_assembled referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints GlobalReplay.candidateSlopes).1
      (by simpa only [referenceMesh_endpoints.2] using hz)
  rw [he x hx, he y hy]
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator
      referenceMesh |>.differentiable_one z)
    (fun z hz ↦ show ‖deriv ((referenceInput GlobalReplay.candidateSlopes).assembledEvaluator
      referenceMesh) z‖ ≤ (501 / 500 : ℝ) by
      simpa only [Real.norm_eq_abs] using abs_candidate_assembled_deriv_le hz) hy hx
  simpa only [Real.norm_eq_abs] using h

private theorem abs_profile_sub_le_ordered {x y : ℝ}
    (hx : x ∈ Icc (-10 : ℝ) 10) (hy : y ∈ Icc (-10 : ℝ) 10) (hxy : x ≤ y) :
    |interpolatedProfile GlobalReplay.candidateSlopes x -
      interpolatedProfile GlobalReplay.candidateSlopes y| ≤
        (501 / 500) * |x - y| := by
  by_cases hx0 : 0 ≤ x
  · exact abs_profile_sub_le_nonneg ⟨hx0, hx.2⟩ ⟨hx0.trans hxy, hy.2⟩
  by_cases hy0 : y ≤ 0
  · have h := abs_profile_sub_le_nonneg
      (show -x ∈ Icc (0 : ℝ) 10 by constructor <;> linarith [hx.1])
      (show -y ∈ Icc (0 : ℝ) 10 by constructor <;> linarith [hy.1])
    rw [odd_interpolatedProfile _ x, odd_interpolatedProfile _ y] at h
    simpa only [neg_sub_neg, abs_sub_comm] using h
  have hzero : interpolatedProfile GlobalReplay.candidateSlopes 0 = 0 :=
    (referenceInput GlobalReplay.candidateSlopes).compactOddProfile_zero referenceMesh
  have ha := abs_profile_sub_le_nonneg
    (show -x ∈ Icc (0 : ℝ) 10 by constructor <;> linarith [hx.1])
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num)
  have hb := abs_profile_sub_le_nonneg
    (show y ∈ Icc (0 : ℝ) 10 by exact ⟨by linarith, hy.2⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num)
  rw [odd_interpolatedProfile _ x] at ha
  simp only [hzero, sub_zero, abs_neg,
    abs_of_nonneg (show 0 ≤ y by linarith)] at ha hb
  rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]
  have h := abs_sub (interpolatedProfile GlobalReplay.candidateSlopes x)
    (interpolatedProfile GlobalReplay.candidateSlopes y)
  rw [abs_of_nonpos (show x ≤ 0 by linarith)] at ha
  linarith

/-- Odd reflection preserves the checked constant `1.002` throughout the support. -/
theorem abs_profile_sub_le {x y : ℝ}
    (hx : x ∈ Icc (-10 : ℝ) 10) (hy : y ∈ Icc (-10 : ℝ) 10) :
    |interpolatedProfile GlobalReplay.candidateSlopes x -
      interpolatedProfile GlobalReplay.candidateSlopes y| ≤
        (501 / 500) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_profile_sub_le_ordered hx hy hxy
  · simpa only [abs_sub_comm] using abs_profile_sub_le_ordered hy hx hyx

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
