/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.JetVariation
public import DeGregorio.Certificates.Residual.Normalization
public import PDE.Analysis.Fourier.HilbertTransform.CompactBounds

/-!
# Uniform candidate bounds for residual transfer

The exact and rounded spline slopes differ by less than `1.4 × 10⁻¹⁶`.
Transferring a residual enclosure therefore needs only coarse bounds on the
candidate factors. Here the checked first jet controls the profile and its
Lipschitz constant; the compact-support Hilbert estimate then controls velocity.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines PDE.Analysis
open scoped NNReal
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The first-jet bound and the zero right endpoint bound every panel value. -/
theorem abs_candidate_panel_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| ≤ 11 := by
  have h := Convolution.abs_candidate_jet_le_endpoint i hx
  have hs := mem_support_of_mem_referencePanel i hx
  linarith [hs.1]

/-- Odd reflection and zero extension preserve the positive-half value bound. -/
private theorem abs_candidate_profile_le (x : ℝ) :
    |interpolatedProfile GlobalReplay.candidateSlopes x| ≤ 11 := by
  have hpos : ∀ y ∈ Icc (0 : ℝ) 10,
      |interpolatedProfile GlobalReplay.candidateSlopes y| ≤ 11 := by
    intro y hy
    obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by decide)
      (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using hy)
    rw [interpolatedProfile_eq_panel _ i hi]
    exact abs_candidate_panel_le i hi
  by_cases hx : 10 ≤ |x|
  · rw [interpolatedProfile_eq_zero _ hx, abs_zero]
    norm_num
  · have hbound : |x| ≤ 10 := (lt_of_not_ge hx).le
    rcases le_or_gt 0 x with hnonneg | hneg
    · exact hpos x ⟨hnonneg, (le_abs_self x).trans hbound⟩
    · have h := hpos (-x) ⟨by linarith, (neg_le_abs x).trans hbound⟩
      simpa only [odd_interpolatedProfile _ x, abs_neg] using h

/-- Clamping and odd reflection give an explicit global Lipschitz constant. -/
theorem lipschitzWith_candidate_profile :
    LipschitzWith 4 (interpolatedProfile GlobalReplay.candidateSlopes) := by
  have hf : LipschitzOnWith 2
      ((referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh)
      (Icc (0 : ℝ) 10) := by
    apply (convex_Icc (0 : ℝ) 10).lipschitzOnWith_of_nnNorm_deriv_le
    · intro x _
      exact (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator
        referenceMesh |>.differentiable_one x
    · intro x hx
      apply NNReal.coe_le_coe.mp
      change |deriv ((referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh)
        x| ≤ (2 : ℝ)
      exact (Convolution.abs_candidate_assembled_deriv_le hx).trans (by norm_num)
  simpa only [interpolatedProfile, HermiteData.compactOddProfile,
    referenceMesh_endpoints.2, show (2 + 2 : ℝ≥0) = 4 by norm_num] using
      Calculus.lipschitzWith_compactOddExtension (by norm_num : (0 : ℝ) ≤ 10) hf

/-- Compact support and the checked profile bound control the velocity gradient. -/
theorem abs_candidate_velocity_deriv_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x| ≤ 200 := by
  rw [(hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv]
  have h := abs_hilbertPV_le_of_lipschitzWith_of_support lipschitzWith_candidate_profile
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)
    abs_candidate_profile_le (fun _ hy ↦ interpolatedProfile_eq_zero _ hy)
    (show |x| ≤ 10 by simpa only [abs_of_nonneg hx.1] using hx.2)
  apply h.trans
  apply (div_le_iff₀ Real.pi_pos).mpr
  norm_num
  linarith [Real.pi_gt_three]

/-- Integrating the velocity-gradient bound from its zero at the origin. -/
theorem abs_candidate_velocity_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |interpolatedVelocity GlobalReplay.candidateSlopes x| ≤ 2000 := by
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt)
    (fun y hy ↦ show ‖deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y‖ ≤
        (200 : ℝ) by simpa only [Real.norm_eq_abs] using abs_candidate_velocity_deriv_le hy)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num) hx
  simp only [interpolatedVelocity_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] at h
  linarith [hx.2]

/-- The checked normalization interval lies strictly inside the unit interval. -/
theorem abs_candidateNormalization_le : |candidateNormalization| ≤ 1 := by
  have h := candidateNormalization_mem
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

end DeGregorio.Certificates.Residual
