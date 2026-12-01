/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.SharpJets
public import DeGregorio.Certificates.Residual.Quadrature.LogConvolution
public import DeGregorio.Certificates.Residual.Quadrature.SupportLog

/-!
# Source variation and endpoint decay

The assembled candidate is continuously differentiable even at its knots.
Its uniform first-jet bound controls source differences and decay at the
support endpoint. The same source bound controls the logarithmic convolution
that represents the velocity gradient.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- The assembled candidate has the same first-jet bound across all knots. -/
theorem abs_candidate_assembled_deriv_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |deriv ((referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh) x| ≤
      501 / 500 := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by decide)
    (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using hx)
  rw [HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hi]
  exact abs_candidate_first_jet_le i hi

/-- The profile's zero endpoint value supplies a linear vanishing factor on every panel. -/
theorem abs_candidate_jet_le_endpoint (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| ≤ (501 / 500) * (10 - x) := by
  let f := (referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh
  have hf : ContDiff ℝ 1 f :=
    (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
  have hs := mem_support_of_mem_referencePanel i hx
  have h10 : f 10 = 0 := by
    dsimp only [f]
    rw [← referenceMesh_endpoints.2, HermiteData.assembledEvaluator_knot _ _ (by decide)]
    exact (referenceInput_endpoints _).2
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hf.differentiable_one y)
    (fun y hy ↦ show ‖deriv f y‖ ≤ (501 / 500 : ℝ) by
      simpa only [Real.norm_eq_abs] using abs_candidate_assembled_deriv_le hy)
    hs (show (10 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num)
  rw [h10, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  dsimp only [f] at h
  rw [HermiteData.assembledEvaluator_eq_piece _ _ i hx] at h
  exact h

/-- Within a closed panel, the first-jet bound controls the source displacement. -/
theorem abs_candidate_jet_sub_le (i : Fin 8000) {x m : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hm : m ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x -
      (profilePanel GlobalReplay.candidateSlopes i).eval m| ≤
      (501 / 500) * |x - m| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (profilePanel GlobalReplay.candidateSlopes i).differentiableAt)
    (fun y hy ↦ show ‖deriv (profilePanel GlobalReplay.candidateSlopes i).eval y‖ ≤
        (501 / 500 : ℝ) by
      rw [Polynomial.deriv, Real.norm_eq_abs]
      exact abs_candidate_first_jet_le i hy)
    (convex_Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) hm hx
  simpa only [Real.norm_eq_abs] using h

/-- The velocity gradient changes by less than `0.006` over a half-cell. -/
theorem abs_candidate_velocity_deriv_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600) :
    |deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
      deriv (interpolatedVelocity GlobalReplay.candidateSlopes) m| ≤ 3 / 500 := by
  have h := abs_reflectedPolynomialLogSum_sub_le_half_cell
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative)
    (s := 1) (M := 501 / 500) (by norm_num) (by norm_num)
    (fun i y hy ↦ abs_candidate_first_jet_le i hy) hx hm hxm
  simp only [reflectedPolynomialLogSum, one_mul] at h
  rw [(hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv,
    (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes m).deriv,
    hilbertPV_interpolatedProfile_eq_panels, hilbertPV_interpolatedProfile_eq_panels,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ Real.pi_pos).mpr
  linarith [Real.pi_gt_three]

end DeGregorio.Certificates.Residual.Convolution
