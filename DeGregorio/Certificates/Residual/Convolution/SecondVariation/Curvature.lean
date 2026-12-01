/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Support

/-!
# Curvature times the first profile jet

The curvature modulus retains its right endpoint logarithm. The remaining
source and reflected support terms have a uniform half-cell bound.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles
open CAS.Analysis (abs_log_sub_log_le)
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (candidateCurvature_eq candidateCurvatureLogSum
    referencePanel_ne_knot neg_referencePanel_ne_knot)
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The curvature variation on every open panel retains its endpoint logarithm. -/
private theorem abs_curvature_sub_midpoint_le_log (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (referenceMidpointQ i)| ≤
      11 / 4000 + (2 / 9) *
        |Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))| := by
  let m : ℝ := referenceMidpointQ i
  let l : ℝ := |Real.log (10 - x) - Real.log (10 - m)|
  have hl : 0 ≤ l := abs_nonneg _
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hxs := mem_support_of_mem_referencePanel i hxc
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hxm := abs_sub_referenceMidpoint_le i hxc
  have hplus := abs_log_sub_log_le (a := x + 10) (b := m + 10)
    (ε := 10) (by norm_num) (by linarith [hxs.1])
    (by dsimp [m]; linarith [hms.1])
  simp only [add_sub_add_right_eq_sub] at hplus
  have hp : |Real.log (x + 10) - Real.log (m + 10)| ≤ 1 / 16000 := by linarith
  have hlogs (y : ℝ) : Real.log (y - 10) = Real.log (10 - y) := by
    rw [← neg_sub, Real.log_neg_eq_log]
  have hlog : |(Real.log (x + 10) - Real.log (x - 10)) -
      (Real.log (m + 10) - Real.log (m - 10))| ≤ 1 / 16000 + l := by
    simp only [hlogs]
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; cas]
    exact (abs_sub _ _).trans (add_le_add hp le_rfl)
  have hsum := abs_candidate_curvature_log_sub_le sharpSource_checked hxs hms hxm
  have hs : |GlobalReplay.candidateSlopes (Fin.last 8000)| ≤ (2 / 3 : ℝ) :=
    abs_candidate_endpoint_slope_le.trans (by norm_num)
  have hprod := mul_le_mul hs hlog (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have ht := abs_add_le
    (candidateCurvatureLogSum x - candidateCurvatureLogSum m)
    (GlobalReplay.candidateSlopes (Fin.last 8000) *
      ((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))))
  rw [abs_mul] at ht
  rw [candidateCurvature_eq x (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx),
    candidateCurvature_eq (referenceMidpointQ i) (referencePanel_ne_knot i hm)
      (neg_referencePanel_ne_knot i hm), ← sub_div, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [show ∀ a b c d s : ℝ, (a + s * b) - (c + s * d) =
    (a - c) + s * (b - d) by intros; cas]
  have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
    (show 0 ≤ 11 / 4000 + (2 / 9 : ℝ) * l by positivity)
  dsimp only [m, l] at *
  linarith

/-- The first jet changes by the checked second-jet bound within a closed panel. -/
private theorem abs_candidate_first_jet_sub_le (i : Fin 8000) {x m : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hm : m ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.eval m| ≤
      (13 / 25) * |x - m| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.differentiableAt)
    (fun y hy ↦ show ‖deriv (profilePanel GlobalReplay.candidateSlopes i).derivative.eval y‖ ≤
        (13 / 25 : ℝ) by
      rw [Polynomial.deriv, Real.norm_eq_abs]
      exact abs_candidate_second_jet_le_of_checked i (sharpSource_checked i) hy)
    (convex_Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) hm hx
  simpa only [Real.norm_eq_abs] using h

/-- The curvature times the first jet has an integrable logarithmic midpoint modulus. -/
theorem abs_curvature_mul_first_jet_sub_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
        (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x -
      deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (referenceMidpointQ i) *
        (profilePanel GlobalReplay.candidateSlopes i).derivative.eval (referenceMidpointQ i : ℝ)| ≤
      7 / 2000 + (1 / 4) *
        |Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))| := by
  let v := deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
  let p := (profilePanel GlobalReplay.candidateSlopes i).derivative.eval
  let m : ℝ := referenceMidpointQ i
  let l : ℝ := |Real.log (10 - x) - Real.log (10 - m)|
  have hl : 0 ≤ l := abs_nonneg _
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hv := abs_curvature_sub_midpoint_le_log i hx
  have hp : |p x| ≤ 501 / 500 := abs_candidate_first_jet_le i hxc
  have hprod : |p x * (v x - v m)| ≤ (501 / 500) * (11 / 4000 + (2 / 9) * l) := by
    rw [abs_mul]
    exact mul_le_mul hp hv (abs_nonneg _) (by norm_num)
  have hvm : |v m| ≤ 2 := by
    have h := Stability.Nonlocal.Canonical.Convolution.CurvatureBounds.candidateCurvature_mem i
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hd : |p x - p m| ≤ 13 / 40000 := by
    have h := abs_candidate_first_jet_sub_le i hxc ⟨hm.1.le, hm.2.le⟩
    have hd := abs_sub_referenceMidpoint_le i hxc
    dsimp only [p, m]
    linarith
  have hmid : |v m * (p x - p m)| ≤ 13 / 20000 := by
    rw [abs_mul]
    have h := mul_le_mul hvm hd (abs_nonneg _) (by norm_num)
    linarith
  have he : v x * p x - v m * p m = p x * (v x - v m) + v m * (p x - p m) := by cas
  change |v x * p x - v m * p m| ≤ 7 / 2000 + (1 / 4) * l
  rw [he]
  have ht := abs_add_le (p x * (v x - v m)) (v m * (p x - p m))
  nlinarith

end DeGregorio.Certificates.Residual.Convolution
