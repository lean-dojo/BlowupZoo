/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.JetVariation
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorCells

/-!
# Curvature variation with the vanishing source factor

The curvature itself diverges logarithmically at the support endpoint.
The residual derivative contains its product with the profile, whose linear
decay cancels this divergence. The bound below therefore covers all 8000
target panels, including the final one.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open CAS.Analysis (abs_log_sub_log_le)
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (candidateCurvature_eq candidateCurvatureLogSum
    abs_candidate_last_slope_le_one referencePanel_ne_knot neg_referencePanel_ne_knot)
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution

/-- Every target midpoint is at least half a cell from the right support endpoint. -/
theorem half_cell_le_ten_sub_referenceMidpoint (i : Fin 8000) :
    (1 / 1600 : ℝ) ≤ 10 - (referenceMidpointQ i : ℝ) := by
  have hi : (i.val : ℝ) ≤ 7999 := by exact_mod_cast (show i.val ≤ 7999 by omega)
  unfold referenceMidpointQ
  push_cast
  linarith

/-- The source factor makes support-log variation uniformly small on the final panel too. -/
theorem abs_candidate_jet_mul_supportLog_sub_le (i : Fin 8000)
    (hi : sharpSourceCheck i.val = true) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| *
      |(Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log ((referenceMidpointQ i : ℝ) + 10) -
          Real.log ((referenceMidpointQ i : ℝ) - 10))| ≤ 461 / 320000 := by
  let m : ℝ := referenceMidpointQ i
  let p : ℝ := (profilePanel GlobalReplay.candidateSlopes i).eval x
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hxs := mem_support_of_mem_referencePanel i hxc
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hxm := abs_sub_referenceMidpoint_le i hxc
  have hdist := half_cell_le_ten_sub_referenceMidpoint i
  have hx10 : x < 10 := hx.2.trans_le
    (mem_support_of_mem_referencePanel i
      (show referenceMesh.panelRight i ∈ Icc (referenceMesh.panelLeft i)
        (referenceMesh.panelRight i)
        from ⟨(referenceMesh.panelLeft_lt_panelRight i).le, le_rfl⟩)).2
  have hp : |p| ≤ 301 / 100 := abs_candidate_jet_le_of_checked i hi hxc
  have hpend : |p| ≤ (501 / 500) * (10 - x) := abs_candidate_jet_le_endpoint i hxc
  have hplus := abs_log_sub_log_le (a := x + 10) (b := m + 10)
    (ε := 10) (by norm_num) (by linarith [hxs.1]) (by dsimp [m]; linarith [hms.1])
  simp only [add_sub_add_right_eq_sub] at hplus
  have hminus := mul_abs_log_sub_le (r := 10 - x) (s := 10 - m)
    (δ := 1 / 1600) (by linarith) (by dsimp [m]; linarith) hdist
    (by simpa only [sub_sub_sub_cancel_left, abs_sub_comm m x] using hxm)
  have hpplus : |p| * |Real.log (x + 10) - Real.log (m + 10)| ≤ 301 / 1600000 := by
    have hlog : |Real.log (x + 10) - Real.log (m + 10)| ≤ 1 / 16000 := by
      linarith
    have hmul := mul_le_mul hp hlog (abs_nonneg _) (by norm_num)
    norm_num at hmul ⊢
    exact hmul
  have hpminus : |p| * |Real.log (10 - x) - Real.log (10 - m)| ≤ 501 / 400000 := by
    have hmul := mul_le_mul_of_nonneg_right hpend
      (abs_nonneg (Real.log (10 - x) - Real.log (10 - m)))
    have hscaled := mul_le_mul_of_nonneg_left hminus (by norm_num : (0 : ℝ) ≤ 501 / 500)
    linarith
  have hlogs (z : ℝ) : Real.log (z - 10) = Real.log (10 - z) := by
    rw [← neg_sub, Real.log_neg_eq_log]
  change |p| * |_ - _| ≤ _
  simp only [hlogs]
  rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; cas]
  have ht := abs_sub_le
    (Real.log (x + 10) - Real.log (m + 10)) 0
    (Real.log (10 - x) - Real.log (10 - m))
  simp only [sub_zero, zero_sub, abs_neg] at ht
  have hmul := mul_le_mul_of_nonneg_left ht (abs_nonneg p)
  linarith

/-- The second-jet convolution uses the sharp source bound before summing all source panels. -/
theorem abs_candidate_curvature_log_sub_le
    (hc : ∀ i : Fin 8000, sharpSourceCheck i.val = true) {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600) :
    |candidateCurvatureLogSum x - candidateCurvatureLogSum m| ≤ 13 / 1600 := by
  have h := abs_reflectedPolynomialLogSum_sub_le_half_cell
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative)
    (s := -1) (M := 13 / 25) (by norm_num) (by norm_num)
    (fun i y hy ↦ abs_candidate_second_jet_le_of_checked i (hc i) hy) hx hm hxm
  simpa only [reflectedPolynomialLogSum, neg_one_mul, ← sub_eq_add_neg,
    candidateCurvatureLogSum, show (13 / 25 : ℝ) / 64 = 13 / 1600 by norm_num] using h

/-- Uniform control of the curvature displacement after multiplication by the source.
Unlike a curvature bound alone, this includes the final support panel. -/
theorem abs_candidate_jet_mul_curvature_sub_le
    (hc : ∀ i : Fin 8000, sharpSourceCheck i.val = true) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| *
      |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
        deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (referenceMidpointQ i)| ≤
      83 / 10000 := by
  let p : ℝ := (profilePanel GlobalReplay.candidateSlopes i).eval x
  let m : ℝ := referenceMidpointQ i
  let s : ℝ := GlobalReplay.candidateSlopes (Fin.last 8000)
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hsum := abs_candidate_curvature_log_sub_le hc
    (mem_support_of_mem_referencePanel i hxc)
    (mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩)
    (abs_sub_referenceMidpoint_le i hxc)
  have hlog := abs_candidate_jet_mul_supportLog_sub_le i (hc i) hx
  have hp := abs_candidate_jet_le_of_checked i (hc i) hxc
  have hsumprod := mul_le_mul hp hsum (abs_nonneg _) (by norm_num)
  have hs : |s| ≤ 1 := abs_candidate_last_slope_le_one
  have hscale := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (abs_nonneg p)
      (abs_nonneg ((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10)))))
  rw [candidateCurvature_eq x (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx),
    candidateCurvature_eq (referenceMidpointQ i) (referencePanel_ne_knot i hm)
      (neg_referencePanel_ne_knot i hm), ← sub_div, abs_div, abs_of_pos Real.pi_pos,
    ← mul_div_assoc]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [show ∀ a b c d s : ℝ, (a + s * b) - (c + s * d) =
    (a - c) + s * (b - d) by intros; cas]
  have ht := mul_le_mul_of_nonneg_left
    (abs_add_le (candidateCurvatureLogSum x - candidateCurvatureLogSum m)
      (s * ((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))))) (abs_nonneg p)
  simp only [abs_mul, mul_add, mul_one] at ht hscale
  change |p| * _ ≤ _ at hlog hsumprod ⊢
  dsimp only [p, m, s] at *
  nlinarith [Real.pi_gt_d2]

end DeGregorio.Certificates.Residual.Convolution
