/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.CurvatureVariation
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Convolution.CurvatureVariation
public meta import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table

/-!
# Curvature error in the right-half midpoint model

We retain the distance to the last panel when bounding the support logarithm.
The regular convolution contributes a uniform error; the singular term
contributes a multiple of the reciprocal panel distance. This is small enough
to integrate after replacing the velocity by its quadratic midpoint model.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution
open CAS.Analysis (abs_log_sub_log_le)
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (candidateCurvature_eq candidateCurvatureLogSum
    referencePanel_ne_knot neg_referencePanel_ne_knot)
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The curvature error on a panel with `k` complete panels between it and ten. -/
def curvatureRadius (k : ℕ) : ℚ :=
  13 / 4800 + 1 / 108000 + 1 / (9 * k)

/-- The outer slope is bounded by two thirds, directly from its stored rational value. -/
private theorem abs_candidate_last_slope_le_two_thirds :
    |GlobalReplay.candidateSlopes (Fin.last 8000)| ≤ 2 / 3 := by
  have h : |candidateSlopeQ (Fin.last 8000)| ≤ 2 / 3 := by cega [fast]
  rw [← candidateSlopeQ_cast]
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr h

/-- The last support logarithm is controlled by the distance of this panel from ten. -/
theorem abs_curvature_sub_midpoint_le (i : Fin 8000)
    (hileft : 4000 ≤ i.val) (hiright : i.val < 7999) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (referenceMidpointQ i)| ≤
        (curvatureRadius (7999 - i.val) : ℝ) := by
  let m : ℝ := referenceMidpointQ i
  let k : ℝ := (7999 - i.val : ℕ)
  have hk : 0 < k := by
    dsimp only [k]
    exact_mod_cast (show 0 < 7999 - i.val by omega)
  have hki : k = 7999 - (i.val : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    Ioo_subset_Icc_self hx
  have hm := Convolution.referenceMidpoint_mem_panel i
  have hmc := Ioo_subset_Icc_self hm
  have hxm : |x - m| ≤ 1 / 1600 := abs_sub_referenceMidpoint_le i hxc
  have hloc {y : ℝ} (hy : y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
      5 ≤ y ∧ k / 800 ≤ 10 - y := by
    have hi : (4000 : ℝ) ≤ i.val := by exact_mod_cast hileft
    rw [← panelLeftQ_cast, ← panelRightQ_cast] at hy
    simp only [panelLeftQ, panelRightQ] at hy
    push_cast at hy
    constructor <;> linarith [hy.1, hy.2]
  have hplus := abs_log_sub_log_le (a := x + 10) (b := m + 10)
    (ε := 15) (by norm_num) (by linarith [(hloc hxc).1])
    (by linarith [(hloc hmc).1])
  simp only [add_sub_add_right_eq_sub] at hplus
  have hminus := abs_log_sub_log_le (a := 10 - x) (b := 10 - m)
    (ε := k / 800) (by positivity) (hloc hxc).2 (hloc hmc).2
  rw [sub_sub_sub_cancel_left, abs_sub_comm m x] at hminus
  have hplus' : |Real.log (x + 10) - Real.log (m + 10)| ≤ 1 / 24000 := by
    linarith
  have hminus' : |Real.log (10 - x) - Real.log (10 - m)| ≤ 1 / (2 * k) := by
    apply hminus.trans
    apply (div_le_iff₀ (by positivity : 0 < k / 800)).mpr
    have he : 1 / (2 * k) * (k / 800) = (1 / 1600 : ℝ) := by
      cas using hk.ne'
    rw [he]
    exact hxm
  have hlogs (z : ℝ) : Real.log (z - 10) = Real.log (10 - z) := by
    rw [← neg_sub, Real.log_neg_eq_log]
  have hlog :
      |(Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))| ≤
          1 / 24000 + 1 / (2 * k) := by
    simp only [hlogs]
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) =
      (a - c) - (b - d) by intros; cas]
    exact (abs_sub _ _).trans (add_le_add hplus' hminus')
  have hsum := abs_candidate_curvature_log_sub_le sharpSource_checked
    (mem_support_of_mem_referencePanel i hxc) (mem_support_of_mem_referencePanel i hmc) hxm
  have hprod := mul_le_mul abs_candidate_last_slope_le_two_thirds hlog
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have ht := abs_add_le
    (candidateCurvatureLogSum x - candidateCurvatureLogSum m)
    (GlobalReplay.candidateSlopes (Fin.last 8000) *
      ((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))))
  rw [abs_mul] at ht
  have hr : (curvatureRadius (7999 - i.val) : ℝ) =
      13 / 4800 + 1 / 108000 + 1 / (9 * k) := by
    simp only [curvatureRadius, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, k]
  rw [candidateCurvature_eq x (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx),
    candidateCurvature_eq (referenceMidpointQ i) (referencePanel_ne_knot i hm)
      (neg_referencePanel_ne_knot i hm), ← sub_div, abs_div, abs_of_pos Real.pi_pos, hr]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [show ∀ a b c d s : ℝ, (a + s * b) - (c + s * d) =
    (a - c) + s * (b - d) by intros; cas]
  have he : 13 / 1600 + (2 / 3 : ℝ) * (1 / 24000 + 1 / (2 * k)) =
      3 * (13 / 4800 + 1 / 108000 + 1 / (9 * k)) := by cas
  have hpos : 0 ≤ 13 / 4800 + 1 / 108000 + 1 / (9 * k) := by positivity
  have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hpos
  dsimp only [m] at hsum hprod ht
  linarith

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
