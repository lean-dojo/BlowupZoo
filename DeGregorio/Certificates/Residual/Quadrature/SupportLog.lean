/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CAS.ExactTactic

/-!
# Endpoint normalization of the support logarithm

Multiplication by the distance to the support endpoint controls logarithmic
variation even on the final panel. Only the midpoint distance needs a
positive lower bound; the evaluation point may approach the endpoint.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual

/-- Concavity of the logarithm, with the denominator removed. -/
private theorem mul_log_sub_log_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r * (Real.log s - Real.log r) ≤ s - r := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hr.le
  have he : r * (s / r - 1) = s - r := by cas using hr.ne'
  rwa [he] at hm

/-- A normalized logarithmic displacement is at most twice the cell radius. -/
theorem mul_abs_log_sub_le {r s δ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hδs : δ ≤ s) (hrs : |r - s| ≤ δ) :
    r * |Real.log r - Real.log s| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hrs
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hr h))]
    have he : r * -(Real.log r - Real.log s) =
        r * (Real.log s - Real.log r) := by cas
    rw [he]
    have hd := (abs_le.mp hrs).1
    linarith [mul_log_sub_log_le hr hs]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hs h))]
    have hlog : 0 ≤ Real.log r - Real.log s :=
      sub_nonneg.mpr (Real.log_le_log hs h)
    have hd := (abs_le.mp hrs).2
    have hratio : r ≤ 2 * s := by linarith
    have hmul := mul_le_mul_of_nonneg_right hratio hlog
    linarith [mul_log_sub_log_le hs hr]

end DeGregorio.Certificates.Residual
