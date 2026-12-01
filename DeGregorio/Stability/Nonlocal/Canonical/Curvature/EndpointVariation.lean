/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# First-derivative variation up to the support endpoint

The regular remainder obeys the mean value theorem on the closed final panel.
The explicit logarithmic primitive supplies the remaining variation, giving
a uniform bound even at ten.
-/

@[expose] public section

noncomputable section

open Set PDE.Analysis
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Curvature

/-- The bounded derivative controls the continuous remainder on the closed
panel, without asking for a derivative at the support endpoint. -/
private theorem abs_regularFirst_sub_le {x m : ℝ}
    (hx : x ∈ Icc (7999 / 800 : ℝ) 10)
    (hm : m ∈ Icc (7999 / 800 : ℝ) 10) :
    |regularFirst x - regularFirst m| ≤ 6 * |x - m| := by
  have hdiff : DifferentiableOn ℝ regularFirst (interior (Icc (7999 / 800 : ℝ) 10)) := by
    rw [interior_Icc]
    exact fun y hy ↦ (hasDerivAt_regularFirst hy).differentiableAt.differentiableWithinAt
  have hb (y : ℝ) (hy : y ∈ interior (Icc (7999 / 800 : ℝ) 10)) :
      -6 ≤ deriv regularFirst y ∧ deriv regularFirst y ≤ 6 :=
    abs_le.mp (abs_regularFirst_deriv_le (by simpa only [interior_Icc] using hy))
  have ordered (a b : ℝ) (ha : a ∈ Icc (7999 / 800 : ℝ) 10)
      (hb' : b ∈ Icc (7999 / 800 : ℝ) 10) (hab : a ≤ b) :
      |regularFirst b - regularFirst a| ≤ 6 * (b - a) := by
    have hlo := (convex_Icc (7999 / 800 : ℝ) 10).mul_sub_le_image_sub_of_le_deriv
      continuous_regularFirst.continuousOn hdiff (fun y hy ↦ (hb y hy).1) a ha b hb' hab
    have hhi := (convex_Icc (7999 / 800 : ℝ) 10).image_sub_le_mul_sub_of_deriv_le
      continuous_regularFirst.continuousOn hdiff (fun y hy ↦ (hb y hy).2) a ha b hb' hab
    exact abs_le.mpr ⟨by linarith, hhi⟩
  rcases le_total m x with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using ordered m x hm hx h
  · rw [abs_sub_comm, abs_sub_comm x m, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered x m hx hm h

/-- Over half a paper cell the support primitive varies by at most `51/4000`. -/
private theorem abs_supportPrimitive_sub_le {x m : ℝ}
    (hx : x ∈ Icc (7999 / 800 : ℝ) 10)
    (hm : m ∈ Icc (7999 / 800 : ℝ) 10) (hxm : |x - m| ≤ 1 / 1600) :
    |supportPrimitive x - supportPrimitive m| ≤ 51 / 4000 := by
  have hp := abs_positive_mul_log_sub_le hx hm
  have hrx := endpoint_mul_log_mem hx
  have hrm := endpoint_mul_log_mem hm
  have hr : |(x - 10) * Real.log (x - 10) - (m - 10) * Real.log (m - 10)| ≤
      9 / 1000 := abs_le.mpr ⟨by linarith [hrx.1, hrm.2], by linarith [hrx.2, hrm.1]⟩
  unfold supportPrimitive
  rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by
    intros; ring]
  have h := abs_sub
    ((x + 10) * Real.log (x + 10) - (m + 10) * Real.log (m + 10))
    ((x - 10) * Real.log (x - 10) - (m - 10) * Real.log (m - 10))
  linarith

/-- A closed last-cell enclosure follows from the midpoint and the integrated
support logarithm. This concerns the frozen velocity, not sampled values. -/
theorem abs_candidateFirst_sub_last_midpoint_le {x : ℝ}
    (hx : x ∈ Icc (7999 / 800 : ℝ) 10) :
    |deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
      deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (15999 / 1600)| ≤
        1 / 125 := by
  have hm : (15999 / 1600 : ℝ) ∈ Icc (7999 / 800 : ℝ) 10 := by norm_num
  have hxm : |x - 15999 / 1600| ≤ 1 / 1600 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hreg := abs_regularFirst_sub_le hx hm
  have hp := abs_supportPrimitive_sub_le hx hm hxm
  have hs := abs_candidate_last_slope_le_one
  have hterm :
      |GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi *
        (supportPrimitive x - supportPrimitive (15999 / 1600))| ≤ 17 / 4000 := by
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).mpr
    have h := mul_le_mul hs hp (abs_nonneg _) (by norm_num)
    linarith [Real.pi_gt_three]
  have he :
      deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
          deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (15999 / 1600) =
        (regularFirst x - regularFirst (15999 / 1600)) +
          GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi *
            (supportPrimitive x - supportPrimitive (15999 / 1600)) := by
    unfold regularFirst
    ring
  rw [he]
  have ht := abs_add_le (regularFirst x - regularFirst (15999 / 1600))
    (GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi *
      (supportPrimitive x - supportPrimitive (15999 / 1600)))
  linarith

end DeGregorio.Stability.Nonlocal.Canonical.Curvature
