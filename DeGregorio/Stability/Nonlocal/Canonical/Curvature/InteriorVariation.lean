/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.SplineTranslation
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Curvature
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.Curvature.SplineTranslation
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Curvature

/-!
# Curvature variation away from the last support panel

The interior convolution has a uniform translation bound. The remaining
support-slope logarithm is Lipschitz a fixed distance from ten. Together they
bound curvature variation by `1/2` over half a cell on all but the last panel.
The last panel needs an integrated endpoint estimate because its curvature
has a logarithmic singularity.
-/

@[expose] public section

noncomputable section

open Set PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Curvature

/-- The stored outer slope lies in `[-1,1]`, checked with exact rational arithmetic. -/
theorem abs_candidate_last_slope_le_one :
    |GlobalReplay.candidateSlopes (Fin.last 8000)| ≤ 1 := by
  have h : |candidateSlopeQ (Fin.last 8000)| ≤ 1 := by cega [fast]
  rw [← candidateSlopeQ_cast]
  exact_mod_cast h

/-- A half-cell displacement changes the support logarithm by at most `8001/16000`
when both points are at least one cell from ten. -/
private theorem abs_supportLog_sub_le {x m : ℝ}
    (hx : x ∈ Icc 0 (10 - 1 / 800 : ℝ))
    (hm : m ∈ Icc 0 (10 - 1 / 800 : ℝ))
    (hxm : |x - m| ≤ 1 / 1600) :
    |(Real.log (x + 10) - Real.log (x - 10)) -
      (Real.log (m + 10) - Real.log (m - 10))| ≤ 8001 / 16000 := by
  have hp := abs_log_sub_log_le (a := x + 10) (b := m + 10)
    (ε := 10) (by norm_num) (by linarith [hx.1]) (by linarith [hm.1])
  have hn := abs_log_sub_log_le (a := 10 - x) (b := 10 - m)
    (ε := 1 / 800) (by norm_num) (by linarith [hx.2]) (by linarith [hm.2])
  have hlogs (z : ℝ) : Real.log (z - 10) = Real.log (10 - z) := by
    rw [← neg_sub, Real.log_neg_eq_log]
  simp only [add_sub_add_right_eq_sub] at hp
  rw [sub_sub_sub_cancel_left, abs_sub_comm m x] at hn
  simp only [hlogs]
  rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
  have ht := abs_sub_le
    (Real.log (x + 10) - Real.log (m + 10)) 0
    (Real.log (10 - x) - Real.log (10 - m))
  simp only [sub_zero, zero_sub, abs_neg] at ht
  linarith

/-- The full candidate curvature, including the outer slope logarithm. -/
theorem candidateCurvature_eq (x : ℝ)
    (hx : ∀ k, x ≠ referenceMesh.knot k) (hneg : ∀ k, -x ≠ referenceMesh.knot k) :
    deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x =
      (candidateCurvatureLogSum x + GlobalReplay.candidateSlopes (Fin.last 8000) *
        (Real.log (x + 10) - Real.log (x - 10))) / Real.pi := by
  have heq : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun z ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes z).deriv
  rw [heq, (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes x hx hneg).deriv]
  simp only [candidateCurvatureLogSum, div_eq_mul_inv, mul_comm]

/-- The candidate curvature varies by at most `1/2` over a half-cell
displacement before the last panel. Knot points are excluded only from curvature evaluation. -/
theorem abs_candidateCurvature_sub_le {x m : ℝ}
    (hx : x ∈ Icc 0 (10 - 1 / 800 : ℝ))
    (hm : m ∈ Icc 0 (10 - 1 / 800 : ℝ))
    (hxm : |x - m| ≤ 1 / 1600)
    (hxk : ∀ k, x ≠ referenceMesh.knot k) (hxneg : ∀ k, -x ≠ referenceMesh.knot k)
    (hmk : ∀ k, m ≠ referenceMesh.knot k) (hmneg : ∀ k, -m ≠ referenceMesh.knot k) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m| ≤ 1 / 2 := by
  have hsum := abs_candidateCurvatureLogSum_sub_le_half_cell hxm
  have hlog := abs_supportLog_sub_le hx hm hxm
  have hs := abs_candidate_last_slope_le_one
  rw [candidateCurvature_eq x hxk hxneg, candidateCurvature_eq m hmk hmneg, ← sub_div,
    abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hproduct :
      |GlobalReplay.candidateSlopes (Fin.last 8000) *
        ((Real.log (x + 10) - Real.log (x - 10)) -
          (Real.log (m + 10) - Real.log (m - 10)))| ≤ 8001 / 16000 := by
    rw [abs_mul]
    exact (mul_le_mul hs hlog (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  rw [show ∀ a b c d s : ℝ, (a + s * b) - (c + s * d) =
      (a - c) + s * (b - d) by intros; ring]
  have ht := abs_add_le (candidateCurvatureLogSum x - candidateCurvatureLogSum m)
    (GlobalReplay.candidateSlopes (Fin.last 8000) *
      ((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))))
  linarith [Real.pi_gt_three]

end DeGregorio.Stability.Nonlocal.Canonical.Curvature
