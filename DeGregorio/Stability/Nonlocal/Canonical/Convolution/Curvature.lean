/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureChecks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues
public import DeGregorio.Certificates.Residual.LogTable.Table
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues
public meta import DeGregorio.Certificates.Residual.LogTable.Table

/-!
# Checked curvature bounds at all panel midpoints

The bounds are decided on the balls of the curvature enclosures (`CurvatureChecks`).
-/

@[expose] public section

open DeGregorio.Certificates.Residual CAS.Numerics

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureBounds

/-- The interval endpoints satisfy the checked bounds at every midpoint. -/
private theorem interval_bounds (j : Fin 8000) :
    -1 ≤ (candidateCurvature j).lo ∧ (candidateCurvature j).hi ≤ 2 := by
  have hc : curvatureBallCheck j.val = true := by
    have hj := j.isLt
    rcases Nat.lt_or_ge (j.val) 1000 with h | h
    · exact natAll_range_spec curvature_balls_0 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 2000 with h | h
    · exact natAll_range_spec curvature_balls_1 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 3000 with h | h
    · exact natAll_range_spec curvature_balls_2 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 4000 with h | h
    · exact natAll_range_spec curvature_balls_3 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 5000 with h | h
    · exact natAll_range_spec curvature_balls_4 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 6000 with h | h
    · exact natAll_range_spec curvature_balls_5 (by omega) (by omega)
    rcases Nat.lt_or_ge (j.val) 7000 with h | h
    · exact natAll_range_spec curvature_balls_6 (by omega) (by omega)
    exact natAll_range_spec curvature_balls_7 (by omega) (by omega)
  simp only [curvatureBallCheck, Bool.and_eq_true] at hc
  have hb := candidateCurvatureBalls_encloses 128 j
  have h₁ := GridBall.le_of_leCertain (GridBall.neg_encloses (GridBall.ofNat_encloses 128 1))
    hb.1 hc.1
  have h₂ := GridBall.le_of_leCertain hb.2 (GridBall.ofNat_encloses 128 2) hc.2
  push_cast at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The velocity of the candidate spline has curvature in `[-1, 2]` at each of the
8000 panel midpoints. -/
theorem candidateCurvature_mem (j : Fin 8000) :
    deriv (deriv (Profiles.interpolatedVelocity Profiles.GlobalReplay.candidateSlopes))
      (referenceMidpointQ j) ∈ Set.Icc (-1 : ℝ) 2 := by
  have h := interval_bounds j
  have hm := candidateCurvature_sound j
  have hlo : (-1 : ℝ) ≤ (candidateCurvature j).lo := by exact_mod_cast h.1
  have hhi : ((candidateCurvature j).hi : ℝ) ≤ 2 := by exact_mod_cast h.2
  exact ⟨hlo.trans hm.1, hm.2.trans hhi⟩

end DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureBounds
end
