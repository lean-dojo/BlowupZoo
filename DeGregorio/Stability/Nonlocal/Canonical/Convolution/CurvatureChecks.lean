/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the frozen velocity curvature

`curvatureBallCheck j` decides the bounds `-1 ≤ (candidateCurvature j).lo` and
`(candidateCurvature j).hi ≤ 2` from balls of precision `128`. It passes at all 8000 panel
midpoints, in ranges of 1000 midpoints.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

open CAS.Numerics

/-- The curvature bounds of `CurvatureBounds.interval_bounds` at the midpoint `j`, decided on
balls of precision `128`. -/
def curvatureBallCheck (j : ℕ) : Bool :=
  GridBall.leCertain (GridBall.ofNat 128 1).neg (candidateCurvatureBalls 128 j).lo &&
    GridBall.leCertain (candidateCurvatureBalls 128 j).hi (GridBall.ofNat 128 2)

/-- The midpoints `0` to `999` pass the ball check. -/
theorem curvature_balls_0 : natAll 1000 (fun k ↦ curvatureBallCheck (0 + k)) = true := by
  cega [fast]

/-- The midpoints `1000` to `1999` pass the ball check. -/
theorem curvature_balls_1 : natAll 1000 (fun k ↦ curvatureBallCheck (1000 + k)) = true := by
  cega [fast]

/-- The midpoints `2000` to `2999` pass the ball check. -/
theorem curvature_balls_2 : natAll 1000 (fun k ↦ curvatureBallCheck (2000 + k)) = true := by
  cega [fast]

/-- The midpoints `3000` to `3999` pass the ball check. -/
theorem curvature_balls_3 : natAll 1000 (fun k ↦ curvatureBallCheck (3000 + k)) = true := by
  cega [fast]

/-- The midpoints `4000` to `4999` pass the ball check. -/
theorem curvature_balls_4 : natAll 1000 (fun k ↦ curvatureBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The midpoints `5000` to `5999` pass the ball check. -/
theorem curvature_balls_5 : natAll 1000 (fun k ↦ curvatureBallCheck (5000 + k)) = true := by
  cega [fast]

/-- The midpoints `6000` to `6999` pass the ball check. -/
theorem curvature_balls_6 : natAll 1000 (fun k ↦ curvatureBallCheck (6000 + k)) = true := by
  cega [fast]

/-- The midpoints `7000` to `7999` pass the ball check. -/
theorem curvature_balls_7 : natAll 1000 (fun k ↦ curvatureBallCheck (7000 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
