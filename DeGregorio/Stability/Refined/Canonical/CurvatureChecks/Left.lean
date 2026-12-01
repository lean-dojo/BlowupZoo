/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureRangesBalls
public meta import DeGregorio.Stability.Refined.Canonical.CurvatureRangesBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the curvature factor on the panels 400 to 2799

The panels pass `curvatureFactorBallCheck`, in ranges of 600 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `400` to `999` pass the ball check. -/
theorem curvature_factor_balls_0 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (400 + k)) = true := by
  cega [fast]

/-- The panels `1000` to `1599` pass the ball check. -/
theorem curvature_factor_balls_1 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (1000 + k)) = true := by
  cega [fast]

/-- The panels `1600` to `2199` pass the ball check. -/
theorem curvature_factor_balls_2 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (1600 + k)) = true := by
  cega [fast]

/-- The panels `2200` to `2799` pass the ball check. -/
theorem curvature_factor_balls_3 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (2200 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
