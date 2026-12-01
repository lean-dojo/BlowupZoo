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
# Ball checks of the curvature factor on the panels 5200 to 7599

The panels pass `curvatureFactorBallCheck`, in ranges of 600 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `5200` to `5799` pass the ball check. -/
theorem curvature_factor_balls_8 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (5200 + k)) = true := by
  cega [fast]

/-- The panels `5800` to `6399` pass the ball check. -/
theorem curvature_factor_balls_9 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (5800 + k)) = true := by
  cega [fast]

/-- The panels `6400` to `6999` pass the ball check. -/
theorem curvature_factor_balls_10 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (6400 + k)) = true := by
  cega [fast]

/-- The panels `7000` to `7599` pass the ball check. -/
theorem curvature_factor_balls_11 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (7000 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
