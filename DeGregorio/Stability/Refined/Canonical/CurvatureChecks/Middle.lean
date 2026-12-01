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
# Ball checks of the curvature factor on the panels 2800 to 5199

The panels pass `curvatureFactorBallCheck`, in ranges of 600 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `2800` to `3399` pass the ball check. -/
theorem curvature_factor_balls_4 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (2800 + k)) = true := by
  cega [fast]

/-- The panels `3400` to `3999` pass the ball check. -/
theorem curvature_factor_balls_5 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (3400 + k)) = true := by
  cega [fast]

/-- The panels `4000` to `4599` pass the ball check. -/
theorem curvature_factor_balls_6 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The panels `4600` to `5199` pass the ball check. -/
theorem curvature_factor_balls_7 :
    natAll 600 (fun k ↦ curvatureFactorBallCheck (4600 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
