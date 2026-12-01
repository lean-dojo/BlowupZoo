/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.MidpointBalls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.MidpointBalls

/-!
# Ball checks of the midpoint rows, first half

The rows `0` to `3999` pass `midpointBallCheck`, in ranges of 1000 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics

/-- The rows `0` to `999` pass the ball check. -/
theorem midpoint_balls_checked_0 :
    natAll 1000 (fun k ↦ midpointBallCheck (0 + k)) = true := by
  cega [fast]

/-- The rows `1000` to `1999` pass the ball check. -/
theorem midpoint_balls_checked_1000 :
    natAll 1000 (fun k ↦ midpointBallCheck (1000 + k)) = true := by
  cega [fast]

/-- The rows `2000` to `2999` pass the ball check. -/
theorem midpoint_balls_checked_2000 :
    natAll 1000 (fun k ↦ midpointBallCheck (2000 + k)) = true := by
  cega [fast]

/-- The rows `3000` to `3999` pass the ball check. -/
theorem midpoint_balls_checked_3000 :
    natAll 1000 (fun k ↦ midpointBallCheck (3000 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
