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
# Ball checks of the midpoint rows, second half

The rows `4000` to `7998` pass `midpointBallCheck`, in ranges of 1000 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics

/-- The rows `4000` to `4999` pass the ball check. -/
theorem midpoint_balls_checked_4000 :
    natAll 1000 (fun k ↦ midpointBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The rows `5000` to `5999` pass the ball check. -/
theorem midpoint_balls_checked_5000 :
    natAll 1000 (fun k ↦ midpointBallCheck (5000 + k)) = true := by
  cega [fast]

/-- The rows `6000` to `6999` pass the ball check. -/
theorem midpoint_balls_checked_6000 :
    natAll 1000 (fun k ↦ midpointBallCheck (6000 + k)) = true := by
  cega [fast]

/-- The rows `7000` to `7998` pass the ball check. -/
theorem midpoint_balls_checked_7000 :
    natAll 999 (fun k ↦ midpointBallCheck (7000 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
