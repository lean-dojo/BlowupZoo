/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.TransitionBalls
public meta import DeGregorio.Profiles.NonlinearWeightBounds.TransitionBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the transition panels

`transitionPanelBallCheck i` evaluates the eight cutoff-corner margins of transition panel `i`
on balls of precision `64` and tests that each lower endpoint is certainly nonnegative. The
inputs are integers, so the balls are exact up to the truncations of the products, far below the
margins. The check passes on the 1600 panels between four and six, in four ranges of 400.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics

/-- One cutoff corner of `TransitionPanelCheck i`, decided on balls of precision `64`. -/
def transitionCornerBallCheck (i : ℕ) (origin upper derivative : Bool) : Bool :=
  GridBall.nonnegCertain (transitionMarginBalls 64
    (integerHullBalls (GridBall.ofNat 64 i) (GridBall.ofNat 64 (i + 1)))
    (transitionValueBalls 64 i) (transitionFirstBalls 64 i) (transitionSecondBalls 64 i)
    (if derivative then (if i < 3360 then -5 else -8) else 0) (i < 4000) origin upper).lo

/-- All eight cutoff corners of `TransitionPanelCheck i`, decided on balls. -/
def transitionPanelBallCheck (i : ℕ) : Bool :=
  transitionCornerBallCheck i true true true && transitionCornerBallCheck i true true false &&
    transitionCornerBallCheck i true false true && transitionCornerBallCheck i true false false &&
    transitionCornerBallCheck i false true true && transitionCornerBallCheck i false true false &&
    transitionCornerBallCheck i false false true && transitionCornerBallCheck i false false false

/-- The panels `3200` to `3599` pass the ball check. -/
theorem transition_panel_balls_0 :
    natAll 400 (fun k ↦ transitionPanelBallCheck (3200 + k)) = true := by
  cega [fast]

/-- The panels `3600` to `3999` pass the ball check. -/
theorem transition_panel_balls_1 :
    natAll 400 (fun k ↦ transitionPanelBallCheck (3600 + k)) = true := by
  cega [fast]

/-- The panels `4000` to `4399` pass the ball check. -/
theorem transition_panel_balls_2 :
    natAll 400 (fun k ↦ transitionPanelBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The panels `4400` to `4799` pass the ball check. -/
theorem transition_panel_balls_3 :
    natAll 400 (fun k ↦ transitionPanelBallCheck (4400 + k)) = true := by
  cega [fast]

end DeGregorio.Profiles.NonlinearWeightBounds
