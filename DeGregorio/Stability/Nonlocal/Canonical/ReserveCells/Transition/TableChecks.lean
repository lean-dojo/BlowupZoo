/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.EvaluationBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.EvaluationBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the reserve in the transition

`transitionCellBallCheck i` decides the region, the denominators and the reserve sign of
transition cell `i` from balls of precision `128`. It passes on the 1600 cells between four and
six, in four ranges of 400 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

open CAS.Numerics

/-- The region, the denominators and the reserve sign of a transition cell, decided on balls of
precision `128`. -/
def transitionCellBallCheck (i : ℕ) : Bool :=
  Nat.ble 3200 i && Nat.blt i 4800 && validCertain 128 (inputsBalls 128 i) (cutoffBalls 128 i) &&
    GridBall.posCertain (reserveBalls 128 (inputsBalls 128 i) (cutoffBalls 128 i)).lo

/-- The cells `3200` to `3599` pass the ball check. -/
theorem transition_cell_balls_0 :
    natAll 400 (fun k ↦ transitionCellBallCheck (3200 + k)) = true := by
  cega [fast]

/-- The cells `3600` to `3999` pass the ball check. -/
theorem transition_cell_balls_1 :
    natAll 400 (fun k ↦ transitionCellBallCheck (3600 + k)) = true := by
  cega [fast]

/-- The cells `4000` to `4399` pass the ball check. -/
theorem transition_cell_balls_2 :
    natAll 400 (fun k ↦ transitionCellBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The cells `4400` to `4799` pass the ball check. -/
theorem transition_cell_balls_3 :
    natAll 400 (fun k ↦ transitionCellBallCheck (4400 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
