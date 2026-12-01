/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the reserve on the right plateau, second half

The cells `6400` to `7935` pass `rightCellBallCheck`, in ranges of 400 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

open CAS.Numerics

/-- The cells `6400` to `6799` pass the ball check. -/
theorem right_cell_balls_high_0 : natAll 400 (fun k ↦ rightCellBallCheck (6400 + k)) = true := by
  cega [fast]

/-- The cells `6800` to `7199` pass the ball check. -/
theorem right_cell_balls_high_1 : natAll 400 (fun k ↦ rightCellBallCheck (6800 + k)) = true := by
  cega [fast]

/-- The cells `7200` to `7599` pass the ball check. -/
theorem right_cell_balls_high_2 : natAll 400 (fun k ↦ rightCellBallCheck (7200 + k)) = true := by
  cega [fast]

/-- The cells `7600` to `7935` pass the ball check. -/
theorem right_cell_balls_high_3 : natAll 336 (fun k ↦ rightCellBallCheck (7600 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
