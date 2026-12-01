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
# Ball checks of the reserve on the origin plateau, first half

The cells `16` to `1599` pass `originCellBallCheck`, in ranges of 400 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

open CAS.Numerics

/-- The cells `16` to `415` pass the ball check. -/
theorem origin_cell_balls_low_0 : natAll 400 (fun k ↦ originCellBallCheck (16 + k)) = true := by
  cega [fast]

/-- The cells `416` to `815` pass the ball check. -/
theorem origin_cell_balls_low_1 : natAll 400 (fun k ↦ originCellBallCheck (416 + k)) = true := by
  cega [fast]

/-- The cells `816` to `1215` pass the ball check. -/
theorem origin_cell_balls_low_2 : natAll 400 (fun k ↦ originCellBallCheck (816 + k)) = true := by
  cega [fast]

/-- The cells `1216` to `1599` pass the ball check. -/
theorem origin_cell_balls_low_3 : natAll 384 (fun k ↦ originCellBallCheck (1216 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
