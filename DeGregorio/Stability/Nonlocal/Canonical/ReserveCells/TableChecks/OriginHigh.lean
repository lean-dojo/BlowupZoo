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
# Ball checks of the reserve on the origin plateau, second half

The cells `1600` to `3199` pass `originCellBallCheck`, in ranges of 400 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

open CAS.Numerics

/-- The cells `1600` to `1999` pass the ball check. -/
theorem origin_cell_balls_high_0 : natAll 400 (fun k ↦ originCellBallCheck (1600 + k)) = true := by
  cega [fast]

/-- The cells `2000` to `2399` pass the ball check. -/
theorem origin_cell_balls_high_1 : natAll 400 (fun k ↦ originCellBallCheck (2000 + k)) = true := by
  cega [fast]

/-- The cells `2400` to `2799` pass the ball check. -/
theorem origin_cell_balls_high_2 : natAll 400 (fun k ↦ originCellBallCheck (2400 + k)) = true := by
  cega [fast]

/-- The cells `2800` to `3199` pass the ball check. -/
theorem origin_cell_balls_high_3 : natAll 400 (fun k ↦ originCellBallCheck (2800 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
