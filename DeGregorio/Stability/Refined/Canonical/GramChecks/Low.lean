/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramRangesBalls
public meta import DeGregorio.Stability.Refined.Canonical.GramRangesBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the refined Gram cells 0 to 512

The cells pass `gramCellBallsCheck 96`, in ranges of at most 128 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The cells `0` to `127` pass the ball check. -/
theorem gram_cell_balls_0 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (0 + k)) = true := by
  cega [fast]

/-- The cells `128` to `255` pass the ball check. -/
theorem gram_cell_balls_1 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (128 + k)) = true := by
  cega [fast]

/-- The cells `256` to `383` pass the ball check. -/
theorem gram_cell_balls_2 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (256 + k)) = true := by
  cega [fast]

/-- The cells `384` to `511` pass the ball check. -/
theorem gram_cell_balls_3 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (384 + k)) = true := by
  cega [fast]

/-- The cells `512` to `512` pass the ball check. -/
theorem gram_cell_balls_4 : natAll 1 (fun k ↦ gramCellBallsCheck 96 (512 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
