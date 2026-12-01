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
# Ball checks of the refined Gram cells 513 to 1025

The cells pass `gramCellBallsCheck 96`, in ranges of at most 128 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The cells `513` to `640` pass the ball check. -/
theorem gram_cell_balls_5 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (513 + k)) = true := by
  cega [fast]

/-- The cells `641` to `768` pass the ball check. -/
theorem gram_cell_balls_6 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (641 + k)) = true := by
  cega [fast]

/-- The cells `769` to `896` pass the ball check. -/
theorem gram_cell_balls_7 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (769 + k)) = true := by
  cega [fast]

/-- The cells `897` to `1024` pass the ball check. -/
theorem gram_cell_balls_8 : natAll 128 (fun k ↦ gramCellBallsCheck 96 (897 + k)) = true := by
  cega [fast]

/-- The cells `1025` to `1025` pass the ball check. -/
theorem gram_cell_balls_9 : natAll 1 (fun k ↦ gramCellBallsCheck 96 (1025 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
