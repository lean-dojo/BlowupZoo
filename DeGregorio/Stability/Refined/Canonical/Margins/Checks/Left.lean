/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.RangesBalls
public meta import DeGregorio.Stability.Refined.Canonical.Margins.RangesBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the comparison margins on the cells 1 to 2000

The cells pass `marginCellBallCheck`, in ranges of 500 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics

/-- The cells `1` to `500` pass the ball check. -/
theorem margin_cell_balls_0 : natAll 500 (fun k ↦ marginCellBallCheck (1 + k)) = true := by
  cega [fast]

/-- The cells `501` to `1000` pass the ball check. -/
theorem margin_cell_balls_1 : natAll 500 (fun k ↦ marginCellBallCheck (501 + k)) = true := by
  cega [fast]

/-- The cells `1001` to `1500` pass the ball check. -/
theorem margin_cell_balls_2 : natAll 500 (fun k ↦ marginCellBallCheck (1001 + k)) = true := by
  cega [fast]

/-- The cells `1501` to `2000` pass the ball check. -/
theorem margin_cell_balls_3 : natAll 500 (fun k ↦ marginCellBallCheck (1501 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical.Margins
