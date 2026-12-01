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
# Ball checks of the comparison margins on the cells 2001 to 4000

The cells pass `marginCellBallCheck`, in ranges of 500 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics

/-- The cells `2001` to `2500` pass the ball check. -/
theorem margin_cell_balls_4 : natAll 500 (fun k ↦ marginCellBallCheck (2001 + k)) = true := by
  cega [fast]

/-- The cells `2501` to `3000` pass the ball check. -/
theorem margin_cell_balls_5 : natAll 500 (fun k ↦ marginCellBallCheck (2501 + k)) = true := by
  cega [fast]

/-- The cells `3001` to `3500` pass the ball check. -/
theorem margin_cell_balls_6 : natAll 500 (fun k ↦ marginCellBallCheck (3001 + k)) = true := by
  cega [fast]

/-- The cells `3501` to `4000` pass the ball check. -/
theorem margin_cell_balls_7 : natAll 500 (fun k ↦ marginCellBallCheck (3501 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical.Margins
