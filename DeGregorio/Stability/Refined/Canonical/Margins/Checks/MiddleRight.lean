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
# Ball checks of the comparison margins on the cells 4001 to 6000

The cells pass `marginCellBallCheck`, in ranges of 500 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics

/-- The cells `4001` to `4500` pass the ball check. -/
theorem margin_cell_balls_8 : natAll 500 (fun k ↦ marginCellBallCheck (4001 + k)) = true := by
  cega [fast]

/-- The cells `4501` to `5000` pass the ball check. -/
theorem margin_cell_balls_9 : natAll 500 (fun k ↦ marginCellBallCheck (4501 + k)) = true := by
  cega [fast]

/-- The cells `5001` to `5500` pass the ball check. -/
theorem margin_cell_balls_10 : natAll 500 (fun k ↦ marginCellBallCheck (5001 + k)) = true := by
  cega [fast]

/-- The cells `5501` to `6000` pass the ball check. -/
theorem margin_cell_balls_11 : natAll 500 (fun k ↦ marginCellBallCheck (5501 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical.Margins
