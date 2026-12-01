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
# Ball checks of the comparison margins on the cells 6001 to 7998

The cells pass `marginCellBallCheck`, in ranges of 500 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics

/-- The cells `6001` to `6500` pass the ball check. -/
theorem margin_cell_balls_12 : natAll 500 (fun k ↦ marginCellBallCheck (6001 + k)) = true := by
  cega [fast]

/-- The cells `6501` to `7000` pass the ball check. -/
theorem margin_cell_balls_13 : natAll 500 (fun k ↦ marginCellBallCheck (6501 + k)) = true := by
  cega [fast]

/-- The cells `7001` to `7500` pass the ball check. -/
theorem margin_cell_balls_14 : natAll 500 (fun k ↦ marginCellBallCheck (7001 + k)) = true := by
  cega [fast]

/-- The cells `7501` to `7998` pass the ball check. -/
theorem margin_cell_balls_15 : natAll 498 (fun k ↦ marginCellBallCheck (7501 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical.Margins
