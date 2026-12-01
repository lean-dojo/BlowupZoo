/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityCellsBalls
public meta import DeGregorio.Stability.Refined.Canonical.DensityCellsBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the derivative density on the right interior cells

The cells `5360` to `7983` pass `densityCellBallCheck`, in ranges of 440 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The cells `5360` to `5799` pass the ball check. -/
theorem density_cell_balls_right_0 :
    natAll 440 (fun k ↦ densityCellBallCheck (5360 + k)) = true := by
  cega [fast]

/-- The cells `5800` to `6239` pass the ball check. -/
theorem density_cell_balls_right_1 :
    natAll 440 (fun k ↦ densityCellBallCheck (5800 + k)) = true := by
  cega [fast]

/-- The cells `6240` to `6679` pass the ball check. -/
theorem density_cell_balls_right_2 :
    natAll 440 (fun k ↦ densityCellBallCheck (6240 + k)) = true := by
  cega [fast]

/-- The cells `6680` to `7119` pass the ball check. -/
theorem density_cell_balls_right_3 :
    natAll 440 (fun k ↦ densityCellBallCheck (6680 + k)) = true := by
  cega [fast]

/-- The cells `7120` to `7559` pass the ball check. -/
theorem density_cell_balls_right_4 :
    natAll 440 (fun k ↦ densityCellBallCheck (7120 + k)) = true := by
  cega [fast]

/-- The cells `7560` to `7983` pass the ball check. -/
theorem density_cell_balls_right_5 :
    natAll 424 (fun k ↦ densityCellBallCheck (7560 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
