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
# Ball checks of the derivative density on the left interior cells

The cells `80` to `2719` pass `densityCellBallCheck`, in ranges of 440 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The cells `80` to `519` pass the ball check. -/
theorem density_cell_balls_left_0 : natAll 440 (fun k ↦ densityCellBallCheck (80 + k)) = true := by
  cega [fast]

/-- The cells `520` to `959` pass the ball check. -/
theorem density_cell_balls_left_1 : natAll 440 (fun k ↦ densityCellBallCheck (520 + k)) = true := by
  cega [fast]

/-- The cells `960` to `1399` pass the ball check. -/
theorem density_cell_balls_left_2 : natAll 440 (fun k ↦ densityCellBallCheck (960 + k)) = true := by
  cega [fast]

/-- The cells `1400` to `1839` pass the ball check. -/
theorem density_cell_balls_left_3 :
    natAll 440 (fun k ↦ densityCellBallCheck (1400 + k)) = true := by
  cega [fast]

/-- The cells `1840` to `2279` pass the ball check. -/
theorem density_cell_balls_left_4 :
    natAll 440 (fun k ↦ densityCellBallCheck (1840 + k)) = true := by
  cega [fast]

/-- The cells `2280` to `2719` pass the ball check. -/
theorem density_cell_balls_left_5 :
    natAll 440 (fun k ↦ densityCellBallCheck (2280 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
