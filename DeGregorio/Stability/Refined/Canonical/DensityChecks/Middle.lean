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
# Ball checks of the derivative density on the middle interior cells

The cells `2720` to `5359` pass `densityCellBallCheck`, in ranges of 440 cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The cells `2720` to `3159` pass the ball check. -/
theorem density_cell_balls_middle_0 :
    natAll 440 (fun k ↦ densityCellBallCheck (2720 + k)) = true := by
  cega [fast]

/-- The cells `3160` to `3599` pass the ball check. -/
theorem density_cell_balls_middle_1 :
    natAll 440 (fun k ↦ densityCellBallCheck (3160 + k)) = true := by
  cega [fast]

/-- The cells `3600` to `4039` pass the ball check. -/
theorem density_cell_balls_middle_2 :
    natAll 440 (fun k ↦ densityCellBallCheck (3600 + k)) = true := by
  cega [fast]

/-- The cells `4040` to `4479` pass the ball check. -/
theorem density_cell_balls_middle_3 :
    natAll 440 (fun k ↦ densityCellBallCheck (4040 + k)) = true := by
  cega [fast]

/-- The cells `4480` to `4919` pass the ball check. -/
theorem density_cell_balls_middle_4 :
    natAll 440 (fun k ↦ densityCellBallCheck (4480 + k)) = true := by
  cega [fast]

/-- The cells `4920` to `5359` pass the ball check. -/
theorem density_cell_balls_middle_5 :
    natAll 440 (fun k ↦ densityCellBallCheck (4920 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
