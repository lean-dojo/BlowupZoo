/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveRangesBalls
public meta import DeGregorio.Stability.Refined.Canonical.ReserveRangesBalls
public import CAS.Numerics.Tactic

/-!
# Ball checks of the refined reserve on the origin regular panels

The panels `1` to `3199`, where only the origin factor is supported, pass
`regularPanelBallCheck`, in ranges of 400 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `1` to `400` pass the ball check. -/
theorem regular_panel_balls_left_0 : natAll 400 (fun k ↦ regularPanelBallCheck (1 + k)) = true := by
  cega [fast]

/-- The panels `401` to `800` pass the ball check. -/
theorem regular_panel_balls_left_1 :
    natAll 400 (fun k ↦ regularPanelBallCheck (401 + k)) = true := by
  cega [fast]

/-- The panels `801` to `1200` pass the ball check. -/
theorem regular_panel_balls_left_2 :
    natAll 400 (fun k ↦ regularPanelBallCheck (801 + k)) = true := by
  cega [fast]

/-- The panels `1201` to `1600` pass the ball check. -/
theorem regular_panel_balls_left_3 :
    natAll 400 (fun k ↦ regularPanelBallCheck (1201 + k)) = true := by
  cega [fast]

/-- The panels `1601` to `2000` pass the ball check. -/
theorem regular_panel_balls_left_4 :
    natAll 400 (fun k ↦ regularPanelBallCheck (1601 + k)) = true := by
  cega [fast]

/-- The panels `2001` to `2400` pass the ball check. -/
theorem regular_panel_balls_left_5 :
    natAll 400 (fun k ↦ regularPanelBallCheck (2001 + k)) = true := by
  cega [fast]

/-- The panels `2401` to `2800` pass the ball check. -/
theorem regular_panel_balls_left_6 :
    natAll 400 (fun k ↦ regularPanelBallCheck (2401 + k)) = true := by
  cega [fast]

/-- The panels `2801` to `3199` pass the ball check. -/
theorem regular_panel_balls_left_7 :
    natAll 399 (fun k ↦ regularPanelBallCheck (2801 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
