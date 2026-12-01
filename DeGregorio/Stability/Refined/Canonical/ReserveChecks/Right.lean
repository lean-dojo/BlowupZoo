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
# Ball checks of the refined reserve on the right regular panels

The panels `4800` to `7997`, where only the right factor is supported, pass
`regularPanelBallCheck`, in ranges of 400 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `4800` to `5199` pass the ball check. -/
theorem regular_panel_balls_right_0 :
    natAll 400 (fun k ↦ regularPanelBallCheck (4800 + k)) = true := by
  cega [fast]

/-- The panels `5200` to `5599` pass the ball check. -/
theorem regular_panel_balls_right_1 :
    natAll 400 (fun k ↦ regularPanelBallCheck (5200 + k)) = true := by
  cega [fast]

/-- The panels `5600` to `5999` pass the ball check. -/
theorem regular_panel_balls_right_2 :
    natAll 400 (fun k ↦ regularPanelBallCheck (5600 + k)) = true := by
  cega [fast]

/-- The panels `6000` to `6399` pass the ball check. -/
theorem regular_panel_balls_right_3 :
    natAll 400 (fun k ↦ regularPanelBallCheck (6000 + k)) = true := by
  cega [fast]

/-- The panels `6400` to `6799` pass the ball check. -/
theorem regular_panel_balls_right_4 :
    natAll 400 (fun k ↦ regularPanelBallCheck (6400 + k)) = true := by
  cega [fast]

/-- The panels `6800` to `7199` pass the ball check. -/
theorem regular_panel_balls_right_5 :
    natAll 400 (fun k ↦ regularPanelBallCheck (6800 + k)) = true := by
  cega [fast]

/-- The panels `7200` to `7599` pass the ball check. -/
theorem regular_panel_balls_right_6 :
    natAll 400 (fun k ↦ regularPanelBallCheck (7200 + k)) = true := by
  cega [fast]

/-- The panels `7600` to `7997` pass the ball check. -/
theorem regular_panel_balls_right_7 :
    natAll 398 (fun k ↦ regularPanelBallCheck (7600 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
