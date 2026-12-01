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
# Ball checks of the refined reserve on the transition panels

The panels `3200` to `4799`, where both profile factors are supported, pass
`regularPanelBallCheck`, in ranges of 200 panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- The panels `3200` to `3399` pass the ball check. -/
theorem regular_panel_balls_middle_0 :
    natAll 200 (fun k ↦ regularPanelBallCheck (3200 + k)) = true := by
  cega [fast]

/-- The panels `3400` to `3599` pass the ball check. -/
theorem regular_panel_balls_middle_1 :
    natAll 200 (fun k ↦ regularPanelBallCheck (3400 + k)) = true := by
  cega [fast]

/-- The panels `3600` to `3799` pass the ball check. -/
theorem regular_panel_balls_middle_2 :
    natAll 200 (fun k ↦ regularPanelBallCheck (3600 + k)) = true := by
  cega [fast]

/-- The panels `3800` to `3999` pass the ball check. -/
theorem regular_panel_balls_middle_3 :
    natAll 200 (fun k ↦ regularPanelBallCheck (3800 + k)) = true := by
  cega [fast]

/-- The panels `4000` to `4199` pass the ball check. -/
theorem regular_panel_balls_middle_4 :
    natAll 200 (fun k ↦ regularPanelBallCheck (4000 + k)) = true := by
  cega [fast]

/-- The panels `4200` to `4399` pass the ball check. -/
theorem regular_panel_balls_middle_5 :
    natAll 200 (fun k ↦ regularPanelBallCheck (4200 + k)) = true := by
  cega [fast]

/-- The panels `4400` to `4599` pass the ball check. -/
theorem regular_panel_balls_middle_6 :
    natAll 200 (fun k ↦ regularPanelBallCheck (4400 + k)) = true := by
  cega [fast]

/-- The panels `4600` to `4799` pass the ball check. -/
theorem regular_panel_balls_middle_7 :
    natAll 200 (fun k ↦ regularPanelBallCheck (4600 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Refined.Canonical
