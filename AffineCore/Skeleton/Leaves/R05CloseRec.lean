/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Close

/-!
# The close leaves for the box record of the construction

The close leaves of `R05Close` specialised to the box record `recordOf`.
-/

public section

namespace AffineCore
namespace Leaves

/-- The leaf `GenCloseTinLe` for `recordOf`. -/
@[expose] def CloseTinLeStatement : Prop := GenCloseTinLe recordOf

/-- The leaf `GenCloseTimes` for `recordOf`. -/
@[expose] def CloseTimesStatement : Prop := GenCloseTimes recordOf

/-- The leaf `GenCloseClockPos` for `recordOf`. -/
@[expose] def CloseClockPosStatement : Prop := GenCloseClockPos recordOf

/-- The leaf `GenCloseSchedNext` for `recordOf`. -/
@[expose] def CloseSchedNextStatement : Prop := GenCloseSchedNext recordOf

/-- The leaf `GenCloseNextLen` for `recordOf`. -/
@[expose] def CloseNextLenStatement : Prop := GenCloseNextLen recordOf

/-- The leaf `GenCloseLanding` for `recordOf`. -/
@[expose] def CloseLandingStatement : Prop := GenCloseLanding recordOf

/-- The leaf `GenCloseCarry` for `recordOf`. -/
@[expose] def CloseCarryStatement : Prop := GenCloseCarry recordOf

/-- The leaf `GenCloseExtra` for `recordOf`. -/
@[expose] def CloseExtraStatement : Prop := GenCloseExtra recordOf

end Leaves
end AffineCore
