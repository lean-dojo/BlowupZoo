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

/-- The leaf `LemSGenCloseTinLe` for `recordOf`. -/
@[expose] def LemSGenCloseTinLeRec : Prop := LemSGenCloseTinLe recordOf

/-- The leaf `LemSGenCloseTimes` for `recordOf`. -/
@[expose] def LemSGenCloseTimesRec : Prop := LemSGenCloseTimes recordOf

/-- The leaf `LemSGenCloseClockPos` for `recordOf`. -/
@[expose] def LemSGenCloseClockPosRec : Prop := LemSGenCloseClockPos recordOf

/-- The leaf `LemSGenCloseSchedNext` for `recordOf`. -/
@[expose] def LemSGenCloseSchedNextRec : Prop := LemSGenCloseSchedNext recordOf

/-- The leaf `LemSGenCloseNextLen` for `recordOf`. -/
@[expose] def LemSGenCloseNextLenRec : Prop := LemSGenCloseNextLen recordOf

/-- The leaf `LemSGenCloseLanding` for `recordOf`. -/
@[expose] def LemSGenCloseLandingRec : Prop := LemSGenCloseLanding recordOf

/-- The leaf `LemSGenCloseCarry` for `recordOf`. -/
@[expose] def LemSGenCloseCarryRec : Prop := LemSGenCloseCarry recordOf

/-- The leaf `LemSGenCloseExtra` for `recordOf`. -/
@[expose] def LemSGenCloseExtraRec : Prop := LemSGenCloseExtra recordOf

end Leaves
end AffineCore
