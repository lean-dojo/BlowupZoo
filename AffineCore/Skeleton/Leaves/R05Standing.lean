/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Step
public import AffineCore.Skeleton.Framework.StageAux.GenStandingOf

/-!
# Standing leaves of Lemma S

Three propositions about the standing assumptions of the generic stages: some choice of the
auxiliary data puts every stage datum in generic standing (`StandingRec`), and the box facts and
schedule facts hold in every pre-standing (`BoxFactsAtRec`, `GenSchedSlotRec`).
-/

public section

namespace AffineCore
namespace Leaves

open StageAnalysis Skeleton.Step

/-- There are choices `ch` for which every stage datum built from them is in generic standing
(`DatumStanding ch`). -/
@[expose] def StandingRec : Prop := ∃ ch : Choices, DatumStanding ch

/-- The slot `BoxFactsSlot`: every datum in pre-standing has the facts about its generic boxes. -/
@[expose] def BoxFactsAtRec : Prop := Skeleton.StageAux.GenStandingOf.BoxFactsSlot

/-- The slot `GenSchedSlot`: every datum in pre-standing has the schedule facts of the stages up to
its own. -/
@[expose] def GenSchedSlotRec : Prop := Skeleton.StageAux.GenStandingOf.GenSchedSlot

end Leaves
end AffineCore
