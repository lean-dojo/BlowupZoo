/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec

/-!
# The heads of Lemma S for the construction

The four propositions that assemble Lemma S for the box record of the construction: the generic,
export and close leaf families of `recordOf` and the closed statements of the steps. Their proofs
are lists of the `.proof` theorems of the single leaves.
-/

public section

namespace AffineCore
namespace Leaves

/-- The box record `recordOf` has all its generic leaves. -/
@[expose] def GenHeadsRec : Prop := Leaves.GenHeads recordOf

/-- The box record `recordOf` has all its export leaves. -/
@[expose] def ExportHeadsRec : Prop := Leaves.ExportHeads recordOf

/-- The box record `recordOf` has all its close leaves. -/
@[expose] def CloseHeadsRec : Prop := Leaves.CloseHeads recordOf

/-- The closed statements of the steps of Lemma S hold. -/
@[expose] def CloseStatementsRec : Prop := Leaves.CloseStatements

end Leaves
end AffineCore
