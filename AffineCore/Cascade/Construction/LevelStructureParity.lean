/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LevelsParity

/-!
# The level parities of the framework cascade

With the three parity leaves, every level of the framework cascade has the parities `ParityOK` of
part A of Lemma 5.6.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade

/-- Every cascade level `n` of level data with the three parity leaves has the level parities. -/
theorem parityOK_level (C : LevelData) (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta)
    (hpω : C.ParityLeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) :
    LevelData.ParityOK F n :=
  C.parity_all hZp hpθ hpω hF (n + 1) n (Nat.lt_succ_self n)

end LevelStructureFacts
end AffineCore.Construction.Cascade
