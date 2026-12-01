/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData304
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData304 -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The literal of the stored table at the `β` nodes of the odd-field energy rules

Kernel loops over many entries of `trigTableWords304` read its packed literal
`trigTableLiteral304` directly by shifts and masks; the tree is built from the literal
(`trigTableWords304_eq_ofPacked`) and the stored entries are its signed 64-bit slots
(`pairedWordEntry_trigTableWords304`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The packed words of `trigTableWords304`. -/
def trigTableLiteral304 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 304 + 1)) (fun i ↦ trigTableWords304.getNat i))

/-- The 304-mesh word tree equals the tree unpacked from the stored literal with 64-bit slots and
`4 * 304 + 1` sine/cosine pairs. -/
theorem trigTableWords304_eq_ofPacked :
    trigTableWords304 =
      Binary64WordTree.ofPacked 64 (2 * (4 * 304 + 1)) trigTableLiteral304 := by
  with_unfolding_all rfl

/-- Every 304-mesh word-tree entry is the pair of signed 64-bit slots at indices `2k` and `2k+1` of
the literal. -/
theorem pairedWordEntry_trigTableWords304 (k : Fin (4 * 304 + 1)) :
    pairedWordEntry trigTableWords304 k = (signedSlot 64 (2 * k) trigTableLiteral304,
      signedSlot 64 (2 * k + 1) trigTableLiteral304) := by
  rw [pairedWordEntry, trigTableWords304_eq_ofPacked, Binary64WordTree.get_ofPacked,
    Binary64WordTree.get_ofPacked, offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

end NavierStokes.SpectralProfile
