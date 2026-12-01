/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The literals of the stored residual-rule tables

The stored tables `trigTableWords606`, `trigTableWords2406` and `trigTableWords612` are lookup
trees over one packed literal of 64-bit words. Kernel loops over many entries read that literal
directly by shifts and masks. The three literals are `trigTableLiteral606`, `trigTableLiteral2406`
and `trigTableLiteral612`, the trees are built from them (`trigTableWords606_eq_ofPacked` and its
analogues for `2406` and `612`), and the paired entries of the tables `606` and `612` are signed
64-bit slots of their literals (`pairedWordEntry_trigTableWords606`,
`pairedWordEntry_trigTableWords612`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The packed words of `trigTableWords606`. -/
def trigTableLiteral606 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 606 + 1)) (fun i ↦ trigTableWords606.getNat i))

/-- The packed words of `trigTableWords2406`. -/
def trigTableLiteral2406 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 2406 + 1)) (fun i ↦ trigTableWords2406.getNat i))

/-- The packed words of `trigTableWords612`. -/
def trigTableLiteral612 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 612 + 1)) (fun i ↦ trigTableWords612.getNat i))

/-- The 606-mesh word tree equals the tree unpacked from the stored literal with 64-bit slots and
`4 * 606 + 1` sine/cosine pairs. -/
theorem trigTableWords606_eq_ofPacked :
    trigTableWords606 = Binary64WordTree.ofPacked 64 (2 * (4 * 606 + 1)) trigTableLiteral606 := by
  with_unfolding_all rfl

/-- The 2406-mesh word tree equals the tree unpacked from the stored literal with 64-bit slots and
`4 * 2406 + 1` sine/cosine pairs. -/
theorem trigTableWords2406_eq_ofPacked :
    trigTableWords2406 =
      Binary64WordTree.ofPacked 64 (2 * (4 * 2406 + 1)) trigTableLiteral2406 := by
  with_unfolding_all rfl

/-- The 612-mesh word tree equals the tree unpacked from the stored literal with 64-bit slots and
`4 * 612 + 1` sine/cosine pairs. -/
theorem trigTableWords612_eq_ofPacked :
    trigTableWords612 = Binary64WordTree.ofPacked 64 (2 * (4 * 612 + 1)) trigTableLiteral612 := by
  with_unfolding_all rfl

/-- Every 606-mesh word-tree entry is the pair of signed 64-bit slots at indices `2k` and `2k+1` of
the literal. -/
theorem pairedWordEntry_trigTableWords606 (k : Fin (4 * 606 + 1)) :
    pairedWordEntry trigTableWords606 k = (signedSlot 64 (2 * k) trigTableLiteral606,
      signedSlot 64 (2 * k + 1) trigTableLiteral606) := by
  rw [pairedWordEntry, trigTableWords606_eq_ofPacked, Binary64WordTree.get_ofPacked,
    Binary64WordTree.get_ofPacked, offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

/-- Every 612-mesh word-tree entry is the pair of signed 64-bit slots at indices `2k` and `2k+1` of
the literal. -/
theorem pairedWordEntry_trigTableWords612 (k : Fin (4 * 612 + 1)) :
    pairedWordEntry trigTableWords612 k = (signedSlot 64 (2 * k) trigTableLiteral612,
      signedSlot 64 (2 * k + 1) trigTableLiteral612) := by
  rw [pairedWordEntry, trigTableWords612_eq_ofPacked, Binary64WordTree.get_ofPacked,
    Binary64WordTree.get_ofPacked, offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

end NavierStokes.SpectralProfile
