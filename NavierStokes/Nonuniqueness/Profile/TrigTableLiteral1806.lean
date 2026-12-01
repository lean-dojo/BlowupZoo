/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData1806
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData1806 -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The literal of the stored table at the `β` nodes of the odd-field residual rules

Kernel loops over many entries of `trigTableWords1806` read its packed literal
`trigTableLiteral1806` directly by shifts and masks; the tree is built from the literal
(`trigTableWords1806_eq_ofPacked`) and the stored entries are its signed 64-bit slots
(`pairedWordEntry_trigTableWords1806`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The packed words of `trigTableWords1806`. -/
def trigTableLiteral1806 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 1806 + 1)) (fun i ↦ trigTableWords1806.getNat i))

/-- The 1806-mesh word tree equals the tree unpacked from the stored literal with 64-bit slots and
`4 * 1806 + 1` sine/cosine pairs. -/
theorem trigTableWords1806_eq_ofPacked :
    trigTableWords1806 =
      Binary64WordTree.ofPacked 64 (2 * (4 * 1806 + 1)) trigTableLiteral1806 := by
  with_unfolding_all rfl

/-- Every 1806-mesh word-tree entry is the pair of signed 64-bit slots at indices `2k` and `2k+1` of
the literal. -/
theorem pairedWordEntry_trigTableWords1806 (k : Fin (4 * 1806 + 1)) :
    pairedWordEntry trigTableWords1806 k = (signedSlot 64 (2 * k) trigTableLiteral1806,
      signedSlot 64 (2 * k + 1) trigTableLiteral1806) := by
  rw [pairedWordEntry, trigTableWords1806_eq_ofPacked, Binary64WordTree.get_ofPacked,
    Binary64WordTree.get_ofPacked, offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

end NavierStokes.SpectralProfile
