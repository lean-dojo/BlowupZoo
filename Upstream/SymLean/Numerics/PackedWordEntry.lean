/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.TrigTableWords

/-!
# The pairs of a table read from its packed literal

## Motivation

A stored trigonometric table is a lookup tree over one packed literal of 64-bit words. A kernel
loop over many entries reads the literal directly by shifts and masks. Which slots of the literal
are the pair `k` of the tree?

## The idea

The tree `Binary64WordTree.ofPacked depth (2 n) lit` returns slot `i` of `lit` at the index `i`
(`Binary64WordTree.get_ofPacked`), and the offset decoding of a 64-bit slot is its signed slot
(`offsetWordValue_eq_signedSlot`). So the pair `k` is the pair of the signed slots `2 k` and
`2 k + 1`.

## Main results

* `CAS.Numerics.pairedWordEntry_ofPacked` (scope: all, every depth, every size and every
  literal): the pair `k` of the tree is `(signedSlot 64 (2 k) lit, signedSlot 64 (2 k + 1) lit)`.

## Relations

BlowupZoo proves this for each of its tables separately
(`NavierStokes.SpectralProfile.pairedWordEntry_trigTableWords606` and
`pairedWordEntry_trigTableWords612`). The soundness of a stored table is
`pairedWordEntry_trigTable_sound`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- The pair `k` of the lookup tree built from the packed literal `lit` is the pair of the
signed 64-bit slots `2 k` and `2 k + 1` of `lit`, for every depth, every size `n` and every
`k < n`. -/
theorem pairedWordEntry_ofPacked (depth : ℕ) {n : ℕ} (lit : ℕ) (k : Fin n) :
    pairedWordEntry (Binary64WordTree.ofPacked depth (2 * n) lit) k =
      (signedSlot 64 (2 * k) lit, signedSlot 64 (2 * k + 1) lit) := by
  rw [pairedWordEntry, Binary64WordTree.get_ofPacked, Binary64WordTree.get_ofPacked,
    offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

end CAS.Numerics
