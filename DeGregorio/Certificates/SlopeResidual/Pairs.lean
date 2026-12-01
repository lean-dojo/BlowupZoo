/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Data
public import CAS.Numerics.PairChecks

/-!
# The stored value and slope numerators as pairs of natural numbers

A stored numerator is a biased slot of its block table; read with its bias as a pair of natural
numbers (`valuePair`, `slopePair`), it has the stored integer as its value
(`pairValue_valuePair`, `pairValue_slopePair`). Checks on the profile data then use
natural-number arithmetic only.
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open CAS.Numerics

/-- The stored value numerator `i` as a pair. -/
def valuePair (i : ℕ) : ℕ × ℕ := (blockSlot 72 128 valueBlocks i, slotBias 72)

/-- The stored slope numerator `i` as a pair. -/
def slopePair (i : ℕ) : ℕ × ℕ := (blockSlot 72 128 slopeBlocks i, slotBias 72)

/-- For `i < 8001`, `valuePair i` has value `valueInteger i`. -/
theorem pairValue_valuePair {i : ℕ} (hi : i < 8001) :
    pairValue (valuePair i) = valueInteger i := by
  simp [valuePair, pairValue, valueInteger, hi, blockSignedSlot_eq]

/-- For `i < 8001`, `slopePair i` has value `slopeInteger i`. -/
theorem pairValue_slopePair {i : ℕ} (hi : i < 8001) :
    pairValue (slopePair i) = slopeInteger i := by
  simp [slopePair, pairValue, slopeInteger, hi, blockSignedSlot_eq]

end DeGregorio.Profiles.GlobalReplay
