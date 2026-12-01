/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.BlockIntegralPairs

/-!
# The integral blocks of the stored signed Gram rows

The ordinary rows form ninety-nine blocks of eighty panels, each with a compact integral matrix,
and the normalized right rows a last block with its own matrix. Their stored entries are biased
slots of the column tables, so `integralBlockPairCheck b` and `rightIntegralPairCheck` decide the
block integral checks on pairs of natural numbers (`integralBlockCheck_of_pairs`,
`rightIntegralCheck_of_pairs`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics CAS.Continuum

/-- Consecutive groups of eighty panels used for the exact integral sums. -/
def blockRows (b : Fin 99) : Array (Array ℤ) :=
  ordinaryRows.extract (80 * b.val) (80 * (b.val + 1))

/-- Compact integral endpoints for an ordinary group of eighty panels. -/
def integralBlockData (b : Fin 99) : Array (ℤ × ℤ) :=
  integralMatrices[b.val]?.getD #[]

/-- Compact integral endpoints for the sixty-three normalized right panels. -/
def rightIntegralData : Array (ℤ × ℤ) := integralMatrices[99]?.getD #[]

/-- Entry `c` of the ordinary row `R`, as a pair. -/
def ordinaryEntryPair (R c : ℕ) : ℕ × ℕ :=
  (blockSlot 66 128 (ordinaryColumnBlocks c) R, slotBias 66)

/-- Entry `c` of the normalized row `R`, as a pair. -/
def rightEntryPair (R c : ℕ) : ℕ × ℕ := (blockSlot 48 128 (rightColumnBlocks c) R, slotBias 48)

/-- Endpoint `upper` of entry `m` of the integral matrix `b`, as a pair. -/
def integralEntryPair (b m : ℕ) (upper : Bool) : ℕ × ℕ :=
  (blockSlot 40 128 (integralEntryBlocks m upper) b, slotBias 40)

/-- `BlockIntegralCheck 80 (blockRows b) (integralBlockData b)` on pairs. -/
def integralBlockPairCheck (b : ℕ) : Bool :=
  blockPairCheck 80 (fun r c ↦ ordinaryEntryPair (80 * b + r) c) (integralEntryPair b)

/-- `BlockIntegralCheck 63 rightRows rightIntegralData` on pairs. -/
def rightIntegralPairCheck : Bool := blockPairCheck 63 rightEntryPair (integralEntryPair 99)

/-- A true `integralBlockPairCheck b.val` proves
`BlockIntegralCheck 80 (blockRows b) (integralBlockData b)`. -/
theorem integralBlockCheck_of_pairs (b : Fin 99) (h : integralBlockPairCheck b.val = true) :
    BlockIntegralCheck 80 (blockRows b) (integralBlockData b) := by
  apply blockIntegralCheck_of_pairs _ _ h
  · intro r hr c hc
    have hindex : r < min (80 * (b.val + 1)) ordinaryRows.size - 80 * b.val := by
      rw [rows_shape.1]
      omega
    rw [blockRows, Array.getElem?_extract, ite_eq_left hindex, ordinaryRows_getD (by omega),
      ordinaryCandidateRow_getD _ hc]
    rfl
  · intro m hm
    rw [integralBlockData, integralMatrices_getD (by omega), integralCandidateMatrix_getD _ hm]
    rfl

/-- A true `rightIntegralPairCheck` proves `BlockIntegralCheck 63 rightRows rightIntegralData`. -/
theorem rightIntegralCheck_of_pairs (h : rightIntegralPairCheck = true) :
    BlockIntegralCheck 63 rightRows rightIntegralData := by
  apply blockIntegralCheck_of_pairs _ _ h
  · intro r hr c hc
    rw [rightRows_getD hr, rightCandidateRow_getD _ hc]
    rfl
  · intro m hm
    rw [rightIntegralData, integralMatrices_getD (by omega), integralCandidateMatrix_getD _ hm]
    rfl

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
