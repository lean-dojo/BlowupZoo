/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Tactic
public import CAS.Numerics.SlotBlocks
public meta import CAS.Numerics.Json
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Exact candidates for signed Gram replay

The JSON proposes seven dyadic intervals for each ordinary or normalized right
panel and all thirty-six signed endpoints in each integral matrix. Shape checks
establish the complete indexing domains. Analytic enclosure and exact integral
claims belong to the replay in `Table`; these integers alone establish neither.

Every column is embedded from `candidates.json` as its own table of biased slots, in blocks of
128, so a kernel lookup reads one short literal. The tables of rows are `Array.ofFn` of the
decoded entries, and their shapes follow from `Array.size_ofFn`.

`Computation/generate_regular_cells.py` writes `candidates.json` from the stored row proposals
and checks the exact aggregate of the integral blocks before writing; Lean checks all of it
again in `Table`.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- Entry 0 of the ordinary rows. -/
def ordinaryColumn0Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "0" 7920

/-- Entry 1 of the ordinary rows. -/
def ordinaryColumn1Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "1" 7920

/-- Entry 2 of the ordinary rows. -/
def ordinaryColumn2Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "2" 7920

/-- Entry 3 of the ordinary rows. -/
def ordinaryColumn3Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "3" 7920

/-- Entry 4 of the ordinary rows. -/
def ordinaryColumn4Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "4" 7920

/-- Entry 5 of the ordinary rows. -/
def ordinaryColumn5Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "5" 7920

/-- Entry 6 of the ordinary rows. -/
def ordinaryColumn6Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "6" 7920

/-- Entry 7 of the ordinary rows. -/
def ordinaryColumn7Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "7" 7920

/-- Entry 8 of the ordinary rows. -/
def ordinaryColumn8Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "8" 7920

/-- Entry 9 of the ordinary rows. -/
def ordinaryColumn9Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "9" 7920

/-- Entry 10 of the ordinary rows. -/
def ordinaryColumn10Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "10" 7920

/-- Entry 11 of the ordinary rows. -/
def ordinaryColumn11Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "11" 7920

/-- Entry 12 of the ordinary rows. -/
def ordinaryColumn12Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "12" 7920

/-- Entry 13 of the ordinary rows. -/
def ordinaryColumn13Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 66 128 (include_str "candidates.json") "ordinaryRows" "13" 7920

/-- The blocks of entry `c` of the ordinary rows. -/
def ordinaryColumnBlocks (c : ℕ) : ℕ → ℕ :=
  cond (Nat.beq c 0) ordinaryColumn0Blocks <|
  cond (Nat.beq c 1) ordinaryColumn1Blocks <|
  cond (Nat.beq c 2) ordinaryColumn2Blocks <|
  cond (Nat.beq c 3) ordinaryColumn3Blocks <|
  cond (Nat.beq c 4) ordinaryColumn4Blocks <|
  cond (Nat.beq c 5) ordinaryColumn5Blocks <|
  cond (Nat.beq c 6) ordinaryColumn6Blocks <|
  cond (Nat.beq c 7) ordinaryColumn7Blocks <|
  cond (Nat.beq c 8) ordinaryColumn8Blocks <|
  cond (Nat.beq c 9) ordinaryColumn9Blocks <|
  cond (Nat.beq c 10) ordinaryColumn10Blocks <|
  cond (Nat.beq c 11) ordinaryColumn11Blocks <|
  cond (Nat.beq c 12) ordinaryColumn12Blocks <|
    ordinaryColumn13Blocks

/-- Entry `c` of the decoded ordinary row `i`. -/
def ordinaryCandidateEntry (i c : ℕ) : ℤ := blockSignedSlot 66 128 (ordinaryColumnBlocks c) i

/-- The decoded ordinary row `i`. -/
def ordinaryCandidateRow (i : ℕ) : Array ℤ :=
  Array.ofFn (n := 14) fun c ↦ ordinaryCandidateEntry i c

/-- Proposed weight and signed moment intervals on the ordinary panels. -/
def ordinaryRows : Array (Array ℤ) := Array.ofFn (n := 7920) fun i ↦ ordinaryCandidateRow i

/-- For `i < 7920`, row `i` of `ordinaryRows` is `ordinaryCandidateRow i`. -/
theorem ordinaryRows_getD {i : ℕ} (hi : i < 7920) :
    ordinaryRows[i]?.getD #[] = ordinaryCandidateRow i := by
  simp [ordinaryRows, hi]

/-- For `c < 14`, entry `c` of `ordinaryCandidateRow i` is `ordinaryCandidateEntry i c`. -/
theorem ordinaryCandidateRow_getD (i : ℕ) {c : ℕ} (hc : c < 14) :
    (ordinaryCandidateRow i)[c]?.getD 0 = ordinaryCandidateEntry i c := by
  simp [ordinaryCandidateRow, hc]

/-- Entry 0 of the normalized right rows. -/
def rightColumn0Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "0" 63

/-- Entry 1 of the normalized right rows. -/
def rightColumn1Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "1" 63

/-- Entry 2 of the normalized right rows. -/
def rightColumn2Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "2" 63

/-- Entry 3 of the normalized right rows. -/
def rightColumn3Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "3" 63

/-- Entry 4 of the normalized right rows. -/
def rightColumn4Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "4" 63

/-- Entry 5 of the normalized right rows. -/
def rightColumn5Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "5" 63

/-- Entry 6 of the normalized right rows. -/
def rightColumn6Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "6" 63

/-- Entry 7 of the normalized right rows. -/
def rightColumn7Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "7" 63

/-- Entry 8 of the normalized right rows. -/
def rightColumn8Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "8" 63

/-- Entry 9 of the normalized right rows. -/
def rightColumn9Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "9" 63

/-- Entry 10 of the normalized right rows. -/
def rightColumn10Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "10" 63

/-- Entry 11 of the normalized right rows. -/
def rightColumn11Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "11" 63

/-- Entry 12 of the normalized right rows. -/
def rightColumn12Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "12" 63

/-- Entry 13 of the normalized right rows. -/
def rightColumn13Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "candidates.json") "rightRows" "13" 63

/-- The blocks of entry `c` of the normalized right rows. -/
def rightColumnBlocks (c : ℕ) : ℕ → ℕ :=
  cond (Nat.beq c 0) rightColumn0Blocks <|
  cond (Nat.beq c 1) rightColumn1Blocks <|
  cond (Nat.beq c 2) rightColumn2Blocks <|
  cond (Nat.beq c 3) rightColumn3Blocks <|
  cond (Nat.beq c 4) rightColumn4Blocks <|
  cond (Nat.beq c 5) rightColumn5Blocks <|
  cond (Nat.beq c 6) rightColumn6Blocks <|
  cond (Nat.beq c 7) rightColumn7Blocks <|
  cond (Nat.beq c 8) rightColumn8Blocks <|
  cond (Nat.beq c 9) rightColumn9Blocks <|
  cond (Nat.beq c 10) rightColumn10Blocks <|
  cond (Nat.beq c 11) rightColumn11Blocks <|
  cond (Nat.beq c 12) rightColumn12Blocks <|
    rightColumn13Blocks

/-- Entry `c` of the decoded normalized right row `i`. -/
def rightCandidateEntry (i c : ℕ) : ℤ := blockSignedSlot 48 128 (rightColumnBlocks c) i

/-- The decoded normalized right row `i`. -/
def rightCandidateRow (i : ℕ) : Array ℤ :=
  Array.ofFn (n := 14) fun c ↦ rightCandidateEntry i c

/-- Proposed normalized intervals on the final sixty-three regular panels. -/
def rightRows : Array (Array ℤ) := Array.ofFn (n := 63) fun i ↦ rightCandidateRow i

/-- For `i < 63`, row `i` of `rightRows` is `rightCandidateRow i`. -/
theorem rightRows_getD {i : ℕ} (hi : i < 63) : rightRows[i]?.getD #[] = rightCandidateRow i := by
  simp [rightRows, hi]

/-- For `c < 14`, entry `c` of `rightCandidateRow i` is `rightCandidateEntry i c`. -/
theorem rightCandidateRow_getD (i : ℕ) {c : ℕ} (hc : c < 14) :
    (rightCandidateRow i)[c]?.getD 0 = rightCandidateEntry i c := by
  simp [rightCandidateRow, hc]

/-- Both tables have their complete panel support and seven endpoint pairs per row. -/
theorem rows_shape : ordinaryRows.size = 7920 ∧ rightRows.size = 63 ∧
    (∀ i : Fin 7920, (ordinaryRows[i.val]?.getD #[]).size = 14) ∧
      (∀ i : Fin 63, (rightRows[i.val]?.getD #[]).size = 14) := by
  refine ⟨Array.size_ofFn, Array.size_ofFn, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [ordinaryRows, ordinaryCandidateRow]
  · simp [rightRows, rightCandidateRow]

/-- The lower endpoints of entry 0 of the integral matrices. -/
def integralEntry0fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "0.fst"
    100

/-- The upper endpoints of entry 0 of the integral matrices. -/
def integralEntry0sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "0.snd"
    100

/-- The lower endpoints of entry 1 of the integral matrices. -/
def integralEntry1fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "1.fst"
    100

/-- The upper endpoints of entry 1 of the integral matrices. -/
def integralEntry1sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "1.snd"
    100

/-- The lower endpoints of entry 2 of the integral matrices. -/
def integralEntry2fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "2.fst"
    100

/-- The upper endpoints of entry 2 of the integral matrices. -/
def integralEntry2sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "2.snd"
    100

/-- The lower endpoints of entry 3 of the integral matrices. -/
def integralEntry3fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "3.fst"
    100

/-- The upper endpoints of entry 3 of the integral matrices. -/
def integralEntry3sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "3.snd"
    100

/-- The lower endpoints of entry 4 of the integral matrices. -/
def integralEntry4fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "4.fst"
    100

/-- The upper endpoints of entry 4 of the integral matrices. -/
def integralEntry4sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "4.snd"
    100

/-- The lower endpoints of entry 5 of the integral matrices. -/
def integralEntry5fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "5.fst"
    100

/-- The upper endpoints of entry 5 of the integral matrices. -/
def integralEntry5sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "5.snd"
    100

/-- The lower endpoints of entry 6 of the integral matrices. -/
def integralEntry6fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "6.fst"
    100

/-- The upper endpoints of entry 6 of the integral matrices. -/
def integralEntry6sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "6.snd"
    100

/-- The lower endpoints of entry 7 of the integral matrices. -/
def integralEntry7fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "7.fst"
    100

/-- The upper endpoints of entry 7 of the integral matrices. -/
def integralEntry7sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "7.snd"
    100

/-- The lower endpoints of entry 8 of the integral matrices. -/
def integralEntry8fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "8.fst"
    100

/-- The upper endpoints of entry 8 of the integral matrices. -/
def integralEntry8sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "8.snd"
    100

/-- The lower endpoints of entry 9 of the integral matrices. -/
def integralEntry9fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "9.fst"
    100

/-- The upper endpoints of entry 9 of the integral matrices. -/
def integralEntry9sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "9.snd"
    100

/-- The lower endpoints of entry 10 of the integral matrices. -/
def integralEntry10fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "10.fst"
    100

/-- The upper endpoints of entry 10 of the integral matrices. -/
def integralEntry10sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "10.snd"
    100

/-- The lower endpoints of entry 11 of the integral matrices. -/
def integralEntry11fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "11.fst"
    100

/-- The upper endpoints of entry 11 of the integral matrices. -/
def integralEntry11sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "11.snd"
    100

/-- The lower endpoints of entry 12 of the integral matrices. -/
def integralEntry12fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "12.fst"
    100

/-- The upper endpoints of entry 12 of the integral matrices. -/
def integralEntry12sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "12.snd"
    100

/-- The lower endpoints of entry 13 of the integral matrices. -/
def integralEntry13fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "13.fst"
    100

/-- The upper endpoints of entry 13 of the integral matrices. -/
def integralEntry13sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "13.snd"
    100

/-- The lower endpoints of entry 14 of the integral matrices. -/
def integralEntry14fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "14.fst"
    100

/-- The upper endpoints of entry 14 of the integral matrices. -/
def integralEntry14sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "14.snd"
    100

/-- The lower endpoints of entry 15 of the integral matrices. -/
def integralEntry15fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "15.fst"
    100

/-- The upper endpoints of entry 15 of the integral matrices. -/
def integralEntry15sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "15.snd"
    100

/-- The lower endpoints of entry 16 of the integral matrices. -/
def integralEntry16fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "16.fst"
    100

/-- The upper endpoints of entry 16 of the integral matrices. -/
def integralEntry16sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "16.snd"
    100

/-- The lower endpoints of entry 17 of the integral matrices. -/
def integralEntry17fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "17.fst"
    100

/-- The upper endpoints of entry 17 of the integral matrices. -/
def integralEntry17sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "17.snd"
    100

/-- The lower endpoints of entry 18 of the integral matrices. -/
def integralEntry18fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "18.fst"
    100

/-- The upper endpoints of entry 18 of the integral matrices. -/
def integralEntry18sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "18.snd"
    100

/-- The lower endpoints of entry 19 of the integral matrices. -/
def integralEntry19fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "19.fst"
    100

/-- The upper endpoints of entry 19 of the integral matrices. -/
def integralEntry19sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "19.snd"
    100

/-- The lower endpoints of entry 20 of the integral matrices. -/
def integralEntry20fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "20.fst"
    100

/-- The upper endpoints of entry 20 of the integral matrices. -/
def integralEntry20sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "20.snd"
    100

/-- The lower endpoints of entry 21 of the integral matrices. -/
def integralEntry21fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "21.fst"
    100

/-- The upper endpoints of entry 21 of the integral matrices. -/
def integralEntry21sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "21.snd"
    100

/-- The lower endpoints of entry 22 of the integral matrices. -/
def integralEntry22fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "22.fst"
    100

/-- The upper endpoints of entry 22 of the integral matrices. -/
def integralEntry22sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "22.snd"
    100

/-- The lower endpoints of entry 23 of the integral matrices. -/
def integralEntry23fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "23.fst"
    100

/-- The upper endpoints of entry 23 of the integral matrices. -/
def integralEntry23sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "23.snd"
    100

/-- The lower endpoints of entry 24 of the integral matrices. -/
def integralEntry24fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "24.fst"
    100

/-- The upper endpoints of entry 24 of the integral matrices. -/
def integralEntry24sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "24.snd"
    100

/-- The lower endpoints of entry 25 of the integral matrices. -/
def integralEntry25fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "25.fst"
    100

/-- The upper endpoints of entry 25 of the integral matrices. -/
def integralEntry25sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "25.snd"
    100

/-- The lower endpoints of entry 26 of the integral matrices. -/
def integralEntry26fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "26.fst"
    100

/-- The upper endpoints of entry 26 of the integral matrices. -/
def integralEntry26sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "26.snd"
    100

/-- The lower endpoints of entry 27 of the integral matrices. -/
def integralEntry27fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "27.fst"
    100

/-- The upper endpoints of entry 27 of the integral matrices. -/
def integralEntry27sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "27.snd"
    100

/-- The lower endpoints of entry 28 of the integral matrices. -/
def integralEntry28fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "28.fst"
    100

/-- The upper endpoints of entry 28 of the integral matrices. -/
def integralEntry28sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "28.snd"
    100

/-- The lower endpoints of entry 29 of the integral matrices. -/
def integralEntry29fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "29.fst"
    100

/-- The upper endpoints of entry 29 of the integral matrices. -/
def integralEntry29sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "29.snd"
    100

/-- The lower endpoints of entry 30 of the integral matrices. -/
def integralEntry30fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "30.fst"
    100

/-- The upper endpoints of entry 30 of the integral matrices. -/
def integralEntry30sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "30.snd"
    100

/-- The lower endpoints of entry 31 of the integral matrices. -/
def integralEntry31fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "31.fst"
    100

/-- The upper endpoints of entry 31 of the integral matrices. -/
def integralEntry31sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "31.snd"
    100

/-- The lower endpoints of entry 32 of the integral matrices. -/
def integralEntry32fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "32.fst"
    100

/-- The upper endpoints of entry 32 of the integral matrices. -/
def integralEntry32sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "32.snd"
    100

/-- The lower endpoints of entry 33 of the integral matrices. -/
def integralEntry33fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "33.fst"
    100

/-- The upper endpoints of entry 33 of the integral matrices. -/
def integralEntry33sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "33.snd"
    100

/-- The lower endpoints of entry 34 of the integral matrices. -/
def integralEntry34fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "34.fst"
    100

/-- The upper endpoints of entry 34 of the integral matrices. -/
def integralEntry34sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "34.snd"
    100

/-- The lower endpoints of entry 35 of the integral matrices. -/
def integralEntry35fstBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "35.fst"
    100

/-- The upper endpoints of entry 35 of the integral matrices. -/
def integralEntry35sndBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 40 128 (include_str "candidates.json") "integralMatrices" "35.snd"
    100

/-- The blocks of the lower (`upper = false`) or upper endpoints of entry `m` of the matrices. -/
def integralEntryBlocks (m : ℕ) (upper : Bool) : ℕ → ℕ :=
  cond (Nat.beq m 0) (cond upper integralEntry0sndBlocks integralEntry0fstBlocks) <|
  cond (Nat.beq m 1) (cond upper integralEntry1sndBlocks integralEntry1fstBlocks) <|
  cond (Nat.beq m 2) (cond upper integralEntry2sndBlocks integralEntry2fstBlocks) <|
  cond (Nat.beq m 3) (cond upper integralEntry3sndBlocks integralEntry3fstBlocks) <|
  cond (Nat.beq m 4) (cond upper integralEntry4sndBlocks integralEntry4fstBlocks) <|
  cond (Nat.beq m 5) (cond upper integralEntry5sndBlocks integralEntry5fstBlocks) <|
  cond (Nat.beq m 6) (cond upper integralEntry6sndBlocks integralEntry6fstBlocks) <|
  cond (Nat.beq m 7) (cond upper integralEntry7sndBlocks integralEntry7fstBlocks) <|
  cond (Nat.beq m 8) (cond upper integralEntry8sndBlocks integralEntry8fstBlocks) <|
  cond (Nat.beq m 9) (cond upper integralEntry9sndBlocks integralEntry9fstBlocks) <|
  cond (Nat.beq m 10) (cond upper integralEntry10sndBlocks integralEntry10fstBlocks) <|
  cond (Nat.beq m 11) (cond upper integralEntry11sndBlocks integralEntry11fstBlocks) <|
  cond (Nat.beq m 12) (cond upper integralEntry12sndBlocks integralEntry12fstBlocks) <|
  cond (Nat.beq m 13) (cond upper integralEntry13sndBlocks integralEntry13fstBlocks) <|
  cond (Nat.beq m 14) (cond upper integralEntry14sndBlocks integralEntry14fstBlocks) <|
  cond (Nat.beq m 15) (cond upper integralEntry15sndBlocks integralEntry15fstBlocks) <|
  cond (Nat.beq m 16) (cond upper integralEntry16sndBlocks integralEntry16fstBlocks) <|
  cond (Nat.beq m 17) (cond upper integralEntry17sndBlocks integralEntry17fstBlocks) <|
  cond (Nat.beq m 18) (cond upper integralEntry18sndBlocks integralEntry18fstBlocks) <|
  cond (Nat.beq m 19) (cond upper integralEntry19sndBlocks integralEntry19fstBlocks) <|
  cond (Nat.beq m 20) (cond upper integralEntry20sndBlocks integralEntry20fstBlocks) <|
  cond (Nat.beq m 21) (cond upper integralEntry21sndBlocks integralEntry21fstBlocks) <|
  cond (Nat.beq m 22) (cond upper integralEntry22sndBlocks integralEntry22fstBlocks) <|
  cond (Nat.beq m 23) (cond upper integralEntry23sndBlocks integralEntry23fstBlocks) <|
  cond (Nat.beq m 24) (cond upper integralEntry24sndBlocks integralEntry24fstBlocks) <|
  cond (Nat.beq m 25) (cond upper integralEntry25sndBlocks integralEntry25fstBlocks) <|
  cond (Nat.beq m 26) (cond upper integralEntry26sndBlocks integralEntry26fstBlocks) <|
  cond (Nat.beq m 27) (cond upper integralEntry27sndBlocks integralEntry27fstBlocks) <|
  cond (Nat.beq m 28) (cond upper integralEntry28sndBlocks integralEntry28fstBlocks) <|
  cond (Nat.beq m 29) (cond upper integralEntry29sndBlocks integralEntry29fstBlocks) <|
  cond (Nat.beq m 30) (cond upper integralEntry30sndBlocks integralEntry30fstBlocks) <|
  cond (Nat.beq m 31) (cond upper integralEntry31sndBlocks integralEntry31fstBlocks) <|
  cond (Nat.beq m 32) (cond upper integralEntry32sndBlocks integralEntry32fstBlocks) <|
  cond (Nat.beq m 33) (cond upper integralEntry33sndBlocks integralEntry33fstBlocks) <|
  cond (Nat.beq m 34) (cond upper integralEntry34sndBlocks integralEntry34fstBlocks) <|
    cond upper integralEntry35sndBlocks integralEntry35fstBlocks

/-- Entry `m` of the decoded integral matrix `b`. -/
def integralCandidateEntry (b m : ℕ) : ℤ × ℤ :=
  (blockSignedSlot 40 128 (integralEntryBlocks m false) b,
    blockSignedSlot 40 128 (integralEntryBlocks m true) b)

/-- The decoded integral matrix `b`. -/
def integralCandidateMatrix (b : ℕ) : Array (ℤ × ℤ) :=
  Array.ofFn (n := 36) fun m ↦ integralCandidateEntry b m

/-- Proposed signed endpoint pairs for the ninety-nine ordinary blocks and right collar. -/
def integralMatrices : Array (Array (ℤ × ℤ)) :=
  Array.ofFn (n := 100) fun b ↦ integralCandidateMatrix b

/-- For `b < 100`, matrix `b` of `integralMatrices` is `integralCandidateMatrix b`. -/
theorem integralMatrices_getD {b : ℕ} (hb : b < 100) :
    integralMatrices[b]?.getD #[] = integralCandidateMatrix b := by
  simp [integralMatrices, hb]

/-- For `m < 36`, entry `m` of `integralCandidateMatrix b` is `integralCandidateEntry b m`. -/
theorem integralCandidateMatrix_getD (b : ℕ) {m : ℕ} (hm : m < 36) :
    (integralCandidateMatrix b)[m]?.getD (0, 0) = integralCandidateEntry b m := by
  simp [integralCandidateMatrix, hm]

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
