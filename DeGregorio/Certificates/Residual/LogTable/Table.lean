/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Certificates.Residual.LogTable.Anchors
public meta import DeGregorio.Certificates.Residual.LogTable.Anchors
public import DeGregorio.Certificates.Residual.Enclosures.LogTableReplay
public meta import DeGregorio.Certificates.Residual.Enclosures.LogTableReplay
public import DeGregorio.Certificates.Residual.LogTable.Entries
public meta import DeGregorio.Certificates.Residual.LogTable.Entries
public meta import CAS.Numerics.Json
public import CAS.Numerics.Tactic

/-!
# All 16000 shared midpoint logarithms, certified in bounded batches

Every stored entry passes the natural-number replay `logEntryCheck` of FloatLib's anchored
logarithm, in eight ranges of 2000 entries; `midpointLogCheck_of_logEntryCheck` turns each
passed check into the stored logarithm check.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.LogTable

/-- One global table, with unused entries padded to a power of two,
in blocks of 128 slots of 104 bits. -/
def logDataBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 104 128 (include_str "candidates.json") "values" 16384

/-- Balanced representation of the proposed logarithm endpoints. -/
def logData : CoefficientTree 14 :=
  .ofFnBlock (blockSlot 104 128 logDataBlocks) 14 0

private theorem entries_checked_0 : natAll 2000 (fun k ↦
    logEntryCheck (0 + k) (blockSlot 104 128 logDataBlocks (0 + k))) = true := by
  cega [fast]

private theorem entries_checked_1 : natAll 2000 (fun k ↦
    logEntryCheck (2000 + k) (blockSlot 104 128 logDataBlocks (2000 + k))) = true := by
  cega [fast]

private theorem entries_checked_2 : natAll 2000 (fun k ↦
    logEntryCheck (4000 + k) (blockSlot 104 128 logDataBlocks (4000 + k))) = true := by
  cega [fast]

private theorem entries_checked_3 : natAll 2000 (fun k ↦
    logEntryCheck (6000 + k) (blockSlot 104 128 logDataBlocks (6000 + k))) = true := by
  cega [fast]

private theorem entries_checked_4 : natAll 2000 (fun k ↦
    logEntryCheck (8000 + k) (blockSlot 104 128 logDataBlocks (8000 + k))) = true := by
  cega [fast]

private theorem entries_checked_5 : natAll 2000 (fun k ↦
    logEntryCheck (10000 + k) (blockSlot 104 128 logDataBlocks (10000 + k))) = true := by
  cega [fast]

private theorem entries_checked_6 : natAll 2000 (fun k ↦
    logEntryCheck (12000 + k) (blockSlot 104 128 logDataBlocks (12000 + k))) = true := by
  cega [fast]

private theorem entries_checked_7 : natAll 2000 (fun k ↦
    logEntryCheck (14000 + k) (blockSlot 104 128 logDataBlocks (14000 + k))) = true := by
  cega [fast]

/-- For `i < 16000`, the stored code of entry `i` of `logDataBlocks` passes `logEntryCheck`. -/
theorem entry_checked {i : ℕ} (hi : i < 16000) :
    logEntryCheck i (blockSlot 104 128 logDataBlocks i) = true := by
  have key {s : ℕ} (hs : natAll 2000 (fun k ↦
      logEntryCheck (s + k) (blockSlot 104 128 logDataBlocks (s + k))) = true)
      (h1 : s ≤ i) (h2 : i < s + 2000) :
      logEntryCheck i (blockSlot 104 128 logDataBlocks i) = true :=
    natAll_range_spec (p := fun j ↦ logEntryCheck j (blockSlot 104 128 logDataBlocks j)) hs h1 h2
  rcases (by omega : i < 2000 ∨ (2000 ≤ i ∧ i < 4000) ∨ (4000 ≤ i ∧ i < 6000) ∨
      (6000 ≤ i ∧ i < 8000) ∨ (8000 ≤ i ∧ i < 10000) ∨ (10000 ≤ i ∧ i < 12000) ∨
      (12000 ≤ i ∧ i < 14000) ∨ 14000 ≤ i) with h | h | h | h | h | h | h | h
  · exact key entries_checked_0 (by omega) (by omega)
  · exact key entries_checked_1 h.1 (by omega)
  · exact key entries_checked_2 h.1 (by omega)
  · exact key entries_checked_3 h.1 (by omega)
  · exact key entries_checked_4 h.1 (by omega)
  · exact key entries_checked_5 h.1 (by omega)
  · exact key entries_checked_6 h.1 (by omega)
  · exact key entries_checked_7 h (by omega)

/-- Every stored endpoint passes the checked logarithm enclosure. -/
private theorem logData_checked :
    logData.check (midpointLogCheck anchors) 0 = true := by
  apply CoefficientTree.check_of_forall ((midpointLogCheck anchors)) logData 0
  intro i
  rw [Nat.zero_add, logData, CoefficientTree.lookup_ofFnBlock _ _ _ i.isLt, Nat.zero_add]
  by_cases hi : i.val < 16000
  · exact midpointLogCheck_of_logEntryCheck hi (entry_checked hi)
  · unfold midpointLogCheck
    simp [hi]

/-- Every common table entry encloses its real logarithm. -/
theorem logData_sound (i : Fin 16000) :
    (storedMidpointLogTable logData i).MemReal
      (Real.log (midpointLogArgument i)) :=
  storedMidpointLogTable_sound anchors anchors_sound logData logData_checked i

end DeGregorio.Certificates.Residual.LogTable
