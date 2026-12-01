/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import CAS.Numerics.Tactic
public import CAS.Numerics.SignedPolynomial
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public meta import CAS.Numerics.Json

/-!
# Signed polynomial coefficients

The JSON columns are proposals. The balanced representation and finite replay
use the shared certificate interface; no separate source blocks are needed.

`Computation/generate_products.py` proposes `candidates.json` from the candidate panel coefficients,
and the replay here checks every entry.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source

/-- The candidate column `degree0`, in blocks of 128 signed (zigzag) slots of 88 bits. -/
def degree0Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 88 128 (include_str "candidates.json") "degree0" 8192

/-- The candidate column `degree1`, in blocks of 128 signed (zigzag) slots of 88 bits. -/
def degree1Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 88 128 (include_str "candidates.json") "degree1" 8192

/-- The candidate column `degree2`, in blocks of 128 signed (zigzag) slots of 88 bits. -/
def degree2Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 88 128 (include_str "candidates.json") "degree2" 8192

/-- The candidate column `degree3`, in blocks of 128 signed (zigzag) slots of 88 bits. -/
def degree3Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 88 128 (include_str "candidates.json") "degree3" 8192

/-- Cache all balanced columns once for repeated row and packing checks. -/
@[irreducible] def dataTrees : Array (CoefficientTree 13) :=
  #[.ofFnBlock (blockSlot 88 128 degree0Blocks) 13 0,
    .ofFnBlock (blockSlot 88 128 degree1Blocks) 13 0,
    .ofFnBlock (blockSlot 88 128 degree2Blocks) 13 0,
    .ofFnBlock (blockSlot 88 128 degree3Blocks) 13 0]

/-- Balanced coefficients, including the checked zero padding. -/
def data (r : Fin 4) : CoefficientTree 13 :=
  dataTrees[r.val]?.getD (.ofArrayBlock #[] 13 0)

/-- The column `degree0` of `data`, read from its slot blocks. -/
theorem data_zero : data 0 = .ofFnBlock (blockSlot 88 128 degree0Blocks) 13 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree1` of `data`, read from its slot blocks. -/
theorem data_one : data 1 = .ofFnBlock (blockSlot 88 128 degree1Blocks) 13 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree2` of `data`, read from its slot blocks. -/
theorem data_two : data 2 = .ofFnBlock (blockSlot 88 128 degree2Blocks) 13 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree3` of `data`, read from its slot blocks. -/
theorem data_three : data 3 = .ofFnBlock (blockSlot 88 128 degree3Blocks) 13 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The four columns at panel `i` hold the encoded source numerators of the panel. -/
private def rowPairCheck (i : ℕ) : Bool :=
  let N := sourcePairs i
  Nat.beq (blockSlot 88 128 degree0Blocks i) (pairZigzag N.n0) &&
    Nat.beq (blockSlot 88 128 degree1Blocks i) (pairZigzag N.n1) &&
    Nat.beq (blockSlot 88 128 degree2Blocks i) (pairZigzag N.n2) &&
    Nat.beq (blockSlot 88 128 degree3Blocks i) (pairZigzag N.n3)

/-- The four columns vanish at the padding entry `i`. -/
private def paddingCheck (i : ℕ) : Bool :=
  Nat.beq (blockSlot 88 128 degree0Blocks i) 0 && Nat.beq (blockSlot 88 128 degree1Blocks i) 0 &&
    Nat.beq (blockSlot 88 128 degree2Blocks i) 0 && Nat.beq (blockSlot 88 128 degree3Blocks i) 0

private theorem rows_checked_0 : natAll 2000 (fun k ↦ rowPairCheck (0 + k)) = true := by
  cega [fast]

private theorem rows_checked_1 : natAll 2000 (fun k ↦ rowPairCheck (2000 + k)) = true := by
  cega [fast]

private theorem rows_checked_2 : natAll 2000 (fun k ↦ rowPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem rows_checked_3 : natAll 2000 (fun k ↦ rowPairCheck (6000 + k)) = true := by
  cega [fast]

private theorem padding_checked : natAll 192 (fun k ↦ paddingCheck (8000 + k)) = true := by
  cega [fast]

private theorem rowPairCheck_of_lt {i : ℕ} (hi : i < 8000) : rowPairCheck i = true := by
  rcases (by omega : i < 2000 ∨ (2000 ≤ i ∧ i < 4000) ∨ (4000 ≤ i ∧ i < 6000) ∨ 6000 ≤ i)
    with h | h | h | h
  · exact natAll_range_spec rows_checked_0 (by omega) (by omega)
  · exact natAll_range_spec rows_checked_1 h.1 (by omega)
  · exact natAll_range_spec rows_checked_2 h.1 (by omega)
  · exact natAll_range_spec rows_checked_3 h (by omega)

private theorem entry_checked (r : Fin 4) {i : ℕ} (blocks : ℕ → ℕ)
    (hlookup : (data r).lookup i = blockSlot 88 128 blocks i)
    (hrow : i < 8000 → signedCoefficient (blockSlot 88 128 blocks i) = sourceNumerator r i)
    (hpad : 8000 ≤ i → blockSlot 88 128 blocks i = 0) :
    sourceEntryCheck r i ((data r).lookup i) = true := by
  rw [sourceEntryCheck, hlookup, decide_eq_true_eq]
  by_cases hi : i < 8000
  · rw [ite_eq_left hi, hrow hi]
  · rw [ite_eq_right hi, hpad (by omega)]
    rfl

/-- Every candidate entry satisfies its exact input or enclosure check. -/
theorem data_checked (r : Fin 4) :
    (data r).check (sourceEntryCheck r) 0 = true := by
  apply CoefficientTree.check_of_forall
  intro ⟨i, hi⟩
  rw [Nat.zero_add]
  have hrow (h : i < 8000) := rowPairCheck_of_lt h
  have hpad (h : 8000 ≤ i) : paddingCheck i = true :=
    natAll_range_spec padding_checked h (by norm_num at hi ⊢; omega)
  have hv (h : i < 8000) := pairValue_sourcePairs h
  simp only [rowPairCheck, paddingCheck, Bool.and_eq_true, Nat.beq_eq] at hrow hpad
  have hl (blocks : ℕ → ℕ) :
      (CoefficientTree.ofFnBlock (blockSlot 88 128 blocks) 13 0).lookup i =
        blockSlot 88 128 blocks i := by
    rw [CoefficientTree.lookup_ofFnBlock _ _ _ hi, Nat.zero_add]
  fin_cases r
  · refine entry_checked 0 degree0Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ ?_) (fun h ↦ (hpad h).1.1.1)
    rw [(hrow h).1.1.1, signedCoefficient_pairZigzag, (hv h).1]
  · refine entry_checked 1 degree1Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ ?_) (fun h ↦ (hpad h).1.1.2)
    rw [(hrow h).1.1.2, signedCoefficient_pairZigzag, (hv h).2.1]
  · refine entry_checked 2 degree2Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ ?_) (fun h ↦ (hpad h).1.2)
    rw [(hrow h).1.2, signedCoefficient_pairZigzag, (hv h).2.2.1]
  · refine entry_checked 3 degree3Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ ?_) (fun h ↦ (hpad h).2)
    rw [(hrow h).2, signedCoefficient_pairZigzag, (hv h).2.2.2]

end DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source
