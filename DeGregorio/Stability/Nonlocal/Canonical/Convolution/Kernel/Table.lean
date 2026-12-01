/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.BlockReads
public import CAS.Numerics.Tactic
public import CAS.Numerics.SignedPolynomial
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.BlockReads
public meta import CAS.Numerics.Json

/-!
# Signed polynomial coefficients

The JSON columns are proposals. The balanced representation and finite replay
use the shared certificate interface; no separate source blocks are needed.

`Computation/generate_products.py` proposes `candidates.json` from the logarithmic moment table,
and the replay here checks every entry.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel

/-- The candidate column `degree0`, in blocks of 128 signed (zigzag) slots of 96 bits. -/
def degree0Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 96 128 (include_str "candidates.json") "degree0" 32768

/-- The candidate column `degree1`, in blocks of 128 signed (zigzag) slots of 96 bits. -/
def degree1Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 96 128 (include_str "candidates.json") "degree1" 32768

/-- The candidate column `degree2`, in blocks of 128 signed (zigzag) slots of 96 bits. -/
def degree2Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 96 128 (include_str "candidates.json") "degree2" 32768

/-- The candidate column `degree3`, in blocks of 128 signed (zigzag) slots of 96 bits. -/
def degree3Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 96 128 (include_str "candidates.json") "degree3" 32768

/-- Cache all balanced columns once for repeated row and packing checks. -/
@[irreducible] def dataTrees : Array (CoefficientTree 15) :=
  #[.ofFnBlock (blockSlot 96 128 degree0Blocks) 15 0,
    .ofFnBlock (blockSlot 96 128 degree1Blocks) 15 0,
    .ofFnBlock (blockSlot 96 128 degree2Blocks) 15 0,
    .ofFnBlock (blockSlot 96 128 degree3Blocks) 15 0]

/-- Balanced coefficients, including the checked zero padding. -/
def data (r : Fin 4) : CoefficientTree 15 :=
  dataTrees[r.val]?.getD (.ofArrayBlock #[] 15 0)

/-- The column `degree0` of `data`, read from its slot blocks. -/
theorem data_zero : data 0 = .ofFnBlock (blockSlot 96 128 degree0Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree1` of `data`, read from its slot blocks. -/
theorem data_one : data 1 = .ofFnBlock (blockSlot 96 128 degree1Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree2` of `data`, read from its slot blocks. -/
theorem data_two : data 2 = .ofFnBlock (blockSlot 96 128 degree2Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `degree3` of `data`, read from its slot blocks. -/
theorem data_three : data 3 = .ofFnBlock (blockSlot 96 128 degree3Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The moment entry at distance `|15999 - (128 b + k)|`, read from the blocks of `moment`. -/
def momentAt (moment : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.ble b 124) (slot 104 (127 - k) (moment (124 - b)))
    (cond (Nat.beq k 127) (slot 104 0 (moment (b - 124))) (slot 104 (k + 1) (moment (b - 125))))

/-- Entry `k` of block `b` of the kernel column `kernel` against the moment column `moment`:
the moment shifted by `2 ^ e - 2 ^ 96`, negated past the diagonal when `odd`. -/
def entryPairCheck (kernel moment : ℕ → ℕ) (e : ℕ) (odd : Bool) (b k : ℕ) : Bool :=
  let v := (Nat.add (momentAt moment b k) (Nat.pow 2 e), Nat.pow 2 96)
  Nat.beq (slot 96 k (kernel b)) (pairZigzag (cond (odd && Nat.blt 124 b) (pairNeg v) v))

/-- The four kernel columns at entry `k` of block `b`: the encoded reflected moment centers
on the 24000 convolution addresses and zero padding after them. -/
private def blockEntryCheck (b k : ℕ) : Bool :=
  cond (Nat.blt (Nat.add (Nat.mul 128 b) k) 24000)
    (entryPairCheck degree0Blocks MomentTable.degree0Blocks 8 false b k &&
      entryPairCheck degree1Blocks MomentTable.degree1Blocks 13 true b k &&
      entryPairCheck degree2Blocks MomentTable.degree2Blocks 18 false b k &&
      entryPairCheck degree3Blocks MomentTable.degree3Blocks 23 true b k)
    (Nat.beq (slot 96 k (degree0Blocks b)) 0 && Nat.beq (slot 96 k (degree1Blocks b)) 0 &&
      Nat.beq (slot 96 k (degree2Blocks b)) 0 && Nat.beq (slot 96 k (degree3Blocks b)) 0)

private theorem blocks_checked_0 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (0 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_1 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (16 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_2 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (32 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_3 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (48 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_4 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (64 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_5 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (80 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_6 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (96 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_7 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (112 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_8 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (128 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_9 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (144 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_10 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (160 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_11 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (176 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_12 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (192 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_13 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (208 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_14 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (224 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_15 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockEntryCheck (240 + b) k)) = true := by
  cega [fast]

/-- Every entry `i < 32768` passes `blockEntryCheck`, at block `i / 128` and position `i % 128`. The
proof finds which of the sixteen kernel checks `blocks_checked_0` to `blocks_checked_15` covers `i`,
each of them `2048` entries, and reads the entry off with `natAll_blocks_spec`. -/
private theorem blockEntryCheck_of_lt {i : ℕ} (hi : i < 32768) :
    blockEntryCheck (i / 128) (i % 128) = true := by
  rcases (by omega : i < 16384 ∨ 16384 ≤ i) with h | h
  · rcases (by omega : i < 2048 ∨ (2048 ≤ i ∧ i < 4096) ∨ (4096 ≤ i ∧ i < 6144) ∨
      (6144 ≤ i ∧ i < 8192) ∨ (8192 ≤ i ∧ i < 10240) ∨ (10240 ≤ i ∧ i < 12288) ∨
      (12288 ≤ i ∧ i < 14336) ∨ 14336 ≤ i) with h' | h' | h' | h' | h' | h' | h' | h'
    · exact natAll_blocks_spec blocks_checked_0 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_1 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_2 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_3 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_4 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_5 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_6 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_7 (by omega) (by omega)
  · rcases (by omega : i < 18432 ∨ (18432 ≤ i ∧ i < 20480) ∨ (20480 ≤ i ∧ i < 22528) ∨
      (22528 ≤ i ∧ i < 24576) ∨ (24576 ≤ i ∧ i < 26624) ∨ (26624 ≤ i ∧ i < 28672) ∨
      (28672 ≤ i ∧ i < 30720) ∨ 30720 ≤ i) with h' | h' | h' | h' | h' | h' | h' | h'
    · exact natAll_blocks_spec blocks_checked_8 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_9 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_10 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_11 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_12 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_13 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_14 (by omega) (by omega)
    · exact natAll_blocks_spec blocks_checked_15 (by omega) (by omega)

/-- The block reading of the moment column is its entry at distance `|15999 - i|`. -/
private theorem momentAt_eq (moment : ℕ → ℕ) {i : ℕ} (hi : i < 24000) :
    momentAt moment (i / 128) (i % 128) =
      blockSlot 104 128 moment (((15999 : ℤ) - i).natAbs) := by
  unfold momentAt
  by_cases hr : i ≤ 15999
  · rw [show Nat.ble (i / 128) 124 = true from Nat.ble_eq.mpr (by omega), Bool.cond_true,
      show ((15999 : ℤ) - i).natAbs = 15999 - i by omega,
      blockSlot_eq_slot _ _ (by omega : (15999 - i) / 128 = 124 - i / 128)
        (by omega : (15999 - i) % 128 = 127 - i % 128)]
  · rw [show Nat.ble (i / 128) 124 = false from
      Bool.eq_false_iff.mpr fun e ↦ by have := Nat.ble_eq.mp e; omega, Bool.cond_false,
      show ((15999 : ℤ) - i).natAbs = i - 15999 by omega]
    by_cases hk : i % 128 = 127
    · rw [show Nat.beq (i % 128) 127 = true from Nat.beq_eq.mpr hk, Bool.cond_true,
        blockSlot_eq_slot _ _ (by omega : (i - 15999) / 128 = i / 128 - 124)
          (by omega : (i - 15999) % 128 = 0)]
    · rw [show Nat.beq (i % 128) 127 = false from
        Bool.eq_false_iff.mpr fun e ↦ hk (Nat.beq_eq.mp e), Bool.cond_false,
        blockSlot_eq_slot _ _ (by omega : (i - 15999) / 128 = i / 128 - 125)
          (by omega : (i - 15999) % 128 = i % 128 + 1)]

/-- A passing entry check decodes to the kernel numerator. -/
private theorem entry_value {r : Fin 4} {kernel moment : ℕ → ℕ} {e : ℕ} {odd : Bool} {i : ℕ}
    (hi : i < 24000) (he : 8 + 5 * r.val = e) (hodd : (-1 : ℤ) ^ r.val = cond odd (-1) 1)
    (hm : ∀ j < 16000, (MomentTable.data r).lookup j = blockSlot 104 128 moment j)
    (h : entryPairCheck kernel moment e odd (i / 128) (i % 128) = true) :
    signedCoefficient (blockSlot 96 128 kernel i) = kernelNumerator r i := by
  simp only [entryPairCheck, Nat.beq_eq] at h
  rw [blockSlot_eq_slot _ _ rfl rfl, h, signedCoefficient_pairZigzag, kernelNumerator,
    momentAt_eq _ hi, ← hm _ (by omega)]
  by_cases hr : 15999 < i
  · have hd : (15999 : ℤ) - i < 0 := by omega
    rw [show Nat.blt 124 (i / 128) = true from Nat.blt_eq.mpr (by omega), ite_eq_left hd, hodd]
    cases odd <;> simp [pairValue, pairNeg, he]
  · have hd : ¬(15999 : ℤ) - i < 0 := by omega
    rw [show Nat.blt 124 (i / 128) = false from
      Bool.eq_false_iff.mpr fun e ↦ by have := Nat.blt_eq.mp e; omega, ite_eq_right hd]
    cases odd <;> simp [pairValue, he]

private theorem entry_checked (r : Fin 4) {i : ℕ} (blocks : ℕ → ℕ)
    (hlookup : (data r).lookup i = blockSlot 96 128 blocks i)
    (hrow : i < 24000 → signedCoefficient (blockSlot 96 128 blocks i) = kernelNumerator r i)
    (hpad : 24000 ≤ i → blockSlot 96 128 blocks i = 0) :
    kernelEntryCheck r i ((data r).lookup i) = true := by
  rw [kernelEntryCheck, hlookup, decide_eq_true_eq]
  by_cases hi : i < 24000
  · rw [ite_eq_left hi, hrow hi]
  · rw [ite_eq_right hi, hpad (by omega)]
    rfl

/-- Every candidate entry satisfies its exact input or enclosure check. -/
theorem data_checked (r : Fin 4) :
    (data r).check (kernelEntryCheck r) 0 = true := by
  apply CoefficientTree.check_of_forall
  intro ⟨i, hi⟩
  rw [Nat.zero_add]
  have hi' : i < 32768 := by norm_num at hi; omega
  have hb := blockEntryCheck_of_lt hi'
  have hsplit : Nat.add (Nat.mul 128 (i / 128)) (i % 128) = i := by
    rw [Nat.add_eq, Nat.mul_eq]
    omega
  have hrow (h : i < 24000) := by
    have := hb
    rw [blockEntryCheck, hsplit, show Nat.blt i 24000 = true from Nat.blt_eq.mpr h,
      Bool.cond_true] at this
    simpa only [Bool.and_eq_true] using this
  have hpad' (h : 24000 ≤ i) := by
    have := hb
    rw [blockEntryCheck, hsplit, show Nat.blt i 24000 = false from
      Bool.eq_false_iff.mpr fun e ↦ by have := Nat.blt_eq.mp e; omega, Bool.cond_false] at this
    simpa only [Bool.and_eq_true, Nat.beq_eq, ← blockSlot_eq_slot _ _ rfl rfl] using this
  have hl (blocks : ℕ → ℕ) :
      (CoefficientTree.ofFnBlock (blockSlot 96 128 blocks) 15 0).lookup i =
        blockSlot 96 128 blocks i := by
    rw [CoefficientTree.lookup_ofFnBlock _ _ _ hi, Nat.zero_add]
  have hm (blocks : ℕ → ℕ) {j : ℕ} (hj : j < 16000) :
      (CoefficientTree.ofFnBlock (blockSlot 104 128 blocks) 14 0).lookup j =
        blockSlot 104 128 blocks j := by
    rw [CoefficientTree.lookup_ofFnBlock _ _ _ (by norm_num; omega), Nat.zero_add]
  fin_cases r
  · refine entry_checked 0 degree0Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ entry_value h rfl rfl (fun j hj ↦ ?_) (hrow h).1.1.1) (fun h ↦ (hpad' h).1.1.1)
    unfold MomentTable.data MomentTable.dataTrees
    exact hm _ hj
  · refine entry_checked 1 degree1Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ entry_value h rfl rfl (fun j hj ↦ ?_) (hrow h).1.1.2) (fun h ↦ (hpad' h).1.1.2)
    unfold MomentTable.data MomentTable.dataTrees
    exact hm _ hj
  · refine entry_checked 2 degree2Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ entry_value h rfl rfl (fun j hj ↦ ?_) (hrow h).1.2) (fun h ↦ (hpad' h).1.2)
    unfold MomentTable.data MomentTable.dataTrees
    exact hm _ hj
  · refine entry_checked 3 degree3Blocks (by unfold data dataTrees; exact hl _)
      (fun h ↦ entry_value h rfl rfl (fun j hj ↦ ?_) (hrow h).2) (fun h ↦ (hpad' h).2)
    unfold MomentTable.data MomentTable.dataTrees
    exact hm _ hj

end DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel
