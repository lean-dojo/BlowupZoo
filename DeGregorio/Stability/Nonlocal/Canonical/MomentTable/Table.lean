/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import CAS.Numerics.PairChecks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.BlockReads
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.BlockReads
public import DeGregorio.Certificates.Residual.Enclosures.MomentTableReplay
public import DeGregorio.Certificates.Residual.LogTable.Table
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.Residual.Enclosures.MomentTableReplay
public meta import DeGregorio.Certificates.Residual.LogTable.Table
public meta import CAS.Numerics.Json

/-!
# Certified logarithmic moment enclosures

The JSON columns are proposals. The balanced representation and finite replay
use the shared certificate interface; no separate source blocks are needed.

`Computation/generate_moments.py` proposes `candidates.json` in rational arithmetic from the
logarithm table of `Certificates.Residual.LogTable`, and the replay here checks every entry.
-/

@[expose] public section

open CAS.Numerics
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.MomentTable

open DeGregorio.Stability.Nonlocal.Canonical.Convolution (blockSlot_eq_slot
  natAll_blocks_spec)

/-- The candidate column `degree0`, in blocks of 128 slots of 104 bits. -/
def degree0Blocks : ℕ → ℕ :=
  json_slot_blocks% nat 104 128 (include_str "candidates.json") "degree0" 16384

/-- The candidate column `degree1`, in blocks of 128 slots of 104 bits. -/
def degree1Blocks : ℕ → ℕ :=
  json_slot_blocks% nat 104 128 (include_str "candidates.json") "degree1" 16384

/-- The candidate column `degree2`, in blocks of 128 slots of 104 bits. -/
def degree2Blocks : ℕ → ℕ :=
  json_slot_blocks% nat 104 128 (include_str "candidates.json") "degree2" 16384

/-- The candidate column `degree3`, in blocks of 128 slots of 104 bits. -/
def degree3Blocks : ℕ → ℕ :=
  json_slot_blocks% nat 104 128 (include_str "candidates.json") "degree3" 16384

/-- Cache all balanced columns once for repeated row and packing checks. -/
@[irreducible] def dataTrees : Array (CoefficientTree 14) :=
  #[.ofFnBlock (blockSlot 104 128 degree0Blocks) 14 0,
    .ofFnBlock (blockSlot 104 128 degree1Blocks) 14 0,
    .ofFnBlock (blockSlot 104 128 degree2Blocks) 14 0,
    .ofFnBlock (blockSlot 104 128 degree3Blocks) 14 0]

/-- Balanced coefficients, including the checked zero padding. -/
def data (r : Fin 4) : CoefficientTree 14 :=
  dataTrees[r.val]?.getD (.ofArrayBlock #[] 14 0)

/-- Numerators `(a, b, c)` of the two-logarithm formula on pairs, as in `momentNumerators`. -/
abbrev MomentPairs := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- The numerators of degree `0` at distance `i`. -/
def momentPairs0 (i : ℕ) : MomentPairs := ((1 + 2 * i, 0), (2 * i, 1), (0, 2))

/-- The numerators of degree `1` at distance `i`. -/
def momentPairs1 (i : ℕ) : MomentPairs := ((1, 4 * (i * i)), (1, 4 * (i * i)), (4 * i, 0))

/-- The numerators of degree `2` at distance `i`. -/
def momentPairs2 (i : ℕ) : MomentPairs :=
  ((3 + 24 * (i * i * i), 0), (24 * (i * i * i), 3), (0, 24 * (i * i) + 2))

/-- The numerators of degree `3` at distance `i`. -/
def momentPairs3 (i : ℕ) : MomentPairs :=
  ((3, 48 * (i * i * i * i)), (3, 48 * (i * i * i * i)), (48 * (i * i * i) + 4 * i, 0))

/-- The center numerator of `momentIntegerBounds` on pairs, from the logarithm entries. -/
def momentCenter (N : MomentPairs) (left right : ℕ) : ℕ × ℕ :=
  pairAdd (pairSub (pairMul N.1 (Nat.add right 4, Nat.mul 8 (Nat.pow 2 96)))
    (pairMul N.2.1 (Nat.add left 4, Nat.mul 8 (Nat.pow 2 96)))) (pairSmul (Nat.pow 2 96) N.2.2)

/-- The outward error of `momentIntegerBounds`, in natural numbers. -/
def momentError (N : MomentPairs) : ℕ := Nat.mul 4 (Nat.add (pairAbs N.1) (pairAbs N.2.1))

/-- The two enclosure inequalities of `logMomentCheck` with denominator `D` and radius
exponent `e`, as natural comparisons. -/
def momentPairCheck (N : MomentPairs) (D e left right value : ℕ) : Bool :=
  let center := momentCenter N left right
  let error := momentError N
  pairLe (Nat.mul D value, Nat.mul D (Nat.pow 2 96)) (pairSub center (error, 0)) &&
    pairLe (pairAdd center (error, 0))
      (Nat.mul D (Nat.add value (Nat.mul 2 (Nat.pow 2 e))), Nat.mul D (Nat.pow 2 96))

/-- The logarithm entry before entry `k` of block `b`, at index `128 b + k - 1`. -/
def precedingLog (b k : ℕ) : ℕ :=
  cond (Nat.beq k 0) (slot 104 (cond (Nat.beq b 0) 0 127) (LogTable.logDataBlocks (b - 1)))
    (slot 104 (k - 1) (LogTable.logDataBlocks b))

/-- The four moment checks at entry `k` of block `b`, the distance `128 b + k`. -/
private def blockRowCheck (b k : ℕ) : Bool :=
  let i := 128 * b + k
  let left := precedingLog b k
  let right := slot 104 k (LogTable.logDataBlocks b)
  momentPairCheck (momentPairs0 i) 1600 8 left right (slot 104 k (degree0Blocks b)) &&
    momentPairCheck (momentPairs1 i) (2 * 1600 ^ 2) 13 left right (slot 104 k (degree1Blocks b)) &&
    momentPairCheck (momentPairs2 i) (9 * 1600 ^ 3) 18 left right (slot 104 k (degree2Blocks b)) &&
    momentPairCheck (momentPairs3 i) (12 * 1600 ^ 4) 23 left right (slot 104 k (degree3Blocks b))

private theorem blocks_checked_0 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (0 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_1 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (16 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_2 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (32 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_3 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (48 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_4 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (64 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_5 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (80 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_6 :
    natAll 16 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (96 + b) k)) = true := by
  cega [fast]

private theorem blocks_checked_7 :
    natAll 13 (fun b ↦ natAll 128 (fun k ↦ blockRowCheck (112 + b) k)) = true := by
  cega [fast]

private theorem blockRowCheck_of_lt {i : ℕ} (hi : i < 16000) :
    blockRowCheck (i / 128) (i % 128) = true := by
  rcases (by omega : i < 2048 ∨ (2048 ≤ i ∧ i < 4096) ∨ (4096 ≤ i ∧ i < 6144) ∨
      (6144 ≤ i ∧ i < 8192) ∨ (8192 ≤ i ∧ i < 10240) ∨ (10240 ≤ i ∧ i < 12288) ∨
      (12288 ≤ i ∧ i < 14336) ∨ 14336 ≤ i) with h | h | h | h | h | h | h | h
  · exact natAll_blocks_spec blocks_checked_0 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_1 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_2 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_3 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_4 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_5 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_6 (by omega) (by omega)
  · exact natAll_blocks_spec blocks_checked_7 (by omega) (by omega)

private theorem precedingLog_eq {i : ℕ} (hi : i < 16000) :
    precedingLog (i / 128) (i % 128) = blockSlot 104 128 LogTable.logDataBlocks (i - 1) := by
  unfold precedingLog
  by_cases hk : i % 128 = 0
  · rw [show Nat.beq (i % 128) 0 = true from Nat.beq_eq.mpr hk, Bool.cond_true]
    by_cases hb : i / 128 = 0
    · rw [show Nat.beq (i / 128) 0 = true from Nat.beq_eq.mpr hb, Bool.cond_true,
        blockSlot_eq_slot _ _ (by omega : (i - 1) / 128 = i / 128 - 1)
          (by omega : (i - 1) % 128 = 0)]
    · rw [show Nat.beq (i / 128) 0 = false from
        Bool.eq_false_iff.mpr fun e ↦ hb (Nat.beq_eq.mp e), Bool.cond_false,
        blockSlot_eq_slot _ _ (by omega : (i - 1) / 128 = i / 128 - 1)
          (by omega : (i - 1) % 128 = 127)]
  · rw [show Nat.beq (i % 128) 0 = false from Bool.eq_false_iff.mpr fun e ↦ hk (Nat.beq_eq.mp e),
      Bool.cond_false, blockSlot_eq_slot _ _ (by omega : (i - 1) / 128 = i / 128)
        (by omega : (i - 1) % 128 = i % 128 - 1)]

/-- The four moment checks at every distance, with the table entries read by index. -/
private theorem rowChecks_of_lt {i : ℕ} (hi : i < 16000) :
    ((momentPairCheck (momentPairs0 i) 1600 8
        (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
        (blockSlot 104 128 LogTable.logDataBlocks i) (blockSlot 104 128 degree0Blocks i) = true ∧
      momentPairCheck (momentPairs1 i) (2 * 1600 ^ 2) 13
        (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
        (blockSlot 104 128 LogTable.logDataBlocks i) (blockSlot 104 128 degree1Blocks i) = true) ∧
      momentPairCheck (momentPairs2 i) (9 * 1600 ^ 3) 18
        (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
        (blockSlot 104 128 LogTable.logDataBlocks i) (blockSlot 104 128 degree2Blocks i) = true) ∧
      momentPairCheck (momentPairs3 i) (12 * 1600 ^ 4) 23
        (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
        (blockSlot 104 128 LogTable.logDataBlocks i)
        (blockSlot 104 128 degree3Blocks i) = true := by
  have hb := blockRowCheck_of_lt hi
  rw [blockRowCheck, precedingLog_eq hi, Nat.div_add_mod,
    ← blockSlot_eq_slot (j := i) 104 LogTable.logDataBlocks rfl rfl,
    ← blockSlot_eq_slot (j := i) 104 degree0Blocks rfl rfl,
    ← blockSlot_eq_slot (j := i) 104 degree1Blocks rfl rfl,
    ← blockSlot_eq_slot (j := i) 104 degree2Blocks rfl rfl,
    ← blockSlot_eq_slot (j := i) 104 degree3Blocks rfl rfl] at hb
  simpa only [Bool.and_eq_true] using hb

/-- The pair computation is `momentIntegerBounds` for matching numerators. -/
private theorem momentIntegerBounds_eq {r : Fin 4} {i : ℕ} {N : MomentPairs}
    (hN : momentNumerators r i = (pairValue N.1, pairValue N.2.1, pairValue N.2.2))
    (left right : ℕ) :
    momentIntegerBounds r i left right =
      (pairValue (momentCenter N left right), (momentError N : ℤ)) := by
  rw [momentIntegerBounds, hN]
  simp only [momentCenter, momentError, pairValue_pairAdd, pairValue_pairSub, pairValue_pairMul,
    pairValue_pairSmul, Nat.mul_eq, Nat.add_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_add,
    cast_pairAbs, Prod.mk.injEq]
  constructor
  · simp only [pairValue]
    push_cast
    ring
  · push_cast
    ring

/-- A passing pair check is the moment check of `logMomentCheck`. -/
private theorem logMomentCheck_of_pair {r : Fin 4} {i : ℕ} (hi : i < 16000) {N : MomentPairs}
    {D e value : ℕ}
    (hN : momentNumerators r i = (pairValue N.1, pairValue N.2.1, pairValue N.2.2))
    (hD : momentDenominator r = D) (he : 8 + 5 * r.val = e)
    (h : momentPairCheck N D e (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
      (blockSlot 104 128 LogTable.logDataBlocks i) value = true) :
    logMomentCheck LogTable.logData r i value = true := by
  have hl {j : ℕ} (hj : j < 16000) :
      LogTable.logData.lookup j = blockSlot 104 128 LogTable.logDataBlocks j := by
    rw [LogTable.logData, CoefficientTree.lookup_ofFnBlock _ _ _ (by norm_num; omega),
      Nat.zero_add]
  simp only [momentPairCheck, Bool.and_eq_true, pairLe_iff, pairValue_pairSub,
    pairValue_pairAdd] at h
  rw [logMomentCheck, ite_eq_left hi, hl (j := i - 1) (by omega), hl hi, momentIntegerBounds_eq hN,
    hD, he]
  simp only [decide_eq_true_eq]
  generalize pairValue (momentCenter N (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
    (blockSlot 104 128 LogTable.logDataBlocks i)) = C at h ⊢
  simp only [pairValue, Nat.mul_eq, Nat.add_eq, Nat.pow_eq] at h
  push_cast at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- A column whose entries pass the pair checks at every distance passes its replay. -/
private theorem column_checked (r : Fin 4) (blocks : ℕ → ℕ) (N : ℕ → MomentPairs) (D e : ℕ)
    (hlookup : ∀ j < 2 ^ 14, (data r).lookup j = blockSlot 104 128 blocks j)
    (hN : ∀ i : ℕ, momentNumerators r i =
      (pairValue (N i).1, pairValue (N i).2.1, pairValue (N i).2.2))
    (hD : momentDenominator r = D) (he : 8 + 5 * r.val = e)
    (hrow : ∀ i < 16000, momentPairCheck (N i) D e
      (blockSlot 104 128 LogTable.logDataBlocks (i - 1))
      (blockSlot 104 128 LogTable.logDataBlocks i) (blockSlot 104 128 blocks i) = true) :
    (data r).check (logMomentCheck LogTable.logData r) 0 = true := by
  apply CoefficientTree.check_of_forall
  intro ⟨i, hi⟩
  simp only [Nat.zero_add]
  by_cases h : i < 16000
  · rw [hlookup i hi]
    exact logMomentCheck_of_pair h (hN i) hD he (hrow i h)
  · simp only [logMomentCheck, h, ↓reduceIte]

/-- Every candidate entry satisfies its exact input or enclosure check. -/
theorem data_checked (r : Fin 4) :
    (data r).check (logMomentCheck LogTable.logData r) 0 = true := by
  have hrow (i : ℕ) (h : i < 16000) := rowChecks_of_lt h
  have hl (blocks : ℕ → ℕ) {j : ℕ} (hj : j < 2 ^ 14) :
      (CoefficientTree.ofFnBlock (blockSlot 104 128 blocks) 14 0).lookup j =
        blockSlot 104 128 blocks j := by
    rw [CoefficientTree.lookup_ofFnBlock _ _ _ hj, Nat.zero_add]
  fin_cases r
  · refine column_checked 0 degree0Blocks momentPairs0 1600 8
      (fun j hj ↦ by unfold data dataTrees; exact hl _ hj) (fun i ↦ ?_) rfl rfl
      (fun i h ↦ (hrow i h).1.1.1)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [momentNumerators, momentPairs0, pairValue]
    ring
  · refine column_checked 1 degree1Blocks momentPairs1 (2 * 1600 ^ 2) 13
      (fun j hj ↦ by unfold data dataTrees; exact hl _ hj) (fun i ↦ ?_) rfl rfl
      (fun i h ↦ (hrow i h).1.1.2)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [momentNumerators, momentPairs1, pairValue]
    all_goals ring
  · refine column_checked 2 degree2Blocks momentPairs2 (9 * 1600 ^ 3) 18
      (fun j hj ↦ by unfold data dataTrees; exact hl _ hj) (fun i ↦ ?_) rfl rfl
      (fun i h ↦ (hrow i h).1.2)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [momentNumerators, momentPairs2, pairValue]
    all_goals ring
  · refine column_checked 3 degree3Blocks momentPairs3 (12 * 1600 ^ 4) 23
      (fun j hj ↦ by unfold data dataTrees; exact hl _ hj) (fun i ↦ ?_) rfl rfl
      (fun i h ↦ (hrow i h).2)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [momentNumerators, momentPairs3, pairValue]
    all_goals ring

end DeGregorio.Stability.Nonlocal.Canonical.MomentTable
