/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramSums.Total
public import CAS.Numerics.PairChecks
public meta import DeGregorio.Stability.Refined.Canonical.GramSums.Total
public meta import CAS.Numerics.PairChecks
public meta import CAS.Numerics.Json

/-!
# Compact enclosures for the refined Gram matrix

All recorded cells are summed by exact signed integer arithmetic. One check
identifies their total with the proposed matrix, then the analytic endpoint
errors are included in the compact Gram intervals.

The sums are evaluated on pairs of natural numbers standing for their differences: the stored
endpoints are biased slots, interval products take the smaller and larger of four corner
products, and the cell width scales both endpoints (`cellPairs`). The value of every pair is
the integer of `cellUnits` (`pairsValue_cellPairs`), so one natural loop over the cells gives
the integer total (`arrayUnits_eq_sumPairs`). The proposed total is compared once with a copy in
slot blocks (`totalStoredPairs`), which the loops then read.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.GramSums

open CAS.Continuum RationalInterval CAS.Numerics

/-- The smaller of two pairs. -/
def pairMin (a b : ℕ × ℕ) : ℕ × ℕ := cond (pairLe a b) a b

/-- The larger of two pairs. -/
def pairMax (a b : ℕ × ℕ) : ℕ × ℕ := cond (pairLe a b) b a

/-- The value of `pairMin a b` is the smaller of the two values. -/
@[simp] theorem pairValue_pairMin (a b : ℕ × ℕ) :
    pairValue (pairMin a b) = min (pairValue a) (pairValue b) := by
  unfold pairMin
  cases h : pairLe a b
  · have h' : ¬pairValue a ≤ pairValue b := fun h' ↦ by
      rw [← pairLe_iff] at h'
      rw [h] at h'
      cases h'
    simp only [Bool.cond_false]
    exact (min_eq_right (le_of_lt (not_le.mp h'))).symm
  · simp only [Bool.cond_true]
    exact (min_eq_left ((pairLe_iff a b).mp h)).symm

/-- The value of `pairMax a b` is the larger of the two values. -/
@[simp] theorem pairValue_pairMax (a b : ℕ × ℕ) :
    pairValue (pairMax a b) = max (pairValue a) (pairValue b) := by
  unfold pairMax
  cases h : pairLe a b
  · have h' : ¬pairValue a ≤ pairValue b := fun h' ↦ by
      rw [← pairLe_iff] at h'
      rw [h] at h'
      cases h'
    simp only [Bool.cond_false]
    exact (max_eq_left (le_of_lt (not_le.mp h'))).symm
  · simp only [Bool.cond_true]
    exact (max_eq_right ((pairLe_iff a b).mp h)).symm

/-- The integer endpoints of an interval of pairs. -/
def pairsValue (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ × ℤ := (pairValue p.1, pairValue p.2)

/-- The stored lower or upper endpoint of interval `j` on cell `k`, as a pair. -/
def endpointPair (k j : ℕ) (upper : Bool) : ℕ × ℕ :=
  (blockSlot 48 128 (gramCellEndpointBlocks j upper) k, slotBias 48)

/-- The ordered stored interval `j` of cell `k`. -/
def orderedPairs (k j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := endpointPair k j false
  let b := endpointPair k j true
  (pairMin a b, pairMax a b)

/-- The four-corner product of two intervals of pairs. -/
def mulPairs (p q : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := pairMul p.1 q.1
  let b := pairMul p.1 q.2
  let c := pairMul p.2 q.1
  let d := pairMul p.2 q.2
  (pairMin (pairMin a b) (pairMin c d), pairMax (pairMax a b) (pairMax c d))

/-- The integral endpoints of the moment pair `(a, b)` on cell `k`, as pairs. -/
def cellPairs (k a b : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let d := mulPairs (mulPairs (orderedPairs k a) (orderedPairs k b)) (orderedPairs k 6)
  (pairSmul (cellWidth k) d.1, pairSmul (cellWidth k) d.2)

/-- The endpoint sums over the first `n` cells, as pairs. -/
def sumPairs (n a b : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ (ℕ × ℕ) × (ℕ × ℕ)) ((0, 0), (0, 0))
    (fun k s ↦ let c := cellPairs k a b; (pairAdd s.1 c.1, pairAdd s.2 c.2)) n

/-- The value of `endpointPair k j upper` is the signed slot `k` of the endpoint blocks
`gramCellEndpointBlocks j upper`. -/
theorem pairValue_endpointPair (k j : ℕ) (upper : Bool) :
    pairValue (endpointPair k j upper) =
      blockSignedSlot 48 128 (gramCellEndpointBlocks j upper) k := rfl

private theorem pairsValue_orderedPairs (k j : ℕ) :
    pairsValue (orderedPairs k j) = orderedUnits (gramCellEndpoints k j) := by
  simp only [pairsValue, orderedPairs, pairValue_pairMin, pairValue_pairMax,
    pairValue_endpointPair, orderedUnits, gramCellEndpoints]

private theorem pairsValue_mulPairs (p q : (ℕ × ℕ) × (ℕ × ℕ)) :
    pairsValue (mulPairs p q) = mulUnits (pairsValue p) (pairsValue q) := by
  simp [pairsValue, mulPairs, mulUnits_eq]

private theorem rowUnits_gramCellRow (k : ℕ) {j : ℕ} (hj : j < 7) :
    rowUnits (gramCellRow k) j = pairsValue (orderedPairs k j) := by
  rw [rowUnits, gramCellRow_getD k hj, pairsValue_orderedPairs]

private theorem mulUnits_comm (p q : ℤ × ℤ) : mulUnits p q = mulUnits q p := by
  rw [mulUnits_eq, mulUnits_eq, mul_comm q.1 p.1, mul_comm q.1 p.2, mul_comm q.2 p.1,
    mul_comm q.2 p.2, min_min_min_comm, max_max_max_comm]

private theorem pairsValue_cellPairs_eq (k a b : ℕ) :
    pairsValue (cellPairs k a b) =
      ((cellWidth k : ℤ) * (mulUnits (mulUnits (pairsValue (orderedPairs k a))
          (pairsValue (orderedPairs k b))) (pairsValue (orderedPairs k 6))).1,
        (cellWidth k : ℤ) * (mulUnits (mulUnits (pairsValue (orderedPairs k a))
          (pairsValue (orderedPairs k b))) (pairsValue (orderedPairs k 6))).2) := by
  rw [← pairsValue_mulPairs, ← pairsValue_mulPairs]
  simp only [cellPairs, pairsValue, pairValue_pairSmul]

private theorem pairsValue_cellPairs_comm (k a b : ℕ) :
    pairsValue (cellPairs k a b) = pairsValue (cellPairs k b a) := by
  rw [pairsValue_cellPairs_eq, pairsValue_cellPairs_eq, mulUnits_comm (pairsValue _)]

/-- Every cell pair has the integer endpoints of `cellUnits`. -/
private theorem pairsValue_cellPairs (k : ℕ) (i j : Fin 3 × Bool) :
    pairsValue (cellPairs k (2 * i.1.val + if i.2 then 1 else 0)
      (2 * j.1.val + if j.2 then 1 else 0)) = cellUnits k (gramCellRow k) i j := by
  have hi : 2 * i.1.val + (if i.2 then 1 else 0) < 7 := by
    have := i.1.isLt
    split <;> omega
  have hj : 2 * j.1.val + (if j.2 then 1 else 0) < 7 := by
    have := j.1.isLt
    split <;> omega
  unfold cellUnits densityUnits
  simp only
  rw [rowUnits_gramCellRow k hi, rowUnits_gramCellRow k hj, rowUnits_gramCellRow k (by norm_num),
    pairsValue_cellPairs_eq]

private theorem pairsValue_sumPairs (n a b : ℕ) :
    pairsValue (sumPairs n a b) = ∑ k ∈ Finset.range n, pairsValue (cellPairs k a b) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change pairsValue (pairAdd (sumPairs n a b).1 (cellPairs n a b).1,
      pairAdd (sumPairs n a b).2 (cellPairs n a b).2) = _
    simp only [pairsValue, pairValue_pairAdd, Prod.mk_add_mk]

/-- The integer sum over the stored cells is the value of the natural loop. -/
private theorem arrayUnits_eq_sumPairs (i j : Fin 3 × Bool) :
    arrayUnits 0 gramCellDyadicData i j =
      pairsValue (sumPairs 1026 (2 * i.1.val + if i.2 then 1 else 0)
        (2 * j.1.val + if j.2 then 1 else 0)) := by
  rw [arrayUnits, pairsValue_sumPairs, gramCellDyadicData_shape.1]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.zero_add, gramCellDyadicData_getD (Finset.mem_range.mp hk), pairsValue_cellPairs]

/-- The lower endpoints of column 0 of the proposed total, by row. -/
def totalEndpoint00Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "0.0" 6

/-- The upper endpoints of column 0 of the proposed total, by row. -/
def totalEndpoint01Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "0.1" 6

/-- The lower endpoints of column 1 of the proposed total, by row. -/
def totalEndpoint10Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "1.0" 6

/-- The upper endpoints of column 1 of the proposed total, by row. -/
def totalEndpoint11Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "1.1" 6

/-- The lower endpoints of column 2 of the proposed total, by row. -/
def totalEndpoint20Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "2.0" 6

/-- The upper endpoints of column 2 of the proposed total, by row. -/
def totalEndpoint21Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "2.1" 6

/-- The lower endpoints of column 3 of the proposed total, by row. -/
def totalEndpoint30Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "3.0" 6

/-- The upper endpoints of column 3 of the proposed total, by row. -/
def totalEndpoint31Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "3.1" 6

/-- The lower endpoints of column 4 of the proposed total, by row. -/
def totalEndpoint40Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "4.0" 6

/-- The upper endpoints of column 4 of the proposed total, by row. -/
def totalEndpoint41Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "4.1" 6

/-- The lower endpoints of column 5 of the proposed total, by row. -/
def totalEndpoint50Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "5.0" 6

/-- The upper endpoints of column 5 of the proposed total, by row. -/
def totalEndpoint51Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 136 128 (include_str "candidates.json") "totalEndpoints" "5.1" 6

/-- The blocks of the lower (`upper = false`) or upper endpoints of column `b` of the total. -/
def totalEndpointBlocks (b : ℕ) (upper : Bool) : ℕ → ℕ :=
  cond (Nat.beq b 0) (cond upper totalEndpoint01Blocks totalEndpoint00Blocks) <|
  cond (Nat.beq b 1) (cond upper totalEndpoint11Blocks totalEndpoint10Blocks) <|
  cond (Nat.beq b 2) (cond upper totalEndpoint21Blocks totalEndpoint20Blocks) <|
  cond (Nat.beq b 3) (cond upper totalEndpoint31Blocks totalEndpoint30Blocks) <|
  cond (Nat.beq b 4) (cond upper totalEndpoint41Blocks totalEndpoint40Blocks) <|
    cond upper totalEndpoint51Blocks totalEndpoint50Blocks

/-- The copy of the proposed total entry `(a, b)` as an interval of pairs. -/
def totalStoredPairs (a b : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((blockSlot 136 128 (totalEndpointBlocks b false) a, slotBias 136),
    (blockSlot 136 128 (totalEndpointBlocks b true) a, slotBias 136))

/-- The copy agrees with the proposed total at the entry `c = 6 a + b`; the copy stores only
the entries with `a ≤ b`, so the total is symmetric. -/
private def totalStoredCheck (c : ℕ) : Bool :=
  decide (pairsValue (totalStoredPairs (min (c / 6) (c % 6)) (max (c / 6) (c % 6))) =
    (totalEndpoints[c / 6]?.getD #[])[c % 6]?.getD (0, 0))

private theorem totalStored_checked : natAll 36 totalStoredCheck = true := by
  cega [fast]

private theorem pairsValue_totalStoredPairs {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    pairsValue (totalStoredPairs (min a b) (max a b)) =
      (totalEndpoints[a]?.getD #[])[b]?.getD (0, 0) := by
  have h := natAll_spec totalStored_checked (j := 6 * a + b) (by omega)
  simp only [totalStoredCheck, decide_eq_true_eq] at h
  rwa [show (6 * a + b) / 6 = a by omega, show (6 * a + b) % 6 = b by omega] at h

/-- Two pairs with equal values, by one natural comparison. -/
def pairEq (x y : ℕ × ℕ) : Bool := Nat.beq (Nat.add x.1 y.2) (Nat.add y.1 x.2)

private theorem pairValue_eq_of_pairEq {x y : ℕ × ℕ} (h : pairEq x y = true) :
    pairValue x = pairValue y := by
  have h' := Nat.eq_of_beq_eq_true h
  simp only [Nat.add_eq] at h'
  simp only [pairValue]
  omega

/-- The natural loop for the moment pair `(a, b)` reaches the copy of the proposed total. -/
def sumCheck (a b : ℕ) : Bool :=
  pairEq (sumPairs 1026 a b).1 (totalStoredPairs a b).1 &&
    pairEq (sumPairs 1026 a b).2 (totalStoredPairs a b).2

/-- The loop check for `a ≤ b`; the entries with `a > b` follow by symmetry. -/
def totalCheck (a b : ℕ) : Bool := cond (Nat.blt b a) true (sumCheck a b)

private theorem totalCheck_0 :
    (natAll 6 (fun b ↦ totalCheck 0 b) && natAll 6 (fun b ↦ totalCheck 1 b)) = true := by
  cega [fast]

private theorem totalCheck_1 :
    (natAll 6 (fun b ↦ totalCheck 2 b) && natAll 6 (fun b ↦ totalCheck 3 b) &&
      natAll 6 (fun b ↦ totalCheck 4 b) && natAll 6 (fun b ↦ totalCheck 5 b)) = true := by
  cega [fast]

private theorem totalCheck_of_lt {a b : ℕ} (ha : a < 6) (hb : b < 6) : totalCheck a b = true := by
  have h0 := totalCheck_0
  have h1 := totalCheck_1
  simp only [Bool.and_eq_true] at h0 h1
  interval_cases a
  · exact natAll_spec h0.1 hb
  · exact natAll_spec h0.2 hb
  · exact natAll_spec h1.1.1.1 hb
  · exact natAll_spec h1.1.1.2 hb
  · exact natAll_spec h1.1.2 hb
  · exact natAll_spec h1.2 hb

private theorem pairsValue_sumPairs_comm (n a b : ℕ) :
    pairsValue (sumPairs n a b) = pairsValue (sumPairs n b a) := by
  rw [pairsValue_sumPairs, pairsValue_sumPairs]
  exact Finset.sum_congr rfl fun k _ ↦ pairsValue_cellPairs_comm k a b

private theorem totalCheck_eq_of_le {a b : ℕ} (hab : a ≤ b) : totalCheck a b = sumCheck a b := by
  have h : Nat.blt b a = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    omega
  rw [totalCheck, h, Bool.cond_false]

private theorem pairsValue_sumPairs_stored {a b : ℕ} (hb : b < 6) (hab : a ≤ b) :
    pairsValue (sumPairs 1026 a b) = pairsValue (totalStoredPairs a b) := by
  have ha : a < 6 := by omega
  have h := totalCheck_of_lt ha hb
  rw [totalCheck_eq_of_le hab, sumCheck, Bool.and_eq_true] at h
  exact Prod.ext (pairValue_eq_of_pairEq h.1) (pairValue_eq_of_pairEq h.2)

/-- Every natural loop reaches the proposed total. -/
private theorem pairsValue_sumPairs_total {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    pairsValue (sumPairs 1026 a b) = (totalEndpoints[a]?.getD #[])[b]?.getD (0, 0) := by
  have h2 := pairsValue_totalStoredPairs ha hb
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at h2
    exact (pairsValue_sumPairs_stored hb hab).trans h2
  · rw [min_eq_right hab, max_eq_left hab] at h2
    exact ((pairsValue_sumPairs_comm 1026 a b).trans
      (pairsValue_sumPairs_stored ha hab)).trans h2

/-- The proposed matrix equals the exact integer sum over every recorded cell. -/
private theorem array_units_total (i j : Fin 3 × Bool) :
    arrayUnits 0 gramCellDyadicData i j = entryUnits totalEndpoints i j := by
  have hi : 2 * i.1.val + (if i.2 then 1 else 0) < 6 := by
    have := i.1.isLt
    split <;> omega
  have hj : 2 * j.1.val + (if j.2 then 1 else 0) < 6 := by
    have := j.1.isLt
    split <;> omega
  rw [arrayUnits_eq_sumPairs, pairsValue_sumPairs_total hi hj, entryUnits]

/-- The regular integral range is the range of the checked integer total. -/
private theorem gramRegularIntegralRange_eq_totalRange (i j : Fin 3 × Bool) :
    gramRegularIntegralRange i j = totalRange i j := by
  rw [gramRegularIntegralRange_eq_unitsRange]
  apply RationalInterval.ext
  · simp only [unitsRange, totalRange, scaleNonneg_lo, ofBounds, array_units_total]
  · simp only [unitsRange, totalRange, scaleNonneg_hi, ofBounds, array_units_total]

/-- All global Gram sums satisfy the compact row bounds. -/
theorem gram_moment_rows (i : Fin 3 × Bool) : GramMomentRowCheck i := by
  intro j
  have h := totalRange_bounds i j
  simpa only [gramGlobalIntegralRange, gramRegularIntegralRange_eq_totalRange,
    add_lo, add_hi, ofBounds, sub_eq_add_neg] using h

end DeGregorio.Stability.Refined.Canonical.GramSums
