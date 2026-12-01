/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenDataRows

/-!
# The tests of the data rows of the stored odd layout against their words

## Motivation

The row program of the eigenpair residual reads the radial coefficients of a stored odd field
in two families of rows: the columns `l ≥ 1` as rows of `L` slots with slot `0` empty
(`laterRowOf`), and column 0 as rows of one slot (`firstRowOf`). Which finite tests say that
stored rows of these two kinds hold the numbers of the words of a file, and what does a passing
test give?

## The idea

A row of the columns `l ≥ 1` passes `laterDataCheck` against its words when slot `0` holds the
bias, every slot `l ≥ 1` is the numerator of its word on the grid `2^-120`, rounded toward zero
(`CAS.Numerics.gridSlotTruncCheck`), and every slot is at most `2^125` (`guardCheck`). Then the
row is packed data of the program, its signed slot `0` is zero, and the value of the word `l`
is within `2^-120` of the number of slot `l`. A row of one slot passes `firstDataCheck` when it
is the truncated numerator of the first word, and then the value of that word is within
`2^-120` of the number of the row. The bound `2^-120` is the one that SymLean proves for every
finite binary64 word whose truncated numerator fits its slot
(`abs_binary64DyadicValue_sub_signedSlot_le`).

## Main results

All for every number of slots, all rows and all words (scope: all).

* `laterDataCheck`, `firstDataCheck`: the two tests.
* `guardCheck_of_laterDataCheck`, `signedSlot_zero_of_laterDataCheck`,
  `dataArray_of_laterDataCheck_of_eq_zero`, `abs_value_sub_dataArray_le_of_laterDataCheck`:
  what a passing `laterDataCheck` gives.
* `abs_value_sub_signedSlot_le_of_firstDataCheck`: what a passing `firstDataCheck` gives.

## Relations

These are the twins of `dataCheck`, `guardCheck_of_dataCheck` and `abs_value_sub_dataArray_le`
of `Residual.DataRows` for the two row programs `laterRowOf` and `firstRowOf` of
`EigenResidual.EigenDataRows`. The swirl and pressure rows of a stored odd field are
`truncRowOf` rows and use `dataCheck` as it is. The kernel runs the tests on the stored rows of
the November eigenpair in `EigenResidual.EigenRadChecks` and `EigenResidual.EigenA0Checks`, and
`EigenResidual.EigenArrays` draws the consequences.

## What stays open

`laterRowOf` and `firstRowOf` are not proved to pass these tests. They only produce the stored
rows, and the test of the stored rows is what the proof uses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Residual

/-! ### Rows of the columns `l ≥ 1` -/

/-- The test of a stored row of the columns `l ≥ 1` against its `L` words: slot `0` holds the
bias, every slot `l ≥ 1` is the truncated numerator of the word `l` on the grid `2^-120`, and
the guard: every signed slot is at most `2^125`. -/
def laterDataCheck (L row : ℕ) (word : ℕ → ℕ) : Bool :=
  natAll L (fun l ↦ cond (Nat.beq l 0) (Nat.beq (slot 224 0 row) (slotBias 224))
    (gridSlotTruncCheck 224 120 row l (word l))) && guardCheck L row

/-- A row that passes `laterDataCheck` passes the guard. -/
theorem guardCheck_of_laterDataCheck {L row : ℕ} {word : ℕ → ℕ}
    (h : laterDataCheck L row word = true) : guardCheck L row = true :=
  (Bool.and_eq_true_iff.mp h).2

/-- The signed slot `0` of a row of `L > 0` slots that passes `laterDataCheck` is zero. -/
theorem signedSlot_zero_of_laterDataCheck {L row : ℕ} {word : ℕ → ℕ}
    (h : laterDataCheck L row word = true) (hL : 0 < L) : signedSlot 224 0 row = 0 := by
  have h0 : cond (Nat.beq 0 0) (Nat.beq (slot 224 0 row) (slotBias 224))
      (gridSlotTruncCheck 224 120 row 0 (word 0)) = true :=
    natAll_spec (Bool.and_eq_true_iff.mp h).1 hL
  rewrite [Nat.beq_refl, Bool.cond_true] at h0
  rw [signedSlot, Nat.eq_of_beq_eq_true h0, sub_self]

/-- Column 0 of the array of rows that pass `laterDataCheck` is zero, for every number of
rows. -/
theorem dataArray_of_laterDataCheck_of_eq_zero {L M' : ℕ} {row : ℕ → ℕ} {word : ℕ → ℕ → ℕ}
    (h : ∀ m < M', laterDataCheck L (row m) (word m) = true) (m : Fin M') {l : Fin L}
    (hl : (l : ℕ) = 0) : dataArray L M' row m l = 0 := by
  rw [dataArray, hl, signedSlot_zero_of_laterDataCheck (h m m.isLt) l.pos, Int.cast_zero,
    zero_div]

/-- The values of the words `word m l` with `l ≥ 1` are within `2^-120` of rows that pass
`laterDataCheck`, for every `L` and every number of rows. -/
theorem abs_value_sub_dataArray_le_of_laterDataCheck {L M' : ℕ} {row : ℕ → ℕ}
    {word : ℕ → ℕ → ℕ} (h : ∀ m < M', laterDataCheck L (row m) (word m) = true) (m : Fin M')
    {l : Fin L} (hl : (l : ℕ) ≠ 0) :
    |((binary64DyadicValue (word m l) : ℚ) : ℝ) - ((dataArray L M' row m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 120 := by
  have hs : cond (Nat.beq (l : ℕ) 0) (Nat.beq (slot 224 0 (row m)) (slotBias 224))
      (gridSlotTruncCheck 224 120 (row m) l (word m l)) = true :=
    natAll_spec (Bool.and_eq_true_iff.mp (h m m.isLt)).1 l.isLt
  have hb : Nat.beq (l : ℕ) 0 = false :=
    Bool.eq_false_iff.mpr fun e ↦ hl (Nat.eq_of_beq_eq_true e)
  rewrite [hb, Bool.cond_false] at hs
  rw [cast_dataArray]
  exact abs_binary64DyadicValue_sub_signedSlot_le hs

/-! ### Rows of one slot -/

/-- The test of a stored row of one slot against the words of its radial row: the row is the
truncated numerator of the word `0` on the grid `2^-120`, in a biased slot of width 224. -/
def firstDataCheck (row : ℕ) (word : ℕ → ℕ) : Bool :=
  gridSlotTruncCheck 224 120 row 0 (word 0)

/-- The value of the word `0` is within `2^-120` of the number of a row of one slot that passes
`firstDataCheck`: its signed slot `0` over `2^120`. -/
theorem abs_value_sub_signedSlot_le_of_firstDataCheck {row : ℕ} {word : ℕ → ℕ}
    (h : firstDataCheck row word = true) :
    |((binary64DyadicValue (word 0) : ℚ) : ℝ) - (signedSlot 224 0 row : ℝ) / 2 ^ 120| ≤
      1 / 2 ^ 120 :=
  abs_binary64DyadicValue_sub_signedSlot_le h

end NavierStokes.Nonuniqueness.Exact.EigenResidual
