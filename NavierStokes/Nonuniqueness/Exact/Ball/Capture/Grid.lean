/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Programs
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs

/-!
# A row of binary64 words as exact numerators on a grid

## Motivation

The matrix certificate of (4.74) and (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
reads the stored eigenvectors as integers over a power of two. What does the finite test of a
stored row of such integers prove about the numbers of the table?

## The idea

The test `storedRowCheck` runs SymLean's `gridSlotCheck` on every word of the row. A passing slot
check says that the word is a finite binary64 number on the grid and that the slot is its
numerator, so the number is the slot divided by `2ᴰ`, with no rounding, and the slot is at most
half the slot range in absolute value.

## Main results

* `value_eq_of_storedRowCheck` (all tables, widths, grids and row lengths): for a row that passes
  the test, every number of the row is its slot over `2 ^ D`, and the slot is at most
  `slotBias w` in absolute value.
* `wideRow_eq_gridRow` (all tables): the coefficient rows of the compensation matrix are the
  rows of this module with `150` slots of `222` bits on the grid `2⁻¹²⁸`.

## Relations

`gridRow`, `storedRowCheck` are defined in `Capture/Programs.lean`. The lemmas of SymLean are
`binary64DyadicValue_eq_toRat_of_gridSlotCheck` and `signedSlot_eq_decodeWordToGrid`; the grid
value as a quotient is FloatLib's `FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div`. The
interaction certificate has the same step for a single word,
`cast_binary64DyadicValue_of_gridSlotCheck` (`ExactCert/Interaction/WordRows.lean`); the two
should become one lemma next to `Data.value`.

## What stays open

A table with a number off the grid does not pass the test.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- **A row of numerators.** If a row passes the test, every number of the row of the table is
its slot over `2 ^ D`, and the slot is at most `slotBias w` in absolute value. -/
theorem value_eq_of_storedRowCheck {w D L : ℕ} {rows : ℕ → ℕ} {m lit : ℕ}
    (h : storedRowCheck w D L (rows m) lit = true) {l : ℕ} (hl : l < L) :
    ((Data.value rows m l : ℚ) : ℝ) = (signedSlot w l lit : ℝ) / 2 ^ D ∧
      (signedSlot w l lit).natAbs ≤ slotBias w := by
  have hc : gridSlotCheck w D lit l (Data.word rows m l) = true := natAll_spec h hl
  constructor
  · rw [Data.value, binary64DyadicValue_eq_toRat_of_gridSlotCheck hc,
      FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
    push_cast
    rfl
  · rw [signedSlot_eq_decodeWordToGrid hc, decodeWordToGrid_eq]
    simp only [gridSlotCheck, Bool.and_eq_true, Nat.ble_eq] at hc
    split_ifs <;> simp [hc.1.2]

/-- The coefficient rows of the compensation matrix are rows of numerators on the grid
`2 ^ (-128)` in `150` slots of `222` bits. -/
theorem wideRow_eq_gridRow (rows : ℕ → ℕ) (m : ℕ) :
    Pairing.wideRow rows m = gridRow 222 128 150 rows m :=
  rfl

end NavierStokes.Nonuniqueness.Exact.Ball.Capture
