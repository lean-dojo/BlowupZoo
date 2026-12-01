/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows

/-!
# Wide data rows of the November even inverse fields 6 to 8

## Motivation

Which integers does the interaction certificate of (4.85) read for the fields `Φ_6` to `Φ_8`?

## The idea

The radial and swirl coefficients of a field are exact integers over `2^103`, and the polar
coefficients are a three-term stencil of the radial ones. `fieldWideChunk` packs 32 rows of 150 such
numerators, in slots of 186 bits, into one natural number, and `nat_literal%` evaluates it once,
when this module is elaborated, from the stored words of the data library.

## Main results

* `wideChunk‹j›_‹A›_‹c›` (one example, the November data): rows `32 c` to `32 c + 31` of
  the radial (`A = 0`), polar (`A = 1`) or swirl (`A = 2`) array of field `j`.
* `wideChunks‹j›`: the chunks of an array of field `j`, in order.

## Relations

The producer is `fieldWideChunk` of `WordRows.lean`. `FieldWide‹j›.lean` and `FieldStencil‹j›.lean`
check in the kernel that the rows are the numerators of the stored words; the literals themselves
prove nothing.

## What stays open

Nothing is proved in this module. Written by `Computation/Exact/generate-interaction.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of array `0` of field `6`. -/
def wideChunk06_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 0)

/-- Rows `32` to `63` of array `0` of field `6`. -/
def wideChunk06_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 1)

/-- Rows `64` to `95` of array `0` of field `6`. -/
def wideChunk06_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 2)

/-- Rows `96` to `127` of array `0` of field `6`. -/
def wideChunk06_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 3)

/-- Rows `128` to `159` of array `0` of field `6`. -/
def wideChunk06_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 4)

/-- Rows `160` to `191` of array `0` of field `6`. -/
def wideChunk06_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 5)

/-- Rows `192` to `223` of array `0` of field `6`. -/
def wideChunk06_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 6)

/-- Rows `224` to `255` of array `0` of field `6`. -/
def wideChunk06_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 7)

/-- Rows `256` to `287` of array `0` of field `6`. -/
def wideChunk06_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 8)

/-- Rows `288` to `319` of array `0` of field `6`. -/
def wideChunk06_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 0 9)

/-- Rows `0` to `31` of array `1` of field `6`. -/
def wideChunk06_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 0)

/-- Rows `32` to `63` of array `1` of field `6`. -/
def wideChunk06_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 1)

/-- Rows `64` to `95` of array `1` of field `6`. -/
def wideChunk06_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 2)

/-- Rows `96` to `127` of array `1` of field `6`. -/
def wideChunk06_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 3)

/-- Rows `128` to `159` of array `1` of field `6`. -/
def wideChunk06_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 4)

/-- Rows `160` to `191` of array `1` of field `6`. -/
def wideChunk06_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 5)

/-- Rows `192` to `223` of array `1` of field `6`. -/
def wideChunk06_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 6)

/-- Rows `224` to `255` of array `1` of field `6`. -/
def wideChunk06_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 7)

/-- Rows `256` to `287` of array `1` of field `6`. -/
def wideChunk06_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 8)

/-- Rows `288` to `319` of array `1` of field `6`. -/
def wideChunk06_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 1 9)

/-- Rows `0` to `31` of array `2` of field `6`. -/
def wideChunk06_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 0)

/-- Rows `32` to `63` of array `2` of field `6`. -/
def wideChunk06_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 1)

/-- Rows `64` to `95` of array `2` of field `6`. -/
def wideChunk06_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 2)

/-- Rows `96` to `127` of array `2` of field `6`. -/
def wideChunk06_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 3)

/-- Rows `128` to `159` of array `2` of field `6`. -/
def wideChunk06_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 4)

/-- Rows `160` to `191` of array `2` of field `6`. -/
def wideChunk06_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 5)

/-- Rows `192` to `223` of array `2` of field `6`. -/
def wideChunk06_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 6)

/-- Rows `224` to `255` of array `2` of field `6`. -/
def wideChunk06_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 7)

/-- Rows `256` to `287` of array `2` of field `6`. -/
def wideChunk06_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 8)

/-- Rows `288` to `319` of array `2` of field `6`. -/
def wideChunk06_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 6) 2 9)

/-- The chunks of the arrays of field `6`. -/
def wideChunks06 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk06_0_0, wideChunk06_0_1, wideChunk06_0_2, wideChunk06_0_3, wideChunk06_0_4,
    wideChunk06_0_5, wideChunk06_0_6, wideChunk06_0_7, wideChunk06_0_8, wideChunk06_0_9]
    (cond (Nat.beq A 1)
    [wideChunk06_1_0, wideChunk06_1_1, wideChunk06_1_2, wideChunk06_1_3, wideChunk06_1_4,
    wideChunk06_1_5, wideChunk06_1_6, wideChunk06_1_7, wideChunk06_1_8, wideChunk06_1_9]
    [wideChunk06_2_0, wideChunk06_2_1, wideChunk06_2_2, wideChunk06_2_3, wideChunk06_2_4,
    wideChunk06_2_5, wideChunk06_2_6, wideChunk06_2_7, wideChunk06_2_8, wideChunk06_2_9])

/-- Rows `0` to `31` of array `0` of field `7`. -/
def wideChunk07_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 0)

/-- Rows `32` to `63` of array `0` of field `7`. -/
def wideChunk07_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 1)

/-- Rows `64` to `95` of array `0` of field `7`. -/
def wideChunk07_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 2)

/-- Rows `96` to `127` of array `0` of field `7`. -/
def wideChunk07_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 3)

/-- Rows `128` to `159` of array `0` of field `7`. -/
def wideChunk07_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 4)

/-- Rows `160` to `191` of array `0` of field `7`. -/
def wideChunk07_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 5)

/-- Rows `192` to `223` of array `0` of field `7`. -/
def wideChunk07_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 6)

/-- Rows `224` to `255` of array `0` of field `7`. -/
def wideChunk07_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 7)

/-- Rows `256` to `287` of array `0` of field `7`. -/
def wideChunk07_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 8)

/-- Rows `288` to `319` of array `0` of field `7`. -/
def wideChunk07_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 0 9)

/-- Rows `0` to `31` of array `1` of field `7`. -/
def wideChunk07_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 0)

/-- Rows `32` to `63` of array `1` of field `7`. -/
def wideChunk07_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 1)

/-- Rows `64` to `95` of array `1` of field `7`. -/
def wideChunk07_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 2)

/-- Rows `96` to `127` of array `1` of field `7`. -/
def wideChunk07_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 3)

/-- Rows `128` to `159` of array `1` of field `7`. -/
def wideChunk07_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 4)

/-- Rows `160` to `191` of array `1` of field `7`. -/
def wideChunk07_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 5)

/-- Rows `192` to `223` of array `1` of field `7`. -/
def wideChunk07_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 6)

/-- Rows `224` to `255` of array `1` of field `7`. -/
def wideChunk07_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 7)

/-- Rows `256` to `287` of array `1` of field `7`. -/
def wideChunk07_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 8)

/-- Rows `288` to `319` of array `1` of field `7`. -/
def wideChunk07_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 1 9)

/-- Rows `0` to `31` of array `2` of field `7`. -/
def wideChunk07_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 0)

/-- Rows `32` to `63` of array `2` of field `7`. -/
def wideChunk07_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 1)

/-- Rows `64` to `95` of array `2` of field `7`. -/
def wideChunk07_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 2)

/-- Rows `96` to `127` of array `2` of field `7`. -/
def wideChunk07_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 3)

/-- Rows `128` to `159` of array `2` of field `7`. -/
def wideChunk07_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 4)

/-- Rows `160` to `191` of array `2` of field `7`. -/
def wideChunk07_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 5)

/-- Rows `192` to `223` of array `2` of field `7`. -/
def wideChunk07_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 6)

/-- Rows `224` to `255` of array `2` of field `7`. -/
def wideChunk07_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 7)

/-- Rows `256` to `287` of array `2` of field `7`. -/
def wideChunk07_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 8)

/-- Rows `288` to `319` of array `2` of field `7`. -/
def wideChunk07_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 7) 2 9)

/-- The chunks of the arrays of field `7`. -/
def wideChunks07 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk07_0_0, wideChunk07_0_1, wideChunk07_0_2, wideChunk07_0_3, wideChunk07_0_4,
    wideChunk07_0_5, wideChunk07_0_6, wideChunk07_0_7, wideChunk07_0_8, wideChunk07_0_9]
    (cond (Nat.beq A 1)
    [wideChunk07_1_0, wideChunk07_1_1, wideChunk07_1_2, wideChunk07_1_3, wideChunk07_1_4,
    wideChunk07_1_5, wideChunk07_1_6, wideChunk07_1_7, wideChunk07_1_8, wideChunk07_1_9]
    [wideChunk07_2_0, wideChunk07_2_1, wideChunk07_2_2, wideChunk07_2_3, wideChunk07_2_4,
    wideChunk07_2_5, wideChunk07_2_6, wideChunk07_2_7, wideChunk07_2_8, wideChunk07_2_9])

/-- Rows `0` to `31` of array `0` of field `8`. -/
def wideChunk08_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 0)

/-- Rows `32` to `63` of array `0` of field `8`. -/
def wideChunk08_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 1)

/-- Rows `64` to `95` of array `0` of field `8`. -/
def wideChunk08_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 2)

/-- Rows `96` to `127` of array `0` of field `8`. -/
def wideChunk08_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 3)

/-- Rows `128` to `159` of array `0` of field `8`. -/
def wideChunk08_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 4)

/-- Rows `160` to `191` of array `0` of field `8`. -/
def wideChunk08_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 5)

/-- Rows `192` to `223` of array `0` of field `8`. -/
def wideChunk08_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 6)

/-- Rows `224` to `255` of array `0` of field `8`. -/
def wideChunk08_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 7)

/-- Rows `256` to `287` of array `0` of field `8`. -/
def wideChunk08_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 8)

/-- Rows `288` to `319` of array `0` of field `8`. -/
def wideChunk08_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 0 9)

/-- Rows `0` to `31` of array `1` of field `8`. -/
def wideChunk08_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 0)

/-- Rows `32` to `63` of array `1` of field `8`. -/
def wideChunk08_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 1)

/-- Rows `64` to `95` of array `1` of field `8`. -/
def wideChunk08_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 2)

/-- Rows `96` to `127` of array `1` of field `8`. -/
def wideChunk08_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 3)

/-- Rows `128` to `159` of array `1` of field `8`. -/
def wideChunk08_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 4)

/-- Rows `160` to `191` of array `1` of field `8`. -/
def wideChunk08_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 5)

/-- Rows `192` to `223` of array `1` of field `8`. -/
def wideChunk08_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 6)

/-- Rows `224` to `255` of array `1` of field `8`. -/
def wideChunk08_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 7)

/-- Rows `256` to `287` of array `1` of field `8`. -/
def wideChunk08_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 8)

/-- Rows `288` to `319` of array `1` of field `8`. -/
def wideChunk08_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 1 9)

/-- Rows `0` to `31` of array `2` of field `8`. -/
def wideChunk08_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 0)

/-- Rows `32` to `63` of array `2` of field `8`. -/
def wideChunk08_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 1)

/-- Rows `64` to `95` of array `2` of field `8`. -/
def wideChunk08_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 2)

/-- Rows `96` to `127` of array `2` of field `8`. -/
def wideChunk08_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 3)

/-- Rows `128` to `159` of array `2` of field `8`. -/
def wideChunk08_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 4)

/-- Rows `160` to `191` of array `2` of field `8`. -/
def wideChunk08_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 5)

/-- Rows `192` to `223` of array `2` of field `8`. -/
def wideChunk08_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 6)

/-- Rows `224` to `255` of array `2` of field `8`. -/
def wideChunk08_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 7)

/-- Rows `256` to `287` of array `2` of field `8`. -/
def wideChunk08_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 8)

/-- Rows `288` to `319` of array `2` of field `8`. -/
def wideChunk08_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 8) 2 9)

/-- The chunks of the arrays of field `8`. -/
def wideChunks08 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk08_0_0, wideChunk08_0_1, wideChunk08_0_2, wideChunk08_0_3, wideChunk08_0_4,
    wideChunk08_0_5, wideChunk08_0_6, wideChunk08_0_7, wideChunk08_0_8, wideChunk08_0_9]
    (cond (Nat.beq A 1)
    [wideChunk08_1_0, wideChunk08_1_1, wideChunk08_1_2, wideChunk08_1_3, wideChunk08_1_4,
    wideChunk08_1_5, wideChunk08_1_6, wideChunk08_1_7, wideChunk08_1_8, wideChunk08_1_9]
    [wideChunk08_2_0, wideChunk08_2_1, wideChunk08_2_2, wideChunk08_2_3, wideChunk08_2_4,
    wideChunk08_2_5, wideChunk08_2_6, wideChunk08_2_7, wideChunk08_2_8, wideChunk08_2_9])

end NavierStokes.Nonuniqueness.Exact.Interaction
