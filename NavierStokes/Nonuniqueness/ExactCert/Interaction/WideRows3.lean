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
# Wide data rows of the November even inverse fields 9 to 11

## Motivation

Which integers does the interaction certificate of (4.85) read for the fields `Φ_9` to `Φ_11`?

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

/-- Rows `0` to `31` of array `0` of field `9`. -/
def wideChunk09_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 0)

/-- Rows `32` to `63` of array `0` of field `9`. -/
def wideChunk09_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 1)

/-- Rows `64` to `95` of array `0` of field `9`. -/
def wideChunk09_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 2)

/-- Rows `96` to `127` of array `0` of field `9`. -/
def wideChunk09_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 3)

/-- Rows `128` to `159` of array `0` of field `9`. -/
def wideChunk09_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 4)

/-- Rows `160` to `191` of array `0` of field `9`. -/
def wideChunk09_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 5)

/-- Rows `192` to `223` of array `0` of field `9`. -/
def wideChunk09_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 6)

/-- Rows `224` to `255` of array `0` of field `9`. -/
def wideChunk09_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 7)

/-- Rows `256` to `287` of array `0` of field `9`. -/
def wideChunk09_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 8)

/-- Rows `288` to `319` of array `0` of field `9`. -/
def wideChunk09_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 0 9)

/-- Rows `0` to `31` of array `1` of field `9`. -/
def wideChunk09_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 0)

/-- Rows `32` to `63` of array `1` of field `9`. -/
def wideChunk09_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 1)

/-- Rows `64` to `95` of array `1` of field `9`. -/
def wideChunk09_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 2)

/-- Rows `96` to `127` of array `1` of field `9`. -/
def wideChunk09_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 3)

/-- Rows `128` to `159` of array `1` of field `9`. -/
def wideChunk09_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 4)

/-- Rows `160` to `191` of array `1` of field `9`. -/
def wideChunk09_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 5)

/-- Rows `192` to `223` of array `1` of field `9`. -/
def wideChunk09_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 6)

/-- Rows `224` to `255` of array `1` of field `9`. -/
def wideChunk09_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 7)

/-- Rows `256` to `287` of array `1` of field `9`. -/
def wideChunk09_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 8)

/-- Rows `288` to `319` of array `1` of field `9`. -/
def wideChunk09_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 1 9)

/-- Rows `0` to `31` of array `2` of field `9`. -/
def wideChunk09_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 0)

/-- Rows `32` to `63` of array `2` of field `9`. -/
def wideChunk09_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 1)

/-- Rows `64` to `95` of array `2` of field `9`. -/
def wideChunk09_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 2)

/-- Rows `96` to `127` of array `2` of field `9`. -/
def wideChunk09_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 3)

/-- Rows `128` to `159` of array `2` of field `9`. -/
def wideChunk09_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 4)

/-- Rows `160` to `191` of array `2` of field `9`. -/
def wideChunk09_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 5)

/-- Rows `192` to `223` of array `2` of field `9`. -/
def wideChunk09_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 6)

/-- Rows `224` to `255` of array `2` of field `9`. -/
def wideChunk09_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 7)

/-- Rows `256` to `287` of array `2` of field `9`. -/
def wideChunk09_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 8)

/-- Rows `288` to `319` of array `2` of field `9`. -/
def wideChunk09_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 9) 2 9)

/-- The chunks of the arrays of field `9`. -/
def wideChunks09 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk09_0_0, wideChunk09_0_1, wideChunk09_0_2, wideChunk09_0_3, wideChunk09_0_4,
    wideChunk09_0_5, wideChunk09_0_6, wideChunk09_0_7, wideChunk09_0_8, wideChunk09_0_9]
    (cond (Nat.beq A 1)
    [wideChunk09_1_0, wideChunk09_1_1, wideChunk09_1_2, wideChunk09_1_3, wideChunk09_1_4,
    wideChunk09_1_5, wideChunk09_1_6, wideChunk09_1_7, wideChunk09_1_8, wideChunk09_1_9]
    [wideChunk09_2_0, wideChunk09_2_1, wideChunk09_2_2, wideChunk09_2_3, wideChunk09_2_4,
    wideChunk09_2_5, wideChunk09_2_6, wideChunk09_2_7, wideChunk09_2_8, wideChunk09_2_9])

/-- Rows `0` to `31` of array `0` of field `10`. -/
def wideChunk10_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 0)

/-- Rows `32` to `63` of array `0` of field `10`. -/
def wideChunk10_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 1)

/-- Rows `64` to `95` of array `0` of field `10`. -/
def wideChunk10_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 2)

/-- Rows `96` to `127` of array `0` of field `10`. -/
def wideChunk10_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 3)

/-- Rows `128` to `159` of array `0` of field `10`. -/
def wideChunk10_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 4)

/-- Rows `160` to `191` of array `0` of field `10`. -/
def wideChunk10_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 5)

/-- Rows `192` to `223` of array `0` of field `10`. -/
def wideChunk10_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 6)

/-- Rows `224` to `255` of array `0` of field `10`. -/
def wideChunk10_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 7)

/-- Rows `256` to `287` of array `0` of field `10`. -/
def wideChunk10_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 8)

/-- Rows `288` to `319` of array `0` of field `10`. -/
def wideChunk10_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 0 9)

/-- Rows `0` to `31` of array `1` of field `10`. -/
def wideChunk10_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 0)

/-- Rows `32` to `63` of array `1` of field `10`. -/
def wideChunk10_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 1)

/-- Rows `64` to `95` of array `1` of field `10`. -/
def wideChunk10_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 2)

/-- Rows `96` to `127` of array `1` of field `10`. -/
def wideChunk10_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 3)

/-- Rows `128` to `159` of array `1` of field `10`. -/
def wideChunk10_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 4)

/-- Rows `160` to `191` of array `1` of field `10`. -/
def wideChunk10_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 5)

/-- Rows `192` to `223` of array `1` of field `10`. -/
def wideChunk10_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 6)

/-- Rows `224` to `255` of array `1` of field `10`. -/
def wideChunk10_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 7)

/-- Rows `256` to `287` of array `1` of field `10`. -/
def wideChunk10_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 8)

/-- Rows `288` to `319` of array `1` of field `10`. -/
def wideChunk10_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 1 9)

/-- Rows `0` to `31` of array `2` of field `10`. -/
def wideChunk10_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 0)

/-- Rows `32` to `63` of array `2` of field `10`. -/
def wideChunk10_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 1)

/-- Rows `64` to `95` of array `2` of field `10`. -/
def wideChunk10_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 2)

/-- Rows `96` to `127` of array `2` of field `10`. -/
def wideChunk10_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 3)

/-- Rows `128` to `159` of array `2` of field `10`. -/
def wideChunk10_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 4)

/-- Rows `160` to `191` of array `2` of field `10`. -/
def wideChunk10_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 5)

/-- Rows `192` to `223` of array `2` of field `10`. -/
def wideChunk10_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 6)

/-- Rows `224` to `255` of array `2` of field `10`. -/
def wideChunk10_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 7)

/-- Rows `256` to `287` of array `2` of field `10`. -/
def wideChunk10_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 8)

/-- Rows `288` to `319` of array `2` of field `10`. -/
def wideChunk10_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 10) 2 9)

/-- The chunks of the arrays of field `10`. -/
def wideChunks10 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk10_0_0, wideChunk10_0_1, wideChunk10_0_2, wideChunk10_0_3, wideChunk10_0_4,
    wideChunk10_0_5, wideChunk10_0_6, wideChunk10_0_7, wideChunk10_0_8, wideChunk10_0_9]
    (cond (Nat.beq A 1)
    [wideChunk10_1_0, wideChunk10_1_1, wideChunk10_1_2, wideChunk10_1_3, wideChunk10_1_4,
    wideChunk10_1_5, wideChunk10_1_6, wideChunk10_1_7, wideChunk10_1_8, wideChunk10_1_9]
    [wideChunk10_2_0, wideChunk10_2_1, wideChunk10_2_2, wideChunk10_2_3, wideChunk10_2_4,
    wideChunk10_2_5, wideChunk10_2_6, wideChunk10_2_7, wideChunk10_2_8, wideChunk10_2_9])

/-- Rows `0` to `31` of array `0` of field `11`. -/
def wideChunk11_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 0)

/-- Rows `32` to `63` of array `0` of field `11`. -/
def wideChunk11_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 1)

/-- Rows `64` to `95` of array `0` of field `11`. -/
def wideChunk11_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 2)

/-- Rows `96` to `127` of array `0` of field `11`. -/
def wideChunk11_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 3)

/-- Rows `128` to `159` of array `0` of field `11`. -/
def wideChunk11_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 4)

/-- Rows `160` to `191` of array `0` of field `11`. -/
def wideChunk11_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 5)

/-- Rows `192` to `223` of array `0` of field `11`. -/
def wideChunk11_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 6)

/-- Rows `224` to `255` of array `0` of field `11`. -/
def wideChunk11_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 7)

/-- Rows `256` to `287` of array `0` of field `11`. -/
def wideChunk11_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 8)

/-- Rows `288` to `319` of array `0` of field `11`. -/
def wideChunk11_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 0 9)

/-- Rows `0` to `31` of array `1` of field `11`. -/
def wideChunk11_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 0)

/-- Rows `32` to `63` of array `1` of field `11`. -/
def wideChunk11_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 1)

/-- Rows `64` to `95` of array `1` of field `11`. -/
def wideChunk11_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 2)

/-- Rows `96` to `127` of array `1` of field `11`. -/
def wideChunk11_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 3)

/-- Rows `128` to `159` of array `1` of field `11`. -/
def wideChunk11_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 4)

/-- Rows `160` to `191` of array `1` of field `11`. -/
def wideChunk11_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 5)

/-- Rows `192` to `223` of array `1` of field `11`. -/
def wideChunk11_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 6)

/-- Rows `224` to `255` of array `1` of field `11`. -/
def wideChunk11_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 7)

/-- Rows `256` to `287` of array `1` of field `11`. -/
def wideChunk11_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 8)

/-- Rows `288` to `319` of array `1` of field `11`. -/
def wideChunk11_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 1 9)

/-- Rows `0` to `31` of array `2` of field `11`. -/
def wideChunk11_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 0)

/-- Rows `32` to `63` of array `2` of field `11`. -/
def wideChunk11_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 1)

/-- Rows `64` to `95` of array `2` of field `11`. -/
def wideChunk11_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 2)

/-- Rows `96` to `127` of array `2` of field `11`. -/
def wideChunk11_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 3)

/-- Rows `128` to `159` of array `2` of field `11`. -/
def wideChunk11_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 4)

/-- Rows `160` to `191` of array `2` of field `11`. -/
def wideChunk11_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 5)

/-- Rows `192` to `223` of array `2` of field `11`. -/
def wideChunk11_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 6)

/-- Rows `224` to `255` of array `2` of field `11`. -/
def wideChunk11_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 7)

/-- Rows `256` to `287` of array `2` of field `11`. -/
def wideChunk11_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 8)

/-- Rows `288` to `319` of array `2` of field `11`. -/
def wideChunk11_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 11) 2 9)

/-- The chunks of the arrays of field `11`. -/
def wideChunks11 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk11_0_0, wideChunk11_0_1, wideChunk11_0_2, wideChunk11_0_3, wideChunk11_0_4,
    wideChunk11_0_5, wideChunk11_0_6, wideChunk11_0_7, wideChunk11_0_8, wideChunk11_0_9]
    (cond (Nat.beq A 1)
    [wideChunk11_1_0, wideChunk11_1_1, wideChunk11_1_2, wideChunk11_1_3, wideChunk11_1_4,
    wideChunk11_1_5, wideChunk11_1_6, wideChunk11_1_7, wideChunk11_1_8, wideChunk11_1_9]
    [wideChunk11_2_0, wideChunk11_2_1, wideChunk11_2_2, wideChunk11_2_3, wideChunk11_2_4,
    wideChunk11_2_5, wideChunk11_2_6, wideChunk11_2_7, wideChunk11_2_8, wideChunk11_2_9])

end NavierStokes.Nonuniqueness.Exact.Interaction
