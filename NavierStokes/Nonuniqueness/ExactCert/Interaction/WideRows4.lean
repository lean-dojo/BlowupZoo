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
# Wide data rows of the November even inverse fields 12 to 14

## Motivation

Which integers does the interaction certificate of (4.85) read for the fields `Φ_12` to `Φ_14`?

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

/-- Rows `0` to `31` of array `0` of field `12`. -/
def wideChunk12_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 0)

/-- Rows `32` to `63` of array `0` of field `12`. -/
def wideChunk12_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 1)

/-- Rows `64` to `95` of array `0` of field `12`. -/
def wideChunk12_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 2)

/-- Rows `96` to `127` of array `0` of field `12`. -/
def wideChunk12_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 3)

/-- Rows `128` to `159` of array `0` of field `12`. -/
def wideChunk12_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 4)

/-- Rows `160` to `191` of array `0` of field `12`. -/
def wideChunk12_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 5)

/-- Rows `192` to `223` of array `0` of field `12`. -/
def wideChunk12_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 6)

/-- Rows `224` to `255` of array `0` of field `12`. -/
def wideChunk12_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 7)

/-- Rows `256` to `287` of array `0` of field `12`. -/
def wideChunk12_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 8)

/-- Rows `288` to `319` of array `0` of field `12`. -/
def wideChunk12_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 0 9)

/-- Rows `0` to `31` of array `1` of field `12`. -/
def wideChunk12_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 0)

/-- Rows `32` to `63` of array `1` of field `12`. -/
def wideChunk12_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 1)

/-- Rows `64` to `95` of array `1` of field `12`. -/
def wideChunk12_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 2)

/-- Rows `96` to `127` of array `1` of field `12`. -/
def wideChunk12_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 3)

/-- Rows `128` to `159` of array `1` of field `12`. -/
def wideChunk12_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 4)

/-- Rows `160` to `191` of array `1` of field `12`. -/
def wideChunk12_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 5)

/-- Rows `192` to `223` of array `1` of field `12`. -/
def wideChunk12_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 6)

/-- Rows `224` to `255` of array `1` of field `12`. -/
def wideChunk12_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 7)

/-- Rows `256` to `287` of array `1` of field `12`. -/
def wideChunk12_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 8)

/-- Rows `288` to `319` of array `1` of field `12`. -/
def wideChunk12_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 1 9)

/-- Rows `0` to `31` of array `2` of field `12`. -/
def wideChunk12_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 0)

/-- Rows `32` to `63` of array `2` of field `12`. -/
def wideChunk12_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 1)

/-- Rows `64` to `95` of array `2` of field `12`. -/
def wideChunk12_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 2)

/-- Rows `96` to `127` of array `2` of field `12`. -/
def wideChunk12_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 3)

/-- Rows `128` to `159` of array `2` of field `12`. -/
def wideChunk12_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 4)

/-- Rows `160` to `191` of array `2` of field `12`. -/
def wideChunk12_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 5)

/-- Rows `192` to `223` of array `2` of field `12`. -/
def wideChunk12_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 6)

/-- Rows `224` to `255` of array `2` of field `12`. -/
def wideChunk12_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 7)

/-- Rows `256` to `287` of array `2` of field `12`. -/
def wideChunk12_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 8)

/-- Rows `288` to `319` of array `2` of field `12`. -/
def wideChunk12_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 12) 2 9)

/-- The chunks of the arrays of field `12`. -/
def wideChunks12 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk12_0_0, wideChunk12_0_1, wideChunk12_0_2, wideChunk12_0_3, wideChunk12_0_4,
    wideChunk12_0_5, wideChunk12_0_6, wideChunk12_0_7, wideChunk12_0_8, wideChunk12_0_9]
    (cond (Nat.beq A 1)
    [wideChunk12_1_0, wideChunk12_1_1, wideChunk12_1_2, wideChunk12_1_3, wideChunk12_1_4,
    wideChunk12_1_5, wideChunk12_1_6, wideChunk12_1_7, wideChunk12_1_8, wideChunk12_1_9]
    [wideChunk12_2_0, wideChunk12_2_1, wideChunk12_2_2, wideChunk12_2_3, wideChunk12_2_4,
    wideChunk12_2_5, wideChunk12_2_6, wideChunk12_2_7, wideChunk12_2_8, wideChunk12_2_9])

/-- Rows `0` to `31` of array `0` of field `13`. -/
def wideChunk13_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 0)

/-- Rows `32` to `63` of array `0` of field `13`. -/
def wideChunk13_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 1)

/-- Rows `64` to `95` of array `0` of field `13`. -/
def wideChunk13_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 2)

/-- Rows `96` to `127` of array `0` of field `13`. -/
def wideChunk13_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 3)

/-- Rows `128` to `159` of array `0` of field `13`. -/
def wideChunk13_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 4)

/-- Rows `160` to `191` of array `0` of field `13`. -/
def wideChunk13_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 5)

/-- Rows `192` to `223` of array `0` of field `13`. -/
def wideChunk13_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 6)

/-- Rows `224` to `255` of array `0` of field `13`. -/
def wideChunk13_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 7)

/-- Rows `256` to `287` of array `0` of field `13`. -/
def wideChunk13_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 8)

/-- Rows `288` to `319` of array `0` of field `13`. -/
def wideChunk13_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 0 9)

/-- Rows `0` to `31` of array `1` of field `13`. -/
def wideChunk13_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 0)

/-- Rows `32` to `63` of array `1` of field `13`. -/
def wideChunk13_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 1)

/-- Rows `64` to `95` of array `1` of field `13`. -/
def wideChunk13_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 2)

/-- Rows `96` to `127` of array `1` of field `13`. -/
def wideChunk13_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 3)

/-- Rows `128` to `159` of array `1` of field `13`. -/
def wideChunk13_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 4)

/-- Rows `160` to `191` of array `1` of field `13`. -/
def wideChunk13_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 5)

/-- Rows `192` to `223` of array `1` of field `13`. -/
def wideChunk13_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 6)

/-- Rows `224` to `255` of array `1` of field `13`. -/
def wideChunk13_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 7)

/-- Rows `256` to `287` of array `1` of field `13`. -/
def wideChunk13_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 8)

/-- Rows `288` to `319` of array `1` of field `13`. -/
def wideChunk13_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 1 9)

/-- Rows `0` to `31` of array `2` of field `13`. -/
def wideChunk13_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 0)

/-- Rows `32` to `63` of array `2` of field `13`. -/
def wideChunk13_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 1)

/-- Rows `64` to `95` of array `2` of field `13`. -/
def wideChunk13_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 2)

/-- Rows `96` to `127` of array `2` of field `13`. -/
def wideChunk13_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 3)

/-- Rows `128` to `159` of array `2` of field `13`. -/
def wideChunk13_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 4)

/-- Rows `160` to `191` of array `2` of field `13`. -/
def wideChunk13_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 5)

/-- Rows `192` to `223` of array `2` of field `13`. -/
def wideChunk13_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 6)

/-- Rows `224` to `255` of array `2` of field `13`. -/
def wideChunk13_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 7)

/-- Rows `256` to `287` of array `2` of field `13`. -/
def wideChunk13_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 8)

/-- Rows `288` to `319` of array `2` of field `13`. -/
def wideChunk13_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 13) 2 9)

/-- The chunks of the arrays of field `13`. -/
def wideChunks13 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk13_0_0, wideChunk13_0_1, wideChunk13_0_2, wideChunk13_0_3, wideChunk13_0_4,
    wideChunk13_0_5, wideChunk13_0_6, wideChunk13_0_7, wideChunk13_0_8, wideChunk13_0_9]
    (cond (Nat.beq A 1)
    [wideChunk13_1_0, wideChunk13_1_1, wideChunk13_1_2, wideChunk13_1_3, wideChunk13_1_4,
    wideChunk13_1_5, wideChunk13_1_6, wideChunk13_1_7, wideChunk13_1_8, wideChunk13_1_9]
    [wideChunk13_2_0, wideChunk13_2_1, wideChunk13_2_2, wideChunk13_2_3, wideChunk13_2_4,
    wideChunk13_2_5, wideChunk13_2_6, wideChunk13_2_7, wideChunk13_2_8, wideChunk13_2_9])

/-- Rows `0` to `31` of array `0` of field `14`. -/
def wideChunk14_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 0)

/-- Rows `32` to `63` of array `0` of field `14`. -/
def wideChunk14_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 1)

/-- Rows `64` to `95` of array `0` of field `14`. -/
def wideChunk14_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 2)

/-- Rows `96` to `127` of array `0` of field `14`. -/
def wideChunk14_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 3)

/-- Rows `128` to `159` of array `0` of field `14`. -/
def wideChunk14_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 4)

/-- Rows `160` to `191` of array `0` of field `14`. -/
def wideChunk14_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 5)

/-- Rows `192` to `223` of array `0` of field `14`. -/
def wideChunk14_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 6)

/-- Rows `224` to `255` of array `0` of field `14`. -/
def wideChunk14_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 7)

/-- Rows `256` to `287` of array `0` of field `14`. -/
def wideChunk14_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 8)

/-- Rows `288` to `319` of array `0` of field `14`. -/
def wideChunk14_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 0 9)

/-- Rows `0` to `31` of array `1` of field `14`. -/
def wideChunk14_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 0)

/-- Rows `32` to `63` of array `1` of field `14`. -/
def wideChunk14_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 1)

/-- Rows `64` to `95` of array `1` of field `14`. -/
def wideChunk14_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 2)

/-- Rows `96` to `127` of array `1` of field `14`. -/
def wideChunk14_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 3)

/-- Rows `128` to `159` of array `1` of field `14`. -/
def wideChunk14_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 4)

/-- Rows `160` to `191` of array `1` of field `14`. -/
def wideChunk14_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 5)

/-- Rows `192` to `223` of array `1` of field `14`. -/
def wideChunk14_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 6)

/-- Rows `224` to `255` of array `1` of field `14`. -/
def wideChunk14_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 7)

/-- Rows `256` to `287` of array `1` of field `14`. -/
def wideChunk14_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 8)

/-- Rows `288` to `319` of array `1` of field `14`. -/
def wideChunk14_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 1 9)

/-- Rows `0` to `31` of array `2` of field `14`. -/
def wideChunk14_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 0)

/-- Rows `32` to `63` of array `2` of field `14`. -/
def wideChunk14_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 1)

/-- Rows `64` to `95` of array `2` of field `14`. -/
def wideChunk14_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 2)

/-- Rows `96` to `127` of array `2` of field `14`. -/
def wideChunk14_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 3)

/-- Rows `128` to `159` of array `2` of field `14`. -/
def wideChunk14_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 4)

/-- Rows `160` to `191` of array `2` of field `14`. -/
def wideChunk14_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 5)

/-- Rows `192` to `223` of array `2` of field `14`. -/
def wideChunk14_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 6)

/-- Rows `224` to `255` of array `2` of field `14`. -/
def wideChunk14_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 7)

/-- Rows `256` to `287` of array `2` of field `14`. -/
def wideChunk14_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 8)

/-- Rows `288` to `319` of array `2` of field `14`. -/
def wideChunk14_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 14) 2 9)

/-- The chunks of the arrays of field `14`. -/
def wideChunks14 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk14_0_0, wideChunk14_0_1, wideChunk14_0_2, wideChunk14_0_3, wideChunk14_0_4,
    wideChunk14_0_5, wideChunk14_0_6, wideChunk14_0_7, wideChunk14_0_8, wideChunk14_0_9]
    (cond (Nat.beq A 1)
    [wideChunk14_1_0, wideChunk14_1_1, wideChunk14_1_2, wideChunk14_1_3, wideChunk14_1_4,
    wideChunk14_1_5, wideChunk14_1_6, wideChunk14_1_7, wideChunk14_1_8, wideChunk14_1_9]
    [wideChunk14_2_0, wideChunk14_2_1, wideChunk14_2_2, wideChunk14_2_3, wideChunk14_2_4,
    wideChunk14_2_5, wideChunk14_2_6, wideChunk14_2_7, wideChunk14_2_8, wideChunk14_2_9])

end NavierStokes.Nonuniqueness.Exact.Interaction
