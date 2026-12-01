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
# Wide data rows of the November even inverse fields 0 to 2

## Motivation

Which integers does the interaction certificate of (4.85) read for the fields `Φ_0` to `Φ_2`?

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

/-- Rows `0` to `31` of array `0` of field `0`. -/
def wideChunk00_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 0)

/-- Rows `32` to `63` of array `0` of field `0`. -/
def wideChunk00_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 1)

/-- Rows `64` to `95` of array `0` of field `0`. -/
def wideChunk00_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 2)

/-- Rows `96` to `127` of array `0` of field `0`. -/
def wideChunk00_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 3)

/-- Rows `128` to `159` of array `0` of field `0`. -/
def wideChunk00_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 4)

/-- Rows `160` to `191` of array `0` of field `0`. -/
def wideChunk00_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 5)

/-- Rows `192` to `223` of array `0` of field `0`. -/
def wideChunk00_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 6)

/-- Rows `224` to `255` of array `0` of field `0`. -/
def wideChunk00_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 7)

/-- Rows `256` to `287` of array `0` of field `0`. -/
def wideChunk00_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 8)

/-- Rows `288` to `319` of array `0` of field `0`. -/
def wideChunk00_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 0 9)

/-- Rows `0` to `31` of array `1` of field `0`. -/
def wideChunk00_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 0)

/-- Rows `32` to `63` of array `1` of field `0`. -/
def wideChunk00_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 1)

/-- Rows `64` to `95` of array `1` of field `0`. -/
def wideChunk00_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 2)

/-- Rows `96` to `127` of array `1` of field `0`. -/
def wideChunk00_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 3)

/-- Rows `128` to `159` of array `1` of field `0`. -/
def wideChunk00_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 4)

/-- Rows `160` to `191` of array `1` of field `0`. -/
def wideChunk00_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 5)

/-- Rows `192` to `223` of array `1` of field `0`. -/
def wideChunk00_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 6)

/-- Rows `224` to `255` of array `1` of field `0`. -/
def wideChunk00_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 7)

/-- Rows `256` to `287` of array `1` of field `0`. -/
def wideChunk00_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 8)

/-- Rows `288` to `319` of array `1` of field `0`. -/
def wideChunk00_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 1 9)

/-- Rows `0` to `31` of array `2` of field `0`. -/
def wideChunk00_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 0)

/-- Rows `32` to `63` of array `2` of field `0`. -/
def wideChunk00_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 1)

/-- Rows `64` to `95` of array `2` of field `0`. -/
def wideChunk00_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 2)

/-- Rows `96` to `127` of array `2` of field `0`. -/
def wideChunk00_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 3)

/-- Rows `128` to `159` of array `2` of field `0`. -/
def wideChunk00_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 4)

/-- Rows `160` to `191` of array `2` of field `0`. -/
def wideChunk00_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 5)

/-- Rows `192` to `223` of array `2` of field `0`. -/
def wideChunk00_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 6)

/-- Rows `224` to `255` of array `2` of field `0`. -/
def wideChunk00_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 7)

/-- Rows `256` to `287` of array `2` of field `0`. -/
def wideChunk00_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 8)

/-- Rows `288` to `319` of array `2` of field `0`. -/
def wideChunk00_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 0) 2 9)

/-- The chunks of the arrays of field `0`. -/
def wideChunks00 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk00_0_0, wideChunk00_0_1, wideChunk00_0_2, wideChunk00_0_3, wideChunk00_0_4,
    wideChunk00_0_5, wideChunk00_0_6, wideChunk00_0_7, wideChunk00_0_8, wideChunk00_0_9]
    (cond (Nat.beq A 1)
    [wideChunk00_1_0, wideChunk00_1_1, wideChunk00_1_2, wideChunk00_1_3, wideChunk00_1_4,
    wideChunk00_1_5, wideChunk00_1_6, wideChunk00_1_7, wideChunk00_1_8, wideChunk00_1_9]
    [wideChunk00_2_0, wideChunk00_2_1, wideChunk00_2_2, wideChunk00_2_3, wideChunk00_2_4,
    wideChunk00_2_5, wideChunk00_2_6, wideChunk00_2_7, wideChunk00_2_8, wideChunk00_2_9])

/-- Rows `0` to `31` of array `0` of field `1`. -/
def wideChunk01_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 0)

/-- Rows `32` to `63` of array `0` of field `1`. -/
def wideChunk01_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 1)

/-- Rows `64` to `95` of array `0` of field `1`. -/
def wideChunk01_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 2)

/-- Rows `96` to `127` of array `0` of field `1`. -/
def wideChunk01_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 3)

/-- Rows `128` to `159` of array `0` of field `1`. -/
def wideChunk01_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 4)

/-- Rows `160` to `191` of array `0` of field `1`. -/
def wideChunk01_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 5)

/-- Rows `192` to `223` of array `0` of field `1`. -/
def wideChunk01_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 6)

/-- Rows `224` to `255` of array `0` of field `1`. -/
def wideChunk01_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 7)

/-- Rows `256` to `287` of array `0` of field `1`. -/
def wideChunk01_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 8)

/-- Rows `288` to `319` of array `0` of field `1`. -/
def wideChunk01_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 0 9)

/-- Rows `0` to `31` of array `1` of field `1`. -/
def wideChunk01_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 0)

/-- Rows `32` to `63` of array `1` of field `1`. -/
def wideChunk01_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 1)

/-- Rows `64` to `95` of array `1` of field `1`. -/
def wideChunk01_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 2)

/-- Rows `96` to `127` of array `1` of field `1`. -/
def wideChunk01_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 3)

/-- Rows `128` to `159` of array `1` of field `1`. -/
def wideChunk01_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 4)

/-- Rows `160` to `191` of array `1` of field `1`. -/
def wideChunk01_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 5)

/-- Rows `192` to `223` of array `1` of field `1`. -/
def wideChunk01_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 6)

/-- Rows `224` to `255` of array `1` of field `1`. -/
def wideChunk01_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 7)

/-- Rows `256` to `287` of array `1` of field `1`. -/
def wideChunk01_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 8)

/-- Rows `288` to `319` of array `1` of field `1`. -/
def wideChunk01_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 1 9)

/-- Rows `0` to `31` of array `2` of field `1`. -/
def wideChunk01_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 0)

/-- Rows `32` to `63` of array `2` of field `1`. -/
def wideChunk01_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 1)

/-- Rows `64` to `95` of array `2` of field `1`. -/
def wideChunk01_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 2)

/-- Rows `96` to `127` of array `2` of field `1`. -/
def wideChunk01_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 3)

/-- Rows `128` to `159` of array `2` of field `1`. -/
def wideChunk01_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 4)

/-- Rows `160` to `191` of array `2` of field `1`. -/
def wideChunk01_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 5)

/-- Rows `192` to `223` of array `2` of field `1`. -/
def wideChunk01_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 6)

/-- Rows `224` to `255` of array `2` of field `1`. -/
def wideChunk01_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 7)

/-- Rows `256` to `287` of array `2` of field `1`. -/
def wideChunk01_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 8)

/-- Rows `288` to `319` of array `2` of field `1`. -/
def wideChunk01_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 1) 2 9)

/-- The chunks of the arrays of field `1`. -/
def wideChunks01 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk01_0_0, wideChunk01_0_1, wideChunk01_0_2, wideChunk01_0_3, wideChunk01_0_4,
    wideChunk01_0_5, wideChunk01_0_6, wideChunk01_0_7, wideChunk01_0_8, wideChunk01_0_9]
    (cond (Nat.beq A 1)
    [wideChunk01_1_0, wideChunk01_1_1, wideChunk01_1_2, wideChunk01_1_3, wideChunk01_1_4,
    wideChunk01_1_5, wideChunk01_1_6, wideChunk01_1_7, wideChunk01_1_8, wideChunk01_1_9]
    [wideChunk01_2_0, wideChunk01_2_1, wideChunk01_2_2, wideChunk01_2_3, wideChunk01_2_4,
    wideChunk01_2_5, wideChunk01_2_6, wideChunk01_2_7, wideChunk01_2_8, wideChunk01_2_9])

/-- Rows `0` to `31` of array `0` of field `2`. -/
def wideChunk02_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 0)

/-- Rows `32` to `63` of array `0` of field `2`. -/
def wideChunk02_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 1)

/-- Rows `64` to `95` of array `0` of field `2`. -/
def wideChunk02_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 2)

/-- Rows `96` to `127` of array `0` of field `2`. -/
def wideChunk02_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 3)

/-- Rows `128` to `159` of array `0` of field `2`. -/
def wideChunk02_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 4)

/-- Rows `160` to `191` of array `0` of field `2`. -/
def wideChunk02_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 5)

/-- Rows `192` to `223` of array `0` of field `2`. -/
def wideChunk02_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 6)

/-- Rows `224` to `255` of array `0` of field `2`. -/
def wideChunk02_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 7)

/-- Rows `256` to `287` of array `0` of field `2`. -/
def wideChunk02_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 8)

/-- Rows `288` to `319` of array `0` of field `2`. -/
def wideChunk02_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 0 9)

/-- Rows `0` to `31` of array `1` of field `2`. -/
def wideChunk02_1_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 0)

/-- Rows `32` to `63` of array `1` of field `2`. -/
def wideChunk02_1_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 1)

/-- Rows `64` to `95` of array `1` of field `2`. -/
def wideChunk02_1_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 2)

/-- Rows `96` to `127` of array `1` of field `2`. -/
def wideChunk02_1_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 3)

/-- Rows `128` to `159` of array `1` of field `2`. -/
def wideChunk02_1_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 4)

/-- Rows `160` to `191` of array `1` of field `2`. -/
def wideChunk02_1_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 5)

/-- Rows `192` to `223` of array `1` of field `2`. -/
def wideChunk02_1_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 6)

/-- Rows `224` to `255` of array `1` of field `2`. -/
def wideChunk02_1_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 7)

/-- Rows `256` to `287` of array `1` of field `2`. -/
def wideChunk02_1_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 8)

/-- Rows `288` to `319` of array `1` of field `2`. -/
def wideChunk02_1_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 1 9)

/-- Rows `0` to `31` of array `2` of field `2`. -/
def wideChunk02_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 0)

/-- Rows `32` to `63` of array `2` of field `2`. -/
def wideChunk02_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 1)

/-- Rows `64` to `95` of array `2` of field `2`. -/
def wideChunk02_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 2)

/-- Rows `96` to `127` of array `2` of field `2`. -/
def wideChunk02_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 3)

/-- Rows `128` to `159` of array `2` of field `2`. -/
def wideChunk02_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 4)

/-- Rows `160` to `191` of array `2` of field `2`. -/
def wideChunk02_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 5)

/-- Rows `192` to `223` of array `2` of field `2`. -/
def wideChunk02_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 6)

/-- Rows `224` to `255` of array `2` of field `2`. -/
def wideChunk02_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 7)

/-- Rows `256` to `287` of array `2` of field `2`. -/
def wideChunk02_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 8)

/-- Rows `288` to `319` of array `2` of field `2`. -/
def wideChunk02_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 103 300 150 (Data.InverseEven.field 2) 2 9)

/-- The chunks of the arrays of field `2`. -/
def wideChunks02 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk02_0_0, wideChunk02_0_1, wideChunk02_0_2, wideChunk02_0_3, wideChunk02_0_4,
    wideChunk02_0_5, wideChunk02_0_6, wideChunk02_0_7, wideChunk02_0_8, wideChunk02_0_9]
    (cond (Nat.beq A 1)
    [wideChunk02_1_0, wideChunk02_1_1, wideChunk02_1_2, wideChunk02_1_3, wideChunk02_1_4,
    wideChunk02_1_5, wideChunk02_1_6, wideChunk02_1_7, wideChunk02_1_8, wideChunk02_1_9]
    [wideChunk02_2_0, wideChunk02_2_1, wideChunk02_2_2, wideChunk02_2_3, wideChunk02_2_4,
    wideChunk02_2_5, wideChunk02_2_6, wideChunk02_2_7, wideChunk02_2_8, wideChunk02_2_9])

end NavierStokes.Nonuniqueness.Exact.Interaction
