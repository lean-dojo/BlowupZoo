/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
meta import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd

/-!
# Wide data rows of the November odd inverse fields `15` to `17`

## Motivation

Which integers does a certificate read for the raw odd inverse fields `Φ_15` to `Φ_17` of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 6.4, p. 64)?

## The idea

The radial and swirl coefficients of a field are binary64 numbers, so they are exact integers
over `2^111`. `fieldWideChunk` packs 32 rows of 150 such numerators, in slots of 186 bits, into
one natural number, and `nat_literal%` evaluates it once, when this module is elaborated, from
the stored words of the data library.

## Main results

* `wideChunk‹j›_‹A›_‹c›` (one example, the November data): rows `32 c` to `32 c + 31` of the
  radial (`A = 0`) or swirl (`A = 2`) array of field `j`.
* `wideChunks‹j›`: the chunks of an array of field `j`, in order.

## Relations

The producer is `fieldWideChunk` of `ExactCert/Interaction/WordRows.lean`, which is stated for
every field file. `FieldWide‹j›.lean` checks in the kernel that the rows are the numerators of
the stored words; the literals themselves prove nothing. The twin for the even inverse fields
is `ExactCert/Interaction/WideRows‹n›.lean`, on the grid `2^103`.

## What stays open

Nothing is proved in this module. The polar array is not stored: for the odd fields it is an
overwrite computed from the radial array (`Eigenpair.CandidateCoefficients.overwrittenPolar`),
with another stencil than the one `fieldWideChunk` has for `A = 1`.
Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of array `0` of field `15`. -/
def wideChunk15_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 0)

/-- Rows `32` to `63` of array `0` of field `15`. -/
def wideChunk15_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 1)

/-- Rows `64` to `95` of array `0` of field `15`. -/
def wideChunk15_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 2)

/-- Rows `96` to `127` of array `0` of field `15`. -/
def wideChunk15_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 3)

/-- Rows `128` to `159` of array `0` of field `15`. -/
def wideChunk15_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 4)

/-- Rows `160` to `191` of array `0` of field `15`. -/
def wideChunk15_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 5)

/-- Rows `192` to `223` of array `0` of field `15`. -/
def wideChunk15_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 6)

/-- Rows `224` to `255` of array `0` of field `15`. -/
def wideChunk15_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 7)

/-- Rows `256` to `287` of array `0` of field `15`. -/
def wideChunk15_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 8)

/-- Rows `288` to `319` of array `0` of field `15`. -/
def wideChunk15_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 0 9)

/-- Rows `0` to `31` of array `2` of field `15`. -/
def wideChunk15_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 0)

/-- Rows `32` to `63` of array `2` of field `15`. -/
def wideChunk15_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 1)

/-- Rows `64` to `95` of array `2` of field `15`. -/
def wideChunk15_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 2)

/-- Rows `96` to `127` of array `2` of field `15`. -/
def wideChunk15_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 3)

/-- Rows `128` to `159` of array `2` of field `15`. -/
def wideChunk15_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 4)

/-- Rows `160` to `191` of array `2` of field `15`. -/
def wideChunk15_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 5)

/-- Rows `192` to `223` of array `2` of field `15`. -/
def wideChunk15_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 6)

/-- Rows `224` to `255` of array `2` of field `15`. -/
def wideChunk15_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 7)

/-- Rows `256` to `287` of array `2` of field `15`. -/
def wideChunk15_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 8)

/-- Rows `288` to `319` of array `2` of field `15`. -/
def wideChunk15_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 15) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `15`. -/
def wideChunks15 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk15_0_0, wideChunk15_0_1, wideChunk15_0_2, wideChunk15_0_3, wideChunk15_0_4,
    wideChunk15_0_5, wideChunk15_0_6, wideChunk15_0_7, wideChunk15_0_8, wideChunk15_0_9]
    [wideChunk15_2_0, wideChunk15_2_1, wideChunk15_2_2, wideChunk15_2_3, wideChunk15_2_4,
    wideChunk15_2_5, wideChunk15_2_6, wideChunk15_2_7, wideChunk15_2_8, wideChunk15_2_9]

/-- Rows `0` to `31` of array `0` of field `16`. -/
def wideChunk16_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 0)

/-- Rows `32` to `63` of array `0` of field `16`. -/
def wideChunk16_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 1)

/-- Rows `64` to `95` of array `0` of field `16`. -/
def wideChunk16_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 2)

/-- Rows `96` to `127` of array `0` of field `16`. -/
def wideChunk16_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 3)

/-- Rows `128` to `159` of array `0` of field `16`. -/
def wideChunk16_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 4)

/-- Rows `160` to `191` of array `0` of field `16`. -/
def wideChunk16_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 5)

/-- Rows `192` to `223` of array `0` of field `16`. -/
def wideChunk16_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 6)

/-- Rows `224` to `255` of array `0` of field `16`. -/
def wideChunk16_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 7)

/-- Rows `256` to `287` of array `0` of field `16`. -/
def wideChunk16_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 8)

/-- Rows `288` to `319` of array `0` of field `16`. -/
def wideChunk16_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 0 9)

/-- Rows `0` to `31` of array `2` of field `16`. -/
def wideChunk16_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 0)

/-- Rows `32` to `63` of array `2` of field `16`. -/
def wideChunk16_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 1)

/-- Rows `64` to `95` of array `2` of field `16`. -/
def wideChunk16_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 2)

/-- Rows `96` to `127` of array `2` of field `16`. -/
def wideChunk16_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 3)

/-- Rows `128` to `159` of array `2` of field `16`. -/
def wideChunk16_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 4)

/-- Rows `160` to `191` of array `2` of field `16`. -/
def wideChunk16_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 5)

/-- Rows `192` to `223` of array `2` of field `16`. -/
def wideChunk16_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 6)

/-- Rows `224` to `255` of array `2` of field `16`. -/
def wideChunk16_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 7)

/-- Rows `256` to `287` of array `2` of field `16`. -/
def wideChunk16_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 8)

/-- Rows `288` to `319` of array `2` of field `16`. -/
def wideChunk16_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 16) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `16`. -/
def wideChunks16 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk16_0_0, wideChunk16_0_1, wideChunk16_0_2, wideChunk16_0_3, wideChunk16_0_4,
    wideChunk16_0_5, wideChunk16_0_6, wideChunk16_0_7, wideChunk16_0_8, wideChunk16_0_9]
    [wideChunk16_2_0, wideChunk16_2_1, wideChunk16_2_2, wideChunk16_2_3, wideChunk16_2_4,
    wideChunk16_2_5, wideChunk16_2_6, wideChunk16_2_7, wideChunk16_2_8, wideChunk16_2_9]

/-- Rows `0` to `31` of array `0` of field `17`. -/
def wideChunk17_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 0)

/-- Rows `32` to `63` of array `0` of field `17`. -/
def wideChunk17_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 1)

/-- Rows `64` to `95` of array `0` of field `17`. -/
def wideChunk17_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 2)

/-- Rows `96` to `127` of array `0` of field `17`. -/
def wideChunk17_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 3)

/-- Rows `128` to `159` of array `0` of field `17`. -/
def wideChunk17_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 4)

/-- Rows `160` to `191` of array `0` of field `17`. -/
def wideChunk17_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 5)

/-- Rows `192` to `223` of array `0` of field `17`. -/
def wideChunk17_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 6)

/-- Rows `224` to `255` of array `0` of field `17`. -/
def wideChunk17_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 7)

/-- Rows `256` to `287` of array `0` of field `17`. -/
def wideChunk17_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 8)

/-- Rows `288` to `319` of array `0` of field `17`. -/
def wideChunk17_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 0 9)

/-- Rows `0` to `31` of array `2` of field `17`. -/
def wideChunk17_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 0)

/-- Rows `32` to `63` of array `2` of field `17`. -/
def wideChunk17_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 1)

/-- Rows `64` to `95` of array `2` of field `17`. -/
def wideChunk17_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 2)

/-- Rows `96` to `127` of array `2` of field `17`. -/
def wideChunk17_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 3)

/-- Rows `128` to `159` of array `2` of field `17`. -/
def wideChunk17_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 4)

/-- Rows `160` to `191` of array `2` of field `17`. -/
def wideChunk17_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 5)

/-- Rows `192` to `223` of array `2` of field `17`. -/
def wideChunk17_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 6)

/-- Rows `224` to `255` of array `2` of field `17`. -/
def wideChunk17_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 7)

/-- Rows `256` to `287` of array `2` of field `17`. -/
def wideChunk17_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 8)

/-- Rows `288` to `319` of array `2` of field `17`. -/
def wideChunk17_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 17) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `17`. -/
def wideChunks17 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk17_0_0, wideChunk17_0_1, wideChunk17_0_2, wideChunk17_0_3, wideChunk17_0_4,
    wideChunk17_0_5, wideChunk17_0_6, wideChunk17_0_7, wideChunk17_0_8, wideChunk17_0_9]
    [wideChunk17_2_0, wideChunk17_2_1, wideChunk17_2_2, wideChunk17_2_3, wideChunk17_2_4,
    wideChunk17_2_5, wideChunk17_2_6, wideChunk17_2_7, wideChunk17_2_8, wideChunk17_2_9]

end NavierStokes.Nonuniqueness.Exact.OddFields
