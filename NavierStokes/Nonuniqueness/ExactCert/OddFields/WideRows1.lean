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
# Wide data rows of the November odd inverse fields `3` to `5`

## Motivation

Which integers does a certificate read for the raw odd inverse fields `Φ_3` to `Φ_5` of Hou, Wang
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

/-- Rows `0` to `31` of array `0` of field `3`. -/
def wideChunk03_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 0)

/-- Rows `32` to `63` of array `0` of field `3`. -/
def wideChunk03_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 1)

/-- Rows `64` to `95` of array `0` of field `3`. -/
def wideChunk03_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 2)

/-- Rows `96` to `127` of array `0` of field `3`. -/
def wideChunk03_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 3)

/-- Rows `128` to `159` of array `0` of field `3`. -/
def wideChunk03_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 4)

/-- Rows `160` to `191` of array `0` of field `3`. -/
def wideChunk03_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 5)

/-- Rows `192` to `223` of array `0` of field `3`. -/
def wideChunk03_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 6)

/-- Rows `224` to `255` of array `0` of field `3`. -/
def wideChunk03_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 7)

/-- Rows `256` to `287` of array `0` of field `3`. -/
def wideChunk03_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 8)

/-- Rows `288` to `319` of array `0` of field `3`. -/
def wideChunk03_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 0 9)

/-- Rows `0` to `31` of array `2` of field `3`. -/
def wideChunk03_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 0)

/-- Rows `32` to `63` of array `2` of field `3`. -/
def wideChunk03_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 1)

/-- Rows `64` to `95` of array `2` of field `3`. -/
def wideChunk03_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 2)

/-- Rows `96` to `127` of array `2` of field `3`. -/
def wideChunk03_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 3)

/-- Rows `128` to `159` of array `2` of field `3`. -/
def wideChunk03_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 4)

/-- Rows `160` to `191` of array `2` of field `3`. -/
def wideChunk03_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 5)

/-- Rows `192` to `223` of array `2` of field `3`. -/
def wideChunk03_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 6)

/-- Rows `224` to `255` of array `2` of field `3`. -/
def wideChunk03_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 7)

/-- Rows `256` to `287` of array `2` of field `3`. -/
def wideChunk03_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 8)

/-- Rows `288` to `319` of array `2` of field `3`. -/
def wideChunk03_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 3) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `3`. -/
def wideChunks03 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk03_0_0, wideChunk03_0_1, wideChunk03_0_2, wideChunk03_0_3, wideChunk03_0_4,
    wideChunk03_0_5, wideChunk03_0_6, wideChunk03_0_7, wideChunk03_0_8, wideChunk03_0_9]
    [wideChunk03_2_0, wideChunk03_2_1, wideChunk03_2_2, wideChunk03_2_3, wideChunk03_2_4,
    wideChunk03_2_5, wideChunk03_2_6, wideChunk03_2_7, wideChunk03_2_8, wideChunk03_2_9]

/-- Rows `0` to `31` of array `0` of field `4`. -/
def wideChunk04_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 0)

/-- Rows `32` to `63` of array `0` of field `4`. -/
def wideChunk04_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 1)

/-- Rows `64` to `95` of array `0` of field `4`. -/
def wideChunk04_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 2)

/-- Rows `96` to `127` of array `0` of field `4`. -/
def wideChunk04_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 3)

/-- Rows `128` to `159` of array `0` of field `4`. -/
def wideChunk04_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 4)

/-- Rows `160` to `191` of array `0` of field `4`. -/
def wideChunk04_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 5)

/-- Rows `192` to `223` of array `0` of field `4`. -/
def wideChunk04_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 6)

/-- Rows `224` to `255` of array `0` of field `4`. -/
def wideChunk04_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 7)

/-- Rows `256` to `287` of array `0` of field `4`. -/
def wideChunk04_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 8)

/-- Rows `288` to `319` of array `0` of field `4`. -/
def wideChunk04_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 0 9)

/-- Rows `0` to `31` of array `2` of field `4`. -/
def wideChunk04_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 0)

/-- Rows `32` to `63` of array `2` of field `4`. -/
def wideChunk04_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 1)

/-- Rows `64` to `95` of array `2` of field `4`. -/
def wideChunk04_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 2)

/-- Rows `96` to `127` of array `2` of field `4`. -/
def wideChunk04_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 3)

/-- Rows `128` to `159` of array `2` of field `4`. -/
def wideChunk04_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 4)

/-- Rows `160` to `191` of array `2` of field `4`. -/
def wideChunk04_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 5)

/-- Rows `192` to `223` of array `2` of field `4`. -/
def wideChunk04_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 6)

/-- Rows `224` to `255` of array `2` of field `4`. -/
def wideChunk04_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 7)

/-- Rows `256` to `287` of array `2` of field `4`. -/
def wideChunk04_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 8)

/-- Rows `288` to `319` of array `2` of field `4`. -/
def wideChunk04_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 4) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `4`. -/
def wideChunks04 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk04_0_0, wideChunk04_0_1, wideChunk04_0_2, wideChunk04_0_3, wideChunk04_0_4,
    wideChunk04_0_5, wideChunk04_0_6, wideChunk04_0_7, wideChunk04_0_8, wideChunk04_0_9]
    [wideChunk04_2_0, wideChunk04_2_1, wideChunk04_2_2, wideChunk04_2_3, wideChunk04_2_4,
    wideChunk04_2_5, wideChunk04_2_6, wideChunk04_2_7, wideChunk04_2_8, wideChunk04_2_9]

/-- Rows `0` to `31` of array `0` of field `5`. -/
def wideChunk05_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 0)

/-- Rows `32` to `63` of array `0` of field `5`. -/
def wideChunk05_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 1)

/-- Rows `64` to `95` of array `0` of field `5`. -/
def wideChunk05_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 2)

/-- Rows `96` to `127` of array `0` of field `5`. -/
def wideChunk05_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 3)

/-- Rows `128` to `159` of array `0` of field `5`. -/
def wideChunk05_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 4)

/-- Rows `160` to `191` of array `0` of field `5`. -/
def wideChunk05_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 5)

/-- Rows `192` to `223` of array `0` of field `5`. -/
def wideChunk05_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 6)

/-- Rows `224` to `255` of array `0` of field `5`. -/
def wideChunk05_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 7)

/-- Rows `256` to `287` of array `0` of field `5`. -/
def wideChunk05_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 8)

/-- Rows `288` to `319` of array `0` of field `5`. -/
def wideChunk05_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 0 9)

/-- Rows `0` to `31` of array `2` of field `5`. -/
def wideChunk05_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 0)

/-- Rows `32` to `63` of array `2` of field `5`. -/
def wideChunk05_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 1)

/-- Rows `64` to `95` of array `2` of field `5`. -/
def wideChunk05_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 2)

/-- Rows `96` to `127` of array `2` of field `5`. -/
def wideChunk05_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 3)

/-- Rows `128` to `159` of array `2` of field `5`. -/
def wideChunk05_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 4)

/-- Rows `160` to `191` of array `2` of field `5`. -/
def wideChunk05_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 5)

/-- Rows `192` to `223` of array `2` of field `5`. -/
def wideChunk05_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 6)

/-- Rows `224` to `255` of array `2` of field `5`. -/
def wideChunk05_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 7)

/-- Rows `256` to `287` of array `2` of field `5`. -/
def wideChunk05_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 8)

/-- Rows `288` to `319` of array `2` of field `5`. -/
def wideChunk05_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 (Data.InverseOdd.field 5) 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of field `5`. -/
def wideChunks05 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk05_0_0, wideChunk05_0_1, wideChunk05_0_2, wideChunk05_0_3, wideChunk05_0_4,
    wideChunk05_0_5, wideChunk05_0_6, wideChunk05_0_7, wideChunk05_0_8, wideChunk05_0_9]
    [wideChunk05_2_0, wideChunk05_2_1, wideChunk05_2_2, wideChunk05_2_3, wideChunk05_2_4,
    wideChunk05_2_5, wideChunk05_2_6, wideChunk05_2_7, wideChunk05_2_8, wideChunk05_2_9]

end NavierStokes.Nonuniqueness.Exact.OddFields
