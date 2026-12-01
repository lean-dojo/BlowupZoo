/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataPrograms
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataPrograms
meta import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd

/-!
# Data rows of the November odd inverse fields `12` to `14`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`12` to `14` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

## The idea

The coefficients of a field are binary64 numbers, so they are exact integers over a power of
two: over `2^111` for the radial and the swirl array and over `2^111` for the pressure array.
`fieldWideChunk` and `pressureWideChunk` pack 32 rows of 150 such numerators, in slots of 224
bits, into one natural number, and `nat_literal%` evaluates it once, when this module is
elaborated, from the stored words of the data library. The slots have 224 bits because the first
stages of the row program sum the rows against second derivatives and stencils of modes, which
need more room than the mass rows do.

## Main results

Definitions only (one example, the November data).

* `dataChunk‹j›_‹A›_‹c›`: rows `32 c` to `32 c + 31` of the radial (`A = 0`), swirl (`A = 2`) or
  pressure (`A = p`) array of the field `j` (`12` to `14`).
* `dataChunks‹j›`: the chunks of an array of the field `j`, in order.

## Relations

The producers are `fieldWideChunk` (`ExactCert/Interaction/WordRows.lean`) and
`pressureWideChunk` (`DataPrograms.lean`), which are stated for every field file.
`DataCheck‹j›.lean` checks in the kernel that the rows are the numerators of the stored words;
the literals themselves prove nothing. The rows of the same arrays in slots of fewer bits,
without the pressure, are `ExactCert/OddFields/WideRows‹n›.lean`.

## What stays open

Nothing is proved in this module. The polar array is not stored: the row program forms the polar
first stage from the radial rows.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of the radial array of field `12`. -/
def dataChunk12_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 0)

/-- Rows `32` to `63` of the radial array of field `12`. -/
def dataChunk12_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 1)

/-- Rows `64` to `95` of the radial array of field `12`. -/
def dataChunk12_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 2)

/-- Rows `96` to `127` of the radial array of field `12`. -/
def dataChunk12_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 3)

/-- Rows `128` to `159` of the radial array of field `12`. -/
def dataChunk12_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 4)

/-- Rows `160` to `191` of the radial array of field `12`. -/
def dataChunk12_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 5)

/-- Rows `192` to `223` of the radial array of field `12`. -/
def dataChunk12_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 6)

/-- Rows `224` to `255` of the radial array of field `12`. -/
def dataChunk12_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 7)

/-- Rows `256` to `287` of the radial array of field `12`. -/
def dataChunk12_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 8)

/-- Rows `288` to `319` of the radial array of field `12`. -/
def dataChunk12_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 0 9)

/-- Rows `0` to `31` of the swirl array of field `12`. -/
def dataChunk12_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 0)

/-- Rows `32` to `63` of the swirl array of field `12`. -/
def dataChunk12_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 1)

/-- Rows `64` to `95` of the swirl array of field `12`. -/
def dataChunk12_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 2)

/-- Rows `96` to `127` of the swirl array of field `12`. -/
def dataChunk12_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 3)

/-- Rows `128` to `159` of the swirl array of field `12`. -/
def dataChunk12_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 4)

/-- Rows `160` to `191` of the swirl array of field `12`. -/
def dataChunk12_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 5)

/-- Rows `192` to `223` of the swirl array of field `12`. -/
def dataChunk12_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 6)

/-- Rows `224` to `255` of the swirl array of field `12`. -/
def dataChunk12_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 7)

/-- Rows `256` to `287` of the swirl array of field `12`. -/
def dataChunk12_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 8)

/-- Rows `288` to `319` of the swirl array of field `12`. -/
def dataChunk12_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 12) 2 9)

/-- Rows `0` to `31` of the pressure array of field `12`. -/
def dataChunk12_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 0)

/-- Rows `32` to `63` of the pressure array of field `12`. -/
def dataChunk12_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 1)

/-- Rows `64` to `95` of the pressure array of field `12`. -/
def dataChunk12_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 2)

/-- Rows `96` to `127` of the pressure array of field `12`. -/
def dataChunk12_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 3)

/-- Rows `128` to `159` of the pressure array of field `12`. -/
def dataChunk12_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 4)

/-- Rows `160` to `191` of the pressure array of field `12`. -/
def dataChunk12_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 5)

/-- Rows `192` to `223` of the pressure array of field `12`. -/
def dataChunk12_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 6)

/-- Rows `224` to `255` of the pressure array of field `12`. -/
def dataChunk12_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 7)

/-- Rows `256` to `287` of the pressure array of field `12`. -/
def dataChunk12_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 8)

/-- Rows `288` to `319` of the pressure array of field `12`. -/
def dataChunk12_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 12) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `12`. -/
def dataChunks12 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk12_0_0, dataChunk12_0_1, dataChunk12_0_2, dataChunk12_0_3, dataChunk12_0_4,
    dataChunk12_0_5, dataChunk12_0_6, dataChunk12_0_7, dataChunk12_0_8, dataChunk12_0_9]
    (cond (Nat.beq A 2)
    [dataChunk12_2_0, dataChunk12_2_1, dataChunk12_2_2, dataChunk12_2_3, dataChunk12_2_4,
    dataChunk12_2_5, dataChunk12_2_6, dataChunk12_2_7, dataChunk12_2_8, dataChunk12_2_9]
    [dataChunk12_p_0, dataChunk12_p_1, dataChunk12_p_2, dataChunk12_p_3, dataChunk12_p_4,
    dataChunk12_p_5, dataChunk12_p_6, dataChunk12_p_7, dataChunk12_p_8, dataChunk12_p_9])

/-- Rows `0` to `31` of the radial array of field `13`. -/
def dataChunk13_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 0)

/-- Rows `32` to `63` of the radial array of field `13`. -/
def dataChunk13_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 1)

/-- Rows `64` to `95` of the radial array of field `13`. -/
def dataChunk13_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 2)

/-- Rows `96` to `127` of the radial array of field `13`. -/
def dataChunk13_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 3)

/-- Rows `128` to `159` of the radial array of field `13`. -/
def dataChunk13_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 4)

/-- Rows `160` to `191` of the radial array of field `13`. -/
def dataChunk13_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 5)

/-- Rows `192` to `223` of the radial array of field `13`. -/
def dataChunk13_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 6)

/-- Rows `224` to `255` of the radial array of field `13`. -/
def dataChunk13_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 7)

/-- Rows `256` to `287` of the radial array of field `13`. -/
def dataChunk13_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 8)

/-- Rows `288` to `319` of the radial array of field `13`. -/
def dataChunk13_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 0 9)

/-- Rows `0` to `31` of the swirl array of field `13`. -/
def dataChunk13_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 0)

/-- Rows `32` to `63` of the swirl array of field `13`. -/
def dataChunk13_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 1)

/-- Rows `64` to `95` of the swirl array of field `13`. -/
def dataChunk13_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 2)

/-- Rows `96` to `127` of the swirl array of field `13`. -/
def dataChunk13_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 3)

/-- Rows `128` to `159` of the swirl array of field `13`. -/
def dataChunk13_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 4)

/-- Rows `160` to `191` of the swirl array of field `13`. -/
def dataChunk13_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 5)

/-- Rows `192` to `223` of the swirl array of field `13`. -/
def dataChunk13_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 6)

/-- Rows `224` to `255` of the swirl array of field `13`. -/
def dataChunk13_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 7)

/-- Rows `256` to `287` of the swirl array of field `13`. -/
def dataChunk13_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 8)

/-- Rows `288` to `319` of the swirl array of field `13`. -/
def dataChunk13_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 13) 2 9)

/-- Rows `0` to `31` of the pressure array of field `13`. -/
def dataChunk13_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 0)

/-- Rows `32` to `63` of the pressure array of field `13`. -/
def dataChunk13_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 1)

/-- Rows `64` to `95` of the pressure array of field `13`. -/
def dataChunk13_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 2)

/-- Rows `96` to `127` of the pressure array of field `13`. -/
def dataChunk13_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 3)

/-- Rows `128` to `159` of the pressure array of field `13`. -/
def dataChunk13_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 4)

/-- Rows `160` to `191` of the pressure array of field `13`. -/
def dataChunk13_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 5)

/-- Rows `192` to `223` of the pressure array of field `13`. -/
def dataChunk13_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 6)

/-- Rows `224` to `255` of the pressure array of field `13`. -/
def dataChunk13_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 7)

/-- Rows `256` to `287` of the pressure array of field `13`. -/
def dataChunk13_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 8)

/-- Rows `288` to `319` of the pressure array of field `13`. -/
def dataChunk13_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 13) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `13`. -/
def dataChunks13 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk13_0_0, dataChunk13_0_1, dataChunk13_0_2, dataChunk13_0_3, dataChunk13_0_4,
    dataChunk13_0_5, dataChunk13_0_6, dataChunk13_0_7, dataChunk13_0_8, dataChunk13_0_9]
    (cond (Nat.beq A 2)
    [dataChunk13_2_0, dataChunk13_2_1, dataChunk13_2_2, dataChunk13_2_3, dataChunk13_2_4,
    dataChunk13_2_5, dataChunk13_2_6, dataChunk13_2_7, dataChunk13_2_8, dataChunk13_2_9]
    [dataChunk13_p_0, dataChunk13_p_1, dataChunk13_p_2, dataChunk13_p_3, dataChunk13_p_4,
    dataChunk13_p_5, dataChunk13_p_6, dataChunk13_p_7, dataChunk13_p_8, dataChunk13_p_9])

/-- Rows `0` to `31` of the radial array of field `14`. -/
def dataChunk14_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 0)

/-- Rows `32` to `63` of the radial array of field `14`. -/
def dataChunk14_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 1)

/-- Rows `64` to `95` of the radial array of field `14`. -/
def dataChunk14_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 2)

/-- Rows `96` to `127` of the radial array of field `14`. -/
def dataChunk14_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 3)

/-- Rows `128` to `159` of the radial array of field `14`. -/
def dataChunk14_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 4)

/-- Rows `160` to `191` of the radial array of field `14`. -/
def dataChunk14_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 5)

/-- Rows `192` to `223` of the radial array of field `14`. -/
def dataChunk14_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 6)

/-- Rows `224` to `255` of the radial array of field `14`. -/
def dataChunk14_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 7)

/-- Rows `256` to `287` of the radial array of field `14`. -/
def dataChunk14_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 8)

/-- Rows `288` to `319` of the radial array of field `14`. -/
def dataChunk14_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 0 9)

/-- Rows `0` to `31` of the swirl array of field `14`. -/
def dataChunk14_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 0)

/-- Rows `32` to `63` of the swirl array of field `14`. -/
def dataChunk14_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 1)

/-- Rows `64` to `95` of the swirl array of field `14`. -/
def dataChunk14_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 2)

/-- Rows `96` to `127` of the swirl array of field `14`. -/
def dataChunk14_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 3)

/-- Rows `128` to `159` of the swirl array of field `14`. -/
def dataChunk14_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 4)

/-- Rows `160` to `191` of the swirl array of field `14`. -/
def dataChunk14_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 5)

/-- Rows `192` to `223` of the swirl array of field `14`. -/
def dataChunk14_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 6)

/-- Rows `224` to `255` of the swirl array of field `14`. -/
def dataChunk14_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 7)

/-- Rows `256` to `287` of the swirl array of field `14`. -/
def dataChunk14_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 8)

/-- Rows `288` to `319` of the swirl array of field `14`. -/
def dataChunk14_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 14) 2 9)

/-- Rows `0` to `31` of the pressure array of field `14`. -/
def dataChunk14_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 0)

/-- Rows `32` to `63` of the pressure array of field `14`. -/
def dataChunk14_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 1)

/-- Rows `64` to `95` of the pressure array of field `14`. -/
def dataChunk14_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 2)

/-- Rows `96` to `127` of the pressure array of field `14`. -/
def dataChunk14_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 3)

/-- Rows `128` to `159` of the pressure array of field `14`. -/
def dataChunk14_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 4)

/-- Rows `160` to `191` of the pressure array of field `14`. -/
def dataChunk14_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 5)

/-- Rows `192` to `223` of the pressure array of field `14`. -/
def dataChunk14_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 6)

/-- Rows `224` to `255` of the pressure array of field `14`. -/
def dataChunk14_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 7)

/-- Rows `256` to `287` of the pressure array of field `14`. -/
def dataChunk14_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 8)

/-- Rows `288` to `319` of the pressure array of field `14`. -/
def dataChunk14_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 14) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `14`. -/
def dataChunks14 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk14_0_0, dataChunk14_0_1, dataChunk14_0_2, dataChunk14_0_3, dataChunk14_0_4,
    dataChunk14_0_5, dataChunk14_0_6, dataChunk14_0_7, dataChunk14_0_8, dataChunk14_0_9]
    (cond (Nat.beq A 2)
    [dataChunk14_2_0, dataChunk14_2_1, dataChunk14_2_2, dataChunk14_2_3, dataChunk14_2_4,
    dataChunk14_2_5, dataChunk14_2_6, dataChunk14_2_7, dataChunk14_2_8, dataChunk14_2_9]
    [dataChunk14_p_0, dataChunk14_p_1, dataChunk14_p_2, dataChunk14_p_3, dataChunk14_p_4,
    dataChunk14_p_5, dataChunk14_p_6, dataChunk14_p_7, dataChunk14_p_8, dataChunk14_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
