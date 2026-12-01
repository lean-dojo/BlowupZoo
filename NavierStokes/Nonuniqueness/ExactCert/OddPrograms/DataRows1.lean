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
# Data rows of the November odd inverse fields `3` to `5`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`3` to `5` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`3` to `5`).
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

/-- Rows `0` to `31` of the radial array of field `3`. -/
def dataChunk03_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 0)

/-- Rows `32` to `63` of the radial array of field `3`. -/
def dataChunk03_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 1)

/-- Rows `64` to `95` of the radial array of field `3`. -/
def dataChunk03_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 2)

/-- Rows `96` to `127` of the radial array of field `3`. -/
def dataChunk03_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 3)

/-- Rows `128` to `159` of the radial array of field `3`. -/
def dataChunk03_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 4)

/-- Rows `160` to `191` of the radial array of field `3`. -/
def dataChunk03_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 5)

/-- Rows `192` to `223` of the radial array of field `3`. -/
def dataChunk03_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 6)

/-- Rows `224` to `255` of the radial array of field `3`. -/
def dataChunk03_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 7)

/-- Rows `256` to `287` of the radial array of field `3`. -/
def dataChunk03_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 8)

/-- Rows `288` to `319` of the radial array of field `3`. -/
def dataChunk03_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 0 9)

/-- Rows `0` to `31` of the swirl array of field `3`. -/
def dataChunk03_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 0)

/-- Rows `32` to `63` of the swirl array of field `3`. -/
def dataChunk03_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 1)

/-- Rows `64` to `95` of the swirl array of field `3`. -/
def dataChunk03_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 2)

/-- Rows `96` to `127` of the swirl array of field `3`. -/
def dataChunk03_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 3)

/-- Rows `128` to `159` of the swirl array of field `3`. -/
def dataChunk03_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 4)

/-- Rows `160` to `191` of the swirl array of field `3`. -/
def dataChunk03_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 5)

/-- Rows `192` to `223` of the swirl array of field `3`. -/
def dataChunk03_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 6)

/-- Rows `224` to `255` of the swirl array of field `3`. -/
def dataChunk03_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 7)

/-- Rows `256` to `287` of the swirl array of field `3`. -/
def dataChunk03_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 8)

/-- Rows `288` to `319` of the swirl array of field `3`. -/
def dataChunk03_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 3) 2 9)

/-- Rows `0` to `31` of the pressure array of field `3`. -/
def dataChunk03_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 0)

/-- Rows `32` to `63` of the pressure array of field `3`. -/
def dataChunk03_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 1)

/-- Rows `64` to `95` of the pressure array of field `3`. -/
def dataChunk03_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 2)

/-- Rows `96` to `127` of the pressure array of field `3`. -/
def dataChunk03_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 3)

/-- Rows `128` to `159` of the pressure array of field `3`. -/
def dataChunk03_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 4)

/-- Rows `160` to `191` of the pressure array of field `3`. -/
def dataChunk03_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 5)

/-- Rows `192` to `223` of the pressure array of field `3`. -/
def dataChunk03_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 6)

/-- Rows `224` to `255` of the pressure array of field `3`. -/
def dataChunk03_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 7)

/-- Rows `256` to `287` of the pressure array of field `3`. -/
def dataChunk03_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 8)

/-- Rows `288` to `319` of the pressure array of field `3`. -/
def dataChunk03_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 3) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `3`. -/
def dataChunks03 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk03_0_0, dataChunk03_0_1, dataChunk03_0_2, dataChunk03_0_3, dataChunk03_0_4,
    dataChunk03_0_5, dataChunk03_0_6, dataChunk03_0_7, dataChunk03_0_8, dataChunk03_0_9]
    (cond (Nat.beq A 2)
    [dataChunk03_2_0, dataChunk03_2_1, dataChunk03_2_2, dataChunk03_2_3, dataChunk03_2_4,
    dataChunk03_2_5, dataChunk03_2_6, dataChunk03_2_7, dataChunk03_2_8, dataChunk03_2_9]
    [dataChunk03_p_0, dataChunk03_p_1, dataChunk03_p_2, dataChunk03_p_3, dataChunk03_p_4,
    dataChunk03_p_5, dataChunk03_p_6, dataChunk03_p_7, dataChunk03_p_8, dataChunk03_p_9])

/-- Rows `0` to `31` of the radial array of field `4`. -/
def dataChunk04_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 0)

/-- Rows `32` to `63` of the radial array of field `4`. -/
def dataChunk04_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 1)

/-- Rows `64` to `95` of the radial array of field `4`. -/
def dataChunk04_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 2)

/-- Rows `96` to `127` of the radial array of field `4`. -/
def dataChunk04_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 3)

/-- Rows `128` to `159` of the radial array of field `4`. -/
def dataChunk04_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 4)

/-- Rows `160` to `191` of the radial array of field `4`. -/
def dataChunk04_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 5)

/-- Rows `192` to `223` of the radial array of field `4`. -/
def dataChunk04_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 6)

/-- Rows `224` to `255` of the radial array of field `4`. -/
def dataChunk04_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 7)

/-- Rows `256` to `287` of the radial array of field `4`. -/
def dataChunk04_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 8)

/-- Rows `288` to `319` of the radial array of field `4`. -/
def dataChunk04_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 0 9)

/-- Rows `0` to `31` of the swirl array of field `4`. -/
def dataChunk04_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 0)

/-- Rows `32` to `63` of the swirl array of field `4`. -/
def dataChunk04_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 1)

/-- Rows `64` to `95` of the swirl array of field `4`. -/
def dataChunk04_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 2)

/-- Rows `96` to `127` of the swirl array of field `4`. -/
def dataChunk04_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 3)

/-- Rows `128` to `159` of the swirl array of field `4`. -/
def dataChunk04_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 4)

/-- Rows `160` to `191` of the swirl array of field `4`. -/
def dataChunk04_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 5)

/-- Rows `192` to `223` of the swirl array of field `4`. -/
def dataChunk04_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 6)

/-- Rows `224` to `255` of the swirl array of field `4`. -/
def dataChunk04_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 7)

/-- Rows `256` to `287` of the swirl array of field `4`. -/
def dataChunk04_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 8)

/-- Rows `288` to `319` of the swirl array of field `4`. -/
def dataChunk04_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 4) 2 9)

/-- Rows `0` to `31` of the pressure array of field `4`. -/
def dataChunk04_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 0)

/-- Rows `32` to `63` of the pressure array of field `4`. -/
def dataChunk04_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 1)

/-- Rows `64` to `95` of the pressure array of field `4`. -/
def dataChunk04_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 2)

/-- Rows `96` to `127` of the pressure array of field `4`. -/
def dataChunk04_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 3)

/-- Rows `128` to `159` of the pressure array of field `4`. -/
def dataChunk04_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 4)

/-- Rows `160` to `191` of the pressure array of field `4`. -/
def dataChunk04_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 5)

/-- Rows `192` to `223` of the pressure array of field `4`. -/
def dataChunk04_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 6)

/-- Rows `224` to `255` of the pressure array of field `4`. -/
def dataChunk04_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 7)

/-- Rows `256` to `287` of the pressure array of field `4`. -/
def dataChunk04_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 8)

/-- Rows `288` to `319` of the pressure array of field `4`. -/
def dataChunk04_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 4) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `4`. -/
def dataChunks04 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk04_0_0, dataChunk04_0_1, dataChunk04_0_2, dataChunk04_0_3, dataChunk04_0_4,
    dataChunk04_0_5, dataChunk04_0_6, dataChunk04_0_7, dataChunk04_0_8, dataChunk04_0_9]
    (cond (Nat.beq A 2)
    [dataChunk04_2_0, dataChunk04_2_1, dataChunk04_2_2, dataChunk04_2_3, dataChunk04_2_4,
    dataChunk04_2_5, dataChunk04_2_6, dataChunk04_2_7, dataChunk04_2_8, dataChunk04_2_9]
    [dataChunk04_p_0, dataChunk04_p_1, dataChunk04_p_2, dataChunk04_p_3, dataChunk04_p_4,
    dataChunk04_p_5, dataChunk04_p_6, dataChunk04_p_7, dataChunk04_p_8, dataChunk04_p_9])

/-- Rows `0` to `31` of the radial array of field `5`. -/
def dataChunk05_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 0)

/-- Rows `32` to `63` of the radial array of field `5`. -/
def dataChunk05_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 1)

/-- Rows `64` to `95` of the radial array of field `5`. -/
def dataChunk05_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 2)

/-- Rows `96` to `127` of the radial array of field `5`. -/
def dataChunk05_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 3)

/-- Rows `128` to `159` of the radial array of field `5`. -/
def dataChunk05_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 4)

/-- Rows `160` to `191` of the radial array of field `5`. -/
def dataChunk05_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 5)

/-- Rows `192` to `223` of the radial array of field `5`. -/
def dataChunk05_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 6)

/-- Rows `224` to `255` of the radial array of field `5`. -/
def dataChunk05_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 7)

/-- Rows `256` to `287` of the radial array of field `5`. -/
def dataChunk05_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 8)

/-- Rows `288` to `319` of the radial array of field `5`. -/
def dataChunk05_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 0 9)

/-- Rows `0` to `31` of the swirl array of field `5`. -/
def dataChunk05_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 0)

/-- Rows `32` to `63` of the swirl array of field `5`. -/
def dataChunk05_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 1)

/-- Rows `64` to `95` of the swirl array of field `5`. -/
def dataChunk05_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 2)

/-- Rows `96` to `127` of the swirl array of field `5`. -/
def dataChunk05_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 3)

/-- Rows `128` to `159` of the swirl array of field `5`. -/
def dataChunk05_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 4)

/-- Rows `160` to `191` of the swirl array of field `5`. -/
def dataChunk05_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 5)

/-- Rows `192` to `223` of the swirl array of field `5`. -/
def dataChunk05_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 6)

/-- Rows `224` to `255` of the swirl array of field `5`. -/
def dataChunk05_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 7)

/-- Rows `256` to `287` of the swirl array of field `5`. -/
def dataChunk05_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 8)

/-- Rows `288` to `319` of the swirl array of field `5`. -/
def dataChunk05_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 5) 2 9)

/-- Rows `0` to `31` of the pressure array of field `5`. -/
def dataChunk05_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 0)

/-- Rows `32` to `63` of the pressure array of field `5`. -/
def dataChunk05_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 1)

/-- Rows `64` to `95` of the pressure array of field `5`. -/
def dataChunk05_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 2)

/-- Rows `96` to `127` of the pressure array of field `5`. -/
def dataChunk05_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 3)

/-- Rows `128` to `159` of the pressure array of field `5`. -/
def dataChunk05_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 4)

/-- Rows `160` to `191` of the pressure array of field `5`. -/
def dataChunk05_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 5)

/-- Rows `192` to `223` of the pressure array of field `5`. -/
def dataChunk05_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 6)

/-- Rows `224` to `255` of the pressure array of field `5`. -/
def dataChunk05_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 7)

/-- Rows `256` to `287` of the pressure array of field `5`. -/
def dataChunk05_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 8)

/-- Rows `288` to `319` of the pressure array of field `5`. -/
def dataChunk05_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 5) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `5`. -/
def dataChunks05 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk05_0_0, dataChunk05_0_1, dataChunk05_0_2, dataChunk05_0_3, dataChunk05_0_4,
    dataChunk05_0_5, dataChunk05_0_6, dataChunk05_0_7, dataChunk05_0_8, dataChunk05_0_9]
    (cond (Nat.beq A 2)
    [dataChunk05_2_0, dataChunk05_2_1, dataChunk05_2_2, dataChunk05_2_3, dataChunk05_2_4,
    dataChunk05_2_5, dataChunk05_2_6, dataChunk05_2_7, dataChunk05_2_8, dataChunk05_2_9]
    [dataChunk05_p_0, dataChunk05_p_1, dataChunk05_p_2, dataChunk05_p_3, dataChunk05_p_4,
    dataChunk05_p_5, dataChunk05_p_6, dataChunk05_p_7, dataChunk05_p_8, dataChunk05_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
