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
# Data rows of the November odd inverse fields `15` to `17`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`15` to `17` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`15` to `17`).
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

/-- Rows `0` to `31` of the radial array of field `15`. -/
def dataChunk15_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 0)

/-- Rows `32` to `63` of the radial array of field `15`. -/
def dataChunk15_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 1)

/-- Rows `64` to `95` of the radial array of field `15`. -/
def dataChunk15_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 2)

/-- Rows `96` to `127` of the radial array of field `15`. -/
def dataChunk15_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 3)

/-- Rows `128` to `159` of the radial array of field `15`. -/
def dataChunk15_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 4)

/-- Rows `160` to `191` of the radial array of field `15`. -/
def dataChunk15_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 5)

/-- Rows `192` to `223` of the radial array of field `15`. -/
def dataChunk15_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 6)

/-- Rows `224` to `255` of the radial array of field `15`. -/
def dataChunk15_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 7)

/-- Rows `256` to `287` of the radial array of field `15`. -/
def dataChunk15_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 8)

/-- Rows `288` to `319` of the radial array of field `15`. -/
def dataChunk15_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 0 9)

/-- Rows `0` to `31` of the swirl array of field `15`. -/
def dataChunk15_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 0)

/-- Rows `32` to `63` of the swirl array of field `15`. -/
def dataChunk15_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 1)

/-- Rows `64` to `95` of the swirl array of field `15`. -/
def dataChunk15_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 2)

/-- Rows `96` to `127` of the swirl array of field `15`. -/
def dataChunk15_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 3)

/-- Rows `128` to `159` of the swirl array of field `15`. -/
def dataChunk15_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 4)

/-- Rows `160` to `191` of the swirl array of field `15`. -/
def dataChunk15_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 5)

/-- Rows `192` to `223` of the swirl array of field `15`. -/
def dataChunk15_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 6)

/-- Rows `224` to `255` of the swirl array of field `15`. -/
def dataChunk15_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 7)

/-- Rows `256` to `287` of the swirl array of field `15`. -/
def dataChunk15_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 8)

/-- Rows `288` to `319` of the swirl array of field `15`. -/
def dataChunk15_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 15) 2 9)

/-- Rows `0` to `31` of the pressure array of field `15`. -/
def dataChunk15_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 0)

/-- Rows `32` to `63` of the pressure array of field `15`. -/
def dataChunk15_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 1)

/-- Rows `64` to `95` of the pressure array of field `15`. -/
def dataChunk15_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 2)

/-- Rows `96` to `127` of the pressure array of field `15`. -/
def dataChunk15_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 3)

/-- Rows `128` to `159` of the pressure array of field `15`. -/
def dataChunk15_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 4)

/-- Rows `160` to `191` of the pressure array of field `15`. -/
def dataChunk15_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 5)

/-- Rows `192` to `223` of the pressure array of field `15`. -/
def dataChunk15_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 6)

/-- Rows `224` to `255` of the pressure array of field `15`. -/
def dataChunk15_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 7)

/-- Rows `256` to `287` of the pressure array of field `15`. -/
def dataChunk15_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 8)

/-- Rows `288` to `319` of the pressure array of field `15`. -/
def dataChunk15_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 15) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `15`. -/
def dataChunks15 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk15_0_0, dataChunk15_0_1, dataChunk15_0_2, dataChunk15_0_3, dataChunk15_0_4,
    dataChunk15_0_5, dataChunk15_0_6, dataChunk15_0_7, dataChunk15_0_8, dataChunk15_0_9]
    (cond (Nat.beq A 2)
    [dataChunk15_2_0, dataChunk15_2_1, dataChunk15_2_2, dataChunk15_2_3, dataChunk15_2_4,
    dataChunk15_2_5, dataChunk15_2_6, dataChunk15_2_7, dataChunk15_2_8, dataChunk15_2_9]
    [dataChunk15_p_0, dataChunk15_p_1, dataChunk15_p_2, dataChunk15_p_3, dataChunk15_p_4,
    dataChunk15_p_5, dataChunk15_p_6, dataChunk15_p_7, dataChunk15_p_8, dataChunk15_p_9])

/-- Rows `0` to `31` of the radial array of field `16`. -/
def dataChunk16_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 0)

/-- Rows `32` to `63` of the radial array of field `16`. -/
def dataChunk16_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 1)

/-- Rows `64` to `95` of the radial array of field `16`. -/
def dataChunk16_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 2)

/-- Rows `96` to `127` of the radial array of field `16`. -/
def dataChunk16_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 3)

/-- Rows `128` to `159` of the radial array of field `16`. -/
def dataChunk16_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 4)

/-- Rows `160` to `191` of the radial array of field `16`. -/
def dataChunk16_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 5)

/-- Rows `192` to `223` of the radial array of field `16`. -/
def dataChunk16_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 6)

/-- Rows `224` to `255` of the radial array of field `16`. -/
def dataChunk16_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 7)

/-- Rows `256` to `287` of the radial array of field `16`. -/
def dataChunk16_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 8)

/-- Rows `288` to `319` of the radial array of field `16`. -/
def dataChunk16_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 0 9)

/-- Rows `0` to `31` of the swirl array of field `16`. -/
def dataChunk16_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 0)

/-- Rows `32` to `63` of the swirl array of field `16`. -/
def dataChunk16_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 1)

/-- Rows `64` to `95` of the swirl array of field `16`. -/
def dataChunk16_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 2)

/-- Rows `96` to `127` of the swirl array of field `16`. -/
def dataChunk16_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 3)

/-- Rows `128` to `159` of the swirl array of field `16`. -/
def dataChunk16_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 4)

/-- Rows `160` to `191` of the swirl array of field `16`. -/
def dataChunk16_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 5)

/-- Rows `192` to `223` of the swirl array of field `16`. -/
def dataChunk16_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 6)

/-- Rows `224` to `255` of the swirl array of field `16`. -/
def dataChunk16_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 7)

/-- Rows `256` to `287` of the swirl array of field `16`. -/
def dataChunk16_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 8)

/-- Rows `288` to `319` of the swirl array of field `16`. -/
def dataChunk16_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 16) 2 9)

/-- Rows `0` to `31` of the pressure array of field `16`. -/
def dataChunk16_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 0)

/-- Rows `32` to `63` of the pressure array of field `16`. -/
def dataChunk16_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 1)

/-- Rows `64` to `95` of the pressure array of field `16`. -/
def dataChunk16_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 2)

/-- Rows `96` to `127` of the pressure array of field `16`. -/
def dataChunk16_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 3)

/-- Rows `128` to `159` of the pressure array of field `16`. -/
def dataChunk16_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 4)

/-- Rows `160` to `191` of the pressure array of field `16`. -/
def dataChunk16_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 5)

/-- Rows `192` to `223` of the pressure array of field `16`. -/
def dataChunk16_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 6)

/-- Rows `224` to `255` of the pressure array of field `16`. -/
def dataChunk16_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 7)

/-- Rows `256` to `287` of the pressure array of field `16`. -/
def dataChunk16_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 8)

/-- Rows `288` to `319` of the pressure array of field `16`. -/
def dataChunk16_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 16) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `16`. -/
def dataChunks16 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk16_0_0, dataChunk16_0_1, dataChunk16_0_2, dataChunk16_0_3, dataChunk16_0_4,
    dataChunk16_0_5, dataChunk16_0_6, dataChunk16_0_7, dataChunk16_0_8, dataChunk16_0_9]
    (cond (Nat.beq A 2)
    [dataChunk16_2_0, dataChunk16_2_1, dataChunk16_2_2, dataChunk16_2_3, dataChunk16_2_4,
    dataChunk16_2_5, dataChunk16_2_6, dataChunk16_2_7, dataChunk16_2_8, dataChunk16_2_9]
    [dataChunk16_p_0, dataChunk16_p_1, dataChunk16_p_2, dataChunk16_p_3, dataChunk16_p_4,
    dataChunk16_p_5, dataChunk16_p_6, dataChunk16_p_7, dataChunk16_p_8, dataChunk16_p_9])

/-- Rows `0` to `31` of the radial array of field `17`. -/
def dataChunk17_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 0)

/-- Rows `32` to `63` of the radial array of field `17`. -/
def dataChunk17_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 1)

/-- Rows `64` to `95` of the radial array of field `17`. -/
def dataChunk17_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 2)

/-- Rows `96` to `127` of the radial array of field `17`. -/
def dataChunk17_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 3)

/-- Rows `128` to `159` of the radial array of field `17`. -/
def dataChunk17_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 4)

/-- Rows `160` to `191` of the radial array of field `17`. -/
def dataChunk17_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 5)

/-- Rows `192` to `223` of the radial array of field `17`. -/
def dataChunk17_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 6)

/-- Rows `224` to `255` of the radial array of field `17`. -/
def dataChunk17_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 7)

/-- Rows `256` to `287` of the radial array of field `17`. -/
def dataChunk17_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 8)

/-- Rows `288` to `319` of the radial array of field `17`. -/
def dataChunk17_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 0 9)

/-- Rows `0` to `31` of the swirl array of field `17`. -/
def dataChunk17_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 0)

/-- Rows `32` to `63` of the swirl array of field `17`. -/
def dataChunk17_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 1)

/-- Rows `64` to `95` of the swirl array of field `17`. -/
def dataChunk17_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 2)

/-- Rows `96` to `127` of the swirl array of field `17`. -/
def dataChunk17_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 3)

/-- Rows `128` to `159` of the swirl array of field `17`. -/
def dataChunk17_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 4)

/-- Rows `160` to `191` of the swirl array of field `17`. -/
def dataChunk17_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 5)

/-- Rows `192` to `223` of the swirl array of field `17`. -/
def dataChunk17_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 6)

/-- Rows `224` to `255` of the swirl array of field `17`. -/
def dataChunk17_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 7)

/-- Rows `256` to `287` of the swirl array of field `17`. -/
def dataChunk17_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 8)

/-- Rows `288` to `319` of the swirl array of field `17`. -/
def dataChunk17_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 17) 2 9)

/-- Rows `0` to `31` of the pressure array of field `17`. -/
def dataChunk17_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 0)

/-- Rows `32` to `63` of the pressure array of field `17`. -/
def dataChunk17_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 1)

/-- Rows `64` to `95` of the pressure array of field `17`. -/
def dataChunk17_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 2)

/-- Rows `96` to `127` of the pressure array of field `17`. -/
def dataChunk17_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 3)

/-- Rows `128` to `159` of the pressure array of field `17`. -/
def dataChunk17_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 4)

/-- Rows `160` to `191` of the pressure array of field `17`. -/
def dataChunk17_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 5)

/-- Rows `192` to `223` of the pressure array of field `17`. -/
def dataChunk17_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 6)

/-- Rows `224` to `255` of the pressure array of field `17`. -/
def dataChunk17_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 7)

/-- Rows `256` to `287` of the pressure array of field `17`. -/
def dataChunk17_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 8)

/-- Rows `288` to `319` of the pressure array of field `17`. -/
def dataChunk17_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 17) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `17`. -/
def dataChunks17 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk17_0_0, dataChunk17_0_1, dataChunk17_0_2, dataChunk17_0_3, dataChunk17_0_4,
    dataChunk17_0_5, dataChunk17_0_6, dataChunk17_0_7, dataChunk17_0_8, dataChunk17_0_9]
    (cond (Nat.beq A 2)
    [dataChunk17_2_0, dataChunk17_2_1, dataChunk17_2_2, dataChunk17_2_3, dataChunk17_2_4,
    dataChunk17_2_5, dataChunk17_2_6, dataChunk17_2_7, dataChunk17_2_8, dataChunk17_2_9]
    [dataChunk17_p_0, dataChunk17_p_1, dataChunk17_p_2, dataChunk17_p_3, dataChunk17_p_4,
    dataChunk17_p_5, dataChunk17_p_6, dataChunk17_p_7, dataChunk17_p_8, dataChunk17_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
