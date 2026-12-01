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
# Data rows of the November odd inverse fields `21` to `23`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`21` to `23` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`21` to `23`).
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

/-- Rows `0` to `31` of the radial array of field `21`. -/
def dataChunk21_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 0)

/-- Rows `32` to `63` of the radial array of field `21`. -/
def dataChunk21_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 1)

/-- Rows `64` to `95` of the radial array of field `21`. -/
def dataChunk21_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 2)

/-- Rows `96` to `127` of the radial array of field `21`. -/
def dataChunk21_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 3)

/-- Rows `128` to `159` of the radial array of field `21`. -/
def dataChunk21_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 4)

/-- Rows `160` to `191` of the radial array of field `21`. -/
def dataChunk21_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 5)

/-- Rows `192` to `223` of the radial array of field `21`. -/
def dataChunk21_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 6)

/-- Rows `224` to `255` of the radial array of field `21`. -/
def dataChunk21_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 7)

/-- Rows `256` to `287` of the radial array of field `21`. -/
def dataChunk21_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 8)

/-- Rows `288` to `319` of the radial array of field `21`. -/
def dataChunk21_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 0 9)

/-- Rows `0` to `31` of the swirl array of field `21`. -/
def dataChunk21_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 0)

/-- Rows `32` to `63` of the swirl array of field `21`. -/
def dataChunk21_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 1)

/-- Rows `64` to `95` of the swirl array of field `21`. -/
def dataChunk21_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 2)

/-- Rows `96` to `127` of the swirl array of field `21`. -/
def dataChunk21_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 3)

/-- Rows `128` to `159` of the swirl array of field `21`. -/
def dataChunk21_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 4)

/-- Rows `160` to `191` of the swirl array of field `21`. -/
def dataChunk21_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 5)

/-- Rows `192` to `223` of the swirl array of field `21`. -/
def dataChunk21_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 6)

/-- Rows `224` to `255` of the swirl array of field `21`. -/
def dataChunk21_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 7)

/-- Rows `256` to `287` of the swirl array of field `21`. -/
def dataChunk21_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 8)

/-- Rows `288` to `319` of the swirl array of field `21`. -/
def dataChunk21_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 21) 2 9)

/-- Rows `0` to `31` of the pressure array of field `21`. -/
def dataChunk21_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 0)

/-- Rows `32` to `63` of the pressure array of field `21`. -/
def dataChunk21_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 1)

/-- Rows `64` to `95` of the pressure array of field `21`. -/
def dataChunk21_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 2)

/-- Rows `96` to `127` of the pressure array of field `21`. -/
def dataChunk21_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 3)

/-- Rows `128` to `159` of the pressure array of field `21`. -/
def dataChunk21_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 4)

/-- Rows `160` to `191` of the pressure array of field `21`. -/
def dataChunk21_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 5)

/-- Rows `192` to `223` of the pressure array of field `21`. -/
def dataChunk21_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 6)

/-- Rows `224` to `255` of the pressure array of field `21`. -/
def dataChunk21_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 7)

/-- Rows `256` to `287` of the pressure array of field `21`. -/
def dataChunk21_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 8)

/-- Rows `288` to `319` of the pressure array of field `21`. -/
def dataChunk21_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 21) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `21`. -/
def dataChunks21 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk21_0_0, dataChunk21_0_1, dataChunk21_0_2, dataChunk21_0_3, dataChunk21_0_4,
    dataChunk21_0_5, dataChunk21_0_6, dataChunk21_0_7, dataChunk21_0_8, dataChunk21_0_9]
    (cond (Nat.beq A 2)
    [dataChunk21_2_0, dataChunk21_2_1, dataChunk21_2_2, dataChunk21_2_3, dataChunk21_2_4,
    dataChunk21_2_5, dataChunk21_2_6, dataChunk21_2_7, dataChunk21_2_8, dataChunk21_2_9]
    [dataChunk21_p_0, dataChunk21_p_1, dataChunk21_p_2, dataChunk21_p_3, dataChunk21_p_4,
    dataChunk21_p_5, dataChunk21_p_6, dataChunk21_p_7, dataChunk21_p_8, dataChunk21_p_9])

/-- Rows `0` to `31` of the radial array of field `22`. -/
def dataChunk22_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 0)

/-- Rows `32` to `63` of the radial array of field `22`. -/
def dataChunk22_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 1)

/-- Rows `64` to `95` of the radial array of field `22`. -/
def dataChunk22_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 2)

/-- Rows `96` to `127` of the radial array of field `22`. -/
def dataChunk22_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 3)

/-- Rows `128` to `159` of the radial array of field `22`. -/
def dataChunk22_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 4)

/-- Rows `160` to `191` of the radial array of field `22`. -/
def dataChunk22_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 5)

/-- Rows `192` to `223` of the radial array of field `22`. -/
def dataChunk22_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 6)

/-- Rows `224` to `255` of the radial array of field `22`. -/
def dataChunk22_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 7)

/-- Rows `256` to `287` of the radial array of field `22`. -/
def dataChunk22_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 8)

/-- Rows `288` to `319` of the radial array of field `22`. -/
def dataChunk22_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 0 9)

/-- Rows `0` to `31` of the swirl array of field `22`. -/
def dataChunk22_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 0)

/-- Rows `32` to `63` of the swirl array of field `22`. -/
def dataChunk22_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 1)

/-- Rows `64` to `95` of the swirl array of field `22`. -/
def dataChunk22_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 2)

/-- Rows `96` to `127` of the swirl array of field `22`. -/
def dataChunk22_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 3)

/-- Rows `128` to `159` of the swirl array of field `22`. -/
def dataChunk22_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 4)

/-- Rows `160` to `191` of the swirl array of field `22`. -/
def dataChunk22_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 5)

/-- Rows `192` to `223` of the swirl array of field `22`. -/
def dataChunk22_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 6)

/-- Rows `224` to `255` of the swirl array of field `22`. -/
def dataChunk22_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 7)

/-- Rows `256` to `287` of the swirl array of field `22`. -/
def dataChunk22_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 8)

/-- Rows `288` to `319` of the swirl array of field `22`. -/
def dataChunk22_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 22) 2 9)

/-- Rows `0` to `31` of the pressure array of field `22`. -/
def dataChunk22_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 0)

/-- Rows `32` to `63` of the pressure array of field `22`. -/
def dataChunk22_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 1)

/-- Rows `64` to `95` of the pressure array of field `22`. -/
def dataChunk22_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 2)

/-- Rows `96` to `127` of the pressure array of field `22`. -/
def dataChunk22_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 3)

/-- Rows `128` to `159` of the pressure array of field `22`. -/
def dataChunk22_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 4)

/-- Rows `160` to `191` of the pressure array of field `22`. -/
def dataChunk22_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 5)

/-- Rows `192` to `223` of the pressure array of field `22`. -/
def dataChunk22_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 6)

/-- Rows `224` to `255` of the pressure array of field `22`. -/
def dataChunk22_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 7)

/-- Rows `256` to `287` of the pressure array of field `22`. -/
def dataChunk22_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 8)

/-- Rows `288` to `319` of the pressure array of field `22`. -/
def dataChunk22_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 22) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `22`. -/
def dataChunks22 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk22_0_0, dataChunk22_0_1, dataChunk22_0_2, dataChunk22_0_3, dataChunk22_0_4,
    dataChunk22_0_5, dataChunk22_0_6, dataChunk22_0_7, dataChunk22_0_8, dataChunk22_0_9]
    (cond (Nat.beq A 2)
    [dataChunk22_2_0, dataChunk22_2_1, dataChunk22_2_2, dataChunk22_2_3, dataChunk22_2_4,
    dataChunk22_2_5, dataChunk22_2_6, dataChunk22_2_7, dataChunk22_2_8, dataChunk22_2_9]
    [dataChunk22_p_0, dataChunk22_p_1, dataChunk22_p_2, dataChunk22_p_3, dataChunk22_p_4,
    dataChunk22_p_5, dataChunk22_p_6, dataChunk22_p_7, dataChunk22_p_8, dataChunk22_p_9])

/-- Rows `0` to `31` of the radial array of field `23`. -/
def dataChunk23_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 0)

/-- Rows `32` to `63` of the radial array of field `23`. -/
def dataChunk23_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 1)

/-- Rows `64` to `95` of the radial array of field `23`. -/
def dataChunk23_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 2)

/-- Rows `96` to `127` of the radial array of field `23`. -/
def dataChunk23_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 3)

/-- Rows `128` to `159` of the radial array of field `23`. -/
def dataChunk23_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 4)

/-- Rows `160` to `191` of the radial array of field `23`. -/
def dataChunk23_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 5)

/-- Rows `192` to `223` of the radial array of field `23`. -/
def dataChunk23_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 6)

/-- Rows `224` to `255` of the radial array of field `23`. -/
def dataChunk23_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 7)

/-- Rows `256` to `287` of the radial array of field `23`. -/
def dataChunk23_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 8)

/-- Rows `288` to `319` of the radial array of field `23`. -/
def dataChunk23_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 0 9)

/-- Rows `0` to `31` of the swirl array of field `23`. -/
def dataChunk23_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 0)

/-- Rows `32` to `63` of the swirl array of field `23`. -/
def dataChunk23_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 1)

/-- Rows `64` to `95` of the swirl array of field `23`. -/
def dataChunk23_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 2)

/-- Rows `96` to `127` of the swirl array of field `23`. -/
def dataChunk23_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 3)

/-- Rows `128` to `159` of the swirl array of field `23`. -/
def dataChunk23_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 4)

/-- Rows `160` to `191` of the swirl array of field `23`. -/
def dataChunk23_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 5)

/-- Rows `192` to `223` of the swirl array of field `23`. -/
def dataChunk23_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 6)

/-- Rows `224` to `255` of the swirl array of field `23`. -/
def dataChunk23_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 7)

/-- Rows `256` to `287` of the swirl array of field `23`. -/
def dataChunk23_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 8)

/-- Rows `288` to `319` of the swirl array of field `23`. -/
def dataChunk23_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 23) 2 9)

/-- Rows `0` to `31` of the pressure array of field `23`. -/
def dataChunk23_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 0)

/-- Rows `32` to `63` of the pressure array of field `23`. -/
def dataChunk23_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 1)

/-- Rows `64` to `95` of the pressure array of field `23`. -/
def dataChunk23_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 2)

/-- Rows `96` to `127` of the pressure array of field `23`. -/
def dataChunk23_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 3)

/-- Rows `128` to `159` of the pressure array of field `23`. -/
def dataChunk23_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 4)

/-- Rows `160` to `191` of the pressure array of field `23`. -/
def dataChunk23_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 5)

/-- Rows `192` to `223` of the pressure array of field `23`. -/
def dataChunk23_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 6)

/-- Rows `224` to `255` of the pressure array of field `23`. -/
def dataChunk23_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 7)

/-- Rows `256` to `287` of the pressure array of field `23`. -/
def dataChunk23_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 8)

/-- Rows `288` to `319` of the pressure array of field `23`. -/
def dataChunk23_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 23) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `23`. -/
def dataChunks23 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk23_0_0, dataChunk23_0_1, dataChunk23_0_2, dataChunk23_0_3, dataChunk23_0_4,
    dataChunk23_0_5, dataChunk23_0_6, dataChunk23_0_7, dataChunk23_0_8, dataChunk23_0_9]
    (cond (Nat.beq A 2)
    [dataChunk23_2_0, dataChunk23_2_1, dataChunk23_2_2, dataChunk23_2_3, dataChunk23_2_4,
    dataChunk23_2_5, dataChunk23_2_6, dataChunk23_2_7, dataChunk23_2_8, dataChunk23_2_9]
    [dataChunk23_p_0, dataChunk23_p_1, dataChunk23_p_2, dataChunk23_p_3, dataChunk23_p_4,
    dataChunk23_p_5, dataChunk23_p_6, dataChunk23_p_7, dataChunk23_p_8, dataChunk23_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
