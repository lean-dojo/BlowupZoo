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
# Data rows of the November odd inverse fields `9` to `11`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`9` to `11` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`9` to `11`).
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

/-- Rows `0` to `31` of the radial array of field `9`. -/
def dataChunk09_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 0)

/-- Rows `32` to `63` of the radial array of field `9`. -/
def dataChunk09_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 1)

/-- Rows `64` to `95` of the radial array of field `9`. -/
def dataChunk09_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 2)

/-- Rows `96` to `127` of the radial array of field `9`. -/
def dataChunk09_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 3)

/-- Rows `128` to `159` of the radial array of field `9`. -/
def dataChunk09_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 4)

/-- Rows `160` to `191` of the radial array of field `9`. -/
def dataChunk09_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 5)

/-- Rows `192` to `223` of the radial array of field `9`. -/
def dataChunk09_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 6)

/-- Rows `224` to `255` of the radial array of field `9`. -/
def dataChunk09_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 7)

/-- Rows `256` to `287` of the radial array of field `9`. -/
def dataChunk09_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 8)

/-- Rows `288` to `319` of the radial array of field `9`. -/
def dataChunk09_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 0 9)

/-- Rows `0` to `31` of the swirl array of field `9`. -/
def dataChunk09_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 0)

/-- Rows `32` to `63` of the swirl array of field `9`. -/
def dataChunk09_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 1)

/-- Rows `64` to `95` of the swirl array of field `9`. -/
def dataChunk09_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 2)

/-- Rows `96` to `127` of the swirl array of field `9`. -/
def dataChunk09_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 3)

/-- Rows `128` to `159` of the swirl array of field `9`. -/
def dataChunk09_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 4)

/-- Rows `160` to `191` of the swirl array of field `9`. -/
def dataChunk09_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 5)

/-- Rows `192` to `223` of the swirl array of field `9`. -/
def dataChunk09_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 6)

/-- Rows `224` to `255` of the swirl array of field `9`. -/
def dataChunk09_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 7)

/-- Rows `256` to `287` of the swirl array of field `9`. -/
def dataChunk09_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 8)

/-- Rows `288` to `319` of the swirl array of field `9`. -/
def dataChunk09_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 9) 2 9)

/-- Rows `0` to `31` of the pressure array of field `9`. -/
def dataChunk09_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 0)

/-- Rows `32` to `63` of the pressure array of field `9`. -/
def dataChunk09_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 1)

/-- Rows `64` to `95` of the pressure array of field `9`. -/
def dataChunk09_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 2)

/-- Rows `96` to `127` of the pressure array of field `9`. -/
def dataChunk09_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 3)

/-- Rows `128` to `159` of the pressure array of field `9`. -/
def dataChunk09_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 4)

/-- Rows `160` to `191` of the pressure array of field `9`. -/
def dataChunk09_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 5)

/-- Rows `192` to `223` of the pressure array of field `9`. -/
def dataChunk09_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 6)

/-- Rows `224` to `255` of the pressure array of field `9`. -/
def dataChunk09_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 7)

/-- Rows `256` to `287` of the pressure array of field `9`. -/
def dataChunk09_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 8)

/-- Rows `288` to `319` of the pressure array of field `9`. -/
def dataChunk09_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 9) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `9`. -/
def dataChunks09 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk09_0_0, dataChunk09_0_1, dataChunk09_0_2, dataChunk09_0_3, dataChunk09_0_4,
    dataChunk09_0_5, dataChunk09_0_6, dataChunk09_0_7, dataChunk09_0_8, dataChunk09_0_9]
    (cond (Nat.beq A 2)
    [dataChunk09_2_0, dataChunk09_2_1, dataChunk09_2_2, dataChunk09_2_3, dataChunk09_2_4,
    dataChunk09_2_5, dataChunk09_2_6, dataChunk09_2_7, dataChunk09_2_8, dataChunk09_2_9]
    [dataChunk09_p_0, dataChunk09_p_1, dataChunk09_p_2, dataChunk09_p_3, dataChunk09_p_4,
    dataChunk09_p_5, dataChunk09_p_6, dataChunk09_p_7, dataChunk09_p_8, dataChunk09_p_9])

/-- Rows `0` to `31` of the radial array of field `10`. -/
def dataChunk10_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 0)

/-- Rows `32` to `63` of the radial array of field `10`. -/
def dataChunk10_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 1)

/-- Rows `64` to `95` of the radial array of field `10`. -/
def dataChunk10_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 2)

/-- Rows `96` to `127` of the radial array of field `10`. -/
def dataChunk10_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 3)

/-- Rows `128` to `159` of the radial array of field `10`. -/
def dataChunk10_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 4)

/-- Rows `160` to `191` of the radial array of field `10`. -/
def dataChunk10_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 5)

/-- Rows `192` to `223` of the radial array of field `10`. -/
def dataChunk10_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 6)

/-- Rows `224` to `255` of the radial array of field `10`. -/
def dataChunk10_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 7)

/-- Rows `256` to `287` of the radial array of field `10`. -/
def dataChunk10_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 8)

/-- Rows `288` to `319` of the radial array of field `10`. -/
def dataChunk10_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 0 9)

/-- Rows `0` to `31` of the swirl array of field `10`. -/
def dataChunk10_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 0)

/-- Rows `32` to `63` of the swirl array of field `10`. -/
def dataChunk10_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 1)

/-- Rows `64` to `95` of the swirl array of field `10`. -/
def dataChunk10_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 2)

/-- Rows `96` to `127` of the swirl array of field `10`. -/
def dataChunk10_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 3)

/-- Rows `128` to `159` of the swirl array of field `10`. -/
def dataChunk10_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 4)

/-- Rows `160` to `191` of the swirl array of field `10`. -/
def dataChunk10_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 5)

/-- Rows `192` to `223` of the swirl array of field `10`. -/
def dataChunk10_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 6)

/-- Rows `224` to `255` of the swirl array of field `10`. -/
def dataChunk10_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 7)

/-- Rows `256` to `287` of the swirl array of field `10`. -/
def dataChunk10_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 8)

/-- Rows `288` to `319` of the swirl array of field `10`. -/
def dataChunk10_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 10) 2 9)

/-- Rows `0` to `31` of the pressure array of field `10`. -/
def dataChunk10_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 0)

/-- Rows `32` to `63` of the pressure array of field `10`. -/
def dataChunk10_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 1)

/-- Rows `64` to `95` of the pressure array of field `10`. -/
def dataChunk10_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 2)

/-- Rows `96` to `127` of the pressure array of field `10`. -/
def dataChunk10_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 3)

/-- Rows `128` to `159` of the pressure array of field `10`. -/
def dataChunk10_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 4)

/-- Rows `160` to `191` of the pressure array of field `10`. -/
def dataChunk10_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 5)

/-- Rows `192` to `223` of the pressure array of field `10`. -/
def dataChunk10_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 6)

/-- Rows `224` to `255` of the pressure array of field `10`. -/
def dataChunk10_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 7)

/-- Rows `256` to `287` of the pressure array of field `10`. -/
def dataChunk10_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 8)

/-- Rows `288` to `319` of the pressure array of field `10`. -/
def dataChunk10_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 10) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `10`. -/
def dataChunks10 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk10_0_0, dataChunk10_0_1, dataChunk10_0_2, dataChunk10_0_3, dataChunk10_0_4,
    dataChunk10_0_5, dataChunk10_0_6, dataChunk10_0_7, dataChunk10_0_8, dataChunk10_0_9]
    (cond (Nat.beq A 2)
    [dataChunk10_2_0, dataChunk10_2_1, dataChunk10_2_2, dataChunk10_2_3, dataChunk10_2_4,
    dataChunk10_2_5, dataChunk10_2_6, dataChunk10_2_7, dataChunk10_2_8, dataChunk10_2_9]
    [dataChunk10_p_0, dataChunk10_p_1, dataChunk10_p_2, dataChunk10_p_3, dataChunk10_p_4,
    dataChunk10_p_5, dataChunk10_p_6, dataChunk10_p_7, dataChunk10_p_8, dataChunk10_p_9])

/-- Rows `0` to `31` of the radial array of field `11`. -/
def dataChunk11_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 0)

/-- Rows `32` to `63` of the radial array of field `11`. -/
def dataChunk11_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 1)

/-- Rows `64` to `95` of the radial array of field `11`. -/
def dataChunk11_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 2)

/-- Rows `96` to `127` of the radial array of field `11`. -/
def dataChunk11_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 3)

/-- Rows `128` to `159` of the radial array of field `11`. -/
def dataChunk11_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 4)

/-- Rows `160` to `191` of the radial array of field `11`. -/
def dataChunk11_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 5)

/-- Rows `192` to `223` of the radial array of field `11`. -/
def dataChunk11_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 6)

/-- Rows `224` to `255` of the radial array of field `11`. -/
def dataChunk11_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 7)

/-- Rows `256` to `287` of the radial array of field `11`. -/
def dataChunk11_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 8)

/-- Rows `288` to `319` of the radial array of field `11`. -/
def dataChunk11_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 0 9)

/-- Rows `0` to `31` of the swirl array of field `11`. -/
def dataChunk11_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 0)

/-- Rows `32` to `63` of the swirl array of field `11`. -/
def dataChunk11_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 1)

/-- Rows `64` to `95` of the swirl array of field `11`. -/
def dataChunk11_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 2)

/-- Rows `96` to `127` of the swirl array of field `11`. -/
def dataChunk11_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 3)

/-- Rows `128` to `159` of the swirl array of field `11`. -/
def dataChunk11_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 4)

/-- Rows `160` to `191` of the swirl array of field `11`. -/
def dataChunk11_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 5)

/-- Rows `192` to `223` of the swirl array of field `11`. -/
def dataChunk11_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 6)

/-- Rows `224` to `255` of the swirl array of field `11`. -/
def dataChunk11_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 7)

/-- Rows `256` to `287` of the swirl array of field `11`. -/
def dataChunk11_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 8)

/-- Rows `288` to `319` of the swirl array of field `11`. -/
def dataChunk11_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 11) 2 9)

/-- Rows `0` to `31` of the pressure array of field `11`. -/
def dataChunk11_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 0)

/-- Rows `32` to `63` of the pressure array of field `11`. -/
def dataChunk11_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 1)

/-- Rows `64` to `95` of the pressure array of field `11`. -/
def dataChunk11_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 2)

/-- Rows `96` to `127` of the pressure array of field `11`. -/
def dataChunk11_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 3)

/-- Rows `128` to `159` of the pressure array of field `11`. -/
def dataChunk11_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 4)

/-- Rows `160` to `191` of the pressure array of field `11`. -/
def dataChunk11_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 5)

/-- Rows `192` to `223` of the pressure array of field `11`. -/
def dataChunk11_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 6)

/-- Rows `224` to `255` of the pressure array of field `11`. -/
def dataChunk11_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 7)

/-- Rows `256` to `287` of the pressure array of field `11`. -/
def dataChunk11_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 8)

/-- Rows `288` to `319` of the pressure array of field `11`. -/
def dataChunk11_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 11) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `11`. -/
def dataChunks11 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk11_0_0, dataChunk11_0_1, dataChunk11_0_2, dataChunk11_0_3, dataChunk11_0_4,
    dataChunk11_0_5, dataChunk11_0_6, dataChunk11_0_7, dataChunk11_0_8, dataChunk11_0_9]
    (cond (Nat.beq A 2)
    [dataChunk11_2_0, dataChunk11_2_1, dataChunk11_2_2, dataChunk11_2_3, dataChunk11_2_4,
    dataChunk11_2_5, dataChunk11_2_6, dataChunk11_2_7, dataChunk11_2_8, dataChunk11_2_9]
    [dataChunk11_p_0, dataChunk11_p_1, dataChunk11_p_2, dataChunk11_p_3, dataChunk11_p_4,
    dataChunk11_p_5, dataChunk11_p_6, dataChunk11_p_7, dataChunk11_p_8, dataChunk11_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
