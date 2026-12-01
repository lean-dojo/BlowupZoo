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
# Data rows of the November odd inverse fields `18` to `20`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`18` to `20` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`18` to `20`).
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

/-- Rows `0` to `31` of the radial array of field `18`. -/
def dataChunk18_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 0)

/-- Rows `32` to `63` of the radial array of field `18`. -/
def dataChunk18_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 1)

/-- Rows `64` to `95` of the radial array of field `18`. -/
def dataChunk18_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 2)

/-- Rows `96` to `127` of the radial array of field `18`. -/
def dataChunk18_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 3)

/-- Rows `128` to `159` of the radial array of field `18`. -/
def dataChunk18_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 4)

/-- Rows `160` to `191` of the radial array of field `18`. -/
def dataChunk18_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 5)

/-- Rows `192` to `223` of the radial array of field `18`. -/
def dataChunk18_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 6)

/-- Rows `224` to `255` of the radial array of field `18`. -/
def dataChunk18_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 7)

/-- Rows `256` to `287` of the radial array of field `18`. -/
def dataChunk18_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 8)

/-- Rows `288` to `319` of the radial array of field `18`. -/
def dataChunk18_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 0 9)

/-- Rows `0` to `31` of the swirl array of field `18`. -/
def dataChunk18_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 0)

/-- Rows `32` to `63` of the swirl array of field `18`. -/
def dataChunk18_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 1)

/-- Rows `64` to `95` of the swirl array of field `18`. -/
def dataChunk18_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 2)

/-- Rows `96` to `127` of the swirl array of field `18`. -/
def dataChunk18_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 3)

/-- Rows `128` to `159` of the swirl array of field `18`. -/
def dataChunk18_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 4)

/-- Rows `160` to `191` of the swirl array of field `18`. -/
def dataChunk18_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 5)

/-- Rows `192` to `223` of the swirl array of field `18`. -/
def dataChunk18_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 6)

/-- Rows `224` to `255` of the swirl array of field `18`. -/
def dataChunk18_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 7)

/-- Rows `256` to `287` of the swirl array of field `18`. -/
def dataChunk18_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 8)

/-- Rows `288` to `319` of the swirl array of field `18`. -/
def dataChunk18_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 18) 2 9)

/-- Rows `0` to `31` of the pressure array of field `18`. -/
def dataChunk18_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 0)

/-- Rows `32` to `63` of the pressure array of field `18`. -/
def dataChunk18_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 1)

/-- Rows `64` to `95` of the pressure array of field `18`. -/
def dataChunk18_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 2)

/-- Rows `96` to `127` of the pressure array of field `18`. -/
def dataChunk18_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 3)

/-- Rows `128` to `159` of the pressure array of field `18`. -/
def dataChunk18_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 4)

/-- Rows `160` to `191` of the pressure array of field `18`. -/
def dataChunk18_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 5)

/-- Rows `192` to `223` of the pressure array of field `18`. -/
def dataChunk18_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 6)

/-- Rows `224` to `255` of the pressure array of field `18`. -/
def dataChunk18_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 7)

/-- Rows `256` to `287` of the pressure array of field `18`. -/
def dataChunk18_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 8)

/-- Rows `288` to `319` of the pressure array of field `18`. -/
def dataChunk18_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 18) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `18`. -/
def dataChunks18 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk18_0_0, dataChunk18_0_1, dataChunk18_0_2, dataChunk18_0_3, dataChunk18_0_4,
    dataChunk18_0_5, dataChunk18_0_6, dataChunk18_0_7, dataChunk18_0_8, dataChunk18_0_9]
    (cond (Nat.beq A 2)
    [dataChunk18_2_0, dataChunk18_2_1, dataChunk18_2_2, dataChunk18_2_3, dataChunk18_2_4,
    dataChunk18_2_5, dataChunk18_2_6, dataChunk18_2_7, dataChunk18_2_8, dataChunk18_2_9]
    [dataChunk18_p_0, dataChunk18_p_1, dataChunk18_p_2, dataChunk18_p_3, dataChunk18_p_4,
    dataChunk18_p_5, dataChunk18_p_6, dataChunk18_p_7, dataChunk18_p_8, dataChunk18_p_9])

/-- Rows `0` to `31` of the radial array of field `19`. -/
def dataChunk19_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 0)

/-- Rows `32` to `63` of the radial array of field `19`. -/
def dataChunk19_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 1)

/-- Rows `64` to `95` of the radial array of field `19`. -/
def dataChunk19_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 2)

/-- Rows `96` to `127` of the radial array of field `19`. -/
def dataChunk19_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 3)

/-- Rows `128` to `159` of the radial array of field `19`. -/
def dataChunk19_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 4)

/-- Rows `160` to `191` of the radial array of field `19`. -/
def dataChunk19_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 5)

/-- Rows `192` to `223` of the radial array of field `19`. -/
def dataChunk19_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 6)

/-- Rows `224` to `255` of the radial array of field `19`. -/
def dataChunk19_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 7)

/-- Rows `256` to `287` of the radial array of field `19`. -/
def dataChunk19_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 8)

/-- Rows `288` to `319` of the radial array of field `19`. -/
def dataChunk19_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 0 9)

/-- Rows `0` to `31` of the swirl array of field `19`. -/
def dataChunk19_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 0)

/-- Rows `32` to `63` of the swirl array of field `19`. -/
def dataChunk19_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 1)

/-- Rows `64` to `95` of the swirl array of field `19`. -/
def dataChunk19_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 2)

/-- Rows `96` to `127` of the swirl array of field `19`. -/
def dataChunk19_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 3)

/-- Rows `128` to `159` of the swirl array of field `19`. -/
def dataChunk19_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 4)

/-- Rows `160` to `191` of the swirl array of field `19`. -/
def dataChunk19_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 5)

/-- Rows `192` to `223` of the swirl array of field `19`. -/
def dataChunk19_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 6)

/-- Rows `224` to `255` of the swirl array of field `19`. -/
def dataChunk19_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 7)

/-- Rows `256` to `287` of the swirl array of field `19`. -/
def dataChunk19_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 8)

/-- Rows `288` to `319` of the swirl array of field `19`. -/
def dataChunk19_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 19) 2 9)

/-- Rows `0` to `31` of the pressure array of field `19`. -/
def dataChunk19_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 0)

/-- Rows `32` to `63` of the pressure array of field `19`. -/
def dataChunk19_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 1)

/-- Rows `64` to `95` of the pressure array of field `19`. -/
def dataChunk19_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 2)

/-- Rows `96` to `127` of the pressure array of field `19`. -/
def dataChunk19_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 3)

/-- Rows `128` to `159` of the pressure array of field `19`. -/
def dataChunk19_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 4)

/-- Rows `160` to `191` of the pressure array of field `19`. -/
def dataChunk19_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 5)

/-- Rows `192` to `223` of the pressure array of field `19`. -/
def dataChunk19_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 6)

/-- Rows `224` to `255` of the pressure array of field `19`. -/
def dataChunk19_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 7)

/-- Rows `256` to `287` of the pressure array of field `19`. -/
def dataChunk19_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 8)

/-- Rows `288` to `319` of the pressure array of field `19`. -/
def dataChunk19_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 19) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `19`. -/
def dataChunks19 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk19_0_0, dataChunk19_0_1, dataChunk19_0_2, dataChunk19_0_3, dataChunk19_0_4,
    dataChunk19_0_5, dataChunk19_0_6, dataChunk19_0_7, dataChunk19_0_8, dataChunk19_0_9]
    (cond (Nat.beq A 2)
    [dataChunk19_2_0, dataChunk19_2_1, dataChunk19_2_2, dataChunk19_2_3, dataChunk19_2_4,
    dataChunk19_2_5, dataChunk19_2_6, dataChunk19_2_7, dataChunk19_2_8, dataChunk19_2_9]
    [dataChunk19_p_0, dataChunk19_p_1, dataChunk19_p_2, dataChunk19_p_3, dataChunk19_p_4,
    dataChunk19_p_5, dataChunk19_p_6, dataChunk19_p_7, dataChunk19_p_8, dataChunk19_p_9])

/-- Rows `0` to `31` of the radial array of field `20`. -/
def dataChunk20_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 0)

/-- Rows `32` to `63` of the radial array of field `20`. -/
def dataChunk20_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 1)

/-- Rows `64` to `95` of the radial array of field `20`. -/
def dataChunk20_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 2)

/-- Rows `96` to `127` of the radial array of field `20`. -/
def dataChunk20_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 3)

/-- Rows `128` to `159` of the radial array of field `20`. -/
def dataChunk20_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 4)

/-- Rows `160` to `191` of the radial array of field `20`. -/
def dataChunk20_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 5)

/-- Rows `192` to `223` of the radial array of field `20`. -/
def dataChunk20_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 6)

/-- Rows `224` to `255` of the radial array of field `20`. -/
def dataChunk20_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 7)

/-- Rows `256` to `287` of the radial array of field `20`. -/
def dataChunk20_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 8)

/-- Rows `288` to `319` of the radial array of field `20`. -/
def dataChunk20_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 0 9)

/-- Rows `0` to `31` of the swirl array of field `20`. -/
def dataChunk20_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 0)

/-- Rows `32` to `63` of the swirl array of field `20`. -/
def dataChunk20_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 1)

/-- Rows `64` to `95` of the swirl array of field `20`. -/
def dataChunk20_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 2)

/-- Rows `96` to `127` of the swirl array of field `20`. -/
def dataChunk20_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 3)

/-- Rows `128` to `159` of the swirl array of field `20`. -/
def dataChunk20_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 4)

/-- Rows `160` to `191` of the swirl array of field `20`. -/
def dataChunk20_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 5)

/-- Rows `192` to `223` of the swirl array of field `20`. -/
def dataChunk20_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 6)

/-- Rows `224` to `255` of the swirl array of field `20`. -/
def dataChunk20_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 7)

/-- Rows `256` to `287` of the swirl array of field `20`. -/
def dataChunk20_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 8)

/-- Rows `288` to `319` of the swirl array of field `20`. -/
def dataChunk20_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 20) 2 9)

/-- Rows `0` to `31` of the pressure array of field `20`. -/
def dataChunk20_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 0)

/-- Rows `32` to `63` of the pressure array of field `20`. -/
def dataChunk20_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 1)

/-- Rows `64` to `95` of the pressure array of field `20`. -/
def dataChunk20_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 2)

/-- Rows `96` to `127` of the pressure array of field `20`. -/
def dataChunk20_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 3)

/-- Rows `128` to `159` of the pressure array of field `20`. -/
def dataChunk20_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 4)

/-- Rows `160` to `191` of the pressure array of field `20`. -/
def dataChunk20_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 5)

/-- Rows `192` to `223` of the pressure array of field `20`. -/
def dataChunk20_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 6)

/-- Rows `224` to `255` of the pressure array of field `20`. -/
def dataChunk20_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 7)

/-- Rows `256` to `287` of the pressure array of field `20`. -/
def dataChunk20_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 8)

/-- Rows `288` to `319` of the pressure array of field `20`. -/
def dataChunk20_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 20) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `20`. -/
def dataChunks20 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk20_0_0, dataChunk20_0_1, dataChunk20_0_2, dataChunk20_0_3, dataChunk20_0_4,
    dataChunk20_0_5, dataChunk20_0_6, dataChunk20_0_7, dataChunk20_0_8, dataChunk20_0_9]
    (cond (Nat.beq A 2)
    [dataChunk20_2_0, dataChunk20_2_1, dataChunk20_2_2, dataChunk20_2_3, dataChunk20_2_4,
    dataChunk20_2_5, dataChunk20_2_6, dataChunk20_2_7, dataChunk20_2_8, dataChunk20_2_9]
    [dataChunk20_p_0, dataChunk20_p_1, dataChunk20_p_2, dataChunk20_p_3, dataChunk20_p_4,
    dataChunk20_p_5, dataChunk20_p_6, dataChunk20_p_7, dataChunk20_p_8, dataChunk20_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
