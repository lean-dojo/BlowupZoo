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
# Data rows of the November odd inverse fields `24` to `24`, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
`24` to `24` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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
  pressure (`A = p`) array of the field `j` (`24` to `24`).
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

/-- Rows `0` to `31` of the radial array of field `24`. -/
def dataChunk24_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 0)

/-- Rows `32` to `63` of the radial array of field `24`. -/
def dataChunk24_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 1)

/-- Rows `64` to `95` of the radial array of field `24`. -/
def dataChunk24_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 2)

/-- Rows `96` to `127` of the radial array of field `24`. -/
def dataChunk24_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 3)

/-- Rows `128` to `159` of the radial array of field `24`. -/
def dataChunk24_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 4)

/-- Rows `160` to `191` of the radial array of field `24`. -/
def dataChunk24_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 5)

/-- Rows `192` to `223` of the radial array of field `24`. -/
def dataChunk24_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 6)

/-- Rows `224` to `255` of the radial array of field `24`. -/
def dataChunk24_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 7)

/-- Rows `256` to `287` of the radial array of field `24`. -/
def dataChunk24_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 8)

/-- Rows `288` to `319` of the radial array of field `24`. -/
def dataChunk24_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 0 9)

/-- Rows `0` to `31` of the swirl array of field `24`. -/
def dataChunk24_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 0)

/-- Rows `32` to `63` of the swirl array of field `24`. -/
def dataChunk24_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 1)

/-- Rows `64` to `95` of the swirl array of field `24`. -/
def dataChunk24_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 2)

/-- Rows `96` to `127` of the swirl array of field `24`. -/
def dataChunk24_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 3)

/-- Rows `128` to `159` of the swirl array of field `24`. -/
def dataChunk24_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 4)

/-- Rows `160` to `191` of the swirl array of field `24`. -/
def dataChunk24_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 5)

/-- Rows `192` to `223` of the swirl array of field `24`. -/
def dataChunk24_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 6)

/-- Rows `224` to `255` of the swirl array of field `24`. -/
def dataChunk24_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 7)

/-- Rows `256` to `287` of the swirl array of field `24`. -/
def dataChunk24_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 8)

/-- Rows `288` to `319` of the swirl array of field `24`. -/
def dataChunk24_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 111 300 150 (Data.InverseOdd.field 24) 2 9)

/-- Rows `0` to `31` of the pressure array of field `24`. -/
def dataChunk24_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 0)

/-- Rows `32` to `63` of the pressure array of field `24`. -/
def dataChunk24_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 1)

/-- Rows `64` to `95` of the pressure array of field `24`. -/
def dataChunk24_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 2)

/-- Rows `96` to `127` of the pressure array of field `24`. -/
def dataChunk24_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 3)

/-- Rows `128` to `159` of the pressure array of field `24`. -/
def dataChunk24_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 4)

/-- Rows `160` to `191` of the pressure array of field `24`. -/
def dataChunk24_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 5)

/-- Rows `192` to `223` of the pressure array of field `24`. -/
def dataChunk24_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 6)

/-- Rows `224` to `255` of the pressure array of field `24`. -/
def dataChunk24_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 7)

/-- Rows `256` to `287` of the pressure array of field `24`. -/
def dataChunk24_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 8)

/-- Rows `288` to `319` of the pressure array of field `24`. -/
def dataChunk24_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 111 150 (Data.InverseOdd.field 24) 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of field `24`. -/
def dataChunks24 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [dataChunk24_0_0, dataChunk24_0_1, dataChunk24_0_2, dataChunk24_0_3, dataChunk24_0_4,
    dataChunk24_0_5, dataChunk24_0_6, dataChunk24_0_7, dataChunk24_0_8, dataChunk24_0_9]
    (cond (Nat.beq A 2)
    [dataChunk24_2_0, dataChunk24_2_1, dataChunk24_2_2, dataChunk24_2_3, dataChunk24_2_4,
    dataChunk24_2_5, dataChunk24_2_6, dataChunk24_2_7, dataChunk24_2_8, dataChunk24_2_9]
    [dataChunk24_p_0, dataChunk24_p_1, dataChunk24_p_2, dataChunk24_p_3, dataChunk24_p_4,
    dataChunk24_p_5, dataChunk24_p_6, dataChunk24_p_7, dataChunk24_p_8, dataChunk24_p_9])

end NavierStokes.Nonuniqueness.Exact.OddPrograms
