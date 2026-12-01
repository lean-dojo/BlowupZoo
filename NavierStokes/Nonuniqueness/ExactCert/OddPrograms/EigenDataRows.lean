/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataPrograms
public import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataPrograms
meta import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair

/-!
# Data rows of the November eigenfunction, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November eigenfunction of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

## The idea

The coefficients of a field are binary64 numbers, so they are exact integers over a power of
two: over `2^127` for the radial and the swirl array and over `2^127` for the pressure array.
`fieldWideChunk` and `pressureWideChunk` pack 32 rows of 150 such numerators, in slots of 224
bits, into one natural number, and `nat_literal%` evaluates it once, when this module is
elaborated, from the stored words of the data library. The slots have 224 bits because the first
stages of the row program sum the rows against second derivatives and stencils of modes, which
need more room than the mass rows do.

## Main results

Definitions only (one example, the November data).

* `eigenDataChunk_‹A›_‹c›`, `eigenDataChunks`: the chunks of the three arrays.
* `eigenRad m`, `eigenSw m`, `eigenPr m`: row `m < 300` of the radial, of the swirl and of the
  pressure array, 150 signed slots of 224 bits.

## Relations

The producers are `fieldWideChunk` (`ExactCert/Interaction/WordRows.lean`) and
`pressureWideChunk` (`DataPrograms.lean`), which are stated for every field file.
`EigenDataCheck.lean` checks in the kernel that the rows are the numerators of the stored words;
the literals themselves prove nothing. The rows of the same arrays in slots of fewer bits,
without the pressure, are `ExactCert/OddFields/EigenWideRows.lean`.

## What stays open

Nothing is proved in this module. The polar array is not stored: the row program forms the polar
first stage from the radial rows.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 0)

/-- Rows `32` to `63` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 1)

/-- Rows `64` to `95` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 2)

/-- Rows `96` to `127` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 3)

/-- Rows `128` to `159` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 4)

/-- Rows `160` to `191` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 5)

/-- Rows `192` to `223` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 6)

/-- Rows `224` to `255` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 7)

/-- Rows `256` to `287` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 8)

/-- Rows `288` to `319` of the radial array of the eigenfunction. -/
def eigenDataChunk_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 0 9)

/-- Rows `0` to `31` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 0)

/-- Rows `32` to `63` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 1)

/-- Rows `64` to `95` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 2)

/-- Rows `96` to `127` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 3)

/-- Rows `128` to `159` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 4)

/-- Rows `160` to `191` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 5)

/-- Rows `192` to `223` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 6)

/-- Rows `224` to `255` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 7)

/-- Rows `256` to `287` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 8)

/-- Rows `288` to `319` of the swirl array of the eigenfunction. -/
def eigenDataChunk_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 224 127 300 150 Data.Eigenpair.field 2 9)

/-- Rows `0` to `31` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_0 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 0)

/-- Rows `32` to `63` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_1 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 1)

/-- Rows `64` to `95` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_2 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 2)

/-- Rows `96` to `127` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_3 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 3)

/-- Rows `128` to `159` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_4 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 4)

/-- Rows `160` to `191` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_5 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 5)

/-- Rows `192` to `223` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_6 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 6)

/-- Rows `224` to `255` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_7 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 7)

/-- Rows `256` to `287` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_8 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 8)

/-- Rows `288` to `319` of the pressure array of the eigenfunction. -/
def eigenDataChunk_p_9 : ℕ :=
  nat_literal% (pressureWideChunk 224 127 150 Data.Eigenpair.field 9)

/-- The chunks of the radial (`A = 0`), of the swirl (`A = 2`) and of the pressure array (any other
`A`) of the eigenfunction. -/
def eigenDataChunks (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [eigenDataChunk_0_0, eigenDataChunk_0_1, eigenDataChunk_0_2, eigenDataChunk_0_3,
    eigenDataChunk_0_4, eigenDataChunk_0_5, eigenDataChunk_0_6, eigenDataChunk_0_7,
    eigenDataChunk_0_8, eigenDataChunk_0_9]
    (cond (Nat.beq A 2)
    [eigenDataChunk_2_0, eigenDataChunk_2_1, eigenDataChunk_2_2, eigenDataChunk_2_3,
    eigenDataChunk_2_4, eigenDataChunk_2_5, eigenDataChunk_2_6, eigenDataChunk_2_7,
    eigenDataChunk_2_8, eigenDataChunk_2_9]
    [eigenDataChunk_p_0, eigenDataChunk_p_1, eigenDataChunk_p_2, eigenDataChunk_p_3,
    eigenDataChunk_p_4, eigenDataChunk_p_5, eigenDataChunk_p_6, eigenDataChunk_p_7,
    eigenDataChunk_p_8, eigenDataChunk_p_9])

/-- Row `m` of the array `A` of the eigenfunction. -/
def eigenDataRow (A m : ℕ) : ℕ := slot (224 * 150) (m % 32) ((eigenDataChunks A).getD (m / 32) 0)

/-- The radial row `m` of the eigenfunction: 150 signed slots of 224 bits. -/
def eigenRad (m : ℕ) : ℕ := eigenDataRow 0 m

/-- The swirl row `m` of the eigenfunction: 150 signed slots of 224 bits. -/
def eigenSw (m : ℕ) : ℕ := eigenDataRow 2 m

/-- The pressure row `m` of the eigenfunction: 150 signed slots of 224 bits. -/
def eigenPr (m : ℕ) : ℕ := eigenDataRow 1 m

end NavierStokes.Nonuniqueness.Exact.OddPrograms
