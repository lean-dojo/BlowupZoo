/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows0
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows1
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows2
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows3
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows4
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows5
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows6
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows7
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows8

/-!
# Data rows of the November odd inverse fields, for the row program of the residual

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) sums the radial, swirl and pressure coefficients of the
field against numbers of a node. Which integers does it read for the November odd inverse fields
of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)?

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

* `rad j m`, `sw j m`, `pr j m`: row `m < 300` of the radial, of the swirl and of the pressure
  array of the field `j < 25`, 150 signed slots of 224 bits.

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

/-- The chunks of the radial (`A = 0`), swirl (`A = 2`) or pressure (any other `A`) array of
field `j`. -/
def dataChunks (j A : ℕ) : List ℕ :=
  cond (Nat.beq j 0) (dataChunks00 A) <|
  cond (Nat.beq j 1) (dataChunks01 A) <|
  cond (Nat.beq j 2) (dataChunks02 A) <|
  cond (Nat.beq j 3) (dataChunks03 A) <|
  cond (Nat.beq j 4) (dataChunks04 A) <|
  cond (Nat.beq j 5) (dataChunks05 A) <|
  cond (Nat.beq j 6) (dataChunks06 A) <|
  cond (Nat.beq j 7) (dataChunks07 A) <|
  cond (Nat.beq j 8) (dataChunks08 A) <|
  cond (Nat.beq j 9) (dataChunks09 A) <|
  cond (Nat.beq j 10) (dataChunks10 A) <|
  cond (Nat.beq j 11) (dataChunks11 A) <|
  cond (Nat.beq j 12) (dataChunks12 A) <|
  cond (Nat.beq j 13) (dataChunks13 A) <|
  cond (Nat.beq j 14) (dataChunks14 A) <|
  cond (Nat.beq j 15) (dataChunks15 A) <|
  cond (Nat.beq j 16) (dataChunks16 A) <|
  cond (Nat.beq j 17) (dataChunks17 A) <|
  cond (Nat.beq j 18) (dataChunks18 A) <|
  cond (Nat.beq j 19) (dataChunks19 A) <|
  cond (Nat.beq j 20) (dataChunks20 A) <|
  cond (Nat.beq j 21) (dataChunks21 A) <|
  cond (Nat.beq j 22) (dataChunks22 A) <|
  cond (Nat.beq j 23) (dataChunks23 A) <|
  dataChunks24 A

/-- Row `m` of the array `A` of field `j`. -/
def dataRow (j A m : ℕ) : ℕ := slot (224 * 150) (m % 32) ((dataChunks j A).getD (m / 32) 0)

/-- The radial row `m` of field `j`: 150 signed slots of 224 bits. -/
def rad (j m : ℕ) : ℕ := dataRow j 0 m

/-- The swirl row `m` of field `j`: 150 signed slots of 224 bits. -/
def sw (j m : ℕ) : ℕ := dataRow j 2 m

/-- The pressure row `m` of field `j`: 150 signed slots of 224 bits. -/
def pr (j m : ℕ) : ℕ := dataRow j 1 m

end NavierStokes.Nonuniqueness.Exact.OddPrograms
