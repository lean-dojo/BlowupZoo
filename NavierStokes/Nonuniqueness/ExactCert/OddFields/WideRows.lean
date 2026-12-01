/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows0
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows1
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows2
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows3
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows4
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows5
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows6
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows7
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows8

/-!
# The data rows of the November odd inverse fields

## Motivation

A certificate for the Gram matrices of the 25 raw odd inverse fields `Φ_j^v` (the matrices `H`,
`D_φ` and the numbers `b`, `d` behind (4.78), (4.81), (4.82) and (4.87) of arXiv:2509.25116v3,
pp. 43-44) reads their coefficients as integers. Where are the rows of field `j`?

## The idea

The rows are stored in chunks of 32, three fields a module. This module selects the chunk and
cuts out the row.

## Main results

Definitions only (one example, the November data).

* `rad j m`, `sw j m`: row `m < 300` of the radial and of the swirl array of field `j < 25`,
  150 signed slots of 186 bits on the grid `2^111`.

## Relations

`FieldWide‹j›.lean` checks the rows against the stored words, and `Fields.lean` states what
they are for `November.rawInverseOdd j`. The twin for the even inverse fields is
`ExactCert/Interaction/WideRows.lean` (`Interaction.rad`, `sw`, and `pol` for the polar array).

## What stays open

Nothing is proved in this module.
Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The chunks of the radial (`A = 0`) or swirl (any other `A`) array of field `j`. -/
def wideChunks (j A : ℕ) : List ℕ :=
  cond (Nat.beq j 0) (wideChunks00 A) <|
  cond (Nat.beq j 1) (wideChunks01 A) <|
  cond (Nat.beq j 2) (wideChunks02 A) <|
  cond (Nat.beq j 3) (wideChunks03 A) <|
  cond (Nat.beq j 4) (wideChunks04 A) <|
  cond (Nat.beq j 5) (wideChunks05 A) <|
  cond (Nat.beq j 6) (wideChunks06 A) <|
  cond (Nat.beq j 7) (wideChunks07 A) <|
  cond (Nat.beq j 8) (wideChunks08 A) <|
  cond (Nat.beq j 9) (wideChunks09 A) <|
  cond (Nat.beq j 10) (wideChunks10 A) <|
  cond (Nat.beq j 11) (wideChunks11 A) <|
  cond (Nat.beq j 12) (wideChunks12 A) <|
  cond (Nat.beq j 13) (wideChunks13 A) <|
  cond (Nat.beq j 14) (wideChunks14 A) <|
  cond (Nat.beq j 15) (wideChunks15 A) <|
  cond (Nat.beq j 16) (wideChunks16 A) <|
  cond (Nat.beq j 17) (wideChunks17 A) <|
  cond (Nat.beq j 18) (wideChunks18 A) <|
  cond (Nat.beq j 19) (wideChunks19 A) <|
  cond (Nat.beq j 20) (wideChunks20 A) <|
  cond (Nat.beq j 21) (wideChunks21 A) <|
  cond (Nat.beq j 22) (wideChunks22 A) <|
  cond (Nat.beq j 23) (wideChunks23 A) <|
  wideChunks24 A

/-- Row `m` of the array `A` of field `j`. -/
def wideRow (j A m : ℕ) : ℕ := slot (186 * 150) (m % 32) ((wideChunks j A).getD (m / 32) 0)

/-- The radial rows. -/
def rad (j m : ℕ) : ℕ := wideRow j 0 m

/-- The swirl rows. -/
def sw (j m : ℕ) : ℕ := wideRow j 2 m

end NavierStokes.Nonuniqueness.Exact.OddFields
