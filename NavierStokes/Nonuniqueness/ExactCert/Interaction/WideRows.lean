/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows0
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows1
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows2
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows3
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows4
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows5

/-!
# The wide data rows of the November even inverse fields

## Motivation

How does the interaction certificate of (4.85) find row `m` of an array of a field?

## The idea

The rows are stored 32 to a literal, so row `m` of array `A` of field `j` is slot `m % 32` of chunk
`m / 32`. The radial, polar and swirl rows are `rad`, `pol` and `sw`.

## Main results

* `wideRow`, `rad`, `pol`, `sw` (one example, the November data): the rows of the 18 fields.

## Relations

The chunks are in `WideRows0.lean` to `WideRows5.lean`. `KernelRows.lean` puts the rows of all
fields side by side.

## What stays open

Nothing is proved in this module. Written by `Computation/Exact/generate-interaction.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics

/-- The chunks of array `A` of field `j`. -/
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
  wideChunks17 A

/-- Row `m` of array `A` of field `j`. -/
def wideRow (j A m : ℕ) : ℕ := slot (186 * 150) (m % 32) ((wideChunks j A).getD (m / 32) 0)

/-- The radial rows. -/
def rad (j m : ℕ) : ℕ := wideRow j 0 m

/-- The polar rows. -/
def pol (j m : ℕ) : ℕ := wideRow j 1 m

/-- The swirl rows. -/
def sw (j m : ℕ) : ℕ := wideRow j 2 m

end NavierStokes.Nonuniqueness.Exact.Interaction
