/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.AngularRowPrograms
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored rows.
meta import NavierStokes.Nonuniqueness.Exact.OddPrograms.AngularRowPrograms -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The stored angular rows of the odd fields, for the row program of the residual

## Motivation

A series of the row program of the residual of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) reads, for each angular column, a row of `601` integers
of its family. The kernel should not form these rows again at every node. Where are they
stored?

## The idea

For each of the twelve families that the program reads, the 150 rows `oddAngRow 224 κ l` are
packed into one natural number, and `nat_literal%` evaluates it once, when this module is
elaborated. The program reads a row with `slotLookup`. The family `11`, which the program does
not read, is stored too, as rows of zero entries: every slot of a signed row holds its entry
plus the bias, so the number `0` would not be a row of zeros.

## Main results

Definitions only (one example: the 150 columns of the November fields).

* `oddLam0` to `oddLam12`: the literals of the thirteen families; `oddLam11` has zero entries.
* `oddLam f`: the literal of the family `f < 13`; the number `0` past the family `12`.

## Relations

`oddAngRow` (`Exact/OddPrograms/AngularRowPrograms.lean`), made of level 8's exact
fractions `Determinant.resNum`, `resDen`. The twin of the even family is `November.opLamF`
(`ExactCert/OperatorRows/LamField.lean`). The records of the November data that read these
rows are in `Records.lean`.

## What stays open

Nothing is proved in this module: that the stored rows are the rows of `oddAngRow` is a kernel
check that is not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- The 150 rows of the family `0` of the odd fields: the zonal harmonics of odd degree; 601 slots
of `224` bits each. -/
def oddLam0 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 0))

/-- The 150 rows of the family `1` of the odd fields: the derivatives in `θ` of the zonal harmonics;
601 slots of `224` bits each. -/
def oddLam1 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 1))

/-- The 150 rows of the family `2` of the odd fields: the zonal harmonics times `μ_l`; 601 slots of
`224` bits each. -/
def oddLam2 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 2))

/-- The 150 rows of the family `3` of the odd fields: the polar angular basis over `4 μ_l`; 601
slots of `224` bits each. -/
def oddLam3 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 3))

/-- The 150 rows of the family `4` of the odd fields: the derivative of the polar angular basis over
`4 μ_l`; 601 slots of `224` bits each. -/
def oddLam4 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 4))

/-- The 150 rows of the family `5` of the odd fields: the polar angular basis over `4`; 601 slots of
`224` bits each. -/
def oddLam5 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 5))

/-- The 150 rows of the family `6` of the odd fields: the rows `sin ((2l+2)θ)`; 601 slots of `224`
bits each. -/
def oddLam6 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 6))

/-- The 150 rows of the family `7` of the odd fields: the derivatives of the rows `sin ((2l+2)θ)`;
601 slots of `224` bits each. -/
def oddLam7 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 7))

/-- The 150 rows of the family `8` of the odd fields: the quotients of the rows `sin ((2l+2)θ)` by
`sin θ`; 601 slots of `224` bits each. -/
def oddLam8 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 8))

/-- The 150 rows of the family `9` of the odd fields: the angular Laplacian rows of the rows `sin
((2l+2)θ)`; 601 slots of `224` bits each. -/
def oddLam9 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 9))

/-- The 150 rows of the family `10` of the odd fields: the rows `cos ((2l+1)θ)`; 601 slots of `224`
bits each. -/
def oddLam10 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 10))

/-- The 150 rows of the family `11` of the odd fields, which the row program does not read: zero
entries; 601 slots of `224` bits each, every slot at the bias. -/
def oddLam11 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 11))

/-- The 150 rows of the family `12` of the odd fields: the rows `-(2l+1) sin ((2l+1)θ)`; 601 slots
of `224` bits each. -/
def oddLam12 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (oddAngRow 224 12))

/-- The literal of the angular rows of the family `f < 13` of the odd fields; the number `0`
past the family `12`. -/
def oddLam (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) oddLam0 <|
  cond (Nat.beq f 1) oddLam1 <|
  cond (Nat.beq f 2) oddLam2 <|
  cond (Nat.beq f 3) oddLam3 <|
  cond (Nat.beq f 4) oddLam4 <|
  cond (Nat.beq f 5) oddLam5 <|
  cond (Nat.beq f 6) oddLam6 <|
  cond (Nat.beq f 7) oddLam7 <|
  cond (Nat.beq f 8) oddLam8 <|
  cond (Nat.beq f 9) oddLam9 <|
  cond (Nat.beq f 10) oddLam10 <|
  cond (Nat.beq f 11) oddLam11 <|
  cond (Nat.beq f 12) oddLam12 0

end NavierStokes.Nonuniqueness.Exact.OddPrograms
