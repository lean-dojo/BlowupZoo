/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.NovemberOperator
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored rows.
meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.NovemberOperator -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The angular rows of the fields for the operator rows

## Motivation

The row program of the operator family of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
multiplies the scalars of a field with the rows of coefficients in `θ` of thirteen families of
angular functions. Where are these rows stored?

## The idea

Each family is one literal: the 150 rows `opLamFieldRow κ l` of 601 slots of 224 bits, on the
grid `2^-80`, computed by compiled code when this module is elaborated. The kernel reads a row
with `slotLookup`.

## Main results

Definitions only (one example, the November data).

* `opLamF0` to `opLamF12`: the thirteen literals.
* `opLamF f`: the literal of the family `f`.

## Relations

`opLamFieldRow` (`Exact/InverseResidual/NovemberOperator.lean`) is `angRow` of
`Exact/InverseResidual/AngularRowPrograms.lean` with level 8's table of central binomial
coefficients. The record `operatorKernelOf` reads the literals.

## What stays open

Nothing is proved here; this module only stores the rows. That every stored row is the row
`opLamFieldRow κ l` is the kernel check `opLamF_row` of `LamRows.lean`.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The 150 rows of the family `0` of the fields:
the scalar rows; 601 slots of `224` bits each. -/
def opLamF0 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 0))

/-- The 150 rows of the family `1` of the fields:
the derivatives of the scalar rows; 601 slots of `224` bits each. -/
def opLamF1 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 1))

/-- The 150 rows of the family `2` of the fields:
the scalar rows times the eigenvalue; 601 slots of `224` bits each. -/
def opLamF2 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 2))

/-- The 150 rows of the family `3` of the fields:
the polar rows over the polar scale; 601 slots of `224` bits each. -/
def opLamF3 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 3))

/-- The 150 rows of the family `4` of the fields:
the derivatives of the polar rows over the polar scale; 601 slots of `224` bits each. -/
def opLamF4 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 4))

/-- The 150 rows of the family `5` of the fields:
the polar rows times the eigenvalue over the polar scale; 601 slots of `224` bits each. -/
def opLamF5 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 5))

/-- The 150 rows of the family `6` of the fields:
the swirl rows; 601 slots of `224` bits each. -/
def opLamF6 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 6))

/-- The 150 rows of the family `7` of the fields:
the derivatives of the swirl rows; 601 slots of `224` bits each. -/
def opLamF7 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 7))

/-- The 150 rows of the family `8` of the fields:
the quotients of the swirl rows by `sin θ`; 601 slots of `224` bits each. -/
def opLamF8 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 8))

/-- The 150 rows of the family `9` of the fields:
the angular Laplacian rows of the swirl rows; 601 slots of `224` bits each. -/
def opLamF9 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 9))

/-- The 150 rows of the family `10` of the fields:
the rows `cos 2lθ`; 601 slots of `224` bits each. -/
def opLamF10 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 10))

/-- The 150 rows of the family `11` of the fields:
the rows `sin 2lθ`; 601 slots of `224` bits each. -/
def opLamF11 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 11))

/-- The 150 rows of the family `12` of the fields:
the rows `-2l sin 2lθ`; 601 slots of `224` bits each. -/
def opLamF12 : ℕ :=
  nat_literal% (packSlots (224 * 601) 150 (opLamFieldRow 12))

/-- The literal of the angular rows of the family `f` of the fields. -/
def opLamF (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) opLamF0 <|
  cond (Nat.beq f 1) opLamF1 <|
  cond (Nat.beq f 2) opLamF2 <|
  cond (Nat.beq f 3) opLamF3 <|
  cond (Nat.beq f 4) opLamF4 <|
  cond (Nat.beq f 5) opLamF5 <|
  cond (Nat.beq f 6) opLamF6 <|
  cond (Nat.beq f 7) opLamF7 <|
  cond (Nat.beq f 8) opLamF8 <|
  cond (Nat.beq f 9) opLamF9 <|
  cond (Nat.beq f 10) opLamF10 <|
  cond (Nat.beq f 11) opLamF11 <|
  opLamF12

end NavierStokes.Nonuniqueness.Exact.November
