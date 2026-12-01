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
# The angular rows of the family `3` of the profile for the operator rows

## Motivation

The row program of the operator family of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
multiplies the scalars of the profile with the rows of coefficients in `θ` of seven families of
angular functions. Where are the rows of the family `3` stored?

## The idea

The family is one literal: the 350 rows `opLamProfileRow 3 l` of 1401 slots of 224 bits, on
the grid `2^-80`, computed by compiled code when this module is elaborated. The kernel reads a
row with `slotLookup`.

## Main results

Definitions only (one example, the November data).

* `opLamP3`: the literal of the family `3`:
  minus the derivatives of the polar rows over the polar scale.

## Relations

`opLamProfileRow` (`Exact/InverseResidual/NovemberOperator.lean`) is `angRow` of
`Exact/InverseResidual/AngularRowPrograms.lean` with the table of central binomial coefficients
of the certificate of (4.65). The record `operatorKernelOf` reads the literal.

## What stays open

Nothing is proved here; this module only stores the rows. That every stored row is the row
`opLamProfileRow 3 l` is the kernel check `opLamP3_row` of `LamRows.lean`.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The 350 rows of the family `3` of the profile:
minus the derivatives of the polar rows over the polar scale; 1401 slots of `224` bits each. -/
def opLamP3 : ℕ :=
  nat_literal% (packSlots (224 * 1401) 350 (opLamProfileRow 3))

end NavierStokes.Nonuniqueness.Exact.November
