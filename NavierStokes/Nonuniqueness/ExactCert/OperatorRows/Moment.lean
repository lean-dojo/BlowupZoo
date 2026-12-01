/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowPrograms
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored row.
meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowPrograms -- shake: keep

/-!
# The moment row of the operator rows

## Motivation

The three forms of a row of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are integrals over `θ ∈ [0, π/2]` with the weight `sin θ` of products of two series. Where are
the moments of `sin θ` stored?

## The idea

One literal: the row `momentRow 640 80 2002`, at the slot `k` the moment of `cos (dθ) sin θ` on
`[0, π/2]` for `d = |k - 2002|` on the grid `2^-80`, rounded, in 4005 signed slots of 640 bits.
It is computed by compiled code when this module is elaborated.

## Main results

Definitions only.

* `opMomentLit`: the literal.

## Relations

`momentRow`, `quarterMoment` (`Exact/InverseResidual/AngularRowPrograms.lean`). The record
`operatorKernelOf` reads the literal.

## What stays open

Nothing is proved here; this module only stores the row. That the stored row is
`momentRow 640 80 2002` is the kernel check `opMomentLit_eq` of `MomentCheck.lean`.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The moment row of the window `2002` on the grid `2^-80`: 4005 slots of `640` bits. -/
def opMomentLit : ℕ := nat_literal% (momentRow 640 80 2002)

end NavierStokes.Nonuniqueness.Exact.November
