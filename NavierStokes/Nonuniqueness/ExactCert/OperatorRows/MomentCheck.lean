/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Moment
import CAS.Numerics.Tactic

/-!
# The stored moment row is the row of its program

## Motivation

The literal `opMomentLit` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Is it the row `momentRow 640 80 2002`?

## The idea

The kernel computes the 4005 rounded moments and compares the packed row with the literal.

## Main results

One example.

* `opMomentLit_eq`: `opMomentLit = momentRow 640 80 2002`.

## Relations

`opMomentLit` (`Moment.lean`); `momentRow`, `quarterMoment`
(`Exact/InverseResidual/AngularRowPrograms.lean`).

## What stays open

Nothing in this module. That `quarterMoment` is near the exact moment is not part of this
family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The stored moment row is the row of the program: a kernel check. -/
theorem opMomentLit_eq : opMomentLit = momentRow 640 80 2002 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
