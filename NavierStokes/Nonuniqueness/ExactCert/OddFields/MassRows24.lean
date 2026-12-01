/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassRows19

/-!
# The mass rows `97` to `100` of the odd inverse fields of the November data

## Motivation

The matrix above the mass Gram matrix of the 25 odd inverse fields for (4.81) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `303` of the mass rule. What
do the rows `97` to `100` add to it?

## The idea

The weighted sums of the row Gram matrices of the 25 fields over these rows, divided by `2²⁷²`
and rounded, are computed once by compiled code when this module is elaborated. Nothing is
trusted in that step: the kernel evaluates the partial sums of the batch itself and checks that
they are within `2²⁷²` of `2²⁷²` times the stored values.

## Main results

* `massSums24` (one example): the stored values of batch `24`, `625` signed slots of width
  `128`.
* `massRows24_check` (one example): batch `24` passes `massCheck`.

## Relations

`massCheck` and `massSumsOf` are those of `MassPrograms.lean`. `MassSums.lean` collects the 76
batches. The twin for the even inverse fields is `ExactCert/TrialGram/MassRows24.lean`.
This module imports `MassRows19.lean` only to order the build: at most 5 batches are
checked at a time.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-mass.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The weighted sums of the row Gram matrices of the 25 odd inverse fields over the `β` rows
`97` to `100`, divided by `2²⁷²` and rounded, in signed slots of width `128`, slot
`25 i + j`. Computed during elaboration. -/
def massSums24 : ℕ :=
  computed_nat% (massSumsOf 24)

/-- For the `β` rows `97` to `100`, every entry of the weighted partial sum of the row Gram
matrices is within `2²⁷²` of `2²⁷²` times its stored value. The kernel evaluates the partial
sums. -/
theorem massRows24_check : massCheck 24 massSums24 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddFields
