/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryGradientPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryGradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryGradRows15

/-!
# The gradient rows `76` to `79` of the trial of (4.87) of the November data

## Motivation

A number above the gradient form `∫ ∑ₖ |∂ₖ w̄|²` of the trial `w̄` of (4.87) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `0` to `306` of the trapezoid
rule with 306 intervals. Which integer do the programs of the gradient rows give on the rows
`76` to `79`?

## The idea

The weighted sum of the two row Gram numbers of the field over these rows, divided by `2¹⁹²`
and rounded, is computed once by compiled code when this module is elaborated. Nothing is
trusted in that step: the kernel evaluates the partial sum of the batch itself and checks that
it is within `2¹⁹²` of `2¹⁹²` times the stored value.

## Main results

* `auxiliaryGradientSums19` (one example): the stored value of batch `19`, one signed slot
  of width `128`.
* `auxiliaryGradientRows19_check` (one example): batch `19` passes
  `auxiliaryGradientCheck`.

## Relations

`auxiliaryGradientCheck` and `auxiliaryGradientSumsOf` are those of
`AuxiliaryGradientPrograms.lean`, for the rows `auxiliaryRad`, `auxiliarySw`.
`AuxiliaryGradSums.lean` collects the 77 batches. The twin for
the eigenfunction is `EigenGradRows19.lean`.
This module imports `AuxiliaryGradRows15.lean` only to order the build: at most 4 batches are
checked at a time.

## What stays open

This module checks stored values against the programs. What the programs bound is not stated
here.
Written by `Computation/Exact/generate-odd-gradient.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The weighted sum of the two row Gram numbers of the gradient rows of the trial over the `β`
rows `76` to `79`, divided by `2¹⁹²` and rounded, in one signed slot of width `128`.
Computed during elaboration. -/
def auxiliaryGradientSums19 : ℕ :=
  computed_nat% (auxiliaryGradientSumsOf 19)

/-- For the `β` rows `76` to `79`, the weighted partial sum of the row Gram numbers of the
gradient rows of the trial is within `2¹⁹²` of `2¹⁹²` times its stored value. The kernel
evaluates the partial sum. -/
theorem auxiliaryGradientRows19_check :
    auxiliaryGradientCheck 19 auxiliaryGradientSums19 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddFields
