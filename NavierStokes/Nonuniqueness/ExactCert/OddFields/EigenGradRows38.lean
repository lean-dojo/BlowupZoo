/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradientPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradRows34

/-!
# The gradient rows `152` to `155` of the eigenfunction of the November data

## Motivation

A number above the gradient form `∫ ∑ₖ |∂ₖ v_raw|²` of the raw eigenfunction, for the bound of
`d₀` in (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), is a sum over the `β` rows `0`
to `306` of the trapezoid rule with 306 intervals. Which integer do the programs of the
gradient rows give on the rows `152` to `155`?

## The idea

The weighted sum of the two row Gram numbers of the field over these rows, divided by `2¹⁹²`
and rounded, is computed once by compiled code when this module is elaborated. Nothing is
trusted in that step: the kernel evaluates the partial sum of the batch itself and checks that
it is within `2¹⁹²` of `2¹⁹²` times the stored value.

## Main results

* `eigenGradientSums38` (one example): the stored value of batch `38`, one signed slot of
  width `128`.
* `eigenGradientRows38_check` (one example): batch `38` passes `eigenGradientCheck`.

## Relations

`eigenGradientCheck` and `eigenGradientSumsOf` are those of `EigenGradientPrograms.lean`, for
the rows `eigenRad`, `eigenSw`. `EigenGradSums.lean` collects the 77 batches. The twin for
the 25 odd inverse fields is `GradRows38.lean`.
This module imports `EigenGradRows34.lean` only to order the build: at most 4 batches are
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

/-- The weighted sum of the two row Gram numbers of the gradient rows of the eigenfunction over
the `β` rows `152` to `155`, divided by `2¹⁹²` and rounded, in one signed slot of width
`128`. Computed during elaboration. -/
def eigenGradientSums38 : ℕ :=
  computed_nat% (eigenGradientSumsOf 38)

/-- For the `β` rows `152` to `155`, the weighted partial sum of the row Gram numbers of the
gradient rows of the eigenfunction is within `2¹⁹²` of `2¹⁹²` times its stored value. The
kernel evaluates the partial sum. -/
theorem eigenGradientRows38_check : eigenGradientCheck 38 eigenGradientSums38 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddFields
