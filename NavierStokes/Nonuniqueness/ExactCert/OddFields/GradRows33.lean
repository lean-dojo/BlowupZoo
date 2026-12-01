/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradRows29

/-!
# The gradient rows `132` to `135` of the odd inverse fields of the November data

## Motivation

A matrix above the Gram matrix of the gradients of the 25 odd inverse fields, for (4.82) of
Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), is a sum over the `β` rows `0` to `306` of the
trapezoid rule with 306 intervals. Which integers do the programs of the gradient rows give on
the rows `132` to `135`?

## The idea

The weighted sums of the two row Gram matrices of the 25 fields over these rows, divided by
`2¹⁹²` and rounded, are computed once by compiled code when this module is elaborated. Nothing
is trusted in that step: the kernel evaluates the partial sums of the batch itself and checks
that they are within `2¹⁹²` of `2¹⁹²` times the stored values.

## Main results

* `gradientSums33` (one example): the stored values of batch `33`, `625` signed slots of
  width `128`.
* `gradientRows33_check` (one example): batch `33` passes `gradientCheck`.

## Relations

`gradientCheck` and `gradientSumsOf` are those of `GradientPrograms.lean`, for the 25 fields
with the rows `rad`, `sw`. `GradSums.lean` collects the 77 batches. The twin for the mass rows is
`MassRows33.lean`.
This module imports `GradRows29.lean` only to order the build: at most 4 batches are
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

/-- The weighted sums of the two row Gram matrices of the gradient rows of the 25 odd inverse
fields over the `β` rows `132` to `135`, divided by `2¹⁹²` and rounded, in signed slots of
width `128`, slot `25 i + j`. Computed during elaboration. -/
def gradientSums33 : ℕ :=
  computed_nat% (gradientSumsOf 25 rad sw 33)

/-- For the `β` rows `132` to `135`, every entry of the weighted partial sum of the row Gram
matrices of the gradient rows is within `2¹⁹²` of `2¹⁹²` times its stored value. The kernel
evaluates the partial sums. -/
theorem gradientRows33_check : gradientCheck 25 rad sw 33 gradientSums33 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddFields
