/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassRows68

/-!
# The mass pairings of the trial of (4.87) with the eigenfunction on the rows `293` to `296`

## Motivation

The pairing of the trial `w̄` of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) with
the stored eigenfunction, and the mass of the trial, are sums over the `β` rows `1` to `303` of
the mass rule. What do the rows `293` to `296` add to them?

## The idea

The four weighted sums of the row Gram entries of the two fields over these rows, divided by
`2²⁷²` and rounded, are computed once by compiled code when this module is elaborated. Nothing is
trusted in that step: the kernel evaluates the partial sums of the batch itself and checks that
they are within `2²⁷²` of `2²⁷²` times the stored values.

## Main results

* `auxiliaryMassSums73` (one example): the stored values of batch `73`, `4` signed slots of
  width `128`.
* `auxiliaryMassRows73_check` (one example): batch `73` passes `auxiliaryMassCheck`.

## Relations

`auxiliaryMassCheck` and `auxiliaryMassSumsOf` are those of `AuxiliaryMassPrograms.lean`.
`AuxiliaryMassSums.lean` collects the 76 batches. The twin for the 25 odd inverse fields is
`MassRows73.lean`.
This module imports `AuxiliaryMassRows68.lean` only to order the build: at most 5 batches are
checked at a time.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-mass.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The weighted sums of the row Gram entries of the trial of (4.87) (field `0`) and the stored
eigenfunction (field `1`) over the `β` rows `293` to `296`, divided by `2²⁷²` and rounded, in
signed slots of width `128`, slot `2 i + j`. Computed during elaboration. -/
def auxiliaryMassSums73 : ℕ :=
  computed_nat% (auxiliaryMassSumsOf 73)

/-- For the `β` rows `293` to `296`, each of the four weighted partial sums of the row Gram
entries of the trial and the eigenfunction is within `2²⁷²` of `2²⁷²` times its stored value. The
kernel evaluates the partial sums. -/
theorem auxiliaryMassRows73_check : auxiliaryMassCheck 73 auxiliaryMassSums73 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddFields
