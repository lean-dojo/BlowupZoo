/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossRows27

/-!
# The mass pairings with the eigenfunction on the rows `129` to `132`, for the November data

## Motivation

The 25 mass pairings of the odd inverse fields with the stored eigenfunction, and the mass of the
eigenfunction, for (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), are sums over the `β`
rows `1` to `303` of the mass rule. What do the rows `129` to `132` add to them?

## The idea

The 26 weighted sums of the row Gram entries of a field and the eigenfunction over these rows,
divided by `2²⁷²` and rounded, are computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the partial sums of the batch
itself and checks that they are within `2²⁷²` of `2²⁷²` times the stored values.

## Main results

* `crossSums32` (one example): the stored values of batch `32`, `26` signed slots of width
  `128`.
* `crossRows32_check` (one example): batch `32` passes `crossCheck`.

## Relations

`crossCheck` and `crossSumsOf` are those of `CrossPrograms.lean`. `CrossSums.lean` collects the 76
batches. The twin for all pairs of the 25 fields is `MassRows32.lean`.
This module imports `CrossRows27.lean` only to order the build: at most 5 batches are
checked at a time.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-mass.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The weighted sums of the row Gram entries of the 26 fields (the 25 odd inverse fields and the
eigenfunction) with the eigenfunction over the `β` rows `129` to `132`, divided by `2²⁷²` and
rounded, in signed slots of width `128`, slot `i`. Computed during elaboration. -/
def crossSums32 : ℕ :=
  computed_nat% (crossSumsOf 32)

/-- For the `β` rows `129` to `132`, each of the 26 weighted partial sums of the row Gram
entries with the eigenfunction is within `2²⁷²` of `2²⁷²` times its stored value. The kernel
evaluates the partial sums. -/
theorem crossRows32_check : crossCheck 32 crossSums32 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddFields
