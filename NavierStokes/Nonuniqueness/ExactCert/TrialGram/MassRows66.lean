/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Trial.MassPrograms

/-!
# The mass rows `265` to `268` of the even inverse fields of the November data

## Motivation

The matrix above the Gram matrix of the even inverse fields `φ_j` for (4.79) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `303` of the mass rule. What
do the rows `265` to `268` add to it?

## The idea

The weighted sums of the row Gram matrices of the 18 fields over these rows, divided by `2²⁷²`
and rounded, are computed once by compiled code when this module is elaborated. Nothing is
trusted in that step: the kernel evaluates the partial sums of the batch itself and checks that
they are within `2²⁷²` of `2²⁷²` times the stored values.

## Main results

* `trialMassSums66` (one example): the stored values of batch `66`, `324` signed slots of
  width `128`.
* `trialMassRows66_check` (one example): batch `66` passes `trialMassCheck`.

## Relations

`trialMassCheck` and `trialMassSumsOf` are those of `Exact/Trial/MassPrograms.lean`.
`MassSums.lean` collects the 76 batches. Level 8's twin for its 19 fields of March is
`Profile/FiniteRank/EvenMass/Rows66.lean`.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-trial-mass.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The weighted sums of the row Gram matrices of the 18 even inverse fields over the `β` rows
`265` to `268`, divided by `2²⁷²` and rounded, in signed slots of width `128`, slot
`18 i + j`. Computed during elaboration. -/
def trialMassSums66 : ℕ :=
  computed_nat% (trialMassSumsOf 66)

/-- For the `β` rows `265` to `268`, every entry of the weighted partial sum of the row Gram
matrices is within `2²⁷²` of `2²⁷²` times its stored value. The kernel evaluates the partial
sums. -/
theorem trialMassRows66_check : trialMassCheck 66 trialMassSums66 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
