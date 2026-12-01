/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColumns
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColumns

/-!
# The gradient rows `201` to `204` of the even inverse fields of the November data

## Motivation

The matrix above the Gram matrix of the gradients of the even inverse fields `φ_j` for (4.80)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `302` of
the gradient rule. What do the rows `201` to `204` add to it?

## The idea

For each of these rows the weighted row Gram matrix of the gradients of the 18 fields, divided
by `2³²⁰` and rounded, is computed once by compiled code when this module is elaborated. Nothing
is trusted in that step: the kernel evaluates the weighted row Gram matrix itself, from the data
rows of the fields and the stored columns, and checks that it is within `2³²⁰` of `2³²⁰` times
the stored values.

## Main results

* `trialGradSums201` to `trialGradSums204` (one example): the stored values of the rows, `324`
  signed slots of width `128` each.
* `trialGradSums201_check` to `trialGradSums204_check` (one example): the rows pass
  `trialGradCheck`.

## Relations

`trialGradCheck` and `trialGradRowSumsOf` are those of `GradColumns.lean`, for the programs of
`Exact/Trial/GradPrograms.lean`. `GradSums.lean` collects the 302 rows. The twin for the mass is
`MassRows50.lean`.

## What stays open

The checks are about the stored columns as they are. That the columns are the Gram matrices of
the angular rows, and the bound of the gradient form from the checks, are not proved.
Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`201`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums201 : ℕ :=
  computed_nat% (trialGradRowSumsOf 201)

/-- At the `β` row `201`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums201_check : trialGradCheck 201 trialGradSums201 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`202`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums202 : ℕ :=
  computed_nat% (trialGradRowSumsOf 202)

/-- At the `β` row `202`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums202_check : trialGradCheck 202 trialGradSums202 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`203`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums203 : ℕ :=
  computed_nat% (trialGradRowSumsOf 203)

/-- At the `β` row `203`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums203_check : trialGradCheck 203 trialGradSums203 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`204`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums204 : ℕ :=
  computed_nat% (trialGradRowSumsOf 204)

/-- At the `β` row `204`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums204_check : trialGradCheck 204 trialGradSums204 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
