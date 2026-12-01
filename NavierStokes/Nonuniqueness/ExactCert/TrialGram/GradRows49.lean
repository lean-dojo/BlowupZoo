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
# The gradient rows `197` to `200` of the even inverse fields of the November data

## Motivation

The matrix above the Gram matrix of the gradients of the even inverse fields `φ_j` for (4.80)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `302` of
the gradient rule. What do the rows `197` to `200` add to it?

## The idea

For each of these rows the weighted row Gram matrix of the gradients of the 18 fields, divided
by `2³²⁰` and rounded, is computed once by compiled code when this module is elaborated. Nothing
is trusted in that step: the kernel evaluates the weighted row Gram matrix itself, from the data
rows of the fields and the stored columns, and checks that it is within `2³²⁰` of `2³²⁰` times
the stored values.

## Main results

* `trialGradSums197` to `trialGradSums200` (one example): the stored values of the rows, `324`
  signed slots of width `128` each.
* `trialGradSums197_check` to `trialGradSums200_check` (one example): the rows pass
  `trialGradCheck`.

## Relations

`trialGradCheck` and `trialGradRowSumsOf` are those of `GradColumns.lean`, for the programs of
`Exact/Trial/GradPrograms.lean`. `GradSums.lean` collects the 302 rows. The twin for the mass is
`MassRows49.lean`.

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
`197`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums197 : ℕ :=
  computed_nat% (trialGradRowSumsOf 197)

/-- At the `β` row `197`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums197_check : trialGradCheck 197 trialGradSums197 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`198`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums198 : ℕ :=
  computed_nat% (trialGradRowSumsOf 198)

/-- At the `β` row `198`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums198_check : trialGradCheck 198 trialGradSums198 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`199`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums199 : ℕ :=
  computed_nat% (trialGradRowSumsOf 199)

/-- At the `β` row `199`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums199_check : trialGradCheck 199 trialGradSums199 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`200`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums200 : ℕ :=
  computed_nat% (trialGradRowSumsOf 200)

/-- At the `β` row `200`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums200_check : trialGradCheck 200 trialGradSums200 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
