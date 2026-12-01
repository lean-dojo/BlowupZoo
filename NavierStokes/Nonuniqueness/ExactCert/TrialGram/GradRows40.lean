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
# The gradient rows `161` to `164` of the even inverse fields of the November data

## Motivation

The matrix above the Gram matrix of the gradients of the even inverse fields `φ_j` for (4.80)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `302` of
the gradient rule. What do the rows `161` to `164` add to it?

## The idea

For each of these rows the weighted row Gram matrix of the gradients of the 18 fields, divided
by `2³²⁰` and rounded, is computed once by compiled code when this module is elaborated. Nothing
is trusted in that step: the kernel evaluates the weighted row Gram matrix itself, from the data
rows of the fields and the stored columns, and checks that it is within `2³²⁰` of `2³²⁰` times
the stored values.

## Main results

* `trialGradSums161` to `trialGradSums164` (one example): the stored values of the rows, `324`
  signed slots of width `128` each.
* `trialGradSums161_check` to `trialGradSums164_check` (one example): the rows pass
  `trialGradCheck`.

## Relations

`trialGradCheck` and `trialGradRowSumsOf` are those of `GradColumns.lean`, for the programs of
`Exact/Trial/GradPrograms.lean`. `GradSums.lean` collects the 302 rows. The twin for the mass is
`MassRows40.lean`.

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
`161`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums161 : ℕ :=
  computed_nat% (trialGradRowSumsOf 161)

/-- At the `β` row `161`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums161_check : trialGradCheck 161 trialGradSums161 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`162`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums162 : ℕ :=
  computed_nat% (trialGradRowSumsOf 162)

/-- At the `β` row `162`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums162_check : trialGradCheck 162 trialGradSums162 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`163`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums163 : ℕ :=
  computed_nat% (trialGradRowSumsOf 163)

/-- At the `β` row `163`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums163_check : trialGradCheck 163 trialGradSums163 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`164`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums164 : ℕ :=
  computed_nat% (trialGradRowSumsOf 164)

/-- At the `β` row `164`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums164_check : trialGradCheck 164 trialGradSums164 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
