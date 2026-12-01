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
# The gradient rows `109` to `112` of the even inverse fields of the November data

## Motivation

The matrix above the Gram matrix of the gradients of the even inverse fields `φ_j` for (4.80)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `β` rows `1` to `302` of
the gradient rule. What do the rows `109` to `112` add to it?

## The idea

For each of these rows the weighted row Gram matrix of the gradients of the 18 fields, divided
by `2³²⁰` and rounded, is computed once by compiled code when this module is elaborated. Nothing
is trusted in that step: the kernel evaluates the weighted row Gram matrix itself, from the data
rows of the fields and the stored columns, and checks that it is within `2³²⁰` of `2³²⁰` times
the stored values.

## Main results

* `trialGradSums109` to `trialGradSums112` (one example): the stored values of the rows, `324`
  signed slots of width `128` each.
* `trialGradSums109_check` to `trialGradSums112_check` (one example): the rows pass
  `trialGradCheck`.

## Relations

`trialGradCheck` and `trialGradRowSumsOf` are those of `GradColumns.lean`, for the programs of
`Exact/Trial/GradPrograms.lean`. `GradSums.lean` collects the 302 rows. The twin for the mass is
`MassRows27.lean`.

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
`109`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums109 : ℕ :=
  computed_nat% (trialGradRowSumsOf 109)

/-- At the `β` row `109`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums109_check : trialGradCheck 109 trialGradSums109 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`110`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums110 : ℕ :=
  computed_nat% (trialGradRowSumsOf 110)

/-- At the `β` row `110`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums110_check : trialGradCheck 110 trialGradSums110 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`111`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums111 : ℕ :=
  computed_nat% (trialGradRowSumsOf 111)

/-- At the `β` row `111`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums111_check : trialGradCheck 111 trialGradSums111 = true := by
  cega

/-- The weighted row Gram matrix of the gradients of the 18 even inverse fields at the `β` row
`112`, divided by `2³²⁰` and rounded, in signed slots of width `128`, slot `18 i + j`. Computed
during elaboration. -/
def trialGradSums112 : ℕ :=
  computed_nat% (trialGradRowSumsOf 112)

/-- At the `β` row `112`, every entry of the weighted row Gram matrix of the gradients is within
`2³²⁰` of `2³²⁰` times its stored value. The kernel evaluates the row Gram matrix. -/
theorem trialGradSums112_check : trialGradCheck 112 trialGradSums112 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
