/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryWideRows
public import CAS.Numerics.Tactic

/-!
# The kernel programs of the gradient rows of the trial of (4.87)

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a number above
the gradient form `∫ ∑ₖ |∂ₖ w̄|²` of the trial `w̄` of the authors' file `up_w.mat`. Which
programs does the kernel run on the stored rows `auxiliaryRad`, `auxiliarySw` of the trial,
and in which batches?

## The idea

The rows of the trial are exact numerators on the grid `2⁻¹¹¹` in slots of 186 bits, the layout
of the 25 odd inverse fields. So the programs of the inverse fields, which take the rows as
arguments, are applied to the family of one field with these rows: the trapezoid rule with 306
intervals in `β`, in 77 batches of four rows, with the first stages rounded by `2⁵⁹`. No new
program is written. A batch is the weighted sum of the row Gram numbers of its rows, one
integer on the grid `2⁻²⁹⁹`; its stored value is that integer divided by `2¹⁹²` and rounded,
computed once by compiled code, and the check of the batch is that the kernel finds the
integer within `2¹⁹²` of `2¹⁹²` times the stored value.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a check.

## Main results

Definitions only (one example, the trial of the November data).

* `auxiliaryGradientCheck`: the check of batch `t` against a stored value, `gradientCheck 1`
  for the rows of the trial.
* `auxiliaryGradientSumsOf`: the stored value of batch `t`, for compiled code,
  `gradientSumsOf 1` for the rows of the trial.

## Relations

`gradientCheck` and `gradientSumsOf` are those of `GradientPrograms.lean` of this folder, for
any number of fields and any rows in slots of 186 bits. The rows are `auxiliaryRad`,
`auxiliarySw` of `AuxiliaryWideRows.lean`, and `auxiliaryFieldRows` (`AuxiliaryFields.lean`)
says what they hold. The twins for the eigenfunction are `eigenGradientCheck`,
`eigenGradientSumsOf` (`EigenGradientPrograms.lean`), which have another slot width. The
batches are `AuxiliaryGradRows00.lean` to `AuxiliaryGradRows76.lean` with
`AuxiliaryGradSums.lean` (`Computation/Exact/generate-odd-gradient.py`); their checks call
`cega`, which this module imports for them.

## What stays open

Nothing is proved in this module. What the stored values of a family bound is stated in
`GradientFinal.lean` of `Exact/OddFields/`; its instance for the trial is in
`AuxiliaryGradientFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

/-- **The check of batch `t` of the trial.** The partial sum of the gradient rows of the trial
over the `β` rows `4t ≤ a < 4t + 4` of the rule with 306 intervals is within `2¹⁹²` of `2¹⁹²`
times the signed slot `0` of width `128` of `S`: `gradientCheck` for the family of the one
field with the rows `auxiliaryRad`, `auxiliarySw`. -/
def auxiliaryGradientCheck (t S : ℕ) : Bool :=
  gradientCheck 1 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) t S

/-- The stored value of batch `t` of the trial: the partial sum of the batch divided by `2¹⁹²`
and rounded, in one signed slot of width `128`. Compiled code computes it once; it proves
nothing, and the kernel tests it with `auxiliaryGradientCheck`. -/
def auxiliaryGradientSumsOf (t : ℕ) : ℕ :=
  gradientSumsOf 1 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) t

end NavierStokes.Nonuniqueness.Exact.OddFields
