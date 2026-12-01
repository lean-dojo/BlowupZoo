/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows

/-!
# The kernel programs of the gradient rows of the November eigenfunction

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a bound of
`d₀ = ‖∇v̄‖²` for the normalized eigenfunction `v̄ = v_raw / ‖v_raw‖`, so a number above the
gradient form `∫ ∑ₖ |∂ₖ v_raw|²` of the raw eigenfunction. Which programs does the kernel run
on the stored rows `eigenRad`, `eigenSw` of the raw eigenfunction, and in which batches?

## The idea

The general programs of `Exact/OddFields/GradientPrograms.lean` are applied to the family of
one field with the rows `eigenRad`, `eigenSw`: exact numerators on the grid `2⁻¹²⁷` in slots of
202 bits. The first stages are rounded by `2⁷⁵` into slots of 127 bits, so the rounded rows are
on the grid `2⁻⁵²`, as those of the 25 odd inverse fields. The rule, the words and the table of
the sums of odd reciprocals are those of the inverse fields (`GradientPrograms.lean` of this
folder): the trapezoid rule with 306 intervals in `β`, read at the even indices of the words
of the rule 612, in 77 batches of four rows. The last batch runs one row past the end, where
the weight is `0`. A batch is the weighted sum of the row Gram numbers of its rows, one integer
on the grid `2⁻²⁹⁹`: the sum of triple `0` plus `2²⁰` times the sum of triple `1`. Its stored
value is that integer divided by `2¹⁹²` and rounded, computed once by compiled code, and the
check of the batch is that the kernel finds the integer within `2¹⁹²` of `2¹⁹²` times the
stored value.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a check.

## Main results

Definitions only (one example, the eigenfunction of the November data).

* `eigenGradientPartial`: the partial sum of batch `t`.
* `eigenGradientCheck`: the check of batch `t` against a stored value.
* `eigenGradientSumsOf`: the stored value of batch `t`, for compiled code.

## Relations

`gradientPartialOf`, `gradientPartialArr` are those of `Exact/OddFields/GradientPrograms.lean`;
`rowPartialCheckOf`, `rowPartialSums` those of `Exact/Trial/MassRowPrograms.lean`;
`oddReciprocalTable`, with its kernel check `oddReciprocalTable_check`, is the table of
`GradientPrograms.lean` of this folder; `trigTableLiteral612` is the literal of the words of
the rule 612 (`Profile/TrigTableLiterals.lean`). The rows are `eigenRad`, `eigenSw` of
`EigenWideRows.lean`, and `eigenFieldRows` (`EigenFields.lean`) says what they hold. The twins
for the 25 odd inverse fields are `gradientPartial`, `gradientCheck`, `gradientSumsOf` of
`GradientPrograms.lean`. They take the rows as arguments, with the slot width 186 and the
rounding `2⁵⁹` fixed; the words of the eigenfunction need the grid `2⁻¹²⁷`, so its rows have
another width and it has three definitions of its own. The batches are `EigenGradRows00.lean`
to `EigenGradRows76.lean` with `EigenGradSums.lean`
(`Computation/Exact/generate-odd-gradient.py`).

## What stays open

Nothing is proved in this module. What the stored values of a family bound is stated in
`GradientFinal.lean` of `Exact/OddFields/`; its instance for the eigenfunction is
`integral_sum_inner_fderiv_rawEigenfunction_le` (`EigenGradientFinal.lean`):
`∫ ∑_k ⟨∂_k v_raw, ∂_k v_raw⟩ ≤ 1322/1000` from the 77 batches. The bound `d₀ ≤ 2`, which
these programs are for, follows with the lower bound `9/10` of the mass of `v_raw`: it is
`OddMatrix.gradVbarSq_le_two` (`ExactCert/OddMatrix/GradientTest.lean`), and (4.82) with no
hypothesis is `OddMatrix.grad_amplification_le` of the same module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The weighted partial sum of the gradient rows of the raw eigenfunction over the `β` rows of
batch `t`, `4t ≤ a < 4t + 4`, of the trapezoid rule with 306 intervals: triple `0` plus `2²⁰`
times triple `1`, for the family of the one field with the rows `eigenRad`, `eigenSw` in slots
of 202 bits, rounded by `2⁷⁵`. For the fields `0`, `0` it is on the grid `2⁻²⁹⁹` for numerators
on the grid `2⁻¹²⁷`. The rule has the rows `0` to `306`, so the batches are `t < 77`, and the
row `307` of the last batch has the weight `0`. -/
def eigenGradientPartial (t : ℕ) : ℕ → ℕ → ℤ :=
  gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 (fun _ ↦ eigenRad)
    (fun _ ↦ eigenSw) 202 75 (4 * t) 4

/-- **The check of batch `t` of the eigenfunction.** The partial sum of the batch is within
`2¹⁹²` of `2¹⁹²` times the signed slot `0` of width `128` of `S`. -/
def eigenGradientCheck (t S : ℕ) : Bool :=
  rowPartialCheckOf 1 192 (fun m ↦ signedSlot 128 m S) (eigenGradientPartial t)

/-- The stored value of batch `t` of the eigenfunction: the partial sum of the batch divided by
`2¹⁹²` and rounded, in one signed slot of width `128`. Compiled code computes it once; it
proves nothing, and the kernel tests it with `eigenGradientCheck`. -/
def eigenGradientSumsOf (t : ℕ) : ℕ :=
  rowPartialSums 1 192
    (gradientPartialArr 1 oddReciprocalTable 306 300 trigTableLiteral612 (fun _ ↦ eigenRad)
      (fun _ ↦ eigenSw) 202 75 (4 * t) 4)

end NavierStokes.Nonuniqueness.Exact.OddFields
