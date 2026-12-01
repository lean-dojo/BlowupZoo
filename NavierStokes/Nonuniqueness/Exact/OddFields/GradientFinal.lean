/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientTotal
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowFinal
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientModeRows

/-!
# The gradient form of a family of stored odd fields from the stored values of the batches

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, with other
numbers, a matrix above the Gram matrix `D i j = ∫ ∑ₖ ⟨∂ₖΦ_i, ∂ₖΦ_j⟩` of the gradients of the
odd inverse fields in the order of quadratic forms. The kernel checks stored integers against
the partial sums of the gradient programs, in batches of four rows of the trapezoid rule. Which
bound of the gradient form of a family of stored odd fields do stored values that pass these
checks give?

## The idea

Three statements are put together.

* The rounded rows stand for the exact rows: every slot of the five rows of the two triples,
  over `2^(D-r)`, is within `δ = gradientSlotError M D r d (gradientWeight M)` of the exact slot
  (`abs_sub_gradientRowStage_slot_le_gradientMode`).
* With such rows the gradient form of every combination `∑ⱼ cⱼ F j` is at most `4π s³ · π/(4N)`
  times `(1+η)/(2¹⁹⁵ σ²) · cᵀ R c + (1+1/η) · 2N · rowFormFiveConstant 150 · (2¹⁷ δ/s)² · n |c|²`.
  Here `R = gradientRowSum` is the sum over the rows `a ≤ N` of the rule of the row weight times
  the row Gram matrix of the first triple of rounded rows plus `2²⁰` times that of the second,
  and `σ = s · 2^(D-r)` (`sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram`).
* If the batches of four rows pass their checks, `cᵀ R c ≤ 2¹⁹² (cᵀ G c + n nb |c|²)` with the
  stored matrix `G` (`gradientRowSum_form_le`).

The factor of `cᵀ R c` in the second statement is not negative, so the third bound goes into
it.

## Main results

* `sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored` (scope: all families of `n` stored odd
  fields with `M` radial modes and 150 columns of one positive scale; all rules `N` with
  `2M + 6 < 2N`; all `M` with `slopeWeightMax M ≤ (4M+10) 2^11`; all data rows `FieldRows` on a
  grid `2^-D` in slots of width `w = r + 127`, `1 ≤ r ≤ D`, with a numerator bound that meets
  the two fit conditions; all sound literals of the rule `2N`; all tables that pass
  `oddReciprocalCheck 195 302`; all numbers `nb` of batches with `N < 4 nb`; all stored values
  that pass the `nb` checks; all `c`; all `η > 0`): the gradient form is at most
  `4π s³ · π/(4N) · ((1+η) 2¹⁹² / (2¹⁹⁵ σ²) (cᵀ G c + n nb |c|²) +
  (1+1/η) 2N rowFormFiveConstant 150 (2¹⁷ δ/s)² n |c|²)`.

## Relations

Uses `sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram` (`GradientRowFinal.lean`),
`abs_sub_gradientRowStage_slot_le_gradientMode` (`GradientModeRows.lean`) and
`gradientRowSum_form_le` with `FiniteRank.storedGram` (`GradientTotal.lean`). The definitions
are `gradientPartialOf`, `oddReciprocalCheck`, `slopeWeightMax` (`GradientPrograms.lean`),
`gradientSlotError` (`GradientSound.lean`), `gradientWeight` (`GradientCoefs.lean`),
`rowFormFiveConstant` (`GradientRowBound.lean`), `FieldRows` (`StageValues.lean`) and
`rowPartialCheckOf` (`Exact/Trial/MassRowPrograms.lean`). The twin for the mass form is
`integral_inner_sum_le_rowGramOf` (`Exact/OddFields/MassRows.lean`) with `rowSumOf_form_le`
(`Exact/Trial/MassFinal.lean`), which `sum_integral_inner_rawInverseOdd_le`
(`ExactCert/OddFields/MassFinal.lean`) puts together for one example. The instance of this
module at the November sizes is `sum_integral_fderiv_le_storedGram`
(`ExactCert/OddFields/GradientFinal.lean`), with `sum_integral_fderiv_rawInverseOdd_le` for the
25 odd inverse fields and `integral_sum_inner_fderiv_rawEigenfunction_le`
(`EigenGradientFinal.lean`) for the eigenfunction.

## What stays open

The checks of the batches are a hypothesis: this module holds for any stored values that pass
them and does not import a family of batches. The bound is from above only: it does not
enclose the entries of the Gram matrix. No number is evaluated here: `π`,
`rowFormFiveConstant 150` and `gradientSlotError` stay as they are. The slot bound `δ` uses the
bound `d` of the numerators for every term of a column, not the sum of the numerators of the
column.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound rowPartialCheckOf storedGram)
open scoped RealInnerProductSpace

/-- **The gradient form of a family of stored odd fields from the stored values of the
batches.** Let `F j` be `n` stored odd fields with `M` radial modes and 150 columns, of one
scale `s > 0`, with data rows `FieldRows` on the grid `2^-D` in slots of width `w = r + 127`,
`1 ≤ r ≤ D`, and a numerator bound `d` that meets the two fit conditions `h₁`, `h₂`. Let
`slopeWeightMax M ≤ (4M+10) 2^11`, let `N` be a rule with `2M + 6 < 2N`, `lit` a sound literal
of the rule `2N`, `T` a table that passes `oddReciprocalCheck 195 302`, and `nb` a number of
batches with `N < 4 nb`. If for every `t < nb` the stored value `sums t` passes the check
`rowPartialCheckOf n 192` of the batch of the four rows `4t, …, 4t + 3` of `gradientPartialOf`,
then for every `c` and every `η > 0`

`∑ᵢⱼ cᵢ cⱼ ∫ ∑ₖ ⟨∂ₖ v_i, ∂ₖ v_j⟩ ≤ 4π s³ · π/(4N) · ((1+η) / (2¹⁹⁵ (s 2^(D-r))²) ·
2¹⁹² (cᵀ G c + n nb |c|²) + (1+1/η) · 2N · rowFormFiveConstant 150 · (2¹⁷ δ/s)² · n |c|²)`

with the velocities `v_j` of the fields, the stored matrix `G = storedGram nb n sums` and
`δ = gradientSlotError M D r d (gradientWeight M)`. The right side is a quadratic form
`κ₁ cᵀ G c + κ₂ |c|²` of `c`, so the theorem gives a matrix above the Gram matrix of the
gradients of the fields in the order of quadratic forms, the kind of matrix that the bound
(4.82) of arXiv:2509.25116v3 needs for the odd inverse fields. The checks of the batches are
hypotheses, and the bound is from above only. The proof is
`sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram` with the slot bound
`abs_sub_gradientRowStage_slot_le_gradientMode`, and then `gradientRowSum_form_le` for the form
of the summed row Gram matrices, whose factor is not negative. -/
theorem sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored {M n : ℕ}
    (F : Fin n → CandidateCoefficients M 150) {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    {N : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    {T : ℕ} (hT : oddReciprocalCheck 195 302 T = true)
    {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ} (hrows : ∀ j, FieldRows (F j) D w d (rad j) (sw j))
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (2 * M) * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * M * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (hM : slopeWeightMax M ≤ (4 * M + 10) * 2 ^ 11)
    {lit : ℕ} (hlit : WordsSound (2 * N) lit)
    {nb : ℕ} (hnb : N < 4 * nb) (sums : ℕ → ℕ)
    (hsums : ∀ t < nb, rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m (sums t))
      (gradientPartialOf T N M lit rad sw w r (4 * t) 4) = true)
    (c : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      4 * Real.pi * s ^ 3 * (Real.pi / (4 * N)) *
        ((1 + η) * (1 / (2 ^ 195 * (s * 2 ^ (D - r)) ^ 2)) *
            (2 ^ 192 * (∑ i : Fin n, ∑ j : Fin n, (storedGram nb n sums i j : ℝ) * c i * c j +
              ((n : ℝ) * nb) * ∑ j, c j ^ 2)) +
          (1 + 1 / η) * (2 * N * (rowFormFiveConstant 150 *
            ((2 ^ 17 / s * gradientSlotError M D r d (gradientWeight M)) ^ 2 *
              (n * ∑ j, c j ^ 2))))) := by
  have h0N : 0 < N := by omega
  have key := sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram F hs hF hN hT hrows
    lit (fun a _ t q _ j l ↦ abs_sub_gradientRowStage_slot_le_gradientMode hrows hr hrw hrD h₁
      h₂ hM h0N hlit a t q j l) c hη
  have hA : (0 : ℝ) ≤ 4 * Real.pi * s ^ 3 * (Real.pi / (4 * N)) := by positivity
  have hK : (0 : ℝ) ≤ (1 + η) * (1 / (2 ^ 195 * (s * 2 ^ (D - r)) ^ 2)) := by positivity
  exact key.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (gradientRowSum_form_le hnb hsums c) hK) le_rfl) hA)

end NavierStokes.Nonuniqueness.Exact.OddFields
