/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PDE.Analysis.Normed.YoungSplit

/-!
# Young's inequality for a row of functions corrected by a multiple of a second row

## Motivation

A computation bounds the integral `∫ ∑ₖ |Aₖ|²` of a row of functions, for example the columns
of the gradient of a raw field, and the integral `∫ ∑ₖ |Bₖ|²` of a second row. The row of a
proof is the corrected row `Aₖ - t Bₖ`, for example the gradient of a field minus its
component along a unit function. Which bound of `∫ ∑ₖ |Aₖ - t Bₖ|²` do the two integrals give,
if nothing is known about the pairing of the two rows?

## The idea

For two vectors, `|a - t b|² ≤ (1 + η) |a|² + (1 + 1/η) t² |b|²` for every `η > 0`: the
triangle inequality, and `2 |a| |t b| ≤ η |a|² + |t b|² / η`. The sum over a finite row keeps
the inequality. So does the integral, which is monotone and linear on integrable functions.
Only the norms of the corrected row enter, and the squares are monotone, so the statement
takes any row `G` with `|Gₖ| ≤ |Aₖ - t Bₖ|` almost everywhere, for example the row
`-(Aₖ - t Bₖ)`. The row `G` need not be integrable: the integral of a function that is not
integrable is `0`, and the right side is not negative.

## Main results

* `sum_norm_sq_le_young_of_norm_le_sub_smul` (scope: all seminormed real vector spaces, every
  finite index set, all vectors, every `t` and every `η > 0`): if `|gₖ| ≤ |aₖ - t bₖ|` for all
  `k`, then `∑ₖ |gₖ|² ≤ (1 + η) ∑ₖ |aₖ|² + (1 + 1/η) t² ∑ₖ |bₖ|²`.
* `integral_sum_norm_sq_le_young_of_norm_le_sub_smul` (all measure spaces, all seminormed real
  vector spaces, every finite index set, all rows `G`, `A`, `B` of functions with the squared
  norms of `A` and `B` integrable, every `t` and every `η > 0`): if `|Gₖ| ≤ |Aₖ - t Bₖ|` almost
  everywhere for all `k`, then `∫ ∑ₖ |Gₖ|² ≤ (1 + η) ∫ ∑ₖ |Aₖ|² + (1 + 1/η) t² ∫ ∑ₖ |Bₖ|²`.

## Relations

The inequality for two vectors is `PDE.norm_sub_sq_le_young`
(`PDE/Analysis/Normed/YoungSplit.lean`). The form with a positive semidefinite matrix of
weights, for sums `Xⱼ + Yⱼ` of `L²` functions with values in an inner product space, is
`PDE.Analysis.sum_sum_mul_integral_inner_add_le` (`TraceFormSplit.lean` of this folder); the
statement here asks for no inner product and for no measurability beyond the integrability of
the squared norms. The expansions of `∫ ⟨u₁ - a w₁, u₂ - c w₂⟩`, which keep the pairings, are in
`InnerCombination.lean` of this folder. Two older statements follow from the second statement
here at a row of one function: PDEAtlas's `MeasureTheory.integral_sq_le_of_difference`
(`PDE/Analysis/MeasureTheory/Lp/IntegralEnergy.lean`; real functions, the multiple `-1`) and
BlowupZoo's `integral_norm_sq_sub_le_young`
(`NavierStokes/Nonuniqueness/Correction/FiniteRankReductions.lean`; functions on `ℝ³`, the
multiple `1`). The two links are not proved in Lean.
`NavierStokes.Nonuniqueness.Exact.November.dotProduct_gramGradOdd_mulVec_le_young`
(`Exact/Candidates/OddGradientProjection.lean`) is the case of the three columns of the
gradient of a combination of 25 fields, corrected by a multiple of the gradient of one field.

## What stays open

One correction row with one number `t` is stated. For a family of fields `ψⱼ - bⱼ v` and a
coefficient vector `c` the number is `t = ∑ⱼ cⱼ bⱼ`; the inequality of the two quadratic forms
in `c` that follows is not stated here as an inequality of matrices.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory

/-- **Young's inequality for a row of vectors corrected by a multiple of a second row.** For
all vectors `gₖ`, `aₖ`, `bₖ` of a seminormed real vector space, `k` in a finite index set, every
real `t` and every `η > 0`: if `‖gₖ‖ ≤ ‖aₖ - t • bₖ‖` for all `k`, then
`∑ₖ ‖gₖ‖² ≤ (1 + η) ∑ₖ ‖aₖ‖² + (1 + 1/η) (t² ∑ₖ ‖bₖ‖²)`. Each term is
`PDE.norm_sub_sq_le_young` for `aₖ` and `t • bₖ`, after the square of the hypothesis. -/
theorem sum_norm_sq_le_young_of_norm_le_sub_smul {E κ : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype κ] {g a b : κ → E} {t η : ℝ} (hη : 0 < η)
    (h : ∀ k, ‖g k‖ ≤ ‖a k - t • b k‖) :
    ∑ k, ‖g k‖ ^ 2 ≤ (1 + η) * ∑ k, ‖a k‖ ^ 2 + (1 + 1 / η) * (t ^ 2 * ∑ k, ‖b k‖ ^ 2) := by
  have hk : ∀ k, ‖g k‖ ^ 2 ≤ (1 + η) * ‖a k‖ ^ 2 + (1 + 1 / η) * (t ^ 2 * ‖b k‖ ^ 2) :=
    fun k ↦ by
      have h1 := PDE.norm_sub_sq_le_young (a k) (t • b k) hη
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
      exact (pow_le_pow_left₀ (norm_nonneg _) (h k) 2).trans h1
  refine (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Young's inequality for a row of functions corrected by a multiple of a second row, in
the integral.** For every measure space, all rows `G`, `A`, `B` of functions into a seminormed
real vector space, indexed by a finite set, with the squared norms of `A` and `B` integrable,
every real `t` and every `η > 0`: if `‖Gₖ(x)‖ ≤ ‖Aₖ(x) - t • Bₖ(x)‖` for all `k` at almost
every `x`, then `∫ ∑ₖ ‖Gₖ‖² ≤ (1 + η) ∫ ∑ₖ ‖Aₖ‖² + (1 + 1/η) (t² ∫ ∑ₖ ‖Bₖ‖²)`. No
measurability of the functions themselves and no integrability of the row `G` is asked. The
inequality at a point is `sum_norm_sq_le_young_of_norm_le_sub_smul`; the integral is monotone
on nonnegative functions below an integrable one, and linear. -/
theorem integral_sum_norm_sq_le_young_of_norm_le_sub_smul {α E κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {G A B : κ → α → E} {t η : ℝ} (hη : 0 < η)
    (hA : ∀ k, Integrable (fun x ↦ ‖A k x‖ ^ 2) μ)
    (hB : ∀ k, Integrable (fun x ↦ ‖B k x‖ ^ 2) μ)
    (h : ∀ᵐ x ∂μ, ∀ k, ‖G k x‖ ≤ ‖A k x - t • B k x‖) :
    ∫ x, ∑ k, ‖G k x‖ ^ 2 ∂μ ≤
      (1 + η) * ∫ x, ∑ k, ‖A k x‖ ^ 2 ∂μ + (1 + 1 / η) * (t ^ 2 * ∫ x, ∑ k, ‖B k x‖ ^ 2 ∂μ) := by
  have iA : Integrable (fun x ↦ ∑ k, ‖A k x‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hA k
  have iB : Integrable (fun x ↦ ∑ k, ‖B k x‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hB k
  have iR : Integrable (fun x ↦ (1 + η) * ∑ k, ‖A k x‖ ^ 2 +
      (1 + 1 / η) * (t ^ 2 * ∑ k, ‖B k x‖ ^ 2)) μ :=
    (iA.const_mul (1 + η)).add ((iB.const_mul _).const_mul (1 + 1 / η))
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖G k x‖) iR (by
    filter_upwards [h] with x hx
    exact sum_norm_sq_le_young_of_norm_le_sub_smul (g := fun k ↦ G k x) (a := fun k ↦ A k x)
      (b := fun k ↦ B k x) hη hx)
  rw [integral_add (iA.const_mul _) ((iB.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

end PDE.Analysis
