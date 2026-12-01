/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankNorms
public import PDE.Analysis.Operator.FiniteRankNonlinear

/-!
# A bound of the coordinates of a finite family is a bound of its Gram matrix

## Motivation

A finite family `qⱼ` of a Hilbert space has two natural constants: the best `g` in
`∑ⱼ ⟪qⱼ, u⟫² ≤ g ‖u‖²` for all `u`, and the best `g` in `cᵀ G c ≤ g |c|²` for its Gram matrix `G`.
A paper may print one and a proof may use the other. Are they the same?

## The idea

Yes. Both are the squared norm of the map `u ↦ (⟪qⱼ, u⟫)ⱼ`, once as the map and once as its
adjoint `c ↦ ∑ⱼ cⱼ qⱼ`. From the coordinates to the Gram matrix: for `s = ∑ⱼ cⱼ qⱼ` one has
`‖s‖² = ∑ⱼ cⱼ ⟪qⱼ, s⟫ ≤ |c| (∑ⱼ ⟪qⱼ, s⟫²)^{1/2} ≤ |c| √g ‖s‖` by the Cauchy–Schwarz inequality,
so `‖s‖² ≤ g |c|²`, and `‖s‖² = cᵀ G c`. Only the bound at `u = s` is used.

## Main results

* `dotProduct_gram_mulVec_le_of_sum_sq_inner_le` (all finite families of a real inner product
  space, all coefficients `c`): `cᵀ G c ≤ g |c|²` from the coordinate bound at `∑ⱼ cⱼ qⱼ`.
* `dotProduct_gram_mulVec_le_iff_sum_sq_inner_le` (all finite families, `g ≥ 0`): the two
  bounds are equivalent.

## Relations

The other direction is `sum_sq_inner_le_of_gram_le`
(`PDE/Analysis/Operator/FiniteRankNonlinear.lean`), next to which this module belongs. The
identity `‖∑ⱼ cⱼ qⱼ‖² = cᵀ G c` is `Operator.norm_sq_sum_smul_eq_gram`.

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

open scoped RealInnerProductSpace
open Matrix

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A bound of the coordinates at a combination bounds the Gram quadratic form at its
coefficients**: if `∑ᵢ ⟪qᵢ, s⟫² ≤ g ‖s‖²` for `s = ∑ₖ cₖ qₖ`, then `cᵀ G c ≤ g ∑ᵢ cᵢ²`. -/
theorem dotProduct_gram_mulVec_le_of_sum_sq_inner_le (q : ι → H) {g : ℝ} (hg : 0 ≤ g)
    (c : ι → ℝ) (h : ∑ i, ⟪q i, ∑ k, c k • q k⟫ ^ 2 ≤ g * ‖∑ k, c k • q k‖ ^ 2) :
    c ⬝ᵥ (Matrix.gram ℝ q) *ᵥ c ≤ g * ∑ i, c i ^ 2 := by
  rw [← Operator.norm_sq_sum_smul_eq_gram]
  have hs : ‖∑ k, c k • q k‖ ^ 2 = ∑ i, c i * ⟪q i, ∑ k, c k • q k⟫ := by
    conv_lhs => rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
  generalize ∑ k, c k • q k = s at h hs ⊢
  have hc : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- Cauchy–Schwarz on the coefficients, then the bound of the coordinates.
  have h3 : ‖s‖ ^ 2 * ‖s‖ ^ 2 ≤ (g * ∑ i, c i ^ 2) * ‖s‖ ^ 2 :=
    calc ‖s‖ ^ 2 * ‖s‖ ^ 2 = (∑ i, c i * ⟪q i, s⟫) ^ 2 := by rw [← hs]; ring
      _ ≤ (∑ i, c i ^ 2) * ∑ i, ⟪q i, s⟫ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ i, c i ^ 2) * (g * ‖s‖ ^ 2) := mul_le_mul_of_nonneg_left h hc
      _ = (g * ∑ i, c i ^ 2) * ‖s‖ ^ 2 := by ring
  rcases (sq_nonneg ‖s‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hg hc
  · exact le_of_mul_le_mul_right h3 h0

/-- **The coordinate bound and the Gram bound of a finite family are equivalent**, for `g ≥ 0`:
`cᵀ G c ≤ g |c|²` for all `c` if and only if `∑ᵢ ⟪qᵢ, u⟫² ≤ g ‖u‖²` for all `u`. -/
theorem dotProduct_gram_mulVec_le_iff_sum_sq_inner_le (q : ι → H) {g : ℝ} (hg : 0 ≤ g) :
    (∀ c : ι → ℝ, c ⬝ᵥ (Matrix.gram ℝ q) *ᵥ c ≤ g * ∑ i, c i ^ 2) ↔
      ∀ u : H, ∑ i, ⟪q i, u⟫ ^ 2 ≤ g * ‖u‖ ^ 2 :=
  ⟨fun h u ↦ sum_sq_inner_le_of_gram_le q hg h u,
    fun h c ↦ dotProduct_gram_mulVec_le_of_sum_sq_inner_le q hg c (h _)⟩

end PDE.Analysis
