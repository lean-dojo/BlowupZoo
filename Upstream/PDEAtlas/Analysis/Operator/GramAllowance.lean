/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankNorms
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms

/-!
# The norm of a combination whose coefficients are known up to an error

## Motivation

A vector `∑ⱼ yⱼ qⱼ` of a Hilbert space has coefficients `yⱼ = xⱼ + ⟪Eⱼ, v⟫`: a number `xⱼ` known
up to a radius `aⱼ`, plus the pairing of a small vector `Eⱼ` with a unit vector `v`. How large is
the combination, in terms of the Gram matrices of `q` and of `E`?

## The idea

The two parts are bounded separately. With `C` the Gram matrix of `q`,
`‖∑ⱼ xⱼ qⱼ‖² = xᵀ C x ≤ ∑ᵢⱼ aᵢ |Cᵢⱼ| aⱼ`, entry by entry. The second part is the finite-rank
operator `f ↦ ∑ⱼ ⟪Eⱼ, f⟫ qⱼ` at `v`, whose norm is at most the Hilbert-Schmidt bound
`√tr(R C)`, with `R` the Gram matrix of `E`.

## Main results

All for every real inner product space and all finite families (scope: all).

* `norm_sum_smul_sq_le_abs_gram`: `‖∑ⱼ xⱼ qⱼ‖² ≤ ∑ᵢⱼ aᵢ |⟪qᵢ, qⱼ⟫| aⱼ` if `|xⱼ| ≤ aⱼ`.
* `norm_sum_add_inner_smul_le`: `‖∑ⱼ (xⱼ + ⟪Eⱼ, v⟫) qⱼ‖ ≤ √σ + √τ` for `‖v‖ ≤ 1`, if
  `∑ᵢⱼ aᵢ |⟪qᵢ, qⱼ⟫| aⱼ ≤ σ` and `tr(R C) = ∑ᵢⱼ ⟪Eᵢ, Eⱼ⟫ ⟪qᵢ, qⱼ⟫ ≤ τ`.
* `sum_sum_mul_abs_mul_le_card_sq` (all finite index types, all real matrices of numbers): with
  one radius `a ≥ 0` and entries of absolute value at most `M`, the entrywise form is at most
  `n² · a M a` for `n` indices.

## Relations

Uses `finiteRank`, `finiteRank_apply` and `norm_finiteRank_le_sqrt_trace` of
`PDE/Analysis/Operator/FiniteRankNorms.lean`, and the trace of a product of Gram
matrices `PDE.Analysis.trace_gram_mul_gram` of
`Upstream/PDEAtlas/Analysis/InnerProductSpace/FiniteRankNorms.lean`. Used by
`NavierStokes.Nonuniqueness.Exact.November.norm_sourceError_le`
(`Exact/Candidates/AuxiliaryBound.lean`), the source allowance with the trace of the bound of
`M₅^v` of Hou, Wang and Yang. `ExactCert/OddMatrix/Enclosures.lean` uses
`sum_sum_mul_abs_mul_le_card_sq` for `25` fields.

## What stays open

The first bound is entrywise. The sharper bound by the spectral norm of `C` is
`norm_finiteRank_apply_sq_le_l2_opNorm`; it is not combined with the radii here.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Operator

open scoped Matrix RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ι : Type*} [Fintype ι]

/-- **A combination with coefficients inside radii.** If `|xⱼ| ≤ aⱼ` for every `j`, then
`‖∑ⱼ xⱼ qⱼ‖² ≤ ∑ᵢⱼ aᵢ |⟪qᵢ, qⱼ⟫| aⱼ`: the square of the norm is the quadratic form of the Gram
matrix, and each of its terms is bounded by its absolute value. -/
theorem norm_sum_smul_sq_le_abs_gram (q : ι → X) {x a : ι → ℝ} (hx : ∀ j, |x j| ≤ a j) :
    ‖∑ j, x j • q j‖ ^ 2 ≤ ∑ i, ∑ j, a i * |⟪q i, q j⟫| * a j := by
  have ha (k : ι) : 0 ≤ a k := (abs_nonneg _).trans (hx k)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  calc x i * (x j * ⟪q i, q j⟫) ≤ |x i * (x j * ⟪q i, q j⟫)| := le_abs_self _
    _ = |x i| * (|x j| * |⟪q i, q j⟫|) := by rw [abs_mul, abs_mul]
    _ ≤ a i * (a j * |⟪q i, q j⟫|) :=
        mul_le_mul (hx i) (mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ha i)
    _ = a i * |⟪q i, q j⟫| * a j := by ring

/-- **One radius and bounded entries.** If `|g i j| ≤ M` for all `i`, `j` of a finite index
type with `n` elements and `a ≥ 0`, then `∑ᵢⱼ a |g i j| a ≤ n² · (a M a)`: every term is at most
`a M a`. With `norm_sum_smul_sq_le_abs_gram` this bounds a combination whose coefficients are
all within `a` by `n √M a`. -/
theorem sum_sum_mul_abs_mul_le_card_sq {g : ι → ι → ℝ} {M a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ i j, |g i j| ≤ M) :
    ∑ i, ∑ j, a * |g i j| * a ≤ (Fintype.card ι : ℝ) ^ 2 * (a * M * a) := by
  calc ∑ i, ∑ j, a * |g i j| * a ≤ ∑ _i : ι, ∑ _j : ι, a * M * a :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg i j) ha) ha
    _ = (Fintype.card ι : ℝ) ^ 2 * (a * M * a) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **A combination whose coefficients are known up to an error.** Let `‖v‖ ≤ 1`, let
`|xⱼ| ≤ aⱼ`, let `∑ᵢⱼ aᵢ |⟪qᵢ, qⱼ⟫| aⱼ ≤ σ` and `∑ᵢⱼ ⟪Eᵢ, Eⱼ⟫ ⟪qᵢ, qⱼ⟫ ≤ τ`. Then

`‖∑ⱼ (xⱼ + ⟪Eⱼ, v⟫) qⱼ‖ ≤ √σ + √τ`.

The first part is `norm_sum_smul_sq_le_abs_gram`. The second part is the finite-rank operator
`f ↦ ∑ⱼ ⟪Eⱼ, f⟫ qⱼ` at `v`, bounded by its Hilbert-Schmidt norm `√tr(R C)`. -/
theorem norm_sum_add_inner_smul_le (q E : ι → X) {v : X} (hv : ‖v‖ ≤ 1) {x a : ι → ℝ}
    (hx : ∀ j, |x j| ≤ a j) {σ τ : ℝ} (hσ : ∑ i, ∑ j, a i * |⟪q i, q j⟫| * a j ≤ σ)
    (hτ : ∑ i, ∑ j, ⟪E i, E j⟫ * ⟪q i, q j⟫ ≤ τ) :
    ‖∑ j, (x j + ⟪E j, v⟫) • q j‖ ≤ √σ + √τ := by
  have hsplit : ∑ j, (x j + ⟪E j, v⟫) • q j = ∑ j, x j • q j + finiteRank E q v := by
    rw [finiteRank_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ add_smul _ _ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Real.le_sqrt_of_sq_le ((norm_sum_smul_sq_le_abs_gram q hx).trans hσ)
  · calc ‖finiteRank E q v‖ ≤ ‖finiteRank E q‖ * ‖v‖ := (finiteRank E q).le_opNorm v
      _ ≤ √(Matrix.gram ℝ E * Matrix.gram ℝ q).trace * 1 :=
          mul_le_mul (norm_finiteRank_le_sqrt_trace E q) hv (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ √τ := by
          rw [mul_one, PDE.Analysis.trace_gram_mul_gram]
          exact Real.sqrt_le_sqrt hτ

end PDE.Analysis.Operator
