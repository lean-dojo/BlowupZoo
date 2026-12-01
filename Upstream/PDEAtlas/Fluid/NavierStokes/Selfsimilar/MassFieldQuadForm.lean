/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldFiniteRank
public import PDE.Analysis.Operator.FiniteRankNorms
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination

/-!
# The quadratic form of a finite-rank map on square integrable fields

## Motivation

A finite-rank map sends a square integrable field `f` on `ℝⁿ` to `G f = ∑ⱼ ⟨f, qⱼ⟩ Xⱼ`. The norm
of its symmetric part is the supremum of `|⟨G f, f⟩| / ‖f‖²`. Which statement about the integrals
`∫ ⟨qᵢ, qⱼ⟩`, `∫ ⟨qᵢ, Xⱼ⟩` and `∫ ⟨Xᵢ, Xⱼ⟩` bounds `|∫ ⟨G f, f⟩|` for every `f`?

## The idea

Put the two families side by side, `w = (q, X)`, and let `W` be the matrix of the integrals
`∫ ⟨wₖ, wₗ⟩`. It is the Gram matrix of the classes in `L²(ℝⁿ)ⁿ`. The pairing `⟨G f, f⟩` is
`∑ⱼ ⟨f, qⱼ⟩ ⟨f, Xⱼ⟩`, the form of `K = ½ [[0, 1], [1, 0]]` at the pairings of `f` with `w`.
Remark 8 of Hou, Wang and Yang for vectors of a Hilbert space gives `|⟨G f, f⟩| ≤ θ ‖f‖²` from
`|(W α)ᵀ K (W α)| ≤ θ αᵀ W α` for all `α`, or from an upper matrix `U` of `W` and upper
matrices of `K` and `-K`. Norms and pairings of classes are integrals of functions.

## Main results

All for every dimension `n` and all finite families of square integrable fields (scope: all).

* `gram_massField`: a matrix with the entries `∫ ⟨wₖ, wₗ⟩` is the Gram matrix of the classes.
* `isSymm_of_integral_inner`, `dotProduct_mulVec_nonneg_of_integral_inner`: such a matrix is
  symmetric and its quadratic form is nonnegative.
* `integral_inner_sum_smul_eq_inner`: `∫ ⟨∑ⱼ cⱼ Xⱼ, f⟩` is the pairing of the classes.
* `integral_norm_sq_sum_coord_smul_le_of_gram`: `∫ |∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ|² ≤ t ∫ |f|²` from
  `(C α)ᵀ D (C α) ≤ t αᵀ C α`, with the matrices of the integrals themselves.
* `abs_integral_inner_sum_coord_smul_le_of_gram`: `|∫ ⟨∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ, f⟩| ≤ θ ∫ |f|²` from
  `|(W α)ᵀ K (W α)| ≤ θ αᵀ W α` with `K = swapHalf`.
* `integral_norm_sq_sum_smul_sumElim`: `∫ |∑ₖ xₖ wₖ|² = xᵀ W x` for the two families side by
  side, the form in which an upper matrix of `W` is used.
* `abs_integral_inner_sum_coord_smul_le_of_upper`: the same bound from an upper matrix `U` of
  `W`, upper matrices `V`, `V'` of `K` and `-K`, and the two inequalities
  `(U x)ᵀ V (U x) ≤ t xᵀ U x`, `(U x)ᵀ V' (U x) ≤ t xᵀ U x`, with `U` onto.

## Relations

The module continues `MassFieldFiniteRank.lean`, which has the bounds of `∫ |G f|²`. The
statements for vectors are `PDE.Analysis.Operator.norm_finiteRank_apply_sq_le_of_gram`,
`PDE.Analysis.Operator.abs_inner_finiteRank_le_of_gram` and
`PDE.Analysis.abs_inner_sum_inner_smul_le_of_upper`. The matrix inequality with `W` follows from
upper matrices by `CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper`. The bound of
`Θ_s^v` of the November data uses these results
(`NavierStokes.Nonuniqueness.Exact.November.thetaSBound_of_gram`). The matrix `W_r` of (4.78)
takes its Gram form, its symmetry and the sign of its form from `gram_massField`,
`isSymm_of_integral_inner` and `dotProduct_mulVec_nonneg_of_integral_inner`
(`Exact/Candidates/OddResidual.lean`); its bound is proved there with the classes.

## What stays open

The form of `integral_norm_sq_sum_coord_smul_le_of_gram` for fields with several columns (the
gradient) is not stated; `integral_sum_norm_sq_sum_coord_smul_le_of_upper` covers it with an
upper matrix that is onto.
-/

@[expose] public section

namespace NavierStokes.Selfsimilar

open MeasureTheory
open PDE.Analysis.Operator (swapHalf)
open scoped RealInnerProductSpace Matrix

variable {n : ℕ}

/-- **The Gram matrix of classes is the matrix of the integrals**: a matrix with the entries
`∫ ⟨wₖ, wₗ⟩`, for a family of square integrable fields, is the Gram matrix of their classes in
`L²(ℝⁿ)ⁿ`. -/
theorem gram_massField {κ : Type*} (w : κ → ℝ^n → ℝ^n) (hw : ∀ k, MemLp (w k) 2 volume)
    {W : Matrix κ κ ℝ} (hW : ∀ k l, W k l = ∫ x, ⟪w k x, w l x⟫) :
    Matrix.gram ℝ (fun k ↦ massField (w k) (hw k)) = W :=
  Matrix.ext fun k l ↦ by simp only [Matrix.gram_apply, inner_massField_massField, hW]

/-- A matrix with the entries `∫ ⟨wₖ, wₗ⟩`, for a family of fields, is symmetric. -/
theorem isSymm_of_integral_inner {κ : Type*} (w : κ → ℝ^n → ℝ^n) {W : Matrix κ κ ℝ}
    (hW : ∀ k l, W k l = ∫ x, ⟪w k x, w l x⟫) : W.IsSymm :=
  Matrix.IsSymm.ext fun k l ↦ by
    rw [hW k l, hW l k]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- The quadratic form of a matrix with the entries `∫ ⟨wₖ, wₗ⟩`, for a finite family of square
integrable fields, is nonnegative: `xᵀ W x` is `∫ |∑ₖ xₖ wₖ|²`. -/
theorem dotProduct_mulVec_nonneg_of_integral_inner {κ : Type*} [Fintype κ]
    (w : κ → ℝ^n → ℝ^n) (hw : ∀ k, MemLp (w k) 2 volume) {W : Matrix κ κ ℝ}
    (hW : ∀ k l, W k l = ∫ x, ⟪w k x, w l x⟫) (x : κ → ℝ) : 0 ≤ x ⬝ᵥ W *ᵥ x := by
  rw [← PDE.Analysis.integral_norm_sq_sum_smul hw hW x]
  exact integral_nonneg fun y ↦ sq_nonneg _

/-- The pairing of a combination of fields with `f` is the pairing of the combination of the
classes with the class of `f`: `∫ ⟨∑ⱼ cⱼ Xⱼ, f⟩ = ⟨∑ⱼ cⱼ [Xⱼ], [f]⟩`. -/
theorem integral_inner_sum_smul_eq_inner {ι : Type*} [Fintype ι] (X : ι → ℝ^n → ℝ^n)
    (hX : ∀ j, MemLp (X j) 2 volume) (c : ι → ℝ) {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∫ y, ⟪∑ j, c j • X j y, f y⟫ = ⟪∑ j, c j • massField (X j) (hX j), massField f hf⟫ := by
  have hs : MemLp (fun x ↦ ∑ j, c j • X j x) 2 volume :=
    memLp_finsetSum _ fun j _ ↦ (hX j).const_smul (c j)
  rw [sum_smul_massField X hX c hs, inner_massField_massField]

/-- **The norm of a finite-rank map from a matrix inequality**, on functions (Hou, Wang and
Yang, Remark 8). Let `C i j = ∫ ⟨qᵢ, qⱼ⟩` and `D i j = ∫ ⟨Xᵢ, Xⱼ⟩`. If
`(C α)ᵀ D (C α) ≤ t αᵀ C α` for every `α`, with `t ≥ 0`, then
`∫ |∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ|² ≤ t ∫ |f|²` for every square integrable `f`. No upper matrix is needed,
and `C` may be singular. -/
theorem integral_norm_sq_sum_coord_smul_le_of_gram {ι : Type*} [Fintype ι]
    (q X : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {C D : Matrix ι ι ℝ} (hC : ∀ i j, C i j = ∫ y, ⟪q i y, q j y⟫)
    (hD : ∀ i j, D i j = ∫ y, ⟪X i y, X j y⟫) {t : ℝ} (ht : 0 ≤ t)
    (hcert : ∀ α : ι → ℝ, (C *ᵥ α) ⬝ᵥ D *ᵥ (C *ᵥ α) ≤ t * (α ⬝ᵥ C *ᵥ α))
    {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∫ y, ‖∑ j, (∫ z, ⟪f z, q j z⟫) • X j y‖ ^ 2 ≤ t * ∫ y, ‖f y‖ ^ 2 := by
  have key := PDE.Analysis.Operator.norm_finiteRank_apply_sq_le_of_gram
    (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) ht
    (by rw [gram_massField q hq hC, gram_massField X hX hD]; exact hcert) (massField f hf)
  simpa only [PDE.Analysis.Operator.finiteRank_apply, inner_massField_comm, norm_sq_massField,
    norm_sq_sum_smul_massField X hX] using key

/-- The two families of classes side by side are the classes of the two families of fields
side by side. -/
theorem sumElim_massField {ι : Type*} (q X : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume)
    (hX : ∀ j, MemLp (X j) 2 volume) (hw : ∀ k, MemLp (Sum.elim q X k) 2 volume) :
    Sum.elim (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) =
      fun k ↦ massField (Sum.elim q X k) (hw k) := by
  funext k
  rcases k with j | j <;> rfl

/-- The two families of fields side by side are square integrable. -/
theorem memLp_two_sumElim {ι : Type*} {q X : ι → ℝ^n → ℝ^n} (hq : ∀ j, MemLp (q j) 2 volume)
    (hX : ∀ j, MemLp (X j) 2 volume) : ∀ k, MemLp (Sum.elim q X k) 2 volume := by
  rintro (j | j)
  · exact hq j
  · exact hX j

/-- The form of the Gram matrix of two families side by side: with
`W k l = ∫ ⟨w_k, w_l⟩` for the family `w` of the `qⱼ` followed by the `Xⱼ`,
`∫ |∑ₖ xₖ wₖ|² = xᵀ W x`. It is `PDE.Analysis.integral_norm_sq_sum_smul` for this family, stated
so that an upper matrix of `W` gives the hypothesis `hU` of
`abs_integral_inner_sum_coord_smul_le_of_upper`. -/
theorem integral_norm_sq_sum_smul_sumElim {ι : Type*} [Fintype ι] (q X : ι → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hW : ∀ k l, W k l = ∫ y, ⟪Sum.elim q X k y, Sum.elim q X l y⟫) (x : ι ⊕ ι → ℝ) :
    ∫ y, ‖∑ k, x k • Sum.elim q X k y‖ ^ 2 = x ⬝ᵥ W *ᵥ x :=
  PDE.Analysis.integral_norm_sq_sum_smul (memLp_two_sumElim hq hX) hW x

/-- **The quadratic form of a finite-rank map from a matrix inequality**, on functions (Hou,
Wang and Yang, Remark 8). Let `W` be the matrix of the integrals `∫ ⟨wₖ, wₗ⟩` of the family `w`,
the fields `qⱼ` followed by the fields `Xⱼ`, and `K` the matrix `swapHalf`. If
`|(W α)ᵀ K (W α)| ≤ θ αᵀ W α` for every `α`, then
`|∫ ⟨∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ, f⟩| ≤ θ ∫ |f|²` for every square integrable `f`. The left side is the
quadratic form of the symmetric part of the map. -/
theorem abs_integral_inner_sum_coord_smul_le_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q X : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hW : ∀ k l, W k l = ∫ y, ⟪Sum.elim q X k y, Sum.elim q X l y⟫) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcert : ∀ α : ι ⊕ ι → ℝ,
      |(W *ᵥ α) ⬝ᵥ swapHalf ι *ᵥ (W *ᵥ α)| ≤ θ * (α ⬝ᵥ W *ᵥ α))
    {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    |∫ y, ⟪∑ j, (∫ z, ⟪f z, q j z⟫) • X j y, f y⟫| ≤ θ * ∫ y, ‖f y‖ ^ 2 := by
  have hw := memLp_two_sumElim hq hX
  have hgram : Matrix.gram ℝ (Sum.elim (fun j ↦ massField (q j) (hq j))
      (fun j ↦ massField (X j) (hX j))) = W := by
    rw [sumElim_massField q X hq hX hw]
    exact gram_massField (Sum.elim q X) hw hW
  have key := PDE.Analysis.Operator.abs_inner_finiteRank_le_of_gram
    (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) hθ
    (by rw [hgram]; exact hcert) (massField f hf)
  rw [PDE.Analysis.Operator.finiteRank_apply, real_inner_comm, norm_sq_massField] at key
  simp only [inner_massField_comm] at key
  exact (congrArg (fun s : ℝ ↦ |s|)
    (integral_inner_sum_smul_eq_inner X hX (fun j ↦ ∫ z, ⟪f z, q j z⟫) hf)).le.trans key

/-- **The quadratic form of a finite-rank map from upper matrices**, on functions (Hou, Wang
and Yang, Remark 8, as their code tests it). Let `U` be above the Gram matrix of the family
`w`, the fields `qⱼ` followed by the fields `Xⱼ`, and onto. Let `V` and `V'` be above `K` and
`-K` for `K = ½ [[0, 1], [1, 0]]`, that is `∑ⱼ c (inl j) c (inr j) ≤ cᵀ V c` and
`-∑ⱼ c (inl j) c (inr j) ≤ cᵀ V' c`. If `(U x)ᵀ V (U x) ≤ t xᵀ U x` and the same for `V'`, with
`t ≥ 0`, then `|∫ ⟨∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ, f⟩| ≤ t ∫ |f|²` for every square integrable `f`. -/
theorem abs_integral_inner_sum_coord_smul_le_of_upper {ι : Type*} [Fintype ι]
    (q X : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {U V V' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι ⊕ ι → ℝ, ∫ y, ‖∑ k, x k • Sum.elim q X k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι ⊕ ι → ℝ, ∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V *ᵥ c)
    (hV' : ∀ c : ι ⊕ ι → ℝ, -∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V' *ᵥ c)
    (hcert : ∀ x : ι ⊕ ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hcert' : ∀ x : ι ⊕ ι → ℝ, (U *ᵥ x) ⬝ᵥ V' *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    |∫ y, ⟪∑ j, (∫ z, ⟪f z, q j z⟫) • X j y, f y⟫| ≤ t * ∫ y, ‖f y‖ ^ 2 := by
  have hw := memLp_two_sumElim hq hX
  have hnorm (x : ι ⊕ ι → ℝ) :
      ‖∑ k, x k • Sum.elim (fun j ↦ massField (q j) (hq j))
        (fun j ↦ massField (X j) (hX j)) k‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x := by
    rw [sumElim_massField q X hq hX hw]
    exact (norm_sq_sum_smul_massField (Sum.elim q X) hw x).trans_le (hU x)
  have key := PDE.Analysis.abs_inner_sum_inner_smul_le_of_upper
    (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) ht hnorm hV hV' hcert
    hcert' hsurj (massField f hf)
  rw [norm_sq_massField] at key
  simp only [inner_massField_comm] at key
  exact (congrArg (fun s : ℝ ↦ |s|)
    (integral_inner_sum_smul_eq_inner X hX (fun j ↦ ∫ z, ⟪f z, q j z⟫) hf)).le.trans key

end NavierStokes.Selfsimilar
