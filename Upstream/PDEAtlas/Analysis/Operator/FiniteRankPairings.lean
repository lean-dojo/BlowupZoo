/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankCapture
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Quadratic expressions in finitely many pairings: the best constant is a matrix constant

## Motivation

Let `M` be a symmetric positive semidefinite form, `g₁, …, gₙ` a finite family and `K` a real
matrix. What is the best constant `t` in `∑ₖₗ Kₖₗ M(gₖ, f) M(gₗ, f) ≤ t M(f, f)` for all `f`?

## The idea

The left side depends on `f` only through its pairings with the family, and the projection of
`f` onto the span of the family has the same pairings and a smaller `M(f, f)`. So it is enough
to take `f = ∑ₖ yₖ gₖ`. For such `f` the pairings are the entries of `W y`, with the Gram
matrix `W = (M(gₖ, gₗ))`, and `M(f, f) = yᵀ W y`. The inequality for all `f` is therefore the
matrix inequality `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`. With square roots the matrix
inequality reads `λmax(W^{1/2} K W^{1/2}) ≤ t`. The family may be dependent and the form
degenerate.

## Main results

* `form_pairings_le_iff` (all symmetric positive semidefinite forms, all finite families, all
  matrices `K`, all `t ≥ 0`): the inequality for all `f` holds if and only if the matrix
  inequality holds for all `y`.
* `abs_form_pairings_le_iff` (the same): the two-sided version, for the numerical radius.
* `form_sum_form_smul_le_iff` (all finite families `a`, `b` in two spaces): the norm of
  `T f = ∑ⱼ M(aⱼ, f) bⱼ` in a second form `N`. `N(T f, T f) ≤ t M(f, f)` for all `f` if and
  only if `(C y)ᵀ D (C y) ≤ t yᵀ C y` for all `y`, with the Gram matrices `C` of `a` and `D`
  of `b`.

## Relations

The reduction to the span is `le_mul_form_of_forall_mem_span`, which rests on the projection
`exists_sub_sum_smul_orthogonal`. The matrix of the form is `formMatrix`, with
`form_sum_smul_sum_smul`. The matrix inequality is the conclusion of
`CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper`, which certifies it from upper matrices of
`W` and `K`. So that certificate bounds the best constant, and by this file nothing is lost
between the matrix inequality and the inequality for all `f`.
`PDE.Analysis.dotProduct_mulVec_inner_le_of_upper` goes from the upper matrices to all `f` in
one step, for an inner product.

## What stays open

The matrix inequality is not rewritten with Mathlib's square root of a positive semidefinite
matrix. For an inner product space the form `M` has to be given as a continuous bilinear form.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Remark 8, p. 33.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Operator

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] {ι : Type*} [Fintype ι]

/-- The pairings of a combination `∑ᵢ yᵢ gᵢ` with the family `g` are the entries of `W y`, for
the Gram matrix `W = formMatrix M g g`. -/
theorem form_apply_sum_smul_eq_mulVec (M : H →L[ℝ] H →L[ℝ] ℝ) (g : ι → H) (y : ι → ℝ) :
    (fun k ↦ M (g k) (∑ i, y i • g i)) = formMatrix M g g *ᵥ y := by
  funext k
  rw [form_sum_smul_right, Matrix.mulVec_apply_eq_sum]
  exact sum_congr rfl fun i _ ↦ by rw [formMatrix_apply, mul_comm]

/-- **The best constant of a quadratic expression in pairings.** Let `M` be a symmetric
positive semidefinite form, `g` a finite family with Gram matrix `W`, `K` a matrix and `t ≥ 0`.
Then `∑ₖₗ Kₖₗ M(gₖ, f) M(gₗ, f) ≤ t M(f, f)` for all `f` if and only if
`(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`.

From left to right take `f = ∑ₖ yₖ gₖ`. From right to left the left side depends on `f` only
through its pairings, so `le_mul_form_of_forall_mem_span` reduces to `f` in the span. -/
theorem form_pairings_le_iff (M : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ f g, M f g = M g f)
    (hnonneg : ∀ f, 0 ≤ M f f) (g : ι → H) (K : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ f : H, (fun k ↦ M (g k) f) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) f) ≤ t * M f f) ↔
      ∀ y : ι → ℝ, (formMatrix M g g *ᵥ y) ⬝ᵥ K *ᵥ (formMatrix M g g *ᵥ y) ≤
        t * (y ⬝ᵥ formMatrix M g g *ᵥ y) := by
  constructor
  · intro h y
    have hy := h (∑ i, y i • g i)
    rw [form_apply_sum_smul_eq_mulVec M g y, form_sum_smul_sum_smul M g g y y] at hy
    exact hy
  · intro h f
    refine le_mul_form_of_forall_mem_span M hsymm hnonneg g
      (fun u ↦ (fun k ↦ M (g k) u) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) u)) (fun u v huv ↦ ?_) ht
      (fun u hu ↦ ?_) f
    · -- equal pairings give equal values
      have hpair : (fun k ↦ M (g k) u) = fun k ↦ M (g k) v := by
        funext k
        rw [hsymm (g k) u, hsymm (g k) v, huv k]
      change (fun k ↦ M (g k) u) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) u) =
        (fun k ↦ M (g k) v) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) v)
      rw [hpair]
    · -- on the span the inequality is the matrix inequality
      obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
      change (fun k ↦ M (g k) (∑ i, y i • g i)) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) (∑ i, y i • g i)) ≤
        t * M (∑ i, y i • g i) (∑ i, y i • g i)
      rw [form_apply_sum_smul_eq_mulVec M g y, form_sum_smul_sum_smul M g g y y]
      exact h y

/-- **The best two-sided constant of a quadratic expression in pairings.** With the hypotheses
of `form_pairings_le_iff`, `|∑ₖₗ Kₖₗ M(gₖ, f) M(gₗ, f)| ≤ t M(f, f)` for all `f` if and only if
`|(W y)ᵀ K (W y)| ≤ t yᵀ W y` for all `y`. It is `form_pairings_le_iff` for `K` and for `-K`. -/
theorem abs_form_pairings_le_iff (M : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ f g, M f g = M g f)
    (hnonneg : ∀ f, 0 ≤ M f f) (g : ι → H) (K : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ f : H, |(fun k ↦ M (g k) f) ⬝ᵥ K *ᵥ (fun k ↦ M (g k) f)| ≤ t * M f f) ↔
      ∀ y : ι → ℝ, |(formMatrix M g g *ᵥ y) ⬝ᵥ K *ᵥ (formMatrix M g g *ᵥ y)| ≤
        t * (y ⬝ᵥ formMatrix M g g *ᵥ y) := by
  have hneg : ∀ v : ι → ℝ, v ⬝ᵥ (-K) *ᵥ v = -(v ⬝ᵥ K *ᵥ v) := fun v ↦ by
    rw [Matrix.neg_mulVec, dotProduct_neg]
  have h1 := form_pairings_le_iff M hsymm hnonneg g K ht
  have h2 := form_pairings_le_iff M hsymm hnonneg g (-K) ht
  simp only [hneg] at h2
  constructor
  · intro h y
    have hlo := h2.mp (fun f ↦ by linarith [(abs_le.mp (h f)).1]) y
    have hup := h1.mp (fun f ↦ (abs_le.mp (h f)).2) y
    exact abs_le.mpr ⟨by linarith, hup⟩
  · intro h f
    have hlo := h2.mpr (fun y ↦ by linarith [(abs_le.mp (h y)).1]) f
    have hup := h1.mpr (fun y ↦ (abs_le.mp (h y)).2) f
    exact abs_le.mpr ⟨by linarith, hup⟩

/-- **The norm of a finite-rank map as a matrix constant.** Let `M` be a symmetric positive
semidefinite form on `H`, `N` a form on `H'`, `a` a finite family in `H` and `b` one in `H'`,
with the Gram matrices `C = formMatrix M a a` and `D = formMatrix N b b`, and `t ≥ 0`. For
`T f = ∑ⱼ M(aⱼ, f) bⱼ`, `N(T f, T f) ≤ t M(f, f)` for all `f` if and only if
`(C y)ᵀ D (C y) ≤ t yᵀ C y` for all `y`. With square roots the matrix inequality reads
`λmax(C^{1/2} D C^{1/2}) ≤ t`. -/
theorem form_sum_form_smul_le_iff {H' : Type*} [AddCommGroup H'] [Module ℝ H']
    [TopologicalSpace H'] (M : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ f g, M f g = M g f)
    (hnonneg : ∀ f, 0 ≤ M f f) (N : H' →L[ℝ] H' →L[ℝ] ℝ) (a : ι → H) (b : ι → H') {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ f : H, N (∑ j, M (a j) f • b j) (∑ j, M (a j) f • b j) ≤ t * M f f) ↔
      ∀ y : ι → ℝ, (formMatrix M a a *ᵥ y) ⬝ᵥ formMatrix N b b *ᵥ (formMatrix M a a *ᵥ y) ≤
        t * (y ⬝ᵥ formMatrix M a a *ᵥ y) := by
  refine Iff.trans (forall_congr' fun f ↦ ?_)
    (form_pairings_le_iff M hsymm hnonneg a (formMatrix N b b) ht)
  rw [form_sum_smul_sum_smul N b b (fun j ↦ M (a j) f) (fun j ↦ M (a j) f)]

end PDE.Analysis.Operator
