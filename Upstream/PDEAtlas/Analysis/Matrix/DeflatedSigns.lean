/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Matrix.DeflatedCertificate

/-!
# Signs of the basis in a deflated matrix and in a Gram form

## Motivation

A certificate of the deflated matrix `τ B - A + (A V) Λ⁻¹ (A V)ᵀ` is computed for a matrix `A`
in one basis. The matrix of the problem may be given in a basis whose vectors differ from it by
signs. Does the certificate have to be computed again?

## The idea

If `s i = ±1` and `A' i j = s i s j A i j`, then `A' = D A D` with `D = diag(s)` and `D² = 1`.
For a diagonal `B`, the form of the deflated matrix of `A'` with the columns `V` at a vector
`x` is the form of the deflated matrix of `A` with the columns `D V` at `D x`: each of its three
terms is unchanged. So a nonnegative form for `A` and the signed columns gives a nonnegative
form for `A'` and the columns as they are. The Gram form `Cᵀ (A - δ B) C - θ diag(μ)` on the
signed columns `C = D V` is, in the same way, the form of `A' - δ B` at the vector `V d` minus
`θ ∑ μⱼ dⱼ²`.

## Main results

* `deflatedMatrix_signs_dotProduct` (all matrices `A`, diagonal `B`, all columns, weights and
  signs with `s i ^ 2 = 1`): the two forms are equal.
* `gramMatrix_signs_dotProduct` (the same scope): the Gram form on the signed columns in terms of
  the signed matrix and the columns as they are.

## Relations

`deflatedMatrix`, `deflatedMatrix_dotProduct_eq` are those of `DeflatedCertificate.lean`, and
`gramMatrix_dotProduct_eq` is PDEAtlas's (`PDE/Analysis/Matrix/CenterCertificates.lean`). The
certificate of (4.74) and (4.75) of arXiv:2509.25116v3 uses `deflatedMatrix_signs_dotProduct`
for the signs `-1` of the toroidal modes of the authors' code (`evenK6_nonneg`, `oddK6_nonneg`),
and the lower bound of the retained eigenvalues uses `gramMatrix_signs_dotProduct`
(`even_retained_rayleigh_ge`, `odd_retained_rayleigh_ge`;
`NavierStokes/Nonuniqueness/ExactCert/Capture/`).

## What stays open

The matrix `B` is diagonal here. For a general `B` the statement holds with `D B D` in place of
`B`; it is not needed.
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Signs in a deflated matrix.** For signs `s` with `s i ^ 2 = 1`, the form of the deflated
matrix of `(s i s j A i j)` with a diagonal `B` and columns `V` at `x` is the form of the
deflated matrix of `A` with the columns `(s i V i j)` at `(s i x i)`. The proof compares the
three terms of `deflatedMatrix_dotProduct_eq`. -/
theorem deflatedMatrix_signs_dotProduct (A : _root_.Matrix ι ι ℝ) (e : ι → ℝ)
    (V : _root_.Matrix ι κ ℝ) (μ : κ → ℝ) (τ : ℝ) (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (x : ι → ℝ) :
    x ⬝ᵥ deflatedMatrix (Matrix.of fun i j ↦ s i * s j * A i j) (diagonal e) V μ τ *ᵥ x =
      (fun i ↦ s i * x i) ⬝ᵥ
        deflatedMatrix A (diagonal e) (Matrix.of fun i j ↦ s i * V i j) μ τ *ᵥ
          fun i ↦ s i * x i := by
  rw [deflatedMatrix_dotProduct_eq, deflatedMatrix_dotProduct_eq]
  have h1 : x ⬝ᵥ diagonal e *ᵥ x = (fun i ↦ s i * x i) ⬝ᵥ diagonal e *ᵥ fun i ↦ s i * x i := by
    simp only [dotProduct, mulVec_diagonal]
    refine sum_congr rfl fun i _ ↦ ?_
    calc x i * (e i * x i) = (s i ^ 2) * (x i * (e i * x i)) := by rw [hs i, one_mul]
      _ = _ := by ring
  have h2 : x ⬝ᵥ (Matrix.of fun i j ↦ s i * s j * A i j) *ᵥ x =
      (fun i ↦ s i * x i) ⬝ᵥ A *ᵥ fun i ↦ s i * x i := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  have h3 : ∀ j, (x ᵥ* ((Matrix.of fun i j ↦ s i * s j * A i j) * V)) j =
      ((fun i ↦ s i * x i) ᵥ* (A * Matrix.of fun i j ↦ s i * V i j)) j := by
    intro j
    simp only [vecMul, dotProduct, Matrix.mul_apply, of_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, h2]
  congr 1
  exact sum_congr rfl fun j _ ↦ by rw [h3 j]

/-- **Signs in a Gram form.** For signs `s` with `s i ^ 2 = 1`, the form of
`Cᵀ (P - δ diag(e)) C - θ diag(μ)` on the signed columns `C = (s i V i j)` at `d` is
`uᵀ A u - δ uᵀ diag(e) u - θ ∑ μⱼ dⱼ²` with `u = V d` and `A = (s i s j P i j)`. The proof writes
both sides as sums over the entries. -/
theorem gramMatrix_signs_dotProduct (P : _root_.Matrix ι ι ℝ) (e : ι → ℝ)
    (V : _root_.Matrix ι κ ℝ) (μ : κ → ℝ) (δ θ : ℝ) (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (d : κ → ℝ) :
    d ⬝ᵥ (((Matrix.of fun i j ↦ s i * V i j)ᵀ * (P - δ • diagonal e) *
        (Matrix.of fun i j ↦ s i * V i j) - θ • diagonal μ) *ᵥ d) =
      (V *ᵥ d) ⬝ᵥ (Matrix.of fun i j ↦ s i * s j * P i j) *ᵥ (V *ᵥ d) -
        δ * ((V *ᵥ d) ⬝ᵥ diagonal e *ᵥ (V *ᵥ d)) - θ * ∑ j, μ j * d j ^ 2 := by
  rw [gramMatrix_dotProduct_eq]
  congr 1
  have hu : ∀ k, ∑ i, (Matrix.of fun i j ↦ s i * V i j) k i * d i = s k * (V *ᵥ d) k := by
    intro k
    simp only [of_apply, mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [hu]
  generalize V *ᵥ d = u
  have h1 : u ⬝ᵥ (Matrix.of fun i j ↦ s i * s j * P i j) *ᵥ u =
      ∑ k, ∑ l, s k * u k * P k l * (s l * u l) := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  have h2 : u ⬝ᵥ diagonal e *ᵥ u = ∑ k, e k * u k ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have h3 : ∑ l, s k * u k * (P - δ • diagonal e) k l * (s l * u l) =
      ∑ l, s k * u k * P k l * (s l * u l) - δ * (s k ^ 2 * (e k * u k ^ 2)) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply, mul_sub,
      sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ,
      ite_true]
    ring
  rw [h3, hs k, one_mul]

end PDE.Analysis.Matrix
