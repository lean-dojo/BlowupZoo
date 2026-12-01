/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.CenterCertificates
public import Upstream.SymLean.Numerics.MatrixPerturbation

/-!
# The deflated matrix of a constrained Rayleigh quotient

## Motivation

Let `A` and `B` be the matrices of two quadratic forms on a trial space and let the columns of
`V` span a subspace. How does one matrix inequality bound the quotient `uᵀ A u / uᵀ B u` on the
vectors `u` with `Vᵀ Aᵀ u = 0`, without a basis of that constrained space?

## The idea

Put `S = τ B - A + (A V) Λ⁻¹ (A V)ᵀ` with `Λ = diag(μ)`. Its quadratic form is
`τ uᵀ B u - uᵀ A u + ∑ⱼ ((uᵀ A V)ⱼ)² / μⱼ`. On the constrained vectors the sum vanishes, so a
nonnegative form of `S` gives `uᵀ A u ≤ τ uᵀ B u` there, and a positive definite `S` gives the
strict inequality for `u ≠ 0`. The inequality on all vectors is the full-space deflated bound
`uᵀ A u - ∑ⱼ ((uᵀ A V)ⱼ)² / μⱼ ≤ τ uᵀ B u`. Nothing is assumed about the columns of `V` or the
numbers `μⱼ`: they may be approximate eigenpairs.

## Main results

* `deflatedMatrix_dotProduct_eq` (all matrices): the quadratic form of `S`.
* `dotProduct_mulVec_sub_le_of_deflatedMatrix_nonneg` (all matrices): a nonnegative form of `S`
  gives the full-space deflated bound.
* `dotProduct_mulVec_le_of_deflatedMatrix_nonneg`,
  `dotProduct_mulVec_lt_of_deflatedMatrix_posDef` (all matrices): on the vectors with
  `u ᵥ* (A * V) = 0`, `uᵀ A u ≤ τ uᵀ B u`, and `<` for `u ≠ 0` when `S` is positive definite.
* `vecMul_mul_eq_zero_iff_of_isSymm` (all symmetric `A`): the constraint reads `Vᵀ A u = 0`.

## Relations

`PDE.Analysis.Matrix.captureMatrix_dotProduct_eq` is `deflatedMatrix_dotProduct_eq` for a
diagonal `B = K diag(e)`, and both rest on `lowRank_dotProduct_eq`.
`PDE.Analysis.Operator.capture_matrix_of_quadForm_nonneg` proves the full-space bound from the
same matrix written entry by entry. The conclusion of
`dotProduct_mulVec_sub_le_of_deflatedMatrix_nonneg` is the hypothesis of
`PDE.Analysis.Operator.capture_bound_of_matrix`, which turns it into the bound `K₆` on the
`Q`-orthogonal complement of the captured modes. The nonnegative form of `S` comes from the
checks of `CAS.Numerics.CenterLDL` or from `captureMatrix_nonneg_of_center`.

## What stays open

The deflated bound is sufficient for the constrained one and is not equal to it in general.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, (4.19) and the display after
  it on pp. 32-33. <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Matrix

variable {ι : Type*} [Fintype ι]

/-- The deflated matrix `τ B - A + (A V) Λ⁻¹ (A V)ᵀ` of two form matrices `A`, `B`, columns `V`
and weights `Λ = diag(μ)`. -/
noncomputable def deflatedMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : _root_.Matrix ι ι ℝ)
    (V : _root_.Matrix ι κ ℝ) (μ : κ → ℝ) (τ : ℝ) : _root_.Matrix ι ι ℝ :=
  τ • B - A + (A * V) * diagonal (fun j ↦ (μ j)⁻¹) * (A * V)ᵀ

/-- The quadratic form of the deflated matrix:
`uᵀ S u = τ uᵀ B u - uᵀ A u + ∑ⱼ ((uᵀ A V)ⱼ)² / μⱼ`. -/
theorem deflatedMatrix_dotProduct_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : _root_.Matrix ι ι ℝ) (V : _root_.Matrix ι κ ℝ) (μ : κ → ℝ) (τ : ℝ) (u : ι → ℝ) :
    u ⬝ᵥ deflatedMatrix A B V μ τ *ᵥ u =
      τ * (u ⬝ᵥ B *ᵥ u) - u ⬝ᵥ A *ᵥ u + ∑ j, (u ᵥ* (A * V)) j ^ 2 / μ j := by
  rw [deflatedMatrix, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, smul_mulVec,
    dotProduct_smul, lowRank_dotProduct_eq, smul_eq_mul]
  rfl

/-- For a symmetric `A` the constraint `u ᵥ* (A * V) = 0` is `Vᵀ A u = 0`. -/
theorem vecMul_mul_eq_zero_iff_of_isSymm {κ : Type*} {A : _root_.Matrix ι ι ℝ} (hA : A.IsSymm)
    (V : _root_.Matrix ι κ ℝ) (u : ι → ℝ) :
    u ᵥ* (A * V) = 0 ↔ (Vᵀ * A) *ᵥ u = 0 := by
  rw [← mulVec_transpose, transpose_mul, hA.eq]

/-- **Full-space deflated bound.** If the deflated matrix has a nonnegative quadratic form, then
`uᵀ A u - ∑ⱼ ((uᵀ A V)ⱼ)² / μⱼ ≤ τ uᵀ B u` for every `u`. -/
theorem dotProduct_mulVec_sub_le_of_deflatedMatrix_nonneg {κ : Type*} [Fintype κ]
    [DecidableEq κ] {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {μ : κ → ℝ} {τ : ℝ}
    (hS : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ deflatedMatrix A B V μ τ *ᵥ u) (u : ι → ℝ) :
    u ⬝ᵥ A *ᵥ u - ∑ j, (u ᵥ* (A * V)) j ^ 2 / μ j ≤ τ * (u ⬝ᵥ B *ᵥ u) := by
  have h := hS u
  rw [deflatedMatrix_dotProduct_eq] at h
  linarith

/-- On the constrained vectors the low-rank term of the deflated form vanishes. -/
theorem sum_vecMul_sq_div_eq_zero {κ : Type*} [Fintype κ] {A : _root_.Matrix ι ι ℝ}
    {V : _root_.Matrix ι κ ℝ} (μ : κ → ℝ) {u : ι → ℝ} (horth : u ᵥ* (A * V) = 0) :
    ∑ j, (u ᵥ* (A * V)) j ^ 2 / μ j = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [horth, Pi.zero_apply]
  simp

/-- **Constrained bound.** If the deflated matrix has a nonnegative quadratic form, then
`uᵀ A u ≤ τ uᵀ B u` for every `u` with `u ᵥ* (A * V) = 0`. -/
theorem dotProduct_mulVec_le_of_deflatedMatrix_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {μ : κ → ℝ} {τ : ℝ}
    (hS : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ deflatedMatrix A B V μ τ *ᵥ u) {u : ι → ℝ}
    (horth : u ᵥ* (A * V) = 0) : u ⬝ᵥ A *ᵥ u ≤ τ * (u ⬝ᵥ B *ᵥ u) := by
  have h := dotProduct_mulVec_sub_le_of_deflatedMatrix_nonneg hS u
  rw [sum_vecMul_sq_div_eq_zero μ horth] at h
  linarith

/-- **Constrained bound with a margin.** If the deflated matrix has the lower bound `m > 0`,
then `uᵀ A u < τ uᵀ B u` for every `u ≠ 0` with `u ᵥ* (A * V) = 0`. -/
theorem dotProduct_mulVec_lt_of_deflatedMatrix_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {μ : κ → ℝ} {τ m : ℝ} (hm : 0 < m)
    (hS : ∀ u : ι → ℝ, m * (u ⬝ᵥ u) ≤ u ⬝ᵥ deflatedMatrix A B V μ τ *ᵥ u) {u : ι → ℝ}
    (hu : u ≠ 0) (horth : u ᵥ* (A * V) = 0) : u ⬝ᵥ A *ᵥ u < τ * (u ⬝ᵥ B *ᵥ u) := by
  have h := hS u
  rw [deflatedMatrix_dotProduct_eq, sum_vecMul_sq_div_eq_zero μ horth] at h
  have hpos : 0 < m * (u ⬝ᵥ u) := mul_pos hm (CAS.Numerics.dotProduct_self_pos_of_ne_zero hu)
  linarith

/-- **The deflated certificate.** If `S = τ B - A + (A V) Λ⁻¹ (A V)ᵀ` is positive definite,
then `uᵀ A u < τ uᵀ B u` for every `u ≠ 0` with `u ᵥ* (A * V) = 0`. This is the test of the
constant `K₆` of Hou, Wang and Yang as the authors' code runs it (`verify_general_eig`). -/
theorem dotProduct_mulVec_lt_of_deflatedMatrix_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {μ : κ → ℝ} {τ : ℝ}
    (hS : (deflatedMatrix A B V μ τ).PosDef)
    {u : ι → ℝ} (hu : u ≠ 0) (horth : u ᵥ* (A * V) = 0) :
    u ⬝ᵥ A *ᵥ u < τ * (u ⬝ᵥ B *ᵥ u) := by
  have h := hS.dotProduct_mulVec_pos hu
  rw [star_trivial, deflatedMatrix_dotProduct_eq, sum_vecMul_sq_div_eq_zero μ horth] at h
  linarith

end PDE.Analysis.Matrix
