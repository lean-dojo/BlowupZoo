/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.MatrixPerturbation
public import Mathlib.Analysis.Matrix.Order

/-!
# Eigenvalue bounds of a symmetric matrix from bounds of its quadratic form

## Motivation

The certificates of this folder bound quadratic forms, `xᵀ A x ≤ μ |x|²`. A paper states the same
facts as `λmax(A) ≤ μ` and `λmin(A) ≥ μ`. Are the two forms the same statement for the
eigenvalues of Mathlib?

## The idea

Yes. An eigenvector `v` of a symmetric matrix with eigenvalue `λ` has `vᵀ A v = λ |v|²`, so a
bound of the form is a bound of every eigenvalue. In the other direction, if every eigenvalue is
at most `μ`, the spectrum of `μ I - A` is the set of the numbers `μ - λ`, all nonnegative, and a
symmetric matrix with nonnegative spectrum is positive semidefinite.

## Main results

* `eigenvalues_le_iff_quadFormLE` (all real symmetric matrices): every eigenvalue is at most `μ`
  if and only if `xᵀ A x ≤ μ |x|²` for all `x`.
* `le_eigenvalues_iff` (all real symmetric matrices): every eigenvalue is at least `μ` if and
  only if `μ |x|² ≤ xᵀ A x` for all `x`.
* `eigenvalues_lt_of_posDef_smul_one_sub` (all real symmetric matrices): if `t I - A` is
  positive definite, every eigenvalue of `A` is below `t`.
* `eigenvalues_le_of_center`, `le_eigenvalues_of_center` (all real symmetric matrices): Weyl's
  inequality, `λ(A) ≤ λmax(C) + r` and `λ(A) ≥ λmin(C) - r` when the form of `A - C` is at most
  `r |x|²` in absolute value.

## Relations

The eigenvalues are `Matrix.IsHermitian.eigenvalues`, with the eigenvectors of
`Matrix.IsHermitian.mulVec_eigenvectorBasis`. The step from eigenvalues to forms uses
`Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg` and
`Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues`. The bounds of forms come from
`CAS.Numerics.MatrixPerturbation`, and `QuadFormLE` is `CAS.Analysis.Matrix.QuadFormLE`.

## What stays open

Nothing here orders the eigenvalues or names the largest one. A statement `λmax(A) ≤ μ` is
written as `∀ i, hA.eigenvalues i ≤ μ`.
-/

@[expose] public section

open Finset Matrix CAS.Analysis.Matrix

namespace CAS.Numerics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chosen eigenvector `i` of a real symmetric matrix is not the zero vector. -/
theorem eigenvectorBasis_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    WithLp.ofLp (hA.eigenvectorBasis i) ≠ 0 :=
  (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)

/-- The quadratic form of a real symmetric matrix at its chosen eigenvector `i` is the
eigenvalue times the square sum of the eigenvector. -/
theorem dotProduct_mulVec_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    WithLp.ofLp (hA.eigenvectorBasis i) ⬝ᵥ A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i) =
      hA.eigenvalues i *
        (WithLp.ofLp (hA.eigenvectorBasis i) ⬝ᵥ WithLp.ofLp (hA.eigenvectorBasis i)) := by
  have hev : A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i) =
      hA.eigenvalues i • WithLp.ofLp (hA.eigenvectorBasis i) := hA.mulVec_eigenvectorBasis i
  rw [hev, dotProduct_smul, smul_eq_mul]

/-! ### From forms to eigenvalues -/

/-- If `xᵀ A x ≤ μ |x|²` for every `x`, every eigenvalue of the symmetric matrix `A` is at most
`μ`: take `x` an eigenvector. -/
theorem eigenvalues_le_of_quadFormLE {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (h : QuadFormLE A μ) (i : ι) : hA.eigenvalues i ≤ μ := by
  have hpos := dotProduct_self_pos_of_ne_zero (eigenvectorBasis_ne_zero hA i)
  have hle := h (WithLp.ofLp (hA.eigenvectorBasis i))
  rw [dotProduct_mulVec_eigenvectorBasis hA i] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- If `μ |x|² ≤ xᵀ A x` for every `x`, every eigenvalue of the symmetric matrix `A` is at least
`μ`. -/
theorem le_eigenvalues_of_forall_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (h : ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) (i : ι) : μ ≤ hA.eigenvalues i := by
  have hpos := dotProduct_self_pos_of_ne_zero (eigenvectorBasis_ne_zero hA i)
  have hle := h (WithLp.ofLp (hA.eigenvectorBasis i))
  rw [dotProduct_mulVec_eigenvectorBasis hA i] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- **Eigenvalues below `t`.** If `t I - A` is positive definite, every eigenvalue of the
symmetric matrix `A` is below `t`. This is what a passing `LDLᵀ` test of `t I - A` proves. -/
theorem eigenvalues_lt_of_posDef_smul_one_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {t : ℝ}
    (h : (t • (1 : Matrix ι ι ℝ) - A).PosDef) (i : ι) : hA.eigenvalues i < t := by
  have hv0 := eigenvectorBasis_ne_zero hA i
  have hpos := dotProduct_self_pos_of_ne_zero hv0
  have hlt := dotProduct_mulVec_lt_of_posDef_smul_one_sub h hv0
  rw [dotProduct_mulVec_eigenvectorBasis hA i] at hlt
  exact lt_of_mul_lt_mul_right hlt hpos.le

/-! ### From eigenvalues to forms -/

/-- If every eigenvalue of the symmetric matrix `A` is at most `μ`, then `μ I - A` is positive
semidefinite: a number `ν` in its spectrum has `μ - ν` in the spectrum of `A`, which is the set
of the eigenvalues. -/
theorem posSemidef_smul_one_sub_of_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {μ : ℝ} (h : ∀ i, hA.eigenvalues i ≤ μ) : (μ • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    ⟨(isHermitian_one.smul (IsSelfAdjoint.all μ)).sub hA, fun ν hν ↦ ?_⟩
  have hmem : μ - ν ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff] at hν ⊢
    rw [Algebra.algebraMap_eq_smul_one] at hν ⊢
    have e : ν • (1 : Matrix ι ι ℝ) - (μ • (1 : Matrix ι ι ℝ) - A) =
        -((μ - ν) • (1 : Matrix ι ι ℝ) - A) := by
      rw [sub_smul]
      abel
    have hν' : ¬IsUnit (-((μ - ν) • (1 : Matrix ι ι ℝ) - A)) := by
      rw [← e]
      exact hν
    exact fun hu ↦ hν' ((IsUnit.neg_iff _).mpr hu)
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hle := h i
  change 0 ≤ ν
  linarith

/-- If every eigenvalue of the symmetric matrix `A` is at least `μ`, then `A - μ I` is positive
semidefinite. -/
theorem posSemidef_sub_smul_one_of_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {μ : ℝ} (h : ∀ i, μ ≤ hA.eigenvalues i) : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    ⟨hA.sub (isHermitian_one.smul (IsSelfAdjoint.all μ)), fun ν hν ↦ ?_⟩
  have hmem : μ + ν ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff] at hν ⊢
    rw [Algebra.algebraMap_eq_smul_one] at hν ⊢
    have e : ν • (1 : Matrix ι ι ℝ) - (A - μ • (1 : Matrix ι ι ℝ)) =
        (μ + ν) • (1 : Matrix ι ι ℝ) - A := by
      rw [add_smul]
      abel
    have hν' : ¬IsUnit ((μ + ν) • (1 : Matrix ι ι ℝ) - A) := by
      rw [← e]
      exact hν
    exact hν'
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hle := h i
  change 0 ≤ ν
  linarith

/-- If every eigenvalue of the symmetric matrix `A` is at most `μ`, then `xᵀ A x ≤ μ |x|²` for
every `x`. -/
theorem quadFormLE_of_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (h : ∀ i, hA.eigenvalues i ≤ μ) : QuadFormLE A μ :=
  quadFormLE_of_posSemidef_smul_one_sub (posSemidef_smul_one_sub_of_eigenvalues_le hA h)

/-- If every eigenvalue of the symmetric matrix `A` is at least `μ`, then `μ |x|² ≤ xᵀ A x` for
every `x`. -/
theorem forall_le_of_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (h : ∀ i, μ ≤ hA.eigenvalues i) (x : ι → ℝ) : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have h1 := (posSemidef_sub_smul_one_of_le_eigenvalues hA h).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  linarith

/-- **The largest eigenvalue as a bound of the form.** For a real symmetric matrix, every
eigenvalue is at most `μ` if and only if `xᵀ A x ≤ μ |x|²` for every `x`. -/
theorem eigenvalues_le_iff_quadFormLE {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ} :
    (∀ i, hA.eigenvalues i ≤ μ) ↔ QuadFormLE A μ :=
  ⟨quadFormLE_of_eigenvalues_le hA, fun h i ↦ eigenvalues_le_of_quadFormLE hA h i⟩

/-- **The smallest eigenvalue as a bound of the form.** For a real symmetric matrix, every
eigenvalue is at least `μ` if and only if `μ |x|² ≤ xᵀ A x` for every `x`. -/
theorem le_eigenvalues_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ} :
    (∀ i, μ ≤ hA.eigenvalues i) ↔ ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  ⟨forall_le_of_le_eigenvalues hA, fun h i ↦ le_eigenvalues_of_forall_le hA h i⟩

/-! ### Weyl's inequality -/

/-- **Weyl's inequality, upper form.** If every eigenvalue of the symmetric matrix `C` is at
most `m` and `|xᵀ A x - xᵀ C x| ≤ r |x|²` for every `x`, every eigenvalue of the symmetric
matrix `A` is at most `m + r`. -/
theorem eigenvalues_le_of_center {A C : Matrix ι ι ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    {m r : ℝ} (hCm : ∀ i, hC.eigenvalues i ≤ m)
    (hR : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x)) (i : ι) :
    hA.eigenvalues i ≤ m + r :=
  eigenvalues_le_of_quadFormLE hA
    (fun x ↦ dotProduct_mulVec_le_of_center (quadFormLE_of_eigenvalues_le hC hCm) hR x) i

/-- **Weyl's inequality, lower form.** If every eigenvalue of the symmetric matrix `C` is at
least `m` and `|xᵀ A x - xᵀ C x| ≤ r |x|²` for every `x`, every eigenvalue of the symmetric
matrix `A` is at least `m - r`. -/
theorem le_eigenvalues_of_center {A C : Matrix ι ι ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    {m r : ℝ} (hCm : ∀ i, m ≤ hC.eigenvalues i)
    (hR : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x)) (i : ι) :
    m - r ≤ hA.eigenvalues i :=
  le_eigenvalues_of_forall_le hA
    (fun x ↦ dotProduct_mulVec_ge_of_center (forall_le_of_le_eigenvalues hC hCm) hR x) i

end CAS.Numerics
