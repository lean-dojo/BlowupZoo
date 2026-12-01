/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankCapture

/-!
# The eigenvalue problem of two forms on a finite span, as a matrix problem

## Motivation

A Galerkin method solves `Q(φ, ψ) = λ E(φ, ψ)` for all `φ` in the span of a finite family. When
the family is orthonormal for `E`, is this the eigenvalue problem of the matrix of `Q`?

## The idea

Test with the members of the family. The matrix of `E` is the identity, so the coordinates `c`
of `ψ` satisfy `A c = λ c` with `A` the matrix of `Q`. Conversely, both sides are linear in
`φ`, and a member of the span is a combination of the family.

## Main results

* `formMatrix_eq_one` (scope: all finite families): the matrix of `E` on an `E`-orthonormal
  family is the identity.
* `forall_form_eq_iff_formMatrix_mulVec_eq` (scope: all finite families, all forms): the
  equivalence.

## Relations

`formMatrix` and `form_sum_smul_sum_smul` are those of `PDE.Analysis.Operator.FiniteRankCapture`.
`NavierStokes.Nonuniqueness.Exact.Ball.EigenTable.eigen_iff_matrix66` is the case of the matrix
(6.6) of Hou, Wang and Yang.

## What stays open

The family is finite and orthonormal. For a family that is only independent the problem is the
generalized one, `A c = λ B c`.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Section 6.3, pp. 63-64.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

namespace PDE.Analysis.Operator

open scoped Matrix

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The matrix of a form on a family that is orthonormal for it is the identity. -/
theorem formMatrix_eq_one (Eform : H →L[ℝ] H →L[ℝ] ℝ) (ψ : ι → H)
    (horth : ∀ i k, Eform (ψ i) (ψ k) = if i = k then 1 else 0) : formMatrix Eform ψ ψ = 1 := by
  ext i k
  rw [formMatrix_apply, horth, Matrix.one_apply]

/-- **A Galerkin eigenvalue problem is a matrix eigenvalue problem.** Let the finite family `ψ`
be orthonormal for the form `E`. For coordinates `c` and a number `lam`, the combination
`∑ₖ cₖ ψₖ` satisfies `Q(φ, ∑ₖ cₖ ψₖ) = lam E(φ, ∑ₖ cₖ ψₖ)` for every `φ` in the span of `ψ` if
and only if `A c = lam c`, where `A i k = Q(ψᵢ, ψₖ)`. -/
theorem forall_form_eq_iff_formMatrix_mulVec_eq (Eform Qform : H →L[ℝ] H →L[ℝ] ℝ) (ψ : ι → H)
    (horth : ∀ i k, Eform (ψ i) (ψ k) = if i = k then 1 else 0) (c : ι → ℝ) (lam : ℝ) :
    (∀ φ ∈ Submodule.span ℝ (Set.range ψ),
        Qform φ (∑ k, c k • ψ k) = lam * Eform φ (∑ k, c k • ψ k)) ↔
      formMatrix Qform ψ ψ *ᵥ c = lam • c := by
  constructor
  · intro h
    funext i
    have hi := h (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [form_sum_smul_right, form_sum_smul_right] at hi
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at hi
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hi]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [formMatrix_apply, mul_comm]
  · intro h φ hφ
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hφ
    rw [form_sum_smul_sum_smul, form_sum_smul_sum_smul, h, formMatrix_eq_one Eform ψ horth,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

end PDE.Analysis.Operator
