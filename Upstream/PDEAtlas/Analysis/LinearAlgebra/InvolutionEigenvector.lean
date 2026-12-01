/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# An involution on a line of eigenvectors

## Motivation

An operator `A` commutes with an involution `R`, for instance a reflection of the space
variable. If an eigenvalue of `A` is simple, which symmetry do its eigenvectors have?

## The idea

`R` maps the eigenspace of `A` into itself, because `A (R v) = R (A v) = μ R v`. If the
eigenspace is the line spanned by `v₀`, then `R v₀ = c v₀` for a scalar `c`. Applying `R` again
gives `v₀ = c² v₀`, so `c = 1` or `c = -1`. By linearity every eigenvector `v` has `R v = v`, or
every eigenvector has `R v = -v`.

Only the line and the action of `R` on `v₀` enter. So the first two statements do not mention
`A`. They are made for a property `P` of vectors such that every vector with `P` is a multiple
of `v₀`. The operator may then be unbounded, or defined on a domain only, or given by a weak
equation: `P v` says that `v` is an eigenvector.

## Main results

Scope of each: all fields `K`, all vector spaces over `K`, all linear maps `R` with the stated
properties.

* `eq_one_or_eq_neg_one_of_apply_eq_smul`: if `R v = c v`, `R (R v) = v` and `v ≠ 0`, then
  `c = 1` or `c = -1`.
* `forall_apply_eq_or_forall_apply_eq_neg`: if every vector with `P` is a multiple of `v₀`, and
  `R v₀` has `P`, and `R (R v₀) = v₀`, then `R v = v` for all `v` with `P`, or `R v = -v` for all
  `v` with `P`.
* `forall_mem_eigenspace_apply_eq_or_neg`,
  `forall_mem_eigenspace_apply_eq_or_neg_of_finrank_eq_one`: the case of an endomorphism `A`
  that commutes with an involution `R`, with an eigenspace spanned by one vector, or of
  dimension one.
* `exists_hasEigenvector_apply_eq_or_neg`: for an eigenspace of dimension one there is an
  eigenvector `v` with `R v = v` or `R v = -v`.

## Relations

Uses `mul_self_eq_one_iff`, `Module.End.mem_eigenspace_iff` and `finrank_eq_one_iff'` of Mathlib.
Mathlib has the invariance of eigenspaces under a commuting map
(`Module.End.mapsTo_genEigenspace_of_comm`) but not the sign.
`NavierStokes.Nonuniqueness.Exact.Construction.isEvenInZ_or_isOddInZ_of_simple` applies
`forall_apply_eq_or_forall_apply_eq_neg` to the classical eigenfunctions of the linearized
self-similar Navier-Stokes operator at a profile that is even in `z` (Section 5.2 of Hou, Wang
and Yang, arXiv:2509.25116v3, p. 50).

## What stays open

For an eigenspace of dimension two or more the involution splits it into an even and an odd
part, when `2` is invertible. That decomposition is not stated here.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 5.2, p. 50.
-/

@[expose] public section

namespace PDE.Analysis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **An involution acts on an invariant line by a sign.** If a linear map `R` satisfies
`R v = c • v` and `R (R v) = v` for a vector `v ≠ 0`, then `c = 1` or `c = -1`. The proof applies
`R` twice: `v = R (R v) = c² • v`, so `c² = 1`. -/
theorem eq_one_or_eq_neg_one_of_apply_eq_smul {R : V →ₗ[K] V} {v : V} {c : K} (hv : v ≠ 0)
    (hc : R v = c • v) (hRR : R (R v) = v) : c = 1 ∨ c = -1 := by
  have h1 : R (R v) = (c * c) • v := by rw [hc, map_smul, hc, mul_smul]
  have h2 : (c * c) • v = v := h1.symm.trans hRR
  have h3 : c * c = 1 := by
    by_contra hne
    have h4 : (c * c - 1) • v = 0 := by rw [sub_smul, one_smul, h2, sub_self]
    have h5 := inv_smul_smul₀ (sub_ne_zero.mpr hne) v
    rw [h4, smul_zero] at h5
    exact hv h5.symm
  exact mul_self_eq_one_iff.mp h3

/-- **Vectors on a line that an involution preserves are all even or all odd.** Let `P` be a
property of vectors such that every vector with `P` is a multiple of one vector `v₀`. Let `R` be
a linear map such that `R v₀` has `P` and `R (R v₀) = v₀`. Then `R v = v` for every `v` with `P`,
or `R v = -v` for every `v` with `P`.

With `P v` the statement "`v` is an eigenvector of `A` for `μ`" this says: the eigenvectors of a
simple eigenvalue of an operator that commutes with the involution `R` are all even or all odd.
The operator does not occur, so it may be unbounded. The proof writes `R v₀ = c • v₀`, gets
`c = ±1` from `eq_one_or_eq_neg_one_of_apply_eq_smul`, and extends by linearity. -/
theorem forall_apply_eq_or_forall_apply_eq_neg {R : V →ₗ[K] V} {P : V → Prop} {v₀ : V}
    (hP : ∀ v, P v → ∃ c : K, v = c • v₀) (hR : P (R v₀)) (hRR : R (R v₀) = v₀) :
    (∀ v, P v → R v = v) ∨ (∀ v, P v → R v = -v) := by
  obtain ⟨c, hc⟩ := hP (R v₀) hR
  by_cases h0 : v₀ = 0
  · refine Or.inl fun v hv ↦ ?_
    obtain ⟨a, rfl⟩ := hP v hv
    rw [h0, smul_zero, map_zero]
  · rcases eq_one_or_eq_neg_one_of_apply_eq_smul h0 hc hRR with rfl | rfl
    · refine Or.inl fun v hv ↦ ?_
      obtain ⟨a, rfl⟩ := hP v hv
      rw [map_smul, hc, one_smul]
    · refine Or.inr fun v hv ↦ ?_
      obtain ⟨a, rfl⟩ := hP v hv
      rw [map_smul, hc, neg_smul, one_smul, smul_neg]

/-- **A simple eigenvalue of an operator that commutes with an involution.** Let the
endomorphisms `A` and `R` commute, let `R` be an involution, and let the eigenspace of `A` for
`μ` consist of multiples of one eigenvector `v₀`. Then `R v = v` for every eigenvector `v`, or
`R v = -v` for every eigenvector `v`. The eigenspace is invariant under `R` because
`A (R v₀) = R (A v₀) = μ • R v₀`; then `forall_apply_eq_or_forall_apply_eq_neg` applies. -/
theorem forall_mem_eigenspace_apply_eq_or_neg {A R : Module.End K V} (hAR : Commute A R)
    (hRR : Function.Involutive R) {μ : K} {v₀ : V} (hv₀ : v₀ ∈ A.eigenspace μ)
    (hspan : ∀ v ∈ A.eigenspace μ, ∃ c : K, v = c • v₀) :
    (∀ v ∈ A.eigenspace μ, R v = v) ∨ (∀ v ∈ A.eigenspace μ, R v = -v) := by
  have hR : R v₀ ∈ A.eigenspace μ := by
    have h1 := DFunLike.congr_fun hAR.eq v₀
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h1
    rw [Module.End.mem_eigenspace_iff] at hv₀ ⊢
    rw [h1, hv₀, map_smul]
  exact forall_apply_eq_or_forall_apply_eq_neg (P := fun v ↦ v ∈ A.eigenspace μ) hspan hR
    (hRR v₀)

/-- **A one-dimensional eigenspace of an operator that commutes with an involution.** Let the
endomorphisms `A` and `R` commute, let `R` be an involution, and let the eigenspace of `A` for
`μ` have dimension one. Then `R v = v` for every eigenvector `v`, or `R v = -v` for every
eigenvector `v`. This is `forall_mem_eigenspace_apply_eq_or_neg` with a spanning vector from
`finrank_eq_one_iff'`. -/
theorem forall_mem_eigenspace_apply_eq_or_neg_of_finrank_eq_one {A R : Module.End K V}
    (hAR : Commute A R) (hRR : Function.Involutive R) {μ : K}
    (h1 : Module.finrank K (A.eigenspace μ) = 1) :
    (∀ v ∈ A.eigenspace μ, R v = v) ∨ (∀ v ∈ A.eigenspace μ, R v = -v) := by
  obtain ⟨w, -, hw⟩ := finrank_eq_one_iff'.mp h1
  refine forall_mem_eigenspace_apply_eq_or_neg hAR hRR w.2 fun v hv ↦ ?_
  obtain ⟨c, hc⟩ := hw ⟨v, hv⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **An eigenvector of one parity.** Let the endomorphisms `A` and `R` commute, let `R` be an
involution, and let the eigenspace of `A` for `μ` have dimension one. Then `A` has an
eigenvector `v` for `μ` with `R v = v` or `R v = -v`. Every eigenvector has this property, by
`forall_mem_eigenspace_apply_eq_or_neg_of_finrank_eq_one`. -/
theorem exists_hasEigenvector_apply_eq_or_neg {A R : Module.End K V} (hAR : Commute A R)
    (hRR : Function.Involutive R) {μ : K} (h1 : Module.finrank K (A.eigenspace μ) = 1) :
    ∃ v, A.HasEigenvector μ v ∧ (R v = v ∨ R v = -v) := by
  obtain ⟨w, hw0, -⟩ := finrank_eq_one_iff'.mp h1
  have hne : (w : V) ≠ 0 := fun h ↦ hw0 (Submodule.coe_eq_zero.mp h)
  have hw : A.HasEigenvector μ (w : V) := Module.End.hasEigenvector_iff.mpr ⟨w.2, hne⟩
  rcases forall_mem_eigenspace_apply_eq_or_neg_of_finrank_eq_one hAR hRR h1 with h | h
  · exact ⟨w, hw, Or.inl (h w w.2)⟩
  · exact ⟨w, hw, Or.inr (h w w.2)⟩

end PDE.Analysis
