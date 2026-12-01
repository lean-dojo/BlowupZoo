/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Dual

/-!
# The projection onto finitely many weak eigenfunctions

## Motivation

A spectral method projects onto the span of finitely many eigenfunctions. Hou, Wang and Yang use
that their `L²` projection onto the span of ball modes is also an `H¹` projection. When is a
projection orthogonal for two inner products at once, and what does it do to the two norms?

## The idea

Let `B` be a symmetric form on `V`, let `j : V → H` map into an inner product space, and let
`w i` be weak eigenfunctions, `B (w i) v = λ_i ⟪j (w i), j v⟫`, whose images `j (w i)` are
orthogonal and nonzero. Put `P u = ∑ (⟪j (w i), j u⟫ / ‖j (w i)‖²) w i`. Then `u - P u` has no
component along any `j (w i)`, and by the eigenvalue equation `B (w i) (u - P u)` is `λ_i` times
that component, so it vanishes too. The cross terms drop out of both quadratic forms:
`‖j u‖² = ‖j (u - P u)‖² + ‖j (P u)‖²` and
`B u u = B (u - P u) (u - P u) + ∑ λ_i ⟪j (w i), j u⟫² / ‖j (w i)‖²`. So neither norm increases,
the second one as long as the `λ_i` are nonnegative.

## Main results

All of them hold for every finite family with the stated properties (scope: all).

* `eigenProjection`, `eigenProjection_mem_span`: the projection and its range.
* `inner_map_sub_eigenProjection`, `apply_sub_eigenProjection`: `u - P u` is orthogonal to the
  family in `H` and for `B`.
* `apply_sub_eigenProjection_self`, `apply_sub_eigenProjection_self_le`: the energy splits, and
  it does not increase.
* `norm_map_sub_eigenProjection_le`: `‖j (u - P u)‖ ≤ ‖j u‖`.
* `exists_forall_apply_eq_of_orthogonal`: on the span of a finite `B`-orthogonal family with
  `B (w k) (w k) ≠ 0` for every `k`, every continuous functional is represented by a vector of
  the span.

## Relations

The setting is that of `PDE.Analysis.Variational.MinMax` (`energy_sum_weakEigenfunctions`,
`sum_eigenvalue_mul_inner_sq_le`), without the normalization `j (u i) = b i` to an orthonormal
family. `NavierStokes.Nonuniqueness.Exact.Ball.SpectralData.projection` is this projection for
the ball modes, which gives (6.5) and the tail inequalities of the paper.

## What stays open

The family is finite. For a complete infinite family the same statements are Parseval's
identity, which `mul_norm_sq_le_energy_of_orthogonal` of LeanPDE uses.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.2.1, p. 31, and (6.5),
  pp. 62-63.
-/

@[expose] public section

noncomputable section

namespace PDE.Analysis.Variational

open scoped InnerProductSpace

variable {ι V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projection onto a finite family `w i`, `i ∈ s`, whose pivot images `j (w i)` are
orthogonal: `P u = ∑ i ∈ s, (⟪j (w i), j u⟫ / ‖j (w i)‖²) • w i`. With `ψ i = w i / ‖j (w i)‖`
this is `∑ ⟪ψ i, u⟫ ψ i`. -/
def eigenProjection (j : V →L[ℝ] H) (w : ι → V) (s : Finset ι) (u : V) : V :=
  ∑ i ∈ s, (⟪j (w i), j u⟫_ℝ / ‖j (w i)‖ ^ 2) • w i

variable (B : V →L[ℝ] StrongDual ℝ V) (j : V →L[ℝ] H) (w : ι → V) (s : Finset ι)
  (lambda : ι → ℝ)

/-- The projection lies in the span of the family. -/
theorem eigenProjection_mem_span (u : V) :
    eigenProjection j w s u ∈ Submodule.span ℝ (w '' (s : Set ι)) :=
  Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

variable {j w s}

/-- The pivot coordinates of the projection are those of the vector. -/
theorem inner_map_eigenProjection
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) {i : ι} (hi : i ∈ s) (u : V) :
    ⟪j (w i), j (eigenProjection j w s u)⟫_ℝ = ⟪j (w i), j u⟫_ℝ := by
  rw [eigenProjection, map_sum, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne i hi)))]
  · intro k hk hki
    rw [map_smul, inner_smul_right, horth i hi k hk hki.symm, mul_zero]
  · exact fun h ↦ absurd hi h

/-- **The projection is orthogonal in the pivot space**: `u - P u` is orthogonal to every
member of the family. -/
theorem inner_map_sub_eigenProjection
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) {i : ι} (hi : i ∈ s) (u : V) :
    ⟪j (w i), j (u - eigenProjection j w s u)⟫_ℝ = 0 := by
  rw [map_sub, inner_sub_right, inner_map_eigenProjection horth hne hi, sub_self]

variable {B lambda}

/-- **The projection is orthogonal for the form**: if the `w i` are weak eigenfunctions, then
`B (w i) (u - P u) = 0` for every member of the family. So `P` is at once the projection for the
pivot inner product and for `B`. -/
theorem apply_sub_eigenProjection
    (hweak : ∀ i ∈ s, ∀ v, B (w i) v = lambda i * ⟪j (w i), j v⟫_ℝ)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) {i : ι} (hi : i ∈ s) (u : V) :
    B (w i) (u - eigenProjection j w s u) = 0 := by
  rw [hweak i hi, inner_map_sub_eigenProjection horth hne hi, mul_zero]

/-- The form of the projection against any vector, in pivot coordinates. -/
theorem apply_eigenProjection
    (hweak : ∀ i ∈ s, ∀ v, B (w i) v = lambda i * ⟪j (w i), j v⟫_ℝ) (u v : V) :
    B (eigenProjection j w s u) v =
      ∑ i ∈ s, lambda i * (⟪j (w i), j u⟫_ℝ * ⟪j (w i), j v⟫_ℝ / ‖j (w i)‖ ^ 2) := by
  simp only [eigenProjection, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hweak i hi]
  ring

/-- **The energy splits**: `B (u - P u) (u - P u) = B u u - ∑ λ_i ⟪j (w i), j u⟫² / ‖j (w i)‖²`
for a symmetric form and weak eigenfunctions with orthogonal pivot images. -/
theorem apply_sub_eigenProjection_self (hsymm : ∀ v v', B v v' = B v' v)
    (hweak : ∀ i ∈ s, ∀ v, B (w i) v = lambda i * ⟪j (w i), j v⟫_ℝ)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) (u : V) :
    B (u - eigenProjection j w s u) (u - eigenProjection j w s u) =
      B u u - ∑ i ∈ s, lambda i * (⟪j (w i), j u⟫_ℝ ^ 2 / ‖j (w i)‖ ^ 2) := by
  have hP : B (eigenProjection j w s u) (u - eigenProjection j w s u) = 0 := by
    rw [apply_eigenProjection hweak]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_map_sub_eigenProjection horth hne hi, mul_zero, zero_div, mul_zero]
  rw [map_sub B, sub_apply, hP, sub_zero, map_sub, hsymm u (eigenProjection j w s u),
    apply_eigenProjection hweak]
  simp only [pow_two]

/-- **The projection does not increase the energy** when the eigenvalues of the family are
nonnegative: `B (u - P u) (u - P u) ≤ B u u`. -/
theorem apply_sub_eigenProjection_self_le (hsymm : ∀ v v', B v v' = B v' v)
    (hweak : ∀ i ∈ s, ∀ v, B (w i) v = lambda i * ⟪j (w i), j v⟫_ℝ)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) (hlambda : ∀ i ∈ s, 0 ≤ lambda i) (u : V) :
    B (u - eigenProjection j w s u) (u - eigenProjection j w s u) ≤ B u u := by
  rw [apply_sub_eigenProjection_self hsymm hweak horth hne]
  exact sub_le_self _ (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hlambda i hi) (by positivity))

/-- **The projection does not increase the pivot norm**: `‖j (u - P u)‖ ≤ ‖j u‖`. -/
theorem norm_map_sub_eigenProjection_le
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪j (w i), j (w k)⟫_ℝ = 0)
    (hne : ∀ i ∈ s, j (w i) ≠ 0) (u : V) :
    ‖j (u - eigenProjection j w s u)‖ ≤ ‖j u‖ := by
  have hperp : ⟪j (u - eigenProjection j w s u), j (eigenProjection j w s u)⟫_ℝ = 0 := by
    have hjP : j (eigenProjection j w s u) =
        ∑ i ∈ s, (⟪j (w i), j u⟫_ℝ / ‖j (w i)‖ ^ 2) • j (w i) := by
      simp only [eigenProjection, map_sum, map_smul]
    rw [hjP, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, real_inner_comm (j (w i)),
      inner_map_sub_eigenProjection horth hne hi, mul_zero]
  have hsq : ‖j u‖ ^ 2 =
      ‖j (u - eigenProjection j w s u)‖ ^ 2 + ‖j (eigenProjection j w s u)‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel u (eigenProjection j w s u), map_add]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (j (u - eigenProjection j w s u)) (j (eigenProjection j w s u)), hperp,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖j (eigenProjection j w s u)‖]) (norm_nonneg _)

/-- **Riesz representation on the span of an orthogonal family.** If the vectors `w k` of a
finite family are orthogonal for a form `B` and none has `B (w k) (w k) = 0`, then every
continuous functional `ℓ` is represented on their span by a vector `r` of the span:
`B r v = ℓ v` for all `v` in the span. The proof takes `r = ∑ (ℓ (w k) / B (w k) (w k)) • w k`. -/
theorem exists_forall_apply_eq_of_orthogonal [Finite ι] {B : V →L[ℝ] StrongDual ℝ V}
    {w : ι → V} (horth : ∀ i k, i ≠ k → B (w i) (w k) = 0) (hne : ∀ k, B (w k) (w k) ≠ 0)
    (ℓ : StrongDual ℝ V) :
    ∃ r ∈ Submodule.span ℝ (Set.range w), ∀ v ∈ Submodule.span ℝ (Set.range w),
      B r v = ℓ v := by
  classical
  cases nonempty_fintype ι
  refine ⟨∑ k, (ℓ (w k) / B (w k) (w k)) • w k, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), fun v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [horth k i hki, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), div_mul_cancel₀ _ (hne i)]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end PDE.Analysis.Variational
