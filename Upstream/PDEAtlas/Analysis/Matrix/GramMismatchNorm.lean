/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Matrix.GramMismatch
public import PDE.Analysis.Operator.FiniteRankCapture.TwoSided
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The spectral norm of the Gram mismatch from a Frobenius sum

## Motivation

The constant `ε₃ = ‖1 - G^{1/2} Λ⁻¹ G^{1/2}‖` of Hou, Wang and Yang ((4.16)) is a spectral norm
with matrix square roots. A computation with intervals reaches the entries of `G` and of
`Λ = diag(μ)`, not the square root. Which finite sum over the entries bounds `ε₃` as printed?

## The idea

The spectral norm of a symmetric matrix `M` is the supremum of `|xᵀ M x| / |x|²`. For
`M = 1 - S Λ⁻¹ S` with `S = G^{1/2}` and `x = S d`, the form is
`dᵀ G d - ∑ⱼ ((d G)ⱼ)² / μⱼ` and `|x|² = dᵀ G d`. When `G` is positive definite, every `x` is
`S d` for some `d`, so a bound of this form for every `d` bounds the norm. The Frobenius sum
`∑ᵢⱼ (G i j - δᵢⱼ μᵢ)² / (μᵢ μⱼ) ≤ e²` gives that bound, and for `e < 1` it also makes `G`
positive definite, because then `G ⪰ (1 - e) Λ`.

## Main results

All of them hold for every finite index type (scope: all).

* `l2_opNorm_le_of_forall_abs_dotProduct_mulVec_le`: `‖M‖ ≤ e` for a symmetric real matrix with
  `|xᵀ M x| ≤ e |x|²`.
* `gram_sub_sum_sq_div_eq`: the identity (B.1) with the square root.
* `l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le`: the norm bound from the form bound, for a
  positive definite `G`.
* `l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le_of_frobenius`: the norm bound from the
  Frobenius sum.

## Relations

`l2_opNorm_le_of_forall_abs_dotProduct_mulVec_le` is Mathlib's
`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient` for a matrix, and it is the converse of
`PDE.Analysis.Operator.abs_dotProduct_mulVec_le_l2_opNorm`.
`l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le` is the converse of
`PDE.Analysis.Operator.abs_gram_sub_sum_sq_div_le`, whose proof contains the identity
`gram_sub_sum_sq_div_eq`. The form bounds come from `abs_sub_sum_mul_sq_le_of_frobenius` and
`abs_sub_sum_sq_div_le_of_relative`.

## What stays open

The bound is not sharp: the Frobenius norm of `1 - Λ^{-1/2} G Λ^{-1/2}` can exceed its
spectral norm by the factor `√m`.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, (4.16), p. 32, and (B.1),
  p. 71. <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open Finset Matrix

namespace PDE.Analysis.Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped Matrix.Norms.L2Operator RealInnerProductSpace in
/-- The spectral norm of a real symmetric matrix is at most `e` when its quadratic form is:
`|xᵀ M x| ≤ e |x|²` for every `x` gives `‖M‖ ≤ e`. -/
theorem l2_opNorm_le_of_forall_abs_dotProduct_mulVec_le {M : _root_.Matrix κ κ ℝ}
    (hM : M.IsSymm) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x : κ → ℝ, |x ⬝ᵥ M *ᵥ x| ≤ e * (x ⬝ᵥ x)) : ‖M‖ ≤ e := by
  have hsymm : ((Matrix.toEuclideanCLM (𝕜 := ℝ) M : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) :
      EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ).IsSymmetric := by
    intro x y
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M y⟫
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [Matrix.cstar_norm_def, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsymm]
  refine ciSup_le fun x ↦ ?_
  have hx := h x.ofLp
  have hnum : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).reApplyInnerSelf x = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      Matrix.inner_toEuclideanCLM]
  have hden : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [ContinuousLinearMap.rayleighQuotient, hnum, hden, abs_div]
  rcases (abs_nonneg (x.ofLp ⬝ᵥ x.ofLp)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact he
  · rw [div_le_iff₀ h0]
    exact hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) he)

open scoped MatrixOrder in
/-- **The identity (B.1) with the square root.** For a positive semidefinite real matrix `G`
with square root `S` and `y = S d`,
`dᵀ G d - ∑ⱼ ((d G)ⱼ)² / μⱼ = yᵀ (1 - S diag(μ)⁻¹ S) y` and `dᵀ G d = |y|²`. -/
theorem gram_sub_sum_sq_div_eq {G : _root_.Matrix κ κ ℝ} (hG : G.PosSemidef) (μ : κ → ℝ)
    (d : κ → ℝ) :
    d ⬝ᵥ G *ᵥ d - ∑ j, (d ᵥ* G) j ^ 2 / μ j =
        (CFC.sqrt G *ᵥ d) ⬝ᵥ (1 - CFC.sqrt G * diagonal (fun j ↦ (μ j)⁻¹) * CFC.sqrt G) *ᵥ
          (CFC.sqrt G *ᵥ d) ∧
      d ⬝ᵥ G *ᵥ d = (CFC.sqrt G *ᵥ d) ⬝ᵥ (CFC.sqrt G *ᵥ d) := by
  set S := CFC.sqrt G with hS
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hG)
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hGt : Gᵀ = G := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hG.isHermitian
  set y := S *ᵥ d with hy
  have hvec : d ᵥ* S = y := by rw [← Matrix.mulVec_transpose, hSt]
  have hquad : d ⬝ᵥ G *ᵥ d = y ⬝ᵥ y := by
    rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  have hrow : d ᵥ* G = S *ᵥ y := by
    rw [← Matrix.mulVec_transpose, hGt, ← hSS, ← Matrix.mulVec_mulVec]
  have hsum : ∑ j, (d ᵥ* G) j ^ 2 / μ j =
      y ⬝ᵥ (S * Matrix.diagonal (fun j ↦ (μ j)⁻¹) * S) *ᵥ y := by
    rw [hrow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSt]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨?_, hquad⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hsum, ← hquad]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **The spectral norm of the Gram mismatch from its form.** Let `G` be positive definite. If
`|dᵀ G d - ∑ⱼ ((d G)ⱼ)² / μⱼ| ≤ e dᵀ G d` for every `d`, then
`‖1 - G^{1/2} diag(μ)⁻¹ G^{1/2}‖ ≤ e` in the spectral norm. This is the converse of
`PDE.Analysis.Operator.abs_gram_sub_sum_sq_div_le`: every vector is `G^{1/2} d` for some `d`. -/
theorem l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le {G : _root_.Matrix κ κ ℝ}
    (hG : G.PosDef) (μ : κ → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ d : κ → ℝ, |d ⬝ᵥ G *ᵥ d - ∑ j, (d ᵥ* G) j ^ 2 / μ j| ≤ e * (d ⬝ᵥ G *ᵥ d)) :
    ‖1 - CFC.sqrt G * diagonal (fun j ↦ (μ j)⁻¹) * CFC.sqrt G‖ ≤ e := by
  have hSS : CFC.sqrt G * CFC.sqrt G = G :=
    CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hG.posSemidef)
  have hSt : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hdet : IsUnit (CFC.sqrt G).det := by
    have h0 : (CFC.sqrt G * CFC.sqrt G).det ≠ 0 := by
      rw [hSS]
      exact hG.det_pos.ne'
    rw [Matrix.det_mul] at h0
    exact isUnit_iff_ne_zero.mpr fun hz ↦ h0 (by rw [hz, zero_mul])
  refine l2_opNorm_le_of_forall_abs_dotProduct_mulVec_le ?_ he fun y ↦ ?_
  · change (1 - CFC.sqrt G * diagonal (fun j ↦ (μ j)⁻¹) * CFC.sqrt G)ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hSt, Matrix.mul_assoc]
  · have hy : CFC.sqrt G *ᵥ ((CFC.sqrt G)⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    obtain ⟨h1, h2⟩ := gram_sub_sum_sq_div_eq hG.posSemidef μ ((CFC.sqrt G)⁻¹ *ᵥ y)
    have h3 := h ((CFC.sqrt G)⁻¹ *ᵥ y)
    rw [h1, h2, hy] at h3
    exact h3

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **The spectral norm of the Gram mismatch from a Frobenius sum.** Let `G` be positive
semidefinite and `μ` positive. If `∑ᵢⱼ (G i j - δᵢⱼ μᵢ)² / (μᵢ μⱼ) ≤ e²` with `0 ≤ e < 1`, then
`‖1 - G^{1/2} diag(μ)⁻¹ G^{1/2}‖ ≤ e`. The left side of the hypothesis is the squared Frobenius
norm of `1 - Λ^{-1/2} G Λ^{-1/2}`, a finite sum over the entries of `G`; the conclusion is the
constant `ε₃` of Hou, Wang and Yang, (4.16), as printed. -/
theorem l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le_of_frobenius {G : _root_.Matrix κ κ ℝ}
    (hG : G.PosSemidef) {μ : κ → ℝ} (hμ : ∀ j, 0 < μ j) {e : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (hF : ∑ i, ∑ j, (G i j - if i = j then μ i else 0) ^ 2 / (μ i * μ j) ≤ e ^ 2) :
    ‖1 - CFC.sqrt G * diagonal (fun j ↦ (μ j)⁻¹) * CFC.sqrt G‖ ≤ e := by
  have hGt : G.IsSymm := by
    change Gᵀ = G
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hG.isHermitian
  have hrel := abs_sub_sum_mul_sq_le_of_frobenius hμ he hF
  have hG0 : ∀ d : κ → ℝ, 0 ≤ d ⬝ᵥ G *ᵥ d := fun d ↦ by
    have h := hG.dotProduct_mulVec_nonneg d
    simpa using h
  have hpd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hG.isHermitian fun d hd ↦ ?_
    rw [star_trivial]
    have h1 := (abs_le.mp (hrel d)).1
    have hpos : 0 < ∑ j, μ j * d j ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
      exact sum_pos' (fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _))
        ⟨i, mem_univ i, mul_pos (hμ i) (sq_pos_of_ne_zero (by simpa using hi))⟩
    nlinarith
  exact l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le hpd μ he
    (abs_sub_sum_sq_div_le_of_relative hGt hG0 hμ he hrel)

end PDE.Analysis.Matrix
