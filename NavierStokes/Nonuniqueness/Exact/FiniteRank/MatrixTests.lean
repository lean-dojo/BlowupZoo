/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.Lemmas
public import NavierStokes.Nonuniqueness.Exact.Numerics.Matrix
public import Upstream.PDEAtlas.Analysis.Matrix.GramMismatchNorm

/-!
# The constants `K₆`, `ε₃`, `ε₄` of a setting from finite matrix inequalities

## Motivation

Section 4.5.1 of arXiv:2509.25116v3 certifies `K₆ ≤ 0.449`, `0.445` and `ε₃, ε₄ ≤ 2.8·10⁻⁷`
((4.74) to (4.76), p. 43). In Section 4.2 these constants are a supremum over a subspace, a
spectral norm with matrix square roots, and a quotient with the norms of Riesz representatives.
Which inequalities between finite matrices imply the three bounds, so that a computation with
the matrices of (6.6) proves them as printed?

## The idea

Let `A` and `B` be the matrices of `⟨·, Q ·⟩_Ω` and of the energy on the spectral basis, `C` the
coefficient columns of the retained modes and `Λ̄ = diag(λ̄)`.

* `K₆`: the test of p. 33 asks that `K₆ B - A + (A C) Λ̄⁻¹ (A C)ᵀ` has a nonnegative form. A
  centre matrix with a lower bound `margin` and a residue at most `margin` certify it.
* `ε₃`: with `G_Q = Cᵀ A C`, the Frobenius sum `∑ᵢⱼ (G_Q i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ e²` with
  `e < 1` gives `ε₃ ≤ e`.
* `‖I - G_E‖_F` is a finite sum over `G_E = Cᵀ B C`.
* `ε₄`: when the basis is orthogonal in the energy and the residue `rⱼ` lies in `V_N`, its
  energy is `∑ₖ P k j² / B k k` with `P k j = (A C - B C Λ̄) k j`, so `ε₄` is bounded by
  `ρ / √(1 - γ)` when `∑ⱼₖ (P k j / λ̄ⱼ)² / B k k ≤ ρ²` and `‖I - G_E‖_F ≤ γ < 1`.

## Main results

All of them hold for every setting (scope: all).

* `Setting.GQ_apply`, `Setting.GE_apply`: `G_Q = Cᵀ A C` and `G_E = Cᵀ B C`, entry by entry.
* `Setting.isK6_of_center`: (4.19) from the test of p. 33 with a centre and a residue.
* `Setting.ε₃_le_of_frobenius`: `ε₃ ≤ e` from the Frobenius sum.
* `Setting.gramDefect_le_of_frobenius`: `‖I - G_E‖_F ≤ γ` from the sum of squares.
* `Setting.energy_residue_eq`: the energy of a residue in `V_N`, for an energy-orthogonal basis.
* `Setting.ε₄_le`: `ε₄ ≤ ρ / √(1 - γ)`.

## Relations

`isK6_of_center` is `Numerics.k6_test_of_center` followed by `Setting.IsK6.of_forall_mem_span`.
`ε₃_le_of_frobenius` is
`PDE.Analysis.Matrix.l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le_of_frobenius` for the Gram
matrix of the modes, which is positive semidefinite by `posSemidef_formMatrix`. The bounds are
used by `Ball/MatrixProblem.lean` for the setting of the November data, where the basis is
orthogonal in the energy.

## What stays open

No matrix is computed here. The Frobenius bound of `ε₃` can lose the factor `√m` against the
spectral norm.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.15) to (4.19) and the display
  before Lemma 3, pp. 32-33; (4.74) to (4.76), p. 43.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.FiniteRank.Setting

open PDE.Analysis.Operator PDE.Analysis.Matrix
open scoped Matrix

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {N m : ℕ}
  (S : Setting X N m)

/-- `G_Q = Cᵀ A C`: the entries of the Gram matrix of the modes in `Q` are finite sums over the
matrix `A` of `Q` on the spectral basis. -/
theorem GQ_apply (i j : Fin m) :
    S.GQ i j = (fun k ↦ S.coeff k i) ⬝ᵥ formMatrix S.Q S.basis S.basis *ᵥ fun k ↦ S.coeff k j := by
  rw [GQ, formMatrix_apply, mode, mode, capturedMode, capturedMode, form_sum_smul_sum_smul]

/-- `G_E = Cᵀ B C`: the entries of the Gram matrix of the modes in the energy are finite sums
over the matrix `B` of the energy on the spectral basis. -/
theorem GE_apply (i j : Fin m) :
    S.GE i j =
      (fun k ↦ S.coeff k i) ⬝ᵥ formMatrix S.energy S.basis S.basis *ᵥ fun k ↦ S.coeff k j := by
  rw [GE, formMatrix_apply, mode, mode, capturedMode, capturedMode, form_sum_smul_sum_smul]

/-- **`K₆` from the test of p. 33.** Let `S₀` be a centre matrix with
`margin |x|² ≤ xᵀ S₀ x`, and let the form of `K₆ B - A + (A C) Λ̄⁻¹ (A C)ᵀ - S₀` be at most
`residue |x|²` in absolute value, with `residue ≤ margin`. Then `K₆` is an upper bound in
(4.19): `⟨u, Q u⟩_Ω ≤ K₆ ‖u‖²_{H¹(Ω),η₂}` for every `u ∈ V_N` that is `Q`-orthogonal to the
retained modes. `Ball/MatrixProblem.lean` reduces (4.74) and (4.75) to this test, and
`ExactCert/Capture/Final.lean` proves both (`November.even_capture_le`, `odd_capture_le`). -/
theorem isK6_of_center {K₆ : ℝ} {S₀ : Matrix (Fin N) (Fin N) ℝ} {margin residue : ℝ}
    (hcenter : ∀ x : Fin N → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin N → ℝ,
      |x ⬝ᵥ deflatedMatrix (formMatrix S.Q S.basis S.basis)
          (formMatrix S.energy S.basis S.basis) (Matrix.of S.coeff) S.eigenvalue K₆ *ᵥ x -
        x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) : S.IsK6 K₆ :=
  IsK6.of_forall_mem_span S (Numerics.k6_test_of_center S.energy S.Q S.basis S.coeff
    S.eigenvalue hcenter hresidue hsmall)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **`ε₃` from a Frobenius sum** ((4.16), p. 32). If the approximate eigenvalues are positive
and `∑ᵢⱼ (G_Q i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ e²` with `0 ≤ e < 1`, then
`ε₃ = ‖1 - G_Q^{1/2} Λ̄⁻¹ G_Q^{1/2}‖ ≤ e`. The sum is the squared Frobenius norm of
`1 - Λ̄^{-1/2} G_Q Λ̄^{-1/2}`. -/
theorem ε₃_le_of_frobenius (hev : ∀ j, 0 < S.eigenvalue j) {e : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (hF : ∑ i, ∑ j, (S.GQ i j - if i = j then S.eigenvalue i else 0) ^ 2 /
      (S.eigenvalue i * S.eigenvalue j) ≤ e ^ 2) : S.ε₃ ≤ e :=
  l2_opNorm_one_sub_sqrt_mul_diagonal_mul_sqrt_le_of_frobenius
    (posSemidef_formMatrix S.Q S.Q_symm S.Q_nonneg S.mode) hev he he1 hF

/-- **`‖I - G_E‖_F` from the sum of squares**: if `∑ᵢⱼ (G_E i j - δᵢⱼ)² ≤ γ²` and `0 ≤ γ`, then
`‖I - G_E‖_F ≤ γ`. -/
theorem gramDefect_le_of_frobenius {γ : ℝ} (hγ : 0 ≤ γ)
    (hF : ∑ i, ∑ j, (S.GE i j - if i = j then 1 else 0) ^ 2 ≤ γ ^ 2) : S.gramDefect ≤ γ := by
  rw [gramDefect, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨hγ, le_trans (le_of_eq ?_) hF⟩
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.sub_apply, Matrix.one_apply]
  ring

/-- **The energy of a residue in coordinates.** Let the spectral basis be orthogonal in the
energy with positive energies, and let the residue `rⱼ` lie in `V_N`. Then
`‖rⱼ‖²_{H¹(Ω),η₂} = ∑ₖ P k j² / ‖bₖ‖²_{H¹(Ω),η₂}` with
`P k j = ⟨ψ̄ⱼ, Q bₖ⟩_Ω - λ̄ⱼ ⟨ψ̄ⱼ, bₖ⟩_{H¹(Ω),η₂}`, the entry of `A C - B C Λ̄`. -/
theorem energy_residue_eq
    (horth : ∀ i k, i ≠ k → S.energy (S.basis i) (S.basis k) = 0)
    (hpos : ∀ k, 0 < S.energy (S.basis k) (S.basis k)) (j : Fin m)
    (hmem : S.residue j ∈ S.VN) :
    S.energy (S.residue j) (S.residue j) =
      ∑ k, (S.Q (S.mode j) (S.basis k) - S.eigenvalue j * S.energy (S.mode j) (S.basis k)) ^ 2 /
        S.energy (S.basis k) (S.basis k) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  -- the pairing of the residue with a basis function, from its definition
  have hP (k : Fin N) : S.energy (S.residue j) (S.basis k) =
      S.Q (S.mode j) (S.basis k) - S.eigenvalue j * S.energy (S.mode j) (S.basis k) := by
    have h := S.residue_eq j (S.basis k) (Submodule.subset_span ⟨k, rfl⟩)
    change S.Q (S.mode j) (S.basis k) = _ at h
    rw [h]
    change _ = S.eigenvalue j * S.energy (S.mode j) (S.basis k) + _ - _
    ring
  -- the same pairing from the coordinates
  have hck (k : Fin N) : S.energy (S.residue j) (S.basis k) =
      c k * S.energy (S.basis k) (S.basis k) := by
    rw [← hc, form_sum_smul_left, Finset.sum_eq_single k
      (fun i _ hi ↦ by rw [horth i k hi, mul_zero]) (fun h ↦ absurd (Finset.mem_univ k) h)]
  have hself : S.energy (S.residue j) (S.residue j) =
      ∑ k, c k * S.energy (S.residue j) (S.basis k) := by
    conv_lhs => rw [← hc]
    rw [form_sum_smul_right, hc]
  rw [hself]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := hck k
  have hne := (hpos k).ne'
  rw [← hP k, hk]
  field_simp

/-- **`ε₄` from the residues and the Gram defect** (Lemma 2, p. 32). If `‖I - G_E‖_F ≤ γ < 1`
and `∑ⱼ λ̄ⱼ⁻² ‖rⱼᵉ‖²_{H¹(Ω),η₂} ≤ ρ²` with `0 ≤ ρ`, then `ε₄ ≤ ρ / √(1 - γ)`. -/
theorem ε₄_le {γ ρ : ℝ} (hγ : S.gramDefect ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ)
    (hρ : ∑ j, S.energy (S.residue j) (S.residue j) / S.eigenvalue j ^ 2 ≤ ρ ^ 2) :
    S.ε₄ ≤ ρ / √(1 - γ) := by
  have h1 : √(∑ j, S.energy (S.residue j) (S.residue j) / S.eigenvalue j ^ 2) ≤ ρ :=
    Real.sqrt_le_iff.mpr ⟨hρ0, hρ⟩
  have h2 : √(1 - γ) ≤ √(1 - S.gramDefect) := Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 < √(1 - γ) := Real.sqrt_pos.mpr (by linarith)
  rw [ε₄]
  exact div_le_div₀ hρ0 h1 h3 h2

end NavierStokes.Nonuniqueness.Exact.FiniteRank.Setting
