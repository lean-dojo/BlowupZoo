/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankCapture.TwoSided
public import NavierStokes.Nonuniqueness.Exact.Constants.Defs

/-!
# Lemmas 1, 2 and 3 of Hou, Wang and Yang: the estimates of the finite-rank approximation

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.2, pp. 30-33, and
Appendix B, pp. 71-73. The three lemmas read:

> **Lemma 1 (Quasi-orthonormal projection)** For any `f` with the orthogonal projection
> `f_lg^{Q,⊥} ∈ V_lg` such that `⟨f - f_lg^{Q,⊥}, Q ψ̄ⱼ⟩_Ω = 0`, we have the estimates
> `|‖Q^{1/2} f_lg^{Q,⊥}‖² - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩²_Ω| ⩽ ε₃ ‖λ_max(Q)‖_{L^∞} ‖f‖²_{L²(Ω)}` (4.15),
> with `ε₃ := ‖1ₘ - (G_Q)^{1/2} Λ̄⁻¹ (G_Q)^{1/2}‖` (4.16).
>
> **Lemma 2 (Quasi-orthogonality in `Q`- and `H¹`-inner products)** Define the residues `rⱼᵉ` of
> the approximate eigenvector problem by
> `⟨ψ̄ⱼ, Q v⟩_Ω = λ̄ⱼ ⟨ψ̄ⱼ, v⟩_{H¹(Ω),η₂} + ⟨rⱼᵉ, v⟩_{H¹(Ω),η₂}`, `v ∈ V_N`. For any `f ∈ V_lg` and
> `u` in `V_N` orthogonal to `V_lg` in the `Q`-inner product, we have
> `|⟨f, u⟩_{H¹(Ω),η₂}| ≤ ε₄ ‖f‖_{H¹(Ω),η₂} ‖u‖_{H¹(Ω),η₂}`, with
> `ε₄ := (∑ⱼ λ̄ⱼ⁻² ‖rⱼᵉ‖²_{H¹(Ω),η₂})^{1/2} / √(1 - ‖I - G_E‖_F)`, assuming `‖I - G_E‖_F < 1`.
>
> **Lemma 3 (Finite-rank approximation)** For `L_ap` defined by (4.14) and `L₂` defined by
> (4.11), we have the estimate for any `f` such that `P f = f`:
> `|⟨(L₂ - L_ap) f, f⟩| ⩽ M₁ ‖∇f‖²_{L²(ℝ³)} + M₂ ‖f‖²_{L²(ℝ³)}`, where
> `M₁ := K₅ + K₆ / (1 - ε₄)²`, `M₂ := η₂ M₁ + ε₃ ‖λ_max(Q)‖_{L^∞} + Θ_r` (4.20).

## Motivation

The compact part `L₂ = -P(Q ·)` of the linearized operator is replaced by a finite-rank operator
built from `m` approximate eigenfunctions of `Q`. How much of the coercivity of `L₁` does the
difference `L₂ - L_ap` cost, in terms of numbers that a computation can certify?

## The idea

All three lemmas are statements about three bilinear forms on the fields over `Ω`: the energy
`⟨·, ·⟩_{H¹(Ω),η₂}`, the mass `⟨·, ·⟩_{L²(Ω)}` and `⟨·, Q ·⟩_Ω`. `Setting` collects them with the
trial family, the retained modes and the approximate eigenvalues, and with the facts of
Section 4.2.1 that the lemmas use.

For `P f = f` one has `-⟨(L₂ - L_ap) f, f⟩ = I₁ + I₂ + I₃` (p. 73), with
`I₁ = ‖Q^{1/2}(f - f_lg^Q)‖²`, `I₂ = ‖Q^{1/2} f_lg^Q‖² - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩²` and
`I₃ = -∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩ ⟨f, rⱼ⟩`. Lemma 1 bounds `I₂` through the Gram matrix of `Q` on the
modes. Lemma 2 says that the retained span and its `Q`-complement in `V_N` are nearly orthogonal
in the energy; this gives (B.3), and with the tail bound (B.2) and the bound `K₆` on the
complement it gives (B.4), the bound of `I₁`. `I₃` is bounded by the definition of `Θ_r`.

## Main results

Every statement holds for all settings (scope: all).

* `Setting`: the objects and the standing facts of Section 4.2.1.
* `Q_sum_smul_mode_eq_GQ`, `abs_Q_sub_sum_sq_div_le`: (B.1) and Lemma 1 with (4.15), (4.16).
* `abs_energy_le_of_Q_orthogonal`: Lemma 2.
* `Q_le_of_mass_orthogonal`, `Q_le_of_energy_orthogonal`: the tail estimate, from (4.17).
* `IsK6.of_forall_mem_span`: the matrix characterization of `K₆` (pp. 32-33).
* `energy_split_le_of_Q_orthogonal`: the two inequalities of (B.3).
* `Q_sub_le_of_Q_orthogonal`: the bound of `I₁`.
* `abs_capture_sub_residual_le`: Lemma 3 with (4.20), in the form of the last display of Appendix B.

## Readings

* The forms live on a space `X` of fields over `Ω` that contains `V_N`. A field `f` on `ℝ³`
  enters through its restriction to `Ω`, and Lemma 3 takes the two numbers `‖∇f‖²_{L²(ℝ³)}`,
  `‖f‖²_{L²(ℝ³)}` and the pairings `⟨rⱼ, f⟩_{ℝ³}` as data that dominate the restriction. "The
  residual pairing in this definition is over `ℝ³`, including the part outside `Ω`" (p. 73).
* "The `L²`-projection `I_N` […] onto the space `V_N` is also an `H¹`-projection" (p. 31) is the
  field `orthogonal`: a field that is energy-orthogonal to `V_N` is mass-orthogonal to it.
* (4.17) is a supremum. `IsApproximationRate` and `IsK6` say that a number is an upper bound of
  the supremum of (4.17), respectively of (4.19); the certified values of Section 4.5.1 are such
  bounds.
* Lemma 2 is stated without `Q ⪰ 0`: its proof uses `λ̄ⱼ ≠ 0` only.
* (B.3) is proved with the factor `1 / (1 - ε₄²)`, which Pythagoras gives, and the printed
  `1 / (1 - ε₄)²` follows. (B.4) is taken from `PDE.Analysis.Operator.finiteRank_capture_le`,
  which runs the decomposition of Appendix B with the sharper factor.

## Relations

`abs_Q_sub_sum_sq_div_le` is `PDE.Analysis.Operator.abs_projection_sub_sum_sq_div_le` with the
constant of `abs_sub_sum_sq_div_le_l2_opNorm`, `abs_energy_le_of_Q_orthogonal` is
`form_sq_le_of_residual_frobenius`, and `abs_capture_sub_residual_le` is `abs_finiteRank_capture_le`
with the residual term added; `M1` and `M2` are the formulas of `Constants/Defs.lean`, which Section
4.5 evaluates. The level's own proof uses
`PDE.Analysis.Operator.finiteRank_capture_le_of_shift_gram` for a shifted `Q`; here `Q ⪰ 0` is
(4.70).

## What stays open

No setting is constructed here beyond `Setting.example`, which shows that the hypotheses can be
met. The settings of the November data are `November.evenSetting` and `November.oddSetting`
(`Exact/Ball/NovemberSetting.lean`), from the ball modes and the matrix `Q`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.FiniteRank

open PDE.Analysis.Operator
open scoped Matrix

set_option linter.missingDocs true

/-- **The setting of Section 4.2.1** (pp. 30-31): the forms on the fields over `Ω`, the trial
space `V_N`, the retained approximate eigenpairs `(λ̄ⱼ, ψ̄ⱼ)`, `j ⩽ m`, and the residues of the
approximate eigenvector problem. -/
structure Setting (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] (N m : ℕ) where
  /-- The energy inner product `⟨u, v⟩_{H¹(Ω),η₂}` of (1.19). -/
  energy : X →L[ℝ] X →L[ℝ] ℝ
  /-- The mass inner product `⟨u, v⟩_{L²(Ω)}`. -/
  mass : X →L[ℝ] X →L[ℝ] ℝ
  /-- The Dirichlet form `⟨∇u, ∇v⟩_{L²(Ω)}`. -/
  dirichlet : X →L[ℝ] X →L[ℝ] ℝ
  /-- The form `⟨u, Q v⟩_Ω`. -/
  Q : X →L[ℝ] X →L[ℝ] ℝ
  /-- The spectral energy weight `η₂` of (4.12). -/
  η₂ : ℝ
  /-- An upper bound of `‖λ_max(Q)‖_{L^∞}`, as in (4.72). -/
  lamQ : ℝ
  /-- The bound of `‖λ_max(Q)‖_{L^∞}` is not negative. -/
  lamQ_nonneg : 0 ≤ lamQ
  /-- The spectral basis functions of `V_N`. -/
  basis : Fin N → X
  /-- The coefficients of the retained eigenfunctions in the basis: `ψ̄ⱼ = ∑ₖ coeffₖⱼ basisₖ`. -/
  coeff : Fin N → Fin m → ℝ
  /-- The approximate eigenvalues `λ̄ⱼ`. -/
  eigenvalue : Fin m → ℝ
  /-- The residues `rⱼᵉ` of the approximate eigenvector problem (Lemma 2). -/
  residue : Fin m → X
  /-- (1.19): `‖u‖²_{H¹(Ω),η₂} = η₂ ‖u‖²_{L²(Ω)} + ‖∇u‖²_{L²(Ω)}`. -/
  energy_eq : ∀ u, energy u u = dirichlet u u + η₂ * mass u u
  /-- The energy inner product is symmetric. -/
  energy_symm : ∀ u v, energy u v = energy v u
  /-- The energy inner product is positive semidefinite. -/
  energy_nonneg : ∀ u, 0 ≤ energy u u
  /-- The mass inner product is positive semidefinite. -/
  mass_nonneg : ∀ u, 0 ≤ mass u u
  /-- `Q` is a symmetric matrix function. -/
  Q_symm : ∀ u v, Q u v = Q v u
  /-- (4.70): `Q ⪰ 0`. -/
  Q_nonneg : ∀ u, 0 ≤ Q u u
  /-- (4.72): `⟨u, Q u⟩_Ω ⩽ ‖λ_max(Q)‖_{L^∞} ‖u‖²_{L²(Ω)}`. -/
  Q_le : ∀ u, Q u u ≤ lamQ * mass u u
  /-- "The `L²`-projection `I_N` onto the space `V_N` is also an `H¹`-projection" (p. 31): a
  field that is energy-orthogonal to `V_N` is mass-orthogonal to `V_N`. -/
  orthogonal : ∀ u, (∀ k, energy u (basis k) = 0) → ∀ k, mass u (basis k) = 0
  /-- The approximate eigenvalues are not zero. -/
  eigenvalue_ne_zero : ∀ j, eigenvalue j ≠ 0
  /-- The definition of the residues (Lemma 2):
  `⟨ψ̄ⱼ, Q v⟩_Ω = λ̄ⱼ ⟨ψ̄ⱼ, v⟩_{H¹(Ω),η₂} + ⟨rⱼᵉ, v⟩_{H¹(Ω),η₂}` for `v ∈ V_N`. -/
  residue_eq : ∀ j, ∀ v ∈ Submodule.span ℝ (Set.range basis),
    Q (capturedMode basis coeff j) v =
      eigenvalue j * energy (capturedMode basis coeff j) v + energy (residue j) v

namespace Setting

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {N m : ℕ}
  (S : Setting X N m)

/-- The retained approximate eigenfunction `ψ̄ⱼ ∈ V_N`. -/
def mode (j : Fin m) : X := capturedMode S.basis S.coeff j

/-- The trial space `V_N`, spanned by the spectral basis functions. -/
def VN : Submodule ℝ X := Submodule.span ℝ (Set.range S.basis)

/-- The retained space `V_lg = span{ψ̄ⱼ}`. -/
def Vlg : Submodule ℝ X := Submodule.span ℝ (Set.range S.mode)

/-- `V_lg ⊆ V_N`. -/
theorem Vlg_le_VN : S.Vlg ≤ S.VN := span_capturedMode_le S.basis S.coeff

/-- The Gram matrix `G_E = (⟨ψ̄ᵢ, ψ̄ⱼ⟩_{H¹(Ω),η₂})` (p. 31). -/
def GE : Matrix (Fin m) (Fin m) ℝ := formMatrix S.energy S.mode S.mode

/-- The Gram matrix `G_Q = (⟨ψ̄ᵢ, Q ψ̄ⱼ⟩_Ω)` (p. 31). -/
def GQ : Matrix (Fin m) (Fin m) ℝ := formMatrix S.Q S.mode S.mode

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **(4.16)**: `ε₃ := ‖1ₘ - (G_Q)^{1/2} Λ̄⁻¹ (G_Q)^{1/2}‖`, the spectral norm, "measuring how
close the approximate eigenpairs are to satisfying exact orthonormality in the `Q`-geometry". -/
def ε₃ : ℝ :=
  ‖1 - CFC.sqrt S.GQ * Matrix.diagonal (fun j ↦ (S.eigenvalue j)⁻¹) * CFC.sqrt S.GQ‖

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius distance `‖I - G_E‖_F` of the energy Gram matrix from the identity. -/
def gramDefect : ℝ := ‖(1 : Matrix (Fin m) (Fin m) ℝ) - S.GE‖

/-- **The constant of Lemma 2**:
`ε₄ := (∑ⱼ λ̄ⱼ⁻² ‖rⱼᵉ‖²_{H¹(Ω),η₂})^{1/2} / √(1 - ‖I - G_E‖_F)`. -/
def ε₄ : ℝ :=
  √(∑ j, S.energy (S.residue j) (S.residue j) / S.eigenvalue j ^ 2) / √(1 - S.gramDefect)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- `ε₃` is a norm, so it is not negative. -/
theorem ε₃_nonneg : 0 ≤ S.ε₃ := norm_nonneg _

/-- `ε₄` is a quotient of square roots, so it is not negative. -/
theorem ε₄_nonneg : 0 ≤ S.ε₄ := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `ε₄² = (∑ⱼ λ̄ⱼ⁻² ‖rⱼᵉ‖²) / (1 - ‖I - G_E‖_F)` when `‖I - G_E‖_F < 1`. -/
theorem ε₄_sq (hG : S.gramDefect < 1) :
    S.ε₄ ^ 2 = (∑ j, S.energy (S.residue j) (S.residue j) / S.eigenvalue j ^ 2) /
      (1 - S.gramDefect) := by
  rw [ε₄, div_pow, Real.sq_sqrt (sub_pos.mpr hG).le, Real.sq_sqrt
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (S.energy_nonneg _) (sq_nonneg _))]

/-! ### Lemma 1 -/

/-- **(B.1)**: for `f_lg = ∑ⱼ dⱼ ψ̄ⱼ`, `‖Q^{1/2} f_lg‖² = Dᵀ G_Q D` and
`⟨f_lg, Q ψ̄ⱼ⟩_Ω = (Dᵀ G_Q)ⱼ`, so that `∑ⱼ λ̄ⱼ⁻¹ ⟨f_lg, Q ψ̄ⱼ⟩² = |Λ̄^{-1/2} G_Q D|²`. -/
theorem Q_sum_smul_mode_eq_GQ (d : Fin m → ℝ) :
    S.Q (∑ j, d j • S.mode j) (∑ j, d j • S.mode j) = d ⬝ᵥ S.GQ *ᵥ d ∧
      ∀ j, S.Q (∑ i, d i • S.mode i) (S.mode j) = (d ᵥ* S.GQ) j :=
  ⟨form_sum_smul_sum_smul S.Q S.mode S.mode d d, fun j ↦ by
    simp [GQ, Matrix.vecMul, dotProduct]⟩

/-- **Lemma 1 (Quasi-orthonormal projection)**, (4.15), p. 32. Let `h ∈ V_lg` be a
`Q`-orthogonal projection of `f`: `⟨f - h, Q ψ̄ⱼ⟩_Ω = 0` for every `j`. Then

`|‖Q^{1/2} h‖² - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩²_Ω| ⩽ ε₃ ‖λ_max(Q)‖_{L^∞} ‖f‖²_{L²(Ω)}`.

By (B.1) the left side is the quadratic form of `1 - G_Q^{1/2} Λ̄⁻¹ G_Q^{1/2}` at `G_Q^{1/2} D`,
which `ε₃` bounds by `ε₃ ‖Q^{1/2} h‖²`, and a projection does not increase `‖Q^{1/2} ·‖`. -/
theorem abs_Q_sub_sum_sq_div_le {f h : X} (hh : h ∈ S.Vlg) (hfh : ∀ j, S.Q (f - h) (S.mode j) = 0) :
    |S.Q h h - ∑ j, S.Q f (S.mode j) ^ 2 / S.eigenvalue j| ≤ S.ε₃ * S.lamQ * S.mass f f :=
  abs_projection_sub_sum_sq_div_le S.mass S.Q S.mode S.eigenvalue S.Q_symm S.Q_nonneg S.Q_le
    (abs_sub_sum_sq_div_le_l2_opNorm S.Q S.Q_symm S.Q_nonneg S.mode S.eigenvalue) S.ε₃_nonneg
    hh hfh

/-! ### Lemma 2 -/

/-- Lemma 2 with squares, the form in which the capture estimate takes it:
`⟨g, u⟩²_{H¹(Ω),η₂} ≤ ε₄² ‖g‖²_{H¹(Ω),η₂} ‖u‖²_{H¹(Ω),η₂}`. -/
theorem energy_sq_le_of_Q_orthogonal (hG : S.gramDefect < 1) :
    ∀ g ∈ Submodule.span ℝ (Set.range (capturedMode S.basis S.coeff)),
      ∀ u ∈ Submodule.span ℝ (Set.range S.basis),
        (∀ j, S.Q u (capturedMode S.basis S.coeff j) = 0) →
          S.energy g u ^ 2 ≤ S.ε₄ ^ 2 * S.energy g g * S.energy u u := by
  intro g hg u hu horth
  rw [S.ε₄_sq hG]
  exact form_sq_le_of_residual_frobenius S.energy S.Q S.VN S.mode S.residue S.eigenvalue
    S.energy_symm S.energy_nonneg S.Q_symm S.eigenvalue_ne_zero S.residue_eq hG g hg u hu horth

/-- **Lemma 2 (Quasi-orthogonality in `Q`- and `H¹`-inner products)**, p. 32. Assume
`‖I - G_E‖_F < 1`. For any `f ∈ V_lg` and `u ∈ V_N` orthogonal to `V_lg` in the `Q`-inner
product,

`|⟨f, u⟩_{H¹(Ω),η₂}| ≤ ε₄ ‖f‖_{H¹(Ω),η₂} ‖u‖_{H¹(Ω),η₂}`.

Writing `f = ∑ⱼ dⱼ ψ̄ⱼ`, the residue identity and the `Q`-orthogonality give
`⟨f, u⟩ = -∑ⱼ dⱼ λ̄ⱼ⁻¹ ⟨rⱼᵉ, u⟩`, the Cauchy–Schwarz inequality bounds this by
`|d| (∑ⱼ λ̄ⱼ⁻² ‖rⱼᵉ‖²)^{1/2} ‖u‖`, and `‖f‖² = dᵀ G_E d ≥ (1 - ‖I - G_E‖_F) |d|²`. -/
theorem abs_energy_le_of_Q_orthogonal (hG : S.gramDefect < 1) {f u : X} (hf : f ∈ S.Vlg)
    (hu : u ∈ S.VN) (horth : ∀ j, S.Q u (S.mode j) = 0) :
    |S.energy f u| ≤ S.ε₄ * √(S.energy f f) * √(S.energy u u) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg S.ε₄_nonneg (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt (S.energy_nonneg f), Real.sq_sqrt (S.energy_nonneg u)]
  exact S.energy_sq_le_of_Q_orthogonal hG f hf u hu horth

/-! ### The tail and the complement of the retained modes -/

/-- **(4.17)**: `K₅` is an upper bound of the approximation rate
`‖λ_max(Q)‖_{L^∞} sup ‖u‖²_{L²(Ω)} / ‖u‖²_{H¹(Ω),η₂}`, the supremum over `u ≠ 0` that are
`L²`-orthogonal to `V_N`. -/
def IsApproximationRate (K₅ : ℝ) : Prop :=
  ∀ u, (∀ k, S.mass u (S.basis k) = 0) → S.lamQ * S.mass u u ≤ K₅ * S.energy u u

/-- **(4.19)**: `K₆` is an upper bound of the Rayleigh quotient `‖Q^{1/2} u‖² / ‖u‖²_{H¹(Ω),η₂}`
on the `Q`-orthogonal complement of `V_lg` in `V_N`. -/
def IsK6 (K₆ : ℝ) : Prop :=
  ∀ u ∈ S.VN, (∀ j, S.Q u (S.mode j) = 0) → S.Q u u ≤ K₆ * S.energy u u

/-- **(4.18)**, in the form of (B.2): for `w` that is `L²`-orthogonal to `V_N`, such as
`w = u - I_N u`, `‖Q^{1/2} w‖² ⩽ K₅ ‖w‖²_{H¹(Ω),η₂}`. -/
theorem Q_le_of_mass_orthogonal {K₅ : ℝ} (hK₅ : S.IsApproximationRate K₅) {w : X}
    (hw : ∀ k, S.mass w (S.basis k) = 0) : S.Q w w ≤ K₅ * S.energy w w :=
  (S.Q_le w).trans (hK₅ w hw)

/-- **(B.2)**: `‖Q^{1/2} f_or^H‖² ⩽ K₅ ‖f_or^H‖²_{H¹(Ω),η₂}` for the part `f_or^H` of `f` that is
energy-orthogonal to `V_N`. It is `f - I_N f`, because the `L²`-projection onto `V_N` is also
the `H¹`-projection. -/
theorem Q_le_of_energy_orthogonal {K₅ : ℝ} (hK₅ : S.IsApproximationRate K₅) {w : X}
    (hw : ∀ k, S.energy w (S.basis k) = 0) : S.Q w w ≤ K₅ * S.energy w w :=
  S.Q_le_of_mass_orthogonal hK₅ (S.orthogonal w hw)

/-- **The matrix characterization of `K₆`** (pp. 32-33): if
`K₆ ‖u‖²_{H¹(Ω),η₂} + ∑ⱼ λ̄ⱼ⁻¹ ⟨u, Q ψ̄ⱼ⟩²_Ω - ⟨u, Q u⟩_Ω ⩾ 0` for every `u ∈ V_N`, then `K₆` is an
upper bound in (4.19). On the `Q`-orthogonal complement of `V_lg` the sum vanishes. -/
theorem IsK6.of_forall_mem_span {K₆ : ℝ}
    (h : ∀ u ∈ S.VN, 0 ≤ K₆ * S.energy u u + ∑ j, S.Q u (S.mode j) ^ 2 / S.eigenvalue j -
      S.Q u u) : S.IsK6 K₆ := by
  intro u hu horth
  have := h u hu
  simp only [horth, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, add_zero] at this
  linarith

/-- **(B.3)**. Let `f^H = f_sm + f_lg` with `f_lg ∈ V_lg` and `f_sm ∈ V_N` `Q`-orthogonal to
`V_lg`, and let `p = f_lg^{H,⊥} ∈ V_lg` be the energy-orthogonal projection of `f^H` onto
`V_lg`. Then, for `ε₄ < 1`,

`‖f_lg - p‖ ⩽ ε₄ / (1 - ε₄) ‖f^H - p‖`  and  `‖f_sm‖ ⩽ 1 / (1 - ε₄) ‖f^H - p‖`,

stated with squares. The paper uses the triangle inequality for `‖f_sm‖`; Pythagoras gives
`1 / (1 - ε₄²)`, which is smaller, and the printed factors follow. -/
theorem energy_split_le_of_Q_orthogonal (hG : S.gramDefect < 1) (hε₄ : S.ε₄ < 1) {flg fsm p : X}
    (hflg : flg ∈ S.Vlg) (hfsm : fsm ∈ S.VN) (horth : ∀ j, S.Q fsm (S.mode j) = 0) (hp : p ∈ S.Vlg)
    (hproj : ∀ j, S.energy (fsm + flg - p) (S.mode j) = 0) :
    S.energy (flg - p) (flg - p) ≤
        (S.ε₄ / (1 - S.ε₄)) ^ 2 * S.energy (fsm + flg - p) (fsm + flg - p) ∧
      S.energy fsm fsm ≤ (1 / (1 - S.ε₄)) ^ 2 * S.energy (fsm + flg - p) (fsm + flg - p) := by
  have hε₄0 := S.ε₄_nonneg
  have hsq : S.ε₄ ^ 2 < 1 := pow_lt_one₀ hε₄0 hε₄ two_ne_zero
  have hx : flg - p ∈ S.Vlg := Submodule.sub_mem _ hflg hp
  have hrw : fsm + flg - p = (flg - p) + fsm := by abel
  have h := form_le_of_orthogonal_add S.energy S.energy_symm S.energy_nonneg hsq
    (x := flg - p) (u := fsm)
    (by rw [← hrw]; exact form_eq_zero_of_mem_span S.energy S.mode hproj hx)
    (S.energy_sq_le_of_Q_orthogonal hG _ hx _ hfsm horth)
  rw [← hrw] at h
  have hT := S.energy_nonneg (fsm + flg - p)
  have hpos : 0 < 1 - S.ε₄ := sub_pos.mpr hε₄
  have hcmp : (1 - S.ε₄) ^ 2 ≤ 1 - S.ε₄ ^ 2 := one_sub_sq_le_one_sub_pow hε₄0 hε₄.le
  constructor
  · refine h.1.trans (mul_le_mul_of_nonneg_right ?_ hT)
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos 2) hcmp
  · refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hT)
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hpos 2) hcmp

/-- **(B.4)**: `I₁ = ‖Q^{1/2}(f - f_lg^Q)‖² ⩽ (K₅ + K₆ / (1 - ε₄)²) ‖f‖²_{H¹(Ω),η₂}` for the
`Q`-orthogonal projection `f_lg^Q = h` of `f` onto `V_lg`. The paper combines (B.2), (4.19) and
(B.3) with a weighted arithmetic-geometric mean inequality;
`PDE.Analysis.Operator.capture_projection_residual_le` runs the same decomposition with the
factor `1 / (1 - ε₄²)`. -/
theorem Q_sub_le_of_Q_orthogonal (hG : S.gramDefect < 1) (hε₄ : S.ε₄ < 1) {K₅ K₆ : ℝ}
    (hK₅ : S.IsApproximationRate K₅) (hK₆ : S.IsK6 K₆) (hK₅0 : 0 ≤ K₅) (hK₆0 : 0 ≤ K₆)
    {f h : X} (hh : h ∈ S.Vlg) (hfh : ∀ j, S.Q (f - h) (S.mode j) = 0) :
    S.Q (f - h) (f - h) ≤ M1 K₅ K₆ S.ε₄ * S.energy f f := by
  have hε₄0 := S.ε₄_nonneg
  unfold M1
  have hsharp := capture_projection_residual_le S.energy S.mass S.Q S.basis S.coeff
    S.energy_symm S.energy_nonneg S.Q_symm S.Q_nonneg S.Q_le
    (fun f hf ↦ hK₅ f (S.orthogonal f hf)) hK₆ (S.energy_sq_le_of_Q_orthogonal hG) hK₅0 hK₆0
    (pow_lt_one₀ hε₄0 hε₄ two_ne_zero) hh hfh
  refine hsharp.trans (mul_le_mul_of_nonneg_right ?_ (S.energy_nonneg f))
  gcongr
  exact one_sub_sq_le_one_sub_pow hε₄0 hε₄.le

/-! ### Lemma 3 -/

/-- **Lemma 3 (Finite-rank approximation)**, (4.20), p. 33, with (B.5) and the last display of
Appendix B. Let `g` be the restriction to `Ω` of a field `f` with `P f = f`, and let
`ρⱼ = ⟨rⱼ, f⟩_{ℝ³}` be the pairings with the residuals of the solves (4.13). With

`M₁ := K₅ + K₆ / (1 - ε₄)²`,  `M₂ := η₂ M₁ + ε₃ ‖λ_max(Q)‖_{L^∞} + Θ_r`

(the functions `M1` and `M2` of `Constants/Defs.lean`), and `Θ_r` a bound of
`|∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω ⟨rⱼ, f⟩_{ℝ³}|` by `‖f‖²_{L²(ℝ³)}` (B.5),

`|I₁ + I₂ + I₃| ⩽ M₁ ‖∇f‖²_{L²(ℝ³)} + M₂ ‖f‖²_{L²(ℝ³)}`,

where `I₁ + I₂ + I₃ = ⟨f, Q f⟩_Ω - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩²_Ω - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω ⟨rⱼ, f⟩_{ℝ³}` is
`-⟨(L₂ - L_ap) f, f⟩`. The numbers `gradSq` and `massSq` are `‖∇f‖²_{L²(ℝ³)}` and
`‖f‖²_{L²(ℝ³)}`; they dominate the norms over `Ω`. -/
theorem abs_capture_sub_residual_le (hG : S.gramDefect < 1) (hε₄ : S.ε₄ < 1) (hη₂ : 0 ≤ S.η₂)
    {K₅ K₆ Θr : ℝ} (hK₅ : S.IsApproximationRate K₅) (hK₆ : S.IsK6 K₆) (hK₅0 : 0 ≤ K₅)
    (hK₆0 : 0 ≤ K₆) (g : X) (ρ : Fin m → ℝ) {gradSq massSq : ℝ} (hgrad : S.dirichlet g g ≤ gradSq)
    (hmass : S.mass g g ≤ massSq)
    (hΘ : |∑ j, S.Q g (S.mode j) * ρ j / S.eigenvalue j| ≤ Θr * massSq) :
    |S.Q g g - ∑ j, S.Q g (S.mode j) ^ 2 / S.eigenvalue j -
        ∑ j, S.Q g (S.mode j) * ρ j / S.eigenvalue j| ≤
      M1 K₅ K₆ S.ε₄ * gradSq + M2 S.η₂ (M1 K₅ K₆ S.ε₄) S.ε₃ S.lamQ Θr * massSq := by
  unfold M2 M1
  have hcap : |S.Q g g - ∑ j, S.Q g (S.mode j) ^ 2 / S.eigenvalue j| ≤
      (K₅ + K₆ / (1 - S.ε₄) ^ 2) * S.dirichlet g g +
        (S.η₂ * (K₅ + K₆ / (1 - S.ε₄) ^ 2) + S.ε₃ * S.lamQ) * S.mass g g :=
    abs_finiteRank_capture_le S.energy S.mass S.Q S.dirichlet S.basis S.coeff
      S.eigenvalue S.energy_eq S.energy_symm S.energy_nonneg S.Q_symm S.Q_nonneg S.Q_le
      (fun f hf ↦ hK₅ f (S.orthogonal f hf)) hK₆
      (abs_sub_sum_sq_div_le_l2_opNorm S.Q S.Q_symm S.Q_nonneg S.mode S.eigenvalue)
      (S.energy_sq_le_of_Q_orthogonal hG) hK₅0 hK₆0 S.ε₃_nonneg S.ε₄_nonneg hε₄ g
  have hM₁ : 0 ≤ K₅ + K₆ / (1 - S.ε₄) ^ 2 := add_nonneg hK₅0 (div_nonneg hK₆0 (sq_nonneg _))
  -- The coefficient of the mass is not negative on the mass of `g`.
  have hcoef : (S.η₂ * (K₅ + K₆ / (1 - S.ε₄) ^ 2) + S.ε₃ * S.lamQ) * S.mass g g ≤
      (S.η₂ * (K₅ + K₆ / (1 - S.ε₄) ^ 2) + S.ε₃ * S.lamQ) * massSq := by
    have h1 : S.η₂ * (K₅ + K₆ / (1 - S.ε₄) ^ 2) * S.mass g g ≤
        S.η₂ * (K₅ + K₆ / (1 - S.ε₄) ^ 2) * massSq :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg hη₂ hM₁)
    have h2 : S.ε₃ * (S.lamQ * S.mass g g) ≤ S.ε₃ * (S.lamQ * massSq) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass S.lamQ_nonneg) S.ε₃_nonneg
    linarith
  have hgrad' := mul_le_mul_of_nonneg_left hgrad hM₁
  calc
    _ ≤ |S.Q g g - ∑ j, S.Q g (S.mode j) ^ 2 / S.eigenvalue j| +
        |∑ j, S.Q g (S.mode j) * ρ j / S.eigenvalue j| := abs_sub _ _
    _ ≤ _ := by linarith

end Setting

/-- **The hypotheses of `Setting` can be met**: on the line, with `Q = 1`, one basis function
that is its own retained mode, eigenvalue `1` and no residue. -/
def Setting.example : Setting ℝ 1 1 where
  energy := ContinuousLinearMap.mul ℝ ℝ
  mass := ContinuousLinearMap.mul ℝ ℝ
  dirichlet := ContinuousLinearMap.mul ℝ ℝ
  Q := ContinuousLinearMap.mul ℝ ℝ
  η₂ := 0
  lamQ := 1
  lamQ_nonneg := zero_le_one
  basis := fun _ ↦ 1
  coeff := fun _ _ ↦ 1
  eigenvalue := fun _ ↦ 1
  residue := fun _ ↦ 0
  energy_eq := fun u ↦ by simp
  energy_symm := fun u v ↦ by simp [mul_comm]
  energy_nonneg := fun u ↦ by simpa using mul_self_nonneg u
  mass_nonneg := fun u ↦ by simpa using mul_self_nonneg u
  Q_symm := fun u v ↦ by simp [mul_comm]
  Q_nonneg := fun u ↦ by simpa using mul_self_nonneg u
  Q_le := fun u ↦ by simp
  orthogonal := fun u h k ↦ h k
  eigenvalue_ne_zero := fun _ ↦ one_ne_zero
  residue_eq := fun j v _ ↦ by simp

end NavierStokes.Nonuniqueness.Exact.FiniteRank
