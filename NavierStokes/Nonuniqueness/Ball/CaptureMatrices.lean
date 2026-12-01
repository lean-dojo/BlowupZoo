/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import NavierStokes.Nonuniqueness.Profile.FrozenParameters
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The matrices of the ball capture certificates

A trial family `φ₀, …, φ_{N-1}` of ball modes on `B(0, 32)` with roots `α_k` carries four
matrices that the finite certificates of the capture estimate are stated in.

* `ballCompensationMatrix φ`: `A_kl = ∫_{B(0,32)} ⟪φ_k, Q φ_l⟫` for the published compensation
  `Q`.
* `ballMassMatrix φ`: `M_kl = ∫_{B(0,32)} ⟪φ_k, φ_l⟫`; for the ball modes it is diagonal.
* `ballEnergyWeight α φ`: the diagonal `e_k = ((α_k / 32)² + η₂) M_kk` of the energy Gram matrix
  `∫ ∇φ_k : ∇φ_l + η₂ ∫ ⟪φ_k, φ_l⟫` of the modes, which are weak eigenfunctions with eigenvalue
  `(α_k / 32)²`.
* `ballShiftedMatrix φ`: `A_δ = A + δ_Q M`, the matrix of the shifted compensation
  `Q_δ = Q + δ_Q 1_{B(0,32)} I`, which is positive semidefinite.

For coefficient columns `C` (the captured modes are `ψ̄_j = ∑_k C_kj φ_k`) and approximate
eigenvalues `λ̄_j`, `ballResidualMatrix α φ C λ̄ = A_δ C - E C Λ̄` holds the coefficients of the
residuals of the generalized eigenproblem `A_δ c = λ E c` against the trial family, and
`ballProjectionGram ψ̄ λ̄` is the Gram matrix `∫ ⟪Qψ̄_i, Qψ̄_j⟫ / (λ̄_i λ̄_j)` of the functions
`q_j = λ̄_j⁻¹ Qψ̄_j`, whose largest eigenvalue bounds the finite-rank functional.

The angle certificate is stated in the Loewner form `Λ̄⁻¹ Rᵀ E⁻¹ R Λ̄⁻¹ ≤ ε₄² Cᵀ E C`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Equation (6.6), the residues of Lemma 2 and the Gram matrix `G_Q2`, with norm `Θ_Q` of (4.32).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric Matrix NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

variable {N m : ℕ}

/-- The relative deflation `κ = 2⁻¹²` of the eigenvalues of the capture estimate: the capture
eigenvalues are `λ̃_j = (1 - κ) λ̄_j`, so that the one-sided Gram certificate `Cᵀ A C ⪰ (1 - ε₃) Λ̃`
has the relative margin `κ` over the computed eigenvalues `λ̄_j` (whose Gram mismatch is of order
`10⁻¹⁵`). -/
def captureDeflation : ℚ := 1 / 4096

/-- The compensation matrix `A_kl = ∫_{B(0,32)} ⟪φ_k, Q φ_l⟫` of a trial family. -/
def ballCompensationMatrix (φ : Fin N → ℝ^3 → ℝ^3) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l ↦ ∫ x in ball (0 : ℝ^3) 32,
    ⟪φ k x, publishedCompensation.cartesianOperator x (φ l x)⟫

/-- The pairing is symmetric. -/
theorem ballCompensationMatrix_comm {M : ℕ} (φ : Fin M → ℝ^3 → ℝ^3) (a b : Fin M) :
    ballCompensationMatrix φ a b = ballCompensationMatrix φ b a := by
  unfold ballCompensationMatrix
  simp only [Matrix.of_apply]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  have hs := (publishedCompensation.isSelfAdjoint_cartesianOperator z).isSymmetric (φ b z) (φ a z)
  simp only [ContinuousLinearMap.coe_coe] at hs
  exact (real_inner_comm _ _).trans hs

/-- The mass matrix `M_kl = ∫_{B(0,32)} ⟪φ_k, φ_l⟫` of a trial family. -/
def ballMassMatrix (φ : Fin N → ℝ^3 → ℝ^3) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l ↦ ∫ x in ball (0 : ℝ^3) 32, ⟪φ k x, φ l x⟫

/-- The diagonal `e_k = ((α_k / 32)² + η₂) M_kk` of the energy Gram matrix of a trial family of
ball modes with roots `α_k`. -/
def ballEnergyWeight (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3) (k : Fin N) : ℝ :=
  ((α k / 32) ^ 2 + (Frozen.eta2 : ℝ)) * ballMassMatrix φ k k

/-- The matrix `A_δ = A + δ_Q M` of the shifted compensation on a trial family. -/
def ballShiftedMatrix (φ : Fin N → ℝ^3 → ℝ^3) : Matrix (Fin N) (Fin N) ℝ :=
  ballCompensationMatrix φ + (Frozen.deltaQ : ℝ) • ballMassMatrix φ

/-- The residual coefficients `R = A_δ C - E C Λ̄` of the generalized eigenproblem, with `E` the
diagonal energy Gram matrix: column `j` holds the pairings of the residual of `(ψ̄_j, λ̄_j)` with
the trial family. -/
def ballResidualMatrix (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3) (C : Matrix (Fin N) (Fin m) ℝ)
    (μ : Fin m → ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  ballShiftedMatrix φ * C - diagonal (ballEnergyWeight α φ) * C * diagonal μ

/-- The residual coefficients are linear in the coefficient columns. -/
theorem ballResidualMatrix_smul (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (a : ℝ) :
    ballResidualMatrix α φ (a • C) μ = a • ballResidualMatrix α φ C μ := by
  simp only [ballResidualMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The Gram matrix `∫_{B(0,32)} ⟪Qψ̄_i, Qψ̄_j⟫ / (λ̄_i λ̄_j)` of the functions `λ̄_j⁻¹ Qψ̄_j`. -/
def ballProjectionGram (ψbar : Fin m → ℝ^3 → ℝ^3) (μ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (∫ x in ball (0 : ℝ^3) 32,
    ⟪publishedCompensation.cartesianOperator x (ψbar i x),
      publishedCompensation.cartesianOperator x (ψbar j x)⟫) / (μ i * μ j)

end NavierStokes.Nonuniqueness.Ball
