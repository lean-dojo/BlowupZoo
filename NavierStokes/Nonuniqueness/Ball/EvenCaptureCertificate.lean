/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions

/-!
# The finite certificates of the even capture estimate

The even capture estimate on `B(0, 32)` uses the trial family of the `1257` even basis functions
`ψ_k = besselBasis 32` at the exact roots (`evenTrialFunction`), the `19` even
eigenvectors as coefficient columns `C` (`evenCaptureCoefficients`) and the capture
eigenvalues `λ̃_j` (`evenCaptureEigenvalue`); the captured modes are the approximate
eigenfunctions `ψ̄_j = evenApproximateEigenfunction j = ∑_k C_kj ψ_k`. The class
`EvenCaptureCertificate` holds the four finite inequalities that the capture estimate needs, in
the matrices of `NavierStokes.Nonuniqueness.Ball.CaptureMatrices` and with the frozen constants:

* `k6`: `K₆ E - A_δ + (A_δ C) Λ̃⁻¹ (A_δ C)ᵀ ⪰ 0` with `K₆ = 1089/2500` (paper, after (4.19)), where
  `E = diag(e_k)` is the energy Gram matrix and `A_δ = A + δ_Q M` the shifted compensation
  matrix;
* `eps3`: `Cᵀ A C ⪰ (1 - ε₃) Λ̃` with `ε₃ = 10⁻⁸`, the one-sided Gram mismatch of the unshifted
  compensation (paper Lemma 1, one-sided);
* `eps4`: `Λ̃⁻¹ Rᵀ E⁻¹ R Λ̃⁻¹ ≤ ε₄² Cᵀ E C` with `ε₄ = 3/200` for the residual coefficients
  `R = A_δ C - E C Λ̃` (the Loewner form of Lemma 2; the norm form
  `|w| / √λ_min(Cᵀ E C)` with `w_j = ‖r_j‖_E / λ̃_j` implies it);
* `gram`: the Gram matrix of `λ̃_j⁻¹ Qψ̄_j` is at most `g = 139/25`.

The eigenvector table `V = evenEigenvectors` of `eig-besselbasis.mat` satisfies `Vᵀ B V = I`
for the energy Gram matrix `B` in Euclidean volume divided by `4π`, while every matrix here is a
Lebesgue integral over `B(0, 32)`. The coefficients are therefore `C = (4π)^(-1/2) V`
(`evenCaptureCoefficients_eq_smul`), so that `Cᵀ E C = I` and `Cᵀ A C = Λ̄` up to the rounding of
the tables. The matrix products of the four inequalities reduce to the table with the factor
`(4π)⁻¹` (`transpose_mul_mul_evenCaptureCoefficients`, `ballResidualMatrix_smul`), and the ball
integrals of the basis functions are `2π` times rational quadratures
(`integral_ball_inner_besselBasis_cartesianOperator_mem`), so `π` cancels from each inequality and
the certificates compare rational numbers.

The capture eigenvalues are `λ̃_j = (1 - κ) λ̄_j` with `κ = 2⁻¹²` (`evenCaptureEigenvalue`),
below the stored eigenvalues `λ̄_j`, so that `eps3` has the relative margin `κ`. With
`λ̃_j ≤ 1466/125` (`evenCaptureEigenvalue_le`) the Bessel bound of the finite-rank functional is
`p₀ = 329/5 ≥ λ̃_max g`. All matrices are independent of the profile candidate.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  The positivity condition after (4.19), the constants `ε₃` and `ε₄` of Lemmas 1 and 2, and the
  Gram matrix `G_Q2`, whose norm is `Θ_Q` of equation (4.32).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Matrix

/-- The even trial functions: the `1257` even basis functions `besselBasis 32` at the exact
roots `evenRoot k`. -/
def evenTrialFunction (k : Fin 1257) : ℝ^3 → ℝ^3 :=
  evenBasisFunction k (evenRoot k)

/-- The coefficients `C_kj = (4π)^(-1/2) V_kj` of the `19` even eigenvectors on the
even trial family, normalized in Lebesgue measure. -/
def evenCaptureCoefficients : Matrix (Fin 1257) (Fin 19) ℝ :=
  Matrix.of fun k j ↦ eigenvectorNormalization * evenEigenvectors k j

/-- The even capture eigenvalues `λ̃_j = (1 - κ) λ̄_j` as rationals: the stored eigenvalues
deflated by `κ = captureDeflation = 2⁻¹²`. -/
def evenCaptureEigenvalueRat (j : Fin 19) : ℚ :=
  (1 - captureDeflation) * evenEigenvalues j

/-- The even capture eigenvalues `λ̃_j = (1 - κ) λ̄_j`. -/
def evenCaptureEigenvalue (j : Fin 19) : ℝ :=
  evenCaptureEigenvalueRat j

/-- The even capture eigenvalues are the stored eigenvalues multiplied by `1 - captureDeflation`. -/
theorem evenCaptureEigenvalue_eq (j : Fin 19) :
    evenCaptureEigenvalue j = (1 - (captureDeflation : ℝ)) * evenEigenvalues j := by
  simp only [evenCaptureEigenvalue, evenCaptureEigenvalueRat, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_one]

/-- All 19 rational even capture eigenvalues are at least `44/100`. -/
theorem evenCaptureEigenvalueRat_ge :
    ∀ j : Fin 19, (44 / 100 : ℚ) ≤ evenCaptureEigenvalueRat j := by
  decide +kernel

/-- Each rational even capture eigenvalue is at most `1466/125`. -/
theorem evenCaptureEigenvalueRat_le (j : Fin 19) :
    evenCaptureEigenvalueRat j ≤ (1466 / 125 : ℚ) := by
  have h := evenEigenvalues_le j
  have h0 := (evenEigenvalues_pos j).le
  rw [evenCaptureEigenvalueRat, captureDeflation]
  linarith

/-- Each real even capture eigenvalue is at least `44/100`. -/
theorem evenCaptureEigenvalue_ge (j : Fin 19) : (44 / 100 : ℝ) ≤ evenCaptureEigenvalue j := by
  have h := (Rat.cast_le (K := ℝ)).mpr (evenCaptureEigenvalueRat_ge j)
  push_cast at h
  exact h

/-- Each real even capture eigenvalue is at most `1466/125`. -/
theorem evenCaptureEigenvalue_le (j : Fin 19) : evenCaptureEigenvalue j ≤ (1466 / 125 : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (evenCaptureEigenvalueRat_le j)
  push_cast at h
  exact h

/-- Every even capture eigenvalue is strictly positive. -/
theorem evenCaptureEigenvalue_pos (j : Fin 19) : 0 < evenCaptureEigenvalue j :=
  lt_of_lt_of_le (by norm_num) (evenCaptureEigenvalue_ge j)

/-- The approximate even eigenfunctions are the captured modes `∑_k C_kj ψ_k`. -/
theorem evenApproximateEigenfunction_eq_sum (j : Fin 19) (x : ℝ^3) :
    evenApproximateEigenfunction j x =
      ∑ k, evenCaptureCoefficients k j • evenTrialFunction k x :=
  evenApproximateEigenfunction_apply j x

/-- The capture coefficients are `(4π)^(-1/2)` times the eigenvector table. -/
theorem evenCaptureCoefficients_eq_smul :
    evenCaptureCoefficients =
      eigenvectorNormalization • Matrix.of fun k j ↦ (evenEigenvectors k j : ℝ) := by
  ext k j
  simp only [evenCaptureCoefficients, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- `Cᵀ X C = (4π)⁻¹ Vᵀ X V` for the eigenvector table `V`. -/
theorem transpose_mul_mul_evenCaptureCoefficients (X : Matrix (Fin 1257) (Fin 1257) ℝ) :
    evenCaptureCoefficientsᵀ * X * evenCaptureCoefficients =
      (4 * Real.pi)⁻¹ • ((Matrix.of fun k j ↦ (evenEigenvectors k j : ℝ))ᵀ * X *
        Matrix.of fun k j ↦ (evenEigenvectors k j : ℝ)) := by
  rw [evenCaptureCoefficients_eq_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, eigenvectorNormalization_sq]

/-- **The finite certificates of the even capture estimate**, in the matrices of the
even trial family with the frozen constants `K₆ = 1089/2500`, `ε₃ = 10⁻⁸`, `ε₄ = 3/200` and
`g = 139/25`. -/
class EvenCaptureCertificate : Prop where
  /-- `K₆ E - A_δ + (A_δ C) Λ̃⁻¹ (A_δ C)ᵀ ⪰ 0`. -/
  k6 : ∀ c : Fin 1257 → ℝ, 0 ≤ c ⬝ᵥ
    (((Frozen.k6Even : ℝ) • diagonal (ballEnergyWeight evenRoot evenTrialFunction) -
        ballShiftedMatrix evenTrialFunction +
        (ballShiftedMatrix evenTrialFunction * evenCaptureCoefficients) *
          diagonal (fun j ↦ (evenCaptureEigenvalue j)⁻¹) *
          (ballShiftedMatrix evenTrialFunction * evenCaptureCoefficients)ᵀ) *ᵥ c)
  /-- `Cᵀ A C ⪰ (1 - ε₃) Λ̃` for the unshifted compensation. -/
  eps3 : ∀ d : Fin 19 → ℝ, 0 ≤ d ⬝ᵥ
    ((evenCaptureCoefficientsᵀ * ballCompensationMatrix evenTrialFunction *
        evenCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal evenCaptureEigenvalue) *ᵥ d)
  /-- `Λ̃⁻¹ Rᵀ E⁻¹ R Λ̃⁻¹ ≤ ε₄² Cᵀ E C` for the residual coefficients `R = A_δ C - E C Λ̃`. -/
  eps4 : ∀ b : Fin 19 → ℝ,
    ∑ k, (∑ j, ballResidualMatrix evenRoot evenTrialFunction evenCaptureCoefficients
        evenCaptureEigenvalue k j * (b j / evenCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight evenRoot evenTrialFunction k ≤
      (Frozen.eps4Even : ℝ) ^ 2 *
        ∑ k, ballEnergyWeight evenRoot evenTrialFunction k * (evenCaptureCoefficients *ᵥ b) k ^ 2
  /-- The Gram matrix of `λ̃_j⁻¹ Qψ̄_j` is at most `g`. -/
  gram : ∀ c : Fin 19 → ℝ,
    c ⬝ᵥ (ballProjectionGram evenApproximateEigenfunction evenCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gram : ℝ) * ∑ j, c j ^ 2

end NavierStokes.Nonuniqueness.Ball
