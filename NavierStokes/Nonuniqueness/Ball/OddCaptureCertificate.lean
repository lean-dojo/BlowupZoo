/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions

/-!
# The finite certificates of the odd capture estimate

The odd capture estimate on `B(0, 32)` uses the trial family of the `1260` odd basis functions
`ψ_k = besselBasis 32` at the exact roots (`oddTrialFunction`), the first of which is `e_z` at the
root `0`, the `25` odd eigenvectors as coefficient columns `C`
(`oddCaptureCoefficients`) and the capture eigenvalues `λ̃_j` (`oddCaptureEigenvalue`); the
captured modes are the approximate eigenfunctions `ψ̄_j = oddApproximateEigenfunction j =
∑_k C_kj ψ_k`. The zero mode has energy weight `η₂ ∫ |e_z|²` and enters `A_δ` with the shift
`δ_Q ∫ |e_z|²`. The class `OddCaptureCertificate` holds the four finite inequalities that the
capture estimate needs, in the matrices of `NavierStokes.Nonuniqueness.Ball.CaptureMatrices` and
with the frozen constants:

* `k6`: `K₆ E - A_δ + (A_δ C) Λ̃⁻¹ (A_δ C)ᵀ ⪰ 0` with `K₆ = 1113/2500` (paper, after (4.19)), where
  `E = diag(e_k)` is the energy Gram matrix and `A_δ = A + δ_Q M` the shifted compensation
  matrix;
* `eps3`: `Cᵀ A C ⪰ (1 - ε₃) Λ̃` with `ε₃ = 10⁻⁸`, the one-sided Gram mismatch of the unshifted
  compensation (paper Lemma 1, one-sided);
* `eps4`: `Λ̃⁻¹ Rᵀ E⁻¹ R Λ̃⁻¹ ≤ ε₄² Cᵀ E C` with `ε₄ = 29/2000` for the residual coefficients
  `R = A_δ C - E C Λ̃` (the Loewner form of Lemma 2; the norm form
  `|w| / √λ_min(Cᵀ E C)` with `w_j = ‖r_j‖_E / λ̃_j` implies it);
* `gram`: the Gram matrix of `λ̃_j⁻¹ Qψ̄_j` is at most `g = 301/50`.

The eigenvector table `V = oddEigenvectors` of `eig-besselbasis.mat` satisfies `Vᵀ B V = I`
for the energy Gram matrix `B` in Euclidean volume divided by `4π`, while every matrix here is a
Lebesgue integral over `B(0, 32)`. The coefficients are therefore `C = (4π)^(-1/2) V`
(`oddCaptureCoefficients_eq_smul`), so that `Cᵀ E C = I` and `Cᵀ A C = Λ̄` up to the rounding of the
tables. The matrix products of the four inequalities reduce to the table with the factor `(4π)⁻¹`
(`transpose_mul_mul_oddCaptureCoefficients`, `ballResidualMatrix_smul`), and the ball integrals
of the basis functions are `2π` times rational quadratures
(`integral_ball_inner_besselBasis_cartesianOperator_mem`), so `π` cancels from each inequality and
the certificates compare rational numbers.

The capture eigenvalues are `λ̃_j = (1 - κ) λ̄_j` with `κ = 2⁻¹²` (`oddCaptureEigenvalue`),
below the stored eigenvalues `λ̄_j`, so that `eps3` has the relative margin `κ`. With
`λ̃_j ≤ 42873/1000` (`oddCaptureEigenvalue_le`) the Bessel bound of the finite-rank functional is
`p₀ = 261 ≥ λ̃_max g`. All matrices are independent of the profile candidate.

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

/-- The odd trial functions: the `1260` odd basis functions `besselBasis 32` at the exact roots
`oddRoot k`; the first is `e_z`. -/
def oddTrialFunction (k : Fin 1260) : ℝ^3 → ℝ^3 :=
  oddBasisFunction k (oddRoot k)

/-- The coefficients `C_kj = (4π)^(-1/2) V_kj` of the `25` odd eigenvectors on the
odd trial family, normalized in Lebesgue measure. -/
def oddCaptureCoefficients : Matrix (Fin 1260) (Fin 25) ℝ :=
  Matrix.of fun k j ↦ eigenvectorNormalization * oddEigenvectors k j

/-- The odd capture eigenvalues `λ̃_j = (1 - κ) λ̄_j` as rationals: the stored eigenvalues
deflated by `κ = captureDeflation = 2⁻¹²`. -/
def oddCaptureEigenvalueRat (j : Fin 25) : ℚ :=
  (1 - captureDeflation) * oddEigenvalues j

/-- The odd capture eigenvalues `λ̃_j = (1 - κ) λ̄_j`. -/
def oddCaptureEigenvalue (j : Fin 25) : ℝ :=
  oddCaptureEigenvalueRat j

/-- The odd capture eigenvalues are the stored eigenvalues multiplied by `1 - captureDeflation`. -/
theorem oddCaptureEigenvalue_eq (j : Fin 25) :
    oddCaptureEigenvalue j = (1 - (captureDeflation : ℝ)) * oddEigenvalues j := by
  simp only [oddCaptureEigenvalue, oddCaptureEigenvalueRat, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_one]

/-- All 25 rational odd capture eigenvalues are at least `46/100`. -/
theorem oddCaptureEigenvalueRat_ge :
    ∀ j : Fin 25, (46 / 100 : ℚ) ≤ oddCaptureEigenvalueRat j := by
  decide +kernel

/-- Each rational odd capture eigenvalue is at most `42873/1000`. -/
theorem oddCaptureEigenvalueRat_le (j : Fin 25) :
    oddCaptureEigenvalueRat j ≤ (42873 / 1000 : ℚ) := by
  have h := oddEigenvalues_le j
  have h0 := (oddEigenvalues_pos j).le
  rw [oddCaptureEigenvalueRat, captureDeflation]
  linarith

/-- Each real odd capture eigenvalue is at least `46/100`. -/
theorem oddCaptureEigenvalue_ge (j : Fin 25) : (46 / 100 : ℝ) ≤ oddCaptureEigenvalue j := by
  have h := (Rat.cast_le (K := ℝ)).mpr (oddCaptureEigenvalueRat_ge j)
  push_cast at h
  exact h

/-- Each real odd capture eigenvalue is at most `42873/1000`. -/
theorem oddCaptureEigenvalue_le (j : Fin 25) : oddCaptureEigenvalue j ≤ (42873 / 1000 : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (oddCaptureEigenvalueRat_le j)
  push_cast at h
  exact h

/-- Every odd capture eigenvalue is strictly positive. -/
theorem oddCaptureEigenvalue_pos (j : Fin 25) : 0 < oddCaptureEigenvalue j :=
  lt_of_lt_of_le (by norm_num) (oddCaptureEigenvalue_ge j)

/-- The approximate odd eigenfunctions are the captured modes `∑_k C_kj ψ_k`. -/
theorem oddApproximateEigenfunction_eq_sum (j : Fin 25) (x : ℝ^3) :
    oddApproximateEigenfunction j x =
      ∑ k, oddCaptureCoefficients k j • oddTrialFunction k x :=
  rfl

/-- The capture coefficients are `(4π)^(-1/2)` times the eigenvector table. -/
theorem oddCaptureCoefficients_eq_smul :
    oddCaptureCoefficients =
      eigenvectorNormalization • Matrix.of fun k j ↦ (oddEigenvectors k j : ℝ) := by
  ext k j
  simp only [oddCaptureCoefficients, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- `Cᵀ X C = (4π)⁻¹ Vᵀ X V` for the eigenvector table `V`. -/
theorem transpose_mul_mul_oddCaptureCoefficients (X : Matrix (Fin 1260) (Fin 1260) ℝ) :
    oddCaptureCoefficientsᵀ * X * oddCaptureCoefficients =
      (4 * Real.pi)⁻¹ • ((Matrix.of fun k j ↦ (oddEigenvectors k j : ℝ))ᵀ * X *
        Matrix.of fun k j ↦ (oddEigenvectors k j : ℝ)) := by
  rw [oddCaptureCoefficients_eq_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, eigenvectorNormalization_sq]

/-- **The finite certificates of the odd capture estimate**, in the matrices of the
odd trial family with the frozen constants `K₆ = 1113/2500`, `ε₃ = 10⁻⁸`, `ε₄ = 29/2000` and
`g = 301/50`. -/
class OddCaptureCertificate : Prop where
  /-- `K₆ E - A_δ + (A_δ C) Λ̃⁻¹ (A_δ C)ᵀ ⪰ 0`. -/
  k6 : ∀ c : Fin 1260 → ℝ, 0 ≤ c ⬝ᵥ
    (((Frozen.k6Odd : ℝ) • diagonal (ballEnergyWeight oddRoot oddTrialFunction) -
        ballShiftedMatrix oddTrialFunction +
        (ballShiftedMatrix oddTrialFunction * oddCaptureCoefficients) *
          diagonal (fun j ↦ (oddCaptureEigenvalue j)⁻¹) *
          (ballShiftedMatrix oddTrialFunction * oddCaptureCoefficients)ᵀ) *ᵥ c)
  /-- `Cᵀ A C ⪰ (1 - ε₃) Λ̃` for the unshifted compensation. -/
  eps3 : ∀ d : Fin 25 → ℝ, 0 ≤ d ⬝ᵥ
    ((oddCaptureCoefficientsᵀ * ballCompensationMatrix oddTrialFunction *
        oddCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal oddCaptureEigenvalue) *ᵥ d)
  /-- `Λ̃⁻¹ Rᵀ E⁻¹ R Λ̃⁻¹ ≤ ε₄² Cᵀ E C` for the residual coefficients `R = A_δ C - E C Λ̃`. -/
  eps4 : ∀ b : Fin 25 → ℝ,
    ∑ k, (∑ j, ballResidualMatrix oddRoot oddTrialFunction oddCaptureCoefficients
        oddCaptureEigenvalue k j * (b j / oddCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight oddRoot oddTrialFunction k ≤
      (Frozen.eps4Odd : ℝ) ^ 2 *
        ∑ k, ballEnergyWeight oddRoot oddTrialFunction k * (oddCaptureCoefficients *ᵥ b) k ^ 2
  /-- The Gram matrix of `λ̃_j⁻¹ Qψ̄_j` is at most `g`. -/
  gram : ∀ c : Fin 25 → ℝ,
    c ⬝ᵥ (ballProjectionGram oddApproximateEigenfunction oddCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gramOdd : ℝ) * ∑ j, c j ^ 2

end NavierStokes.Nonuniqueness.Ball
