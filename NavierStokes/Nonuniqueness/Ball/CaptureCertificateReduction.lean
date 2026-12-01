/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateInputs
public import NavierStokes.Nonuniqueness.Ball.EvenCapture
public import NavierStokes.Nonuniqueness.Ball.OddCapture

/-!
# The capture certificate fields from certificates at a center

The fields `eps3`, `eps4` and `gram` of `EvenCaptureCertificate` and `OddCaptureCertificate` reduce
to finite inequalities at a center of the ball matrices, through the theorems of
`PDE.Analysis.Matrix.CenterCertificates`; the field `k6` reduces through
`captureMatrix_nonneg_of_packedChecks`. The capture coefficients are `C = τ V` with the
eigenvector table `V` and `τ = (4π)^(-1/2)`, so the centers and certificates are stated for `V`:
`Cᵀ A C ⪰ (1 - ε₃) Λ̃` becomes `Vᵀ A V ⪰ 4π (1 - ε₃) Λ̃` and the residual bound is homogeneous
in `C`. The compensation matrix is `A = A_δ - δ_Q M` with the diagonal mass matrix `M`. Each
theorem takes the distance of the scaled matrix `σ A_δ σ` from its center as a bilinear bound and
the energy weights through rational bounds, and is otherwise a statement about the center.

The modules of `Ball/CaptureCertificates/` and their data in `Ball/Data/CaptureCertificates/` are
regenerated from a Lean dump of the tile literals by the programs of
`Computation/CaptureCertificates`: `capture-dump.py`, then for each sector the steps listed in
`capture-center.py`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Matrix PDE.Analysis.Matrix NavierStokes.SpectralProfile
open CAS.Analysis.Matrix
open scoped RealInnerProductSpace

/-- The even eigenvector table `V` as a real matrix. -/
def evenEigenvectorMatrix : Matrix (Fin 1257) (Fin 19) ℝ :=
  Matrix.of fun k j ↦ (evenEigenvectors k j : ℝ)

/-- The odd eigenvector table `V` as a real matrix. -/
def oddEigenvectorMatrix : Matrix (Fin 1260) (Fin 25) ℝ :=
  Matrix.of fun k j ↦ (oddEigenvectors k j : ℝ)

/-- The compensation matrix is the shifted matrix minus the mass shift. -/
theorem ballCompensationMatrix_eq_sub {N : ℕ} (φ : Fin N → ℝ^3 → ℝ^3) :
    ballCompensationMatrix φ = ballShiftedMatrix φ - (Frozen.deltaQ : ℝ) • ballMassMatrix φ := by
  rw [ballShiftedMatrix, add_sub_cancel_right]

private theorem dotProduct_smul_sub {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ)
    (θ : ℝ) (d : Fin m → ℝ) :
    d ⬝ᵥ (((4 * Real.pi)⁻¹ • X - θ • diagonal μ) *ᵥ d) =
      (4 * Real.pi)⁻¹ * (d ⬝ᵥ ((X - (4 * Real.pi * θ) • diagonal μ) *ᵥ d)) := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  field_simp

/-- The weighted residual bound is invariant under a common scalar multiplication of all
coefficient columns. -/
private theorem residual_bound_smul {N m : ℕ} (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (s ε : ℝ) (b : Fin m → ℝ)
    (h : ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 /
        ballEnergyWeight α φ k ≤ ε ^ 2 * ∑ k, ballEnergyWeight α φ k * (C *ᵥ b) k ^ 2) :
    ∑ k, (∑ j, ballResidualMatrix α φ (s • C) μ k j * (b j / μ j)) ^ 2 /
        ballEnergyWeight α φ k ≤ ε ^ 2 * ∑ k, ballEnergyWeight α φ k * ((s • C) *ᵥ b) k ^ 2 := by
  rw [ballResidualMatrix_smul, smul_mulVec]
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hl : ∑ k, (∑ j, s * ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 /
        ballEnergyWeight α φ k =
      s ^ 2 * ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 /
        ballEnergyWeight α φ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  have hr : ε ^ 2 * ∑ k, ballEnergyWeight α φ k * (s * (C *ᵥ b) k) ^ 2 =
      s ^ 2 * (ε ^ 2 * ∑ k, ballEnergyWeight α φ k * (C *ᵥ b) k ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- **The even `ε₃` field from a center.** -/
theorem evenCapture_eps3_of_center {σ : Fin 1257 → ℝ} (hσ : ∀ k, σ k ≠ 0)
    {a : Fin 1257 → Fin 1257 → ℝ} {mhi : Fin 1257 → ℝ} {V : Fin 1257 → Fin 19 → ℝ}
    {εS ζ Φ ν : ℝ}
    (hS : BilinearBound (fun k l ↦ σ k * ballShiftedMatrix evenTrialFunction k l * σ l -
      a k l) εS) (hζ : 0 ≤ ζ)
    (hC : ∀ v : Fin 19 → ℝ, ∑ l, (∑ j, evenEigenvectorMatrix l j / σ l * v j) ^ 2 ≤
      ζ ^ 2 * ∑ j, v j ^ 2)
    (hMhi : ∀ k, σ k ^ 2 * ballMassMatrix evenTrialFunction k k ≤ mhi k)
    (hΦ0 : 0 ≤ Φ)
    (hΦ : ∑ k, ∑ j, (∑ l, a k l * (evenEigenvectorMatrix l j / σ l) - V k j) ^ 2 ≤ Φ ^ 2)
    (hν : εS * ζ ^ 2 + Φ * ζ ≤ ν)
    (hcert : ∀ d : Fin 19 → ℝ, ν * ∑ j, d j ^ 2 ≤
      ∑ i, ∑ j, (∑ k, evenEigenvectorMatrix k i / σ k * V k j) * d i * d j -
        (Frozen.deltaQ : ℝ) * ∑ k, mhi k * (∑ j, evenEigenvectorMatrix k j / σ k * d j) ^ 2 -
        4 * Real.pi * (1 - (Frozen.eps3 : ℝ)) * ∑ j, evenCaptureEigenvalue j * d j ^ 2)
    (d : Fin 19 → ℝ) :
    0 ≤ d ⬝ᵥ ((evenCaptureCoefficientsᵀ * ballCompensationMatrix evenTrialFunction *
      evenCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal evenCaptureEigenvalue) *ᵥ
        d) := by
  rw [transpose_mul_mul_evenCaptureCoefficients, dotProduct_smul_sub]
  refine mul_nonneg (by positivity) ?_
  exact gramMatrix_nonneg_of_center (C := evenEigenvectorMatrix) hσ
    (ballCompensationMatrix_eq_sub evenTrialFunction) hS hζ hC
    (fun k l hkl ↦ ballMassMatrix_evenTrialFunction_eq_zero hkl) hMhi
    (by norm_num [Frozen.deltaQ]) hΦ0 hΦ hν hcert d

/-- **The even `ε₄` field from a center.** The residual bound is homogeneous in the
coefficients, so it is the bound for the eigenvector table. -/
theorem evenCapture_eps4_of_center {σ : Fin 1257 → ℝ} (hσ : ∀ k, σ k ≠ 0)
    {a : Fin 1257 → Fin 1257 → ℝ} {elo einv ehat : Fin 1257 → ℝ} {V : Fin 1257 → Fin 19 → ℝ}
    {θ εS ζ Φ εe μlo emax ν : ℝ}
    (hS : BilinearBound (fun k l ↦ σ k * ballShiftedMatrix evenTrialFunction k l * σ l -
      a k l) εS) (hζ : 0 ≤ ζ)
    (hC : ∀ v : Fin 19 → ℝ, ∑ l, (∑ j, evenEigenvectorMatrix l j / σ l * v j) ^ 2 ≤
      ζ ^ 2 * ∑ j, v j ^ 2)
    (hΦ0 : 0 ≤ Φ)
    (hΦ : ∑ k, ∑ j, (∑ l, a k l * (evenEigenvectorMatrix l j / σ l) - V k j) ^ 2 ≤ Φ ^ 2)
    (he : ∀ k, elo k ≤ σ k ^ 2 * ballEnergyWeight evenRoot evenTrialFunction k)
    (helo : ∀ k, 0 < elo k) (hinv : ∀ k, 1 ≤ einv k * elo k) (hmax : ∀ k, einv k ≤ emax)
    (hemax : 0 ≤ emax) (hεe : 0 ≤ εe)
    (heh : ∀ k, |σ k ^ 2 * ballEnergyWeight evenRoot evenTrialFunction k - ehat k| ≤ εe)
    (hμlo : 0 < μlo) (hμ : ∀ j, μlo ≤ evenCaptureEigenvalue j) (hθ : 0 < θ)
    (hν : (1 + θ⁻¹) * emax * (εS * ζ / μlo + Φ / μlo + εe * ζ) ^ 2 ≤ ν)
    (hcert : ∀ b : Fin 19 → ℝ, (1 + θ) * ∑ k, einv k *
        (∑ j, (V k j - ehat k * (evenEigenvectorMatrix k j / σ k) * evenCaptureEigenvalue j) *
          (b j / evenCaptureEigenvalue j)) ^ 2 + ν * ∑ j, b j ^ 2 ≤
      (Frozen.eps4Even : ℝ) ^ 2 * ∑ k, elo k * (∑ j, evenEigenvectorMatrix k j / σ k * b j) ^ 2)
    (b : Fin 19 → ℝ) :
    ∑ k, (∑ j, ballResidualMatrix evenRoot evenTrialFunction evenCaptureCoefficients
        evenCaptureEigenvalue k j * (b j / evenCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight evenRoot evenTrialFunction k ≤
      (Frozen.eps4Even : ℝ) ^ 2 * ∑ k, ballEnergyWeight evenRoot evenTrialFunction k *
        (evenCaptureCoefficients *ᵥ b) k ^ 2 := by
  have h := residualMatrix_le_of_center (S := ballShiftedMatrix evenTrialFunction)
    (e := ballEnergyWeight evenRoot evenTrialFunction) (C := evenEigenvectorMatrix)
    (μ := evenCaptureEigenvalue) (ε := (Frozen.eps4Even : ℝ)) hσ hS hζ hC hΦ0 hΦ he helo hinv
    hmax hemax hεe heh hμlo hμ hθ hν hcert b
  rw [evenCaptureCoefficients_eq_smul]
  exact residual_bound_smul evenRoot evenTrialFunction evenEigenvectorMatrix evenCaptureEigenvalue
    eigenvectorNormalization (Frozen.eps4Even : ℝ) b h

/-- **The even Gram field from a center.** An entrywise enclosure `|H - Ĥ| ≤ h` of the
integrals `H_ij = ∫ ⟪Qψ̄_i, Qψ̄_j⟫` and the certificate `Ĥ + 19 h I ≤ g Λ̃²` give the field. -/
theorem evenCapture_gram_of_center {Hc : Fin 19 → Fin 19 → ℝ} {h : ℝ}
    (hH : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction i x),
        publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) -
        Hc i j| ≤ h)
    (hcert : ∀ y : Fin 19 → ℝ, ∑ i, ∑ j, Hc i j * y i * y j + 19 * h * ∑ j, y j ^ 2 ≤
      (Frozen.gram : ℝ) * ∑ j, evenCaptureEigenvalue j ^ 2 * y j ^ 2) (c : Fin 19 → ℝ) :
    c ⬝ᵥ (ballProjectionGram evenApproximateEigenfunction evenCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gram : ℝ) * ∑ j, c j ^ 2 := by
  rw [← sum_sum_mul_mul_eq_dotProduct_mulVec]
  have hμ : ∀ j, evenCaptureEigenvalue j ≠ 0 := fun j ↦ (evenCaptureEigenvalue_pos j).ne'
  refine (scaled_form_le_of_center hμ hH ?_ c).trans_eq' ?_
  · intro y; simpa using hcert y
  · simp only [ballProjectionGram, Matrix.of_apply]

/-- **The odd `ε₃` field from a center.** -/
theorem oddCapture_eps3_of_center {σ : Fin 1260 → ℝ} (hσ : ∀ k, σ k ≠ 0)
    {a : Fin 1260 → Fin 1260 → ℝ} {mhi : Fin 1260 → ℝ} {V : Fin 1260 → Fin 25 → ℝ}
    {εS ζ Φ ν : ℝ}
    (hS : BilinearBound (fun k l ↦ σ k * ballShiftedMatrix oddTrialFunction k l * σ l -
      a k l) εS) (hζ : 0 ≤ ζ)
    (hC : ∀ v : Fin 25 → ℝ, ∑ l, (∑ j, oddEigenvectorMatrix l j / σ l * v j) ^ 2 ≤
      ζ ^ 2 * ∑ j, v j ^ 2)
    (hMhi : ∀ k, σ k ^ 2 * ballMassMatrix oddTrialFunction k k ≤ mhi k)
    (hΦ0 : 0 ≤ Φ)
    (hΦ : ∑ k, ∑ j, (∑ l, a k l * (oddEigenvectorMatrix l j / σ l) - V k j) ^ 2 ≤ Φ ^ 2)
    (hν : εS * ζ ^ 2 + Φ * ζ ≤ ν)
    (hcert : ∀ d : Fin 25 → ℝ, ν * ∑ j, d j ^ 2 ≤
      ∑ i, ∑ j, (∑ k, oddEigenvectorMatrix k i / σ k * V k j) * d i * d j -
        (Frozen.deltaQ : ℝ) * ∑ k, mhi k * (∑ j, oddEigenvectorMatrix k j / σ k * d j) ^ 2 -
        4 * Real.pi * (1 - (Frozen.eps3 : ℝ)) * ∑ j, oddCaptureEigenvalue j * d j ^ 2)
    (d : Fin 25 → ℝ) :
    0 ≤ d ⬝ᵥ ((oddCaptureCoefficientsᵀ * ballCompensationMatrix oddTrialFunction *
      oddCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal oddCaptureEigenvalue) *ᵥ
        d) := by
  rw [transpose_mul_mul_oddCaptureCoefficients, dotProduct_smul_sub]
  refine mul_nonneg (by positivity) ?_
  exact gramMatrix_nonneg_of_center (C := oddEigenvectorMatrix) hσ
    (ballCompensationMatrix_eq_sub oddTrialFunction) hS hζ hC
    (fun k l hkl ↦ ballMassMatrix_oddTrialFunction_eq_zero hkl) hMhi
    (by norm_num [Frozen.deltaQ]) hΦ0 hΦ hν hcert d

/-- **The odd `ε₄` field from a center.** The residual bound is homogeneous in the
coefficients, so it is the bound for the eigenvector table. -/
theorem oddCapture_eps4_of_center {σ : Fin 1260 → ℝ} (hσ : ∀ k, σ k ≠ 0)
    {a : Fin 1260 → Fin 1260 → ℝ} {elo einv ehat : Fin 1260 → ℝ} {V : Fin 1260 → Fin 25 → ℝ}
    {θ εS ζ Φ εe μlo emax ν : ℝ}
    (hS : BilinearBound (fun k l ↦ σ k * ballShiftedMatrix oddTrialFunction k l * σ l -
      a k l) εS) (hζ : 0 ≤ ζ)
    (hC : ∀ v : Fin 25 → ℝ, ∑ l, (∑ j, oddEigenvectorMatrix l j / σ l * v j) ^ 2 ≤
      ζ ^ 2 * ∑ j, v j ^ 2)
    (hΦ0 : 0 ≤ Φ)
    (hΦ : ∑ k, ∑ j, (∑ l, a k l * (oddEigenvectorMatrix l j / σ l) - V k j) ^ 2 ≤ Φ ^ 2)
    (he : ∀ k, elo k ≤ σ k ^ 2 * ballEnergyWeight oddRoot oddTrialFunction k)
    (helo : ∀ k, 0 < elo k) (hinv : ∀ k, 1 ≤ einv k * elo k) (hmax : ∀ k, einv k ≤ emax)
    (hemax : 0 ≤ emax) (hεe : 0 ≤ εe)
    (heh : ∀ k, |σ k ^ 2 * ballEnergyWeight oddRoot oddTrialFunction k - ehat k| ≤ εe)
    (hμlo : 0 < μlo) (hμ : ∀ j, μlo ≤ oddCaptureEigenvalue j) (hθ : 0 < θ)
    (hν : (1 + θ⁻¹) * emax * (εS * ζ / μlo + Φ / μlo + εe * ζ) ^ 2 ≤ ν)
    (hcert : ∀ b : Fin 25 → ℝ, (1 + θ) * ∑ k, einv k *
        (∑ j, (V k j - ehat k * (oddEigenvectorMatrix k j / σ k) * oddCaptureEigenvalue j) *
          (b j / oddCaptureEigenvalue j)) ^ 2 + ν * ∑ j, b j ^ 2 ≤
      (Frozen.eps4Odd : ℝ) ^ 2 * ∑ k, elo k * (∑ j, oddEigenvectorMatrix k j / σ k * b j) ^ 2)
    (b : Fin 25 → ℝ) :
    ∑ k, (∑ j, ballResidualMatrix oddRoot oddTrialFunction oddCaptureCoefficients
        oddCaptureEigenvalue k j * (b j / oddCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight oddRoot oddTrialFunction k ≤
      (Frozen.eps4Odd : ℝ) ^ 2 * ∑ k, ballEnergyWeight oddRoot oddTrialFunction k *
        (oddCaptureCoefficients *ᵥ b) k ^ 2 := by
  have h := residualMatrix_le_of_center (S := ballShiftedMatrix oddTrialFunction)
    (e := ballEnergyWeight oddRoot oddTrialFunction) (C := oddEigenvectorMatrix)
    (μ := oddCaptureEigenvalue) (ε := (Frozen.eps4Odd : ℝ)) hσ hS hζ hC hΦ0 hΦ he helo hinv
    hmax hemax hεe heh hμlo hμ hθ hν hcert b
  rw [oddCaptureCoefficients_eq_smul]
  exact residual_bound_smul oddRoot oddTrialFunction oddEigenvectorMatrix oddCaptureEigenvalue
    eigenvectorNormalization (Frozen.eps4Odd : ℝ) b h

/-- **The odd Gram field from a center.** An entrywise enclosure `|H - Ĥ| ≤ h` of the
integrals `H_ij = ∫ ⟪Qψ̄_i, Qψ̄_j⟫` and the certificate `Ĥ + 25 h I ≤ g Λ̃²` give the field. -/
theorem oddCapture_gram_of_center {Hc : Fin 25 → Fin 25 → ℝ} {h : ℝ}
    (hH : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (oddApproximateEigenfunction i x),
        publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫) -
        Hc i j| ≤ h)
    (hcert : ∀ y : Fin 25 → ℝ, ∑ i, ∑ j, Hc i j * y i * y j + 25 * h * ∑ j, y j ^ 2 ≤
      (Frozen.gramOdd : ℝ) * ∑ j, oddCaptureEigenvalue j ^ 2 * y j ^ 2) (c : Fin 25 → ℝ) :
    c ⬝ᵥ (ballProjectionGram oddApproximateEigenfunction oddCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gramOdd : ℝ) * ∑ j, c j ^ 2 := by
  rw [← sum_sum_mul_mul_eq_dotProduct_mulVec]
  have hμ : ∀ j, oddCaptureEigenvalue j ≠ 0 := fun j ↦ (oddCaptureEigenvalue_pos j).ne'
  refine (scaled_form_le_of_center hμ hH ?_ c).trans_eq' ?_
  · intro y; simpa using hcert y
  · simp only [ballProjectionGram, Matrix.of_apply]

end NavierStokes.Nonuniqueness.Ball
