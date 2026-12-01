/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.EvenCaptureCertificate
public import NavierStokes.Nonuniqueness.Ball.OddCaptureCertificate
public import PDE.Numerics.Certificates.CaptureCertificateChecks
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The inputs of the capture certificates in integer form

The certificate checks read the eigenvector table `V` and the eigenvalues `λ̄` through their
grid numerators at `2^(-96)`, the capture eigenvalues `λ̃ = (1 - 2⁻¹²) λ̄` through the numerators
`4095 n` at `2^(-108)`, and the normalization `τ = (4π)^(-1/2)` of the capture coefficients
`C = τ V` through rational bounds of `π`: `τ² ≤ 10000 / 125660` and the weight test
`t λ 4 · 3.1416 ≤ 2^(t_W + 96)`, which gives `t / 2^(t_W) ≤ τ² / λ̄`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open FloatLib.Numerics.Interval

/-- Casting a precision-96 binary-grid value to ℝ gives its integer numerator divided by `2^96`. -/
theorem cast_binaryGridToRat_ninetySix (z : ℤ) :
    ((BinaryGrid.toRat 96 z : ℚ) : ℝ) = z / 2 ^ 96 := by
  have h : BinaryGrid.scale 96 = 2 ^ 96 := by decide
  rw [BinaryGrid.toRat_def, h, Rat.divInt_eq_div]
  push_cast
  ring

/-- The 1257 by 19 even capture coefficients are the precision-96 eigenvector numerators multiplied
by the common eigenvector normalization. -/
theorem evenCaptureCoefficients_eq_numerator (k : Fin 1257) (j : Fin 19) :
    evenCaptureCoefficients k j =
      eigenvectorNormalization * ((evenEigenvectorNumerator k j : ℝ) / 2 ^ 96) := by
  simp only [evenCaptureCoefficients, Matrix.of_apply, evenEigenvectors,
    cast_binaryGridToRat_ninetySix]

/-- Each of the 19 stored even eigenvalues is its integer numerator divided by `2^96`. -/
theorem evenEigenvalues_eq_numerator (j : Fin 19) :
    (evenEigenvalues j : ℝ) = (evenEigenvalueNumerator j : ℝ) / 2 ^ 96 := by
  simp only [evenEigenvalues, cast_binaryGridToRat_ninetySix]

/-- The capture eigenvalue `λ̃_j = (1 - 2⁻¹²) λ̄_j` on the grid `2^(-108)`. -/
theorem evenCaptureEigenvalue_eq_numerator (j : Fin 19) :
    evenCaptureEigenvalue j =
      ((evenEigenvalueNumerator j * 4095 : ℤ) : ℝ) / 2 ^ 108 := by
  rw [evenCaptureEigenvalue_eq, evenEigenvalues_eq_numerator, captureDeflation]
  push_cast
  ring

/-- All 19 stored even eigenvalue numerators are strictly positive. -/
theorem evenEigenvalueNumerator_pos (j : Fin 19) :
    0 < evenEigenvalueNumerator j := by
  have h := evenEigenvalues_pos j
  have h' : (0 : ℝ) < (evenEigenvalueNumerator j : ℝ) / 2 ^ 96 := by
    rw [← evenEigenvalues_eq_numerator]; exact_mod_cast h
  have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 96)).mp h'
  exact_mod_cast this

/-- The 1260 by 25 odd capture coefficients are the precision-96 eigenvector numerators multiplied
by the common eigenvector normalization. -/
theorem oddCaptureCoefficients_eq_numerator (k : Fin 1260) (j : Fin 25) :
    oddCaptureCoefficients k j =
      eigenvectorNormalization * ((oddEigenvectorNumerator k j : ℝ) / 2 ^ 96) := by
  simp only [oddCaptureCoefficients, Matrix.of_apply, oddEigenvectors,
    cast_binaryGridToRat_ninetySix]

/-- Each of the 25 stored odd eigenvalues is its integer numerator divided by `2^96`. -/
theorem oddEigenvalues_eq_numerator (j : Fin 25) :
    (oddEigenvalues j : ℝ) = (oddEigenvalueNumerator j : ℝ) / 2 ^ 96 := by
  simp only [oddEigenvalues, cast_binaryGridToRat_ninetySix]

/-- The capture eigenvalue `λ̃_j = (1 - 2⁻¹²) λ̄_j` on the grid `2^(-108)`. -/
theorem oddCaptureEigenvalue_eq_numerator (j : Fin 25) :
    oddCaptureEigenvalue j =
      ((oddEigenvalueNumerator j * 4095 : ℤ) : ℝ) / 2 ^ 108 := by
  rw [oddCaptureEigenvalue_eq, oddEigenvalues_eq_numerator, captureDeflation]
  push_cast
  ring

/-- All 25 stored odd eigenvalue numerators are strictly positive. -/
theorem oddEigenvalueNumerator_pos (j : Fin 25) :
    0 < oddEigenvalueNumerator j := by
  have h := oddEigenvalues_pos j
  have h' : (0 : ℝ) < (oddEigenvalueNumerator j : ℝ) / 2 ^ 96 := by
    rw [← oddEigenvalues_eq_numerator]; exact_mod_cast h
  have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 96)).mp h'
  exact_mod_cast this

/-- `τ² = (4π)⁻¹ ≤ 10000 / 125660`. -/
theorem eigenvectorNormalization_sq_le : eigenvectorNormalization ^ 2 ≤ 10000 / 125660 := by
  rw [eigenvectorNormalization_sq]
  cega

/-- **The weight test.** `t λ 4 · 31416 ≤ 10000 · 2^(t_W + c)` gives
`t / 2^(t_W) ≤ τ² / (λ / 2^c)`. -/
theorem weight_le_of_check {t : ℕ} {lam : ℤ} {c tW : ℕ} (hlam : 0 < lam)
    (h : (t : ℤ) * lam * (4 * 31416) ≤ 10000 * 2 ^ (tW + c)) :
    (t : ℝ) / 2 ^ tW ≤ eigenvectorNormalization ^ 2 / ((lam : ℝ) / 2 ^ c) := by
  rw [eigenvectorNormalization_sq]
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hpi := Real.pi_lt_d4
  have hh : (t : ℝ) * lam * (4 * 31416) ≤ 10000 * 2 ^ (tW + c) := by exact_mod_cast h
  have ht : (0 : ℝ) ≤ t := by positivity
  have hP : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div, mul_div_assoc',
    le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [pow_add] at hh
  nlinarith [mul_nonneg ht hl.le, mul_nonneg (mul_nonneg ht hl.le) hP.le]

end NavierStokes.Nonuniqueness.Ball
