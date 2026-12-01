/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.JetPolynomials
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Error
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products.Table

/-!
# Certified values of the canonical midpoint convolutions

Nine exact signed products supply the logarithmic source sums for the profile
and its first two jets. The error bound includes all moment-rounding errors.
These are values for the frozen candidate; transferring them to the exact
spline and controlling the intervals between midpoints are subsequent steps.
-/

@[expose] public section

open CAS.Numerics

open Polynomial PDE.Analysis DeGregorio.Profiles
open CAS.Analysis
open DeGregorio.Certificates.Residual
open scoped BigOperators

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products

/-- The common denominator of every stored convolution coefficient. -/
def denominator : ℕ := sourceDenominator * kernelDenominator

/-- Sum the exact product columns for the profile and its first two jets. -/
def numerator (k : Fin 3) (i : ℕ) : ℤ :=
  ![signedCoefficient ((Products.data 0).lookup i) +
      signedCoefficient ((Products.data 1).lookup i) +
      signedCoefficient ((Products.data 2).lookup i) +
      signedCoefficient ((Products.data 3).lookup i),
    signedCoefficient ((Products.data 4).lookup i) +
      2 * signedCoefficient ((Products.data 5).lookup i) +
      3 * signedCoefficient ((Products.data 6).lookup i),
    2 * signedCoefficient ((Products.data 7).lookup i) +
      6 * signedCoefficient ((Products.data 8).lookup i)] k

/-- Read the complete rational source sum at a direct or reflected target midpoint. -/
def value (k : Fin 3) (reflected : Bool) (j : Fin 8000) : ℚ :=
  (numerator k (momentProductIndex reflected j) : ℚ) / denominator

private theorem sum_coeff_eq_of_products
    (f : ℕ → Fin 8000 → Fin 4 → ℚ) (g : Fin 4 → Fin 24000 → ℚ)
    (hfirst : ∀ j, f 1 j = ![f 0 j 1, 2 * f 0 j 2, 3 * f 0 j 3, 0])
    (hsecond : ∀ j, f 2 j = ![2 * f 0 j 2, 6 * f 0 j 3, 0, 0])
    (a00 a11 a22 a33 a10 a21 a32 a20 a31 : CoefficientTree 15)
    (h00 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 0) *
      Polynomial.ofFn 24000 (g 0) = rationalPolynomial denominator a00)
    (h11 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 1) *
      Polynomial.ofFn 24000 (g 1) = rationalPolynomial denominator a11)
    (h22 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 2) *
      Polynomial.ofFn 24000 (g 2) = rationalPolynomial denominator a22)
    (h33 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 3) *
      Polynomial.ofFn 24000 (g 3) = rationalPolynomial denominator a33)
    (h10 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 1) *
      Polynomial.ofFn 24000 (g 0) = rationalPolynomial denominator a10)
    (h21 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 2) *
      Polynomial.ofFn 24000 (g 1) = rationalPolynomial denominator a21)
    (h32 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 3) *
      Polynomial.ofFn 24000 (g 2) = rationalPolynomial denominator a32)
    (h20 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 2) *
      Polynomial.ofFn 24000 (g 0) = rationalPolynomial denominator a20)
    (h31 : Polynomial.ofFn 8000 (fun j ↦ f 0 j 3) *
      Polynomial.ofFn 24000 (g 1) = rationalPolynomial denominator a31)
    (k : Fin 3) (i : ℕ) (hi : i < 32768) :
    (∑ r : Fin 4,
      (Polynomial.ofFn 8000 (fun j ↦ f k.val j r) *
        Polynomial.ofFn 24000 (g r)).coeff i) =
      ((![signedCoefficient (a00.lookup i) + signedCoefficient (a11.lookup i) +
          signedCoefficient (a22.lookup i) + signedCoefficient (a33.lookup i),
        signedCoefficient (a10.lookup i) + 2 * signedCoefficient (a21.lookup i) +
          3 * signedCoefficient (a32.lookup i),
        2 * signedCoefficient (a20.lookup i) + 6 * signedCoefficient (a31.lookup i)] k : ℤ) :
        ℚ) / denominator := by
  have hc (a : CoefficientTree 15) :
      (rationalPolynomial denominator a).coeff i =
        (signedCoefficient (a.lookup i) : ℚ) / denominator := by
    rw [rationalPolynomial_coeff]
    exact ite_eq_left (show i < 2 ^ 15 from hi)
  simp only [denominator] at hc
  have hz : Polynomial.ofFn 8000 (fun _ ↦ (0 : ℚ)) = 0 := Polynomial.ofFn_zero 8000
  have hsum₀ (a b c d : ℤ) (D : ℕ) :
      (a : ℚ) / D + (b : ℚ) / D + (c : ℚ) / D + (d : ℚ) / D =
        ((a + b + c + d : ℤ) : ℚ) / D := by
    push_cast
    ring
  have hsum₁ (a b c : ℤ) (D : ℕ) :
      (a : ℚ) / D + 2 * ((b : ℚ) / D) + 3 * ((c : ℚ) / D) =
        ((a + 2 * b + 3 * c : ℤ) : ℚ) / D := by
    push_cast
    ring
  have hsum₂ (a b : ℤ) (D : ℕ) :
      2 * ((a : ℚ) / D) + 6 * ((b : ℚ) / D) =
        ((2 * a + 6 * b : ℤ) : ℚ) / D := by
    push_cast
    ring
  fin_cases k
  · rw [Fin.sum_univ_four, h00, h11,
      h22, h33]
    simp only [denominator, hc, Matrix.cons_val_zero']
    exact hsum₀ _ _ _ _ _
  · simp only [Fin.sum_univ_four, hfirst,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      ofFn_mul_scalar, mul_assoc, hz, zero_mul, coeff_zero, add_zero]
    rw [h10, h21, h32]
    simp only [coeff_C_mul, denominator, hc,
      Matrix.cons_val_succ', Matrix.cons_val_zero']
    exact hsum₁ _ _ _ _
  · simp only [Fin.sum_univ_four, hsecond,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      ofFn_mul_scalar, mul_assoc, hz, zero_mul, coeff_zero, add_zero]
    rw [h20, h31]
    simp only [coeff_C_mul, denominator, hc,
      Matrix.cons_val_succ', Matrix.cons_val_zero']
    exact hsum₂ _ _ _

/-- The stored numerator is the exact sum of the three jets' rational polynomial products. -/
private theorem sum_coeff_eq (k : Fin 3) (i : ℕ) (hi : i < 32768) :
    (∑ r : Fin 4,
      (Polynomial.ofFn 8000 (fun j ↦ candidateCenteredCoefficients k.val j r) *
        Polynomial.ofFn 24000 (MomentTable.kernel r)).coeff i) =
      (numerator k i : ℚ) / denominator := by
  exact sum_coeff_eq_of_products candidateCenteredCoefficients MomentTable.kernel
    candidateCenteredCoefficients_one candidateCenteredCoefficients_two
    (Products.data 0) (Products.data 1) (Products.data 2) (Products.data 3)
    (Products.data 4) (Products.data 5) (Products.data 6) (Products.data 7) (Products.data 8)
    (Products.rational_mul_eq 0) (Products.rational_mul_eq 1) (Products.rational_mul_eq 2)
    (Products.rational_mul_eq 3) (Products.rational_mul_eq 4) (Products.rational_mul_eq 5)
    (Products.rational_mul_eq 6)
    (Products.rational_mul_eq 7) (Products.rational_mul_eq 8) k i hi

/-- Casting recovers the real polynomial expression used in the error bound. -/
private theorem sum_real_coeff_eq (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    (∑ r : Fin 4,
      (Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients k.val i r : ℝ)) *
        Polynomial.ofFn 24000 (fun i ↦ (MomentTable.kernel r i : ℝ))).coeff
          (momentProductIndex reflected j)) = (value k reflected j : ℝ) := by
  have hi : momentProductIndex reflected j < 32768 := by
    unfold momentProductIndex
    split <;> omega
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_coeff_eq k _ hi)
  simp only [Rat.cast_sum] at h
  have hm (p q : ℚ[X]) :
      ((p * q).coeff (momentProductIndex reflected j) : ℝ) =
        (p.map (Rat.castHom ℝ) * q.map (Rat.castHom ℝ)).coeff
          (momentProductIndex reflected j) := by
    rw [← Polynomial.map_mul, coeff_map]
    rfl
  simp only [hm, ofFn_map_coefficients] at h
  exact h

/-- Candidate source sums differ from these checked values by less than `10⁻¹⁵`. -/
theorem value_error (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    |(∑ i : Fin 8000,
      polynomialLogPanel
        (Polynomial.derivative^[k.val] (profilePanel GlobalReplay.candidateSlopes i))
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
        (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) -
      (value k reflected j : ℝ)| < 1 / 10 ^ 15 := by
  have h := midpointSum_error k reflected j
  rwa [sum_real_coeff_eq] at h

end DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products
