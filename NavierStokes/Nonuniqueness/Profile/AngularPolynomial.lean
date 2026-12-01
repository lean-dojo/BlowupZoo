/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularEigenfunction
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Polynomial angular evaluation for Cartesian reconstruction

Chebyshev evaluation expresses the exact angular cosine expansion as a
polynomial in the polar cosine. Its derivative generates the source's polar
sine expansion, and the weighted angular flux identity gives the Legendre equation
at every real argument, including the symmetry axis.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial
open scoped BigOperators

/-- The polynomial in the polar cosine represented by the source's exact angular matrix. -/
def angularPolynomial (L : ℕ) (l : Fin L) : ℝ[X] :=
  ∑ j : Fin (L + 1), C (evenAngularConversion L l j : ℝ) *
    Chebyshev.T ℝ (2 * (j.val : ℤ))

/-- Chebyshev evaluation identifies the polynomial with the exact angular cosine evaluator. -/
theorem angularPolynomial_eval_cos (L : ℕ) (l : Fin L) (θ : ℝ) :
    (angularPolynomial L l).eval (Real.cos θ) = scalarAngularBasis L l θ := by
  simp only [angularPolynomial, eval_finsetSum, eval_mul, eval_C,
    Chebyshev.T_real_cos, scalarAngularBasis, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

/-- The source's polar angular evaluator is the angular polynomial derivative times `sin θ`. -/
theorem angularPolynomial_derivative_eval_cos (L : ℕ) (l : Fin L) (θ : ℝ) :
    (angularPolynomial L l).derivative.eval (Real.cos θ) * Real.sin θ =
      polarAngularBasis L l θ :=
  PDE.Analysis.derivative_eval_cos_mul_sin (angularPolynomial_eval_cos L l)
    (hasDerivAt_scalarAngularBasis L l θ)

/-- The spherical angular polynomial equation holds at every real argument.
In particular, no angular endpoint hypothesis is needed on the symmetry axis. -/
theorem angularPolynomial_equation (L : ℕ) (l : Fin L) (c : ℝ) :
    (1 - c ^ 2) * (angularPolynomial L l).derivative.derivative.eval c -
      2 * c * (angularPolynomial L l).derivative.eval c +
        evenAngularEigenvalue l * (angularPolynomial L l).eval c = 0 := by
  refine PDE.Analysis.legendre_equation_of_hasDerivAt (fun θ ↦ ?_) c
  have h := hasDerivAt_angularFlux L l θ
  rw [← angularPolynomial_eval_cos] at h
  convert h using 1
  funext t
  rw [← angularPolynomial_derivative_eval_cos]
  ring

end NavierStokes.SpectralProfile
