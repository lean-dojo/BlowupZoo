/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularEigenfunction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Candidate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Odd polynomial angular evaluation for Cartesian reconstruction

Chebyshev evaluation expresses the exact angular cosine expansion as a
polynomial of odd degree in the polar cosine. Its derivative generates the source's polar
sine expansion, and the weighted angular flux identity gives the Legendre equation
at every real argument, including the symmetry axis.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial
open scoped BigOperators

/-- The polynomial in the polar cosine represented by the source's exact angular matrix. -/
def angularPolynomial (L : ℕ) (l : Fin L) : ℝ[X] :=
  ∑ j : Fin L, C (angularConversion L l j : ℝ) *
    Chebyshev.T ℝ (2 * (j.val : ℤ) + 1)

/-- The first odd angular polynomial is exactly the Cartesian axial coordinate. -/
theorem angularPolynomial_first {L : ℕ} (l : Fin L) (hl : l.val = 0) :
    angularPolynomial L l = X := by
  simp [angularPolynomial, firstAngularConversion l _ hl, apply_ite, hl]

/-- Chebyshev evaluation identifies the polynomial with the exact angular cosine evaluator. -/
theorem angularPolynomial_eval_cos (L : ℕ) (l : Fin L) (θ : ℝ) :
    (angularPolynomial L l).eval (Real.cos θ) = scalarAngularBasis L l θ := by
  simp only [angularPolynomial, eval_finsetSum, eval_mul, eval_C,
    Chebyshev.T_real_cos, scalarAngularBasis, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_add, Int.cast_one]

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
        angularEigenvalue l * (angularPolynomial L l).eval c = 0 := by
  refine PDE.Analysis.legendre_equation_of_hasDerivAt (fun θ ↦ ?_) c
  have h := hasDerivAt_angularFlux L l θ
  rw [← angularPolynomial_eval_cos] at h
  convert h using 1
  funext t
  rw [← angularPolynomial_derivative_eval_cos]
  ring

end NavierStokes.SpectralProfile.Eigenpair
