/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.CartesianReconstruction
public import PDE.FDeriv.Axisymmetric.SphericalSymmetry
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry
import PDE.Analysis.SpecialFunctions.Trigonometric.ChebyshevParity

/-!
# Odd axisymmetry of the odd finite-rank fields

Every meridional mode uses the odd angular polynomial `Σⱼ aⱼ T_{2j+1}(c)` in the polar cosine
`c`, whose derivative is even, and every swirl mode uses the odd Chebyshev polynomial
`U_{2l+1}(c)`. Hence each mode is equivariant under the rotations about the axis and
antiequivariant under the equatorial reflection, `u(σx) = -σu(x)`, and the Cartesian velocity of
every coefficient array is odd axisymmetric
(`OddCoefficients.isOddAxisymmetric_cartesianVelocity`), the symmetry class of the odd sector of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 1.3).
-/

@[expose] public noncomputable section

open Polynomial
open PDE.CoordinateSystems (axialRotation equatorialReflection)
open PDE.FDeriv.Spherical

namespace NavierStokes.SpectralProfile.Eigenpair

/-- The odd angular polynomial is an odd function of the polar cosine. -/
theorem angularPolynomial_eval_neg (L : ℕ) (l : Fin L) (c : ℝ) :
    (angularPolynomial L l).eval (-c) = -(angularPolynomial L l).eval c := by
  simp only [angularPolynomial, eval_finsetSum, eval_mul, eval_C,
    PDE.Analysis.eval_neg_chebyshevT_two_mul_add_one, mul_neg, Finset.sum_neg_distrib]

/-- The derivative of the odd angular polynomial is an even function of the polar cosine. -/
theorem angularPolynomial_derivative_eval_neg (L : ℕ) (l : Fin L) (c : ℝ) :
    (angularPolynomial L l).derivative.eval (-c) = (angularPolynomial L l).derivative.eval c :=
  PDE.Analysis.derivative_eval_neg_of_odd (angularPolynomial_eval_neg L l) c

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile.Eigenpair (angularPolynomial_eval_neg
  angularPolynomial_derivative_eval_neg)

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- Each meridional mode is equivariant under rotations about the axis. -/
theorem cartesianMeridionalMode_axialRotation (l : Fin L) (θ : ℝ) (x : ℝ^3) :
    B.cartesianMeridionalMode l (axialRotation θ x) =
      axialRotation θ (B.cartesianMeridionalMode l x) :=
  meridionalField_axialRotation _ _ _ _ θ x

/-- Each meridional mode changes sign under the equatorial reflection. -/
theorem cartesianMeridionalMode_equatorialReflection (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l (equatorialReflection x) =
      -equatorialReflection (B.cartesianMeridionalMode l x) :=
  meridionalField_equatorialReflection_of_odd (angularPolynomial_eval_neg L l)
    (angularPolynomial_derivative_eval_neg L l) x

/-- Each swirl mode is equivariant under rotations about the axis. -/
theorem cartesianAzimuthalMode_axialRotation (l : Fin L) (θ : ℝ) (x : ℝ^3) :
    B.cartesianAzimuthalMode l (axialRotation θ x) =
      axialRotation θ (B.cartesianAzimuthalMode l x) :=
  azimuthalField_axialRotation _ _ θ x

/-- Each swirl mode changes sign under the equatorial reflection. -/
theorem cartesianAzimuthalMode_equatorialReflection (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l (equatorialReflection x) =
      -equatorialReflection (B.cartesianAzimuthalMode l x) :=
  azimuthalField_equatorialReflection_of_odd
    (PDE.Analysis.eval_neg_chebyshevU_two_mul_add_one l.val) x

/-- The Cartesian velocity is equivariant under rotations about the axis. -/
theorem cartesianVelocity_axialRotation (θ : ℝ) (x : ℝ^3) :
    B.cartesianVelocity (axialRotation θ x) = axialRotation θ (B.cartesianVelocity x) := by
  simp only [cartesianVelocity, map_sum, map_add, B.cartesianMeridionalMode_axialRotation,
    B.cartesianAzimuthalMode_axialRotation]

/-- The Cartesian velocity changes sign under the equatorial reflection. -/
theorem cartesianVelocity_equatorialReflection (x : ℝ^3) :
    B.cartesianVelocity (equatorialReflection x) =
      -equatorialReflection (B.cartesianVelocity x) := by
  simp only [cartesianVelocity, map_sum, map_add, B.cartesianMeridionalMode_equatorialReflection,
    B.cartesianAzimuthalMode_equatorialReflection, ← Finset.sum_neg_distrib, neg_add]

/-- The Cartesian velocity of every coefficient array is odd axisymmetric. -/
theorem isOddAxisymmetric_cartesianVelocity :
    Nonuniqueness.IsOddAxisymmetric B.cartesianVelocity :=
  Nonuniqueness.IsOddAxisymmetric.of_forall B.cartesianVelocity_axialRotation
    B.cartesianVelocity_equatorialReflection

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
