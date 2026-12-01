/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CartesianReconstruction
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry
import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry
import PDE.FDeriv.Axisymmetric.SphericalSymmetry
import CAS.Analysis.SpecialFunctions.Trigonometric.MultipleAngle

/-!
# Even axisymmetry of the decaying finite-rank fields

The meridional modes of a decaying finite-rank field use the even angular polynomials of the
candidate and the swirl modes the even Chebyshev polynomials `U_{2l}`, so each mode is equivariant
under the rotations about the axis and the equatorial reflection, and every decaying finite-rank
field is even axisymmetric (`isEvenAxisymmetric_cartesianVelocity`), as for the candidate
(`SpectralProfile.CandidateCoefficients.isEvenAxisymmetric_cartesianVelocity`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

open PDE.FDeriv.Spherical
open PDE.CoordinateSystems (axialRotation equatorialReflection)

set_option linter.missingDocs true

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The reconstructed field is equivariant under rotations about the axis. -/
theorem cartesianVelocity_axialRotation (θ : ℝ) (x : ℝ^3) :
    B.cartesianVelocity (axialRotation θ x) = axialRotation θ (B.cartesianVelocity x) := by
  simp only [cartesianVelocity, cartesianMeridionalMode, cartesianAzimuthalMode, map_sum, map_add,
    meridionalField_axialRotation, azimuthalField_axialRotation]

/-- Each meridional mode is equivariant under the equatorial reflection. -/
theorem cartesianMeridionalMode_equatorialReflection (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l (equatorialReflection x) =
      equatorialReflection (B.cartesianMeridionalMode l x) :=
  meridionalField_equatorialReflection (SpectralProfile.angularPolynomial_eval_neg L l)
    (SpectralProfile.angularPolynomial_derivative_eval_neg L l) x

/-- Each swirl mode is equivariant under the equatorial reflection. -/
theorem cartesianAzimuthalMode_equatorialReflection (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l (equatorialReflection x) =
      equatorialReflection (B.cartesianAzimuthalMode l x) :=
  azimuthalField_equatorialReflection (CAS.Analysis.eval_neg_chebyshevU_two_mul l.val) x

/-- The reconstructed field is equivariant under the equatorial reflection. -/
theorem cartesianVelocity_equatorialReflection (x : ℝ^3) :
    B.cartesianVelocity (equatorialReflection x) =
      equatorialReflection (B.cartesianVelocity x) := by
  simp only [cartesianVelocity, map_sum, map_add, B.cartesianMeridionalMode_equatorialReflection,
    B.cartesianAzimuthalMode_equatorialReflection]

/-- Every decaying finite-rank field is even axisymmetric. -/
theorem isEvenAxisymmetric_cartesianVelocity :
    Nonuniqueness.IsEvenAxisymmetric B.cartesianVelocity :=
  Nonuniqueness.IsEvenAxisymmetric.of_forall B.cartesianVelocity_axialRotation
    B.cartesianVelocity_equatorialReflection

end NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients
