/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedData
public import PDE.FDeriv.Axisymmetric.SphericalSymmetry
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry
import PDE.Analysis.MeasureTheory.Function.LocalL2
import CAS.Analysis.SpecialFunctions.Trigonometric.MultipleAngle
import NavierStokes.Nonuniqueness.Profile.LocalLipschitz

/-!
# Even axisymmetry of the spectral candidate

Every meridional mode of a coefficient candidate uses the even angular polynomial
`Σⱼ aⱼ T_{2j}(c)` in the polar cosine `c`, whose derivative is odd, and every swirl mode uses
the even Chebyshev polynomial `U_{2l}(c)`. Hence each mode is equivariant under the rotations
about the axis and under the equatorial reflection, and the reconstructed Cartesian velocity
of any candidate is even axisymmetric
(`CandidateCoefficients.isEvenAxisymmetric_cartesianVelocity`). This is the symmetry class of
the Hou–Wang–Yang profile (arXiv:2509.25116v3, Section 1.3).

The candidate is continuous, so the candidate plus the representative of a whole-space `H¹`
correction is measurable with locally integrable squared norm
(`CandidateCoefficients.locallyIntegrable_norm_add_representative_sq`), the integrability
hypotheses of `WeakProfileEquation.of_symmetric_tests` and `WeakEigenEquation.of_symmetric_tests`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Sections 1.3 and 5.2: the even axisymmetry of `U`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial
open scoped Sobolev
open PDE.CoordinateSystems (axialRotation equatorialReflection)
open PDE.FDeriv.Spherical

/-- The angular polynomial of a meridional mode is an even function of the polar cosine. -/
theorem angularPolynomial_eval_neg (L : ℕ) (l : Fin L) (c : ℝ) :
    (angularPolynomial L l).eval (-c) = (angularPolynomial L l).eval c := by
  simp only [angularPolynomial, eval_finsetSum, eval_mul, eval_C,
    CAS.Analysis.eval_neg_chebyshevT_two_mul]

/-- The derivative of the angular polynomial is an odd function of the polar cosine. -/
theorem angularPolynomial_derivative_eval_neg (L : ℕ) (l : Fin L) (c : ℝ) :
    (angularPolynomial L l).derivative.eval (-c) = -(angularPolynomial L l).derivative.eval c := by
  set P := angularPolynomial L l
  have h1 : HasDerivAt (fun y ↦ P.eval (-y)) (P.derivative.eval (-c) * -1) c :=
    (P.hasDerivAt (-c)).comp c (hasDerivAt_neg c)
  have h2 : (fun y ↦ P.eval (-y)) = fun y ↦ P.eval y := funext (angularPolynomial_eval_neg L l)
  rw [h2] at h1
  have := h1.unique (P.hasDerivAt c)
  linarith

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- Each meridional mode is equivariant under rotations about the axis. -/
theorem CandidateCoefficients.cartesianMeridionalMode_axialRotation (l : Fin L) (θ : ℝ)
    (x : ℝ^3) :
    B.cartesianMeridionalMode l (axialRotation θ x) =
      axialRotation θ (B.cartesianMeridionalMode l x) :=
  meridionalField_axialRotation _ _ _ _ θ x

/-- Each meridional mode is equivariant under the equatorial reflection. -/
theorem CandidateCoefficients.cartesianMeridionalMode_equatorialReflection (l : Fin L)
    (x : ℝ^3) :
    B.cartesianMeridionalMode l (equatorialReflection x) =
      equatorialReflection (B.cartesianMeridionalMode l x) :=
  meridionalField_equatorialReflection (angularPolynomial_eval_neg L l)
    (angularPolynomial_derivative_eval_neg L l) x

/-- Each swirl mode is equivariant under rotations about the axis. -/
theorem CandidateCoefficients.cartesianAzimuthalMode_axialRotation (l : Fin L) (θ : ℝ)
    (x : ℝ^3) :
    B.cartesianAzimuthalMode l (axialRotation θ x) =
      axialRotation θ (B.cartesianAzimuthalMode l x) :=
  azimuthalField_axialRotation _ _ θ x

/-- Each swirl mode is equivariant under the equatorial reflection. -/
theorem CandidateCoefficients.cartesianAzimuthalMode_equatorialReflection (l : Fin L)
    (x : ℝ^3) :
    B.cartesianAzimuthalMode l (equatorialReflection x) =
      equatorialReflection (B.cartesianAzimuthalMode l x) :=
  azimuthalField_equatorialReflection (CAS.Analysis.eval_neg_chebyshevU_two_mul l.val) x

/-- The reconstructed Cartesian velocity is equivariant under rotations about the axis. -/
theorem CandidateCoefficients.cartesianVelocity_axialRotation (θ : ℝ) (x : ℝ^3) :
    B.cartesianVelocity (axialRotation θ x) = axialRotation θ (B.cartesianVelocity x) := by
  simp only [CandidateCoefficients.cartesianVelocity, map_sum, map_add,
    B.cartesianMeridionalMode_axialRotation, B.cartesianAzimuthalMode_axialRotation]

/-- The reconstructed Cartesian velocity is equivariant under the equatorial reflection. -/
theorem CandidateCoefficients.cartesianVelocity_equatorialReflection (x : ℝ^3) :
    B.cartesianVelocity (equatorialReflection x) =
      equatorialReflection (B.cartesianVelocity x) := by
  simp only [CandidateCoefficients.cartesianVelocity, map_sum, map_add,
    B.cartesianMeridionalMode_equatorialReflection,
    B.cartesianAzimuthalMode_equatorialReflection]

/-- The reconstructed Cartesian velocity of every candidate is even axisymmetric. -/
theorem CandidateCoefficients.isEvenAxisymmetric_cartesianVelocity :
    Nonuniqueness.IsEvenAxisymmetric B.cartesianVelocity :=
  Nonuniqueness.IsEvenAxisymmetric.of_forall B.cartesianVelocity_axialRotation
    B.cartesianVelocity_equatorialReflection

/-- The candidate plus the representative of a whole-space `H¹` correction is measurable. -/
theorem CandidateCoefficients.aestronglyMeasurable_add_representative
    (w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))) :
    MeasureTheory.AEStronglyMeasurable (B.cartesianVelocity + Stationary.representative w)
      MeasureTheory.volume :=
  B.locallyLipschitz_cartesianVelocity.continuous.aestronglyMeasurable.add
    (Stationary.memLp_representative w).aestronglyMeasurable

/-- The candidate plus the representative of a whole-space `H¹` correction has locally
integrable squared norm. -/
theorem CandidateCoefficients.locallyIntegrable_norm_add_representative_sq
    (w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))) :
    MeasureTheory.LocallyIntegrable
      (fun x ↦ ‖(B.cartesianVelocity + Stationary.representative w) x‖ ^ 2)
      MeasureTheory.volume := by
  have hc : Continuous B.cartesianVelocity := B.locallyLipschitz_cartesianVelocity.continuous
  have hV := Stationary.memLp_representative w
  exact MeasureTheory.locallyIntegrable_norm_add_sq hc.aestronglyMeasurable
    hV.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable
    hV.locallyIntegrable_norm_sq

end NavierStokes.SpectralProfile
