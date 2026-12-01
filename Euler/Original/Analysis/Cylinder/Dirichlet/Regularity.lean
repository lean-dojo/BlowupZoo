/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Dirichlet.Symmetry.Translation
import Euler.Original.Transverse.Fixed.Evolution.Regularity

/-!
# Mixed-translation smoothness of the cylinder history

The translated variational problems live on one fixed Hilbert space. Smoothness in the translation
parameter follows from their coercive inverses, and covariance identifies that family with the
translation orbit of the constructed field. No regularity assumption is imposed on a solved history
field.

## Main results

* `frameOrbit_contDiff`: the frame operator paths of the translated coefficients depend smoothly on
  the translation
* `frameDerivativeOrbit_contDiff`: the first frame derivative paths depend smoothly on the
  translation
* `hessianOrbit_contDiff`: the Hessian operator paths depend smoothly on the translation
* `velocityPath_orbit_contDiff`: the velocity path of smooth forcing has a smooth translation orbit
* `accelerationPath_orbit_contDiff`: the acceleration path of smooth forcing has a smooth
  translation orbit
* `physicalVelocity_orbit_contDiff`: the physical velocity of smooth forcing has a smooth
  translation orbit
* `physicalDerivative_orbit_contDiff`: the physical derivative of smooth forcing has a smooth
  translation orbit

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.TimeLp Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- The canonical normed additive group on the cylinder input L² space. -/
public local instance inputL2NormedAddCommGroup :
    NormedAddCommGroup (CylinderL2 P U) := inferInstance
/-- The canonical real normed space on the cylinder input L² space. -/
public local instance inputL2NormedSpace :
    NormedSpace ℝ (CylinderL2 P U) := inferInstance
/-- The canonical normed additive group on the cylinder output L² space. -/
public local instance outputL2NormedAddCommGroup :
    NormedAddCommGroup (CylinderL2 P E) := inferInstance
/-- The canonical real normed space on the cylinder output L² space. -/
public local instance outputL2NormedSpace :
    NormedSpace ℝ (CylinderL2 P E) := inferInstance
/-- The canonical normed additive group on cylinder frame operators. -/
public local instance frameOperatorNormedAddCommGroup :
    NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical real normed space on cylinder frame operators. -/
public local instance frameOperatorNormedSpace :
    NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical normed additive group on cylinder Hessian operators. -/
public local instance hessianOperatorNormedAddCommGroup :
    NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical real normed space on cylinder Hessian operators. -/
public local instance hessianOperatorNormedSpace :
    NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical normed additive group on compact paths of cylinder frame operators. -/
public local instance framePathNormedAddCommGroup :
    NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical real normed space on compact paths of cylinder frame operators. -/
public local instance framePathNormedSpace :
    NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical normed additive group on compact paths of cylinder Hessian operators. -/
public local instance hessianPathNormedAddCommGroup :
    NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
/-- The canonical real normed space on compact paths of cylinder Hessian operators. -/
public local instance hessianPathNormedSpace :
    NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

omit [CompleteSpace U] [CompleteSpace E] in
/-- The frame operator paths of the translated coefficients depend smoothly on the translation. -/
theorem frameOrbit_contDiff (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ (D.shifted a.1).frame P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The first frame derivative paths depend smoothly on the translation. -/
theorem frameDerivativeOrbit_contDiff (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ (D.shifted a.1).frameDerivative P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ₁.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The Hessian operator paths depend smoothly on the translation. -/
theorem hessianOrbit_contDiff (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ (D.shifted a.1).hessian P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := E) (F := E) P).contDiff.comp
    (hH.comp contDiff_fst)

variable (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))

include hQ hQ₁ hH

/-- The velocity path of smooth forcing has a smooth translation orbit. -/
theorem velocityPath_orbit_contDiff (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (D.velocityPath P (pathLp T D.time_pos.le f))) := by
  have hs := Euler.TransverseFixedEvolution.continuousVelocity_contDiff T D.time_pos.le
    (fun a : LiftTangent ↦ (D.shifted a.1).frame P)
    (fun a : LiftTangent ↦ (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent ↦ (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a ↦ (D.shifted a.1).frame_lower P)
    (fun a ↦ (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a ↦ (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁)
        (D.hessianOrbit_contDiff P hH)
    (fun a ↦ pathTranslate P a f) hf
  convert hs using 2 with a
  exact ContinuousMap.ext fun t ↦ (D.continuousVelocity_translation P a f t).symm

/-- The acceleration path of smooth forcing has a smooth translation orbit. -/
theorem accelerationPath_orbit_contDiff (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (D.accelerationPath P f)) := by
  have hs := Euler.TransverseFixedEvolution.classicalAcceleration_contDiff T D.time_pos.le
    (fun a : LiftTangent ↦ (D.shifted a.1).frame P)
    (fun a : LiftTangent ↦ (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent ↦ (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a ↦ (D.shifted a.1).frame_lower P)
    (fun a ↦ (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a ↦ (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁)
        (D.hessianOrbit_contDiff P hH)
    (fun a ↦ pathTranslate P a f) hf
  convert hs using 2 with a
  exact ContinuousMap.ext fun t ↦ (D.accelerationPath_translation P a f t).symm

/-- The physical velocity of smooth forcing has a smooth translation orbit. -/
theorem physicalVelocity_orbit_contDiff (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (D.physicalVelocity P f)) := by
  have hs := Euler.TransverseFixedEvolution.physicalVelocity_contDiff T D.time_pos.le
    (fun a : LiftTangent ↦ (D.shifted a.1).frame P)
    (fun a : LiftTangent ↦ (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent ↦ (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a ↦ (D.shifted a.1).frame_lower P)
    (fun a ↦ (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a ↦ (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁)
        (D.hessianOrbit_contDiff P hH)
    (fun a ↦ pathTranslate P a f) hf
  convert hs using 2 with a
  exact ContinuousMap.ext fun t ↦ (D.physicalVelocity_translation P a f t).symm

/-- The physical derivative of smooth forcing has a smooth translation orbit. -/
theorem physicalDerivative_orbit_contDiff (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (D.physicalDerivative P f)) := by
  have hs := Euler.TransverseFixedEvolution.physicalDerivative_contDiff T D.time_pos.le
    (fun a : LiftTangent ↦ (D.shifted a.1).frame P)
    (fun a : LiftTangent ↦ (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent ↦ (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a ↦ (D.shifted a.1).frame_lower P)
    (fun a ↦ (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a ↦ (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁)
        (D.hessianOrbit_contDiff P hH)
    (fun a ↦ pathTranslate P a f) hf
  convert hs using 2 with a
  exact ContinuousMap.ext fun t ↦ (D.physicalDerivative_translation P a f t).symm

end Euler.CylinderDirichlet.Coefficients
