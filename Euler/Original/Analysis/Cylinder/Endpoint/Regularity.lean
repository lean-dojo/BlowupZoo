/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Endpoint.Fields.Forcing
import Euler.Original.Analysis.Cylinder.Dirichlet.Regularity
import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity

/-!
# Mixed regularity of the nonzero-terminal cylinder inverse

The endpoint inverse is the affine lift `t Y/T` minus the zero-endpoint inverse of an explicit
forcing. The only regularity assumed on fields is a smooth translation orbit of the terminal datum
`Y`; smoothness of all outputs follows from the forced inverse.

## Main results

* `constantPath_orbit_contDiff`: a constant path of a field with smooth orbit has a smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointConstant_orbit_contDiff`: the constant path `Y/T`
  has a smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointForcing_orbit_contDiff`: the endpoint forcing has a
  smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointCoordinate_orbit_contDiff`: the endpoint coordinate
  has a smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointAcceleration_orbit_contDiff`: the endpoint
  acceleration has a smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointVelocity_orbit_contDiff`: the endpoint velocity has
  a smooth orbit
* `Euler.CylinderDirichlet.Coefficients.endpointDerivative_orbit_contDiff`: the endpoint derivative
  has a smooth orbit

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open ContinuousLinearMap Euler.LiftedGradientSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A constant path of a field with smooth orbit has a smooth orbit. -/
theorem constantPath_orbit_contDiff (Y : CylinderL2 P V)
    (hY : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a Y)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (ContinuousMap.const K Y)) := by
  convert (ContinuousLinearMap.const ℝ K).contDiff.comp hY using 1
  funext a
  apply ContinuousMap.ext
  intro t
  rfl

end Euler.LpCylinderTranslation

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.MeanCoefficients
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

variable (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a Y))

omit [CompleteSpace U] [CompleteSpace E] in
include hY in
/-- The constant path `Y/T` has a smooth orbit. -/
theorem endpointConstant_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦
      pathTranslate P a (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))) := by
  apply constantPath_orbit_contDiff
  simpa only [map_smul] using hY.const_smul T⁻¹

omit [CompleteSpace U] [CompleteSpace E] in
include hQ₁ hY in
/-- The endpoint forcing has a smooth orbit. -/
theorem endpointForcing_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointForcing P Y)) := by
  have hp := product_orbit_contDiff P D.Q₁ hQ₁
    (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))
    (endpointConstant_orbit_contDiff P Y hY)
  have he : D.endpointForcing P Y = (2 : ℝ) • fullMultiplierMap P D.Q₁
      (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)) := rfl
  simpa only [he,map_smul] using hp.const_smul (2 : ℝ)

include hQ hQ₁ hH hY

/-- The endpoint coordinate has a smooth orbit. -/
theorem endpointCoordinate_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointCoordinate P Y)) := by
  rw [D.endpointCoordinate_eq_forced P Y]
  simp only [map_sub]
  exact (endpointConstant_orbit_contDiff P Y hY).sub
    (D.velocityPath_orbit_contDiff P hQ hQ₁ hH (D.endpointForcing P Y)
      (D.endpointForcing_orbit_contDiff P hQ₁ Y hY))

/-- The endpoint acceleration has a smooth orbit. -/
theorem endpointAcceleration_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointAcceleration P Y)) := by
  rw [D.endpointAcceleration_eq_forced P Y]
  simp only [map_neg]
  exact (D.accelerationPath_orbit_contDiff P hQ hQ₁ hH (D.endpointForcing P Y)
    (D.endpointForcing_orbit_contDiff P hQ₁ Y hY)).neg

/-- The endpoint velocity has a smooth orbit. -/
theorem endpointVelocity_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointVelocity P Y)) := by
  change ContDiff ℝ ∞ (fun a : LiftTangent ↦
    pathTranslate P a (fullMultiplierMap P D.Q (D.endpointCoordinate P Y)))
  exact product_orbit_contDiff P D.Q hQ _ (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ hH Y hY)

/-- The endpoint derivative has a smooth orbit. -/
theorem endpointDerivative_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointDerivative P Y)) := by
  have hv := product_orbit_contDiff P D.Q₁ hQ₁ _
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ hH Y hY)
  have ha := product_orbit_contDiff P D.Q hQ _
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ hH Y hY)
  have he : D.endpointDerivative P Y =
      fullMultiplierMap P D.Q₁ (D.endpointCoordinate P Y)+
        fullMultiplierMap P D.Q (D.endpointAcceleration P Y) := rfl
  simpa only [he,map_add] using hv.add ha

end Euler.CylinderDirichlet.Coefficients
