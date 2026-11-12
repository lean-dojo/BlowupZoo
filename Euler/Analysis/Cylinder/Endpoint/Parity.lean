/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Endpoint.Fields.Forcing
public import Euler.Analysis.Cylinder.Dirichlet.Symmetry.Parity

/-!
# Parity of endpoint histories

For even coefficients, odd terminal data give an odd affine forcing, and the history inverse maps it
to odd coordinates, accelerations, velocities and physical derivatives.

## Main results

* `endpointForcing_odd`: odd terminal data give an odd endpoint forcing
* `endpointCoordinate_odd`: odd terminal data give an odd endpoint coordinate
* `endpointVelocity_odd`: odd terminal data give an odd endpoint velocity

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderRectangular
  Euler.CylinderFieldReflection

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)
  (Y : CylinderL2 P U) (hY : reflection P Y = -Y)

include hQ₁ hY in
omit [CompleteSpace U] [CompleteSpace E] in
/-- Odd terminal data give an odd endpoint forcing. -/
private theorem endpointForcing_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointForcing P Y t) = -D.endpointForcing P Y t := by
  change reflection P ((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y)) =
    -((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y))
  rw [map_smul,reflection_fullOperator P (D.Q₁ t) (hQ₁ t),map_smul,hY,smul_neg,map_neg,smul_neg]

include hQ hQ₁ hH hY

/-- Odd terminal data give an odd endpoint coordinate. -/
theorem endpointCoordinate_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointCoordinate P Y t) = -D.endpointCoordinate P Y t := by
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub,map_smul,hY,smul_neg,
    D.velocityPath_odd P hQ hQ₁ hH (D.endpointForcing P Y) (D.endpointForcing_odd P hQ₁ Y hY) t]
  module

/-- Odd terminal data give an odd endpoint velocity. -/
theorem endpointVelocity_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointVelocity P Y t) = -D.endpointVelocity P Y t := by
  change reflection P (fullOperatorMap P (D.Q t) (D.endpointCoordinate P Y t)) = _
  rw [reflection_fullOperator P (D.Q t) (hQ t),D.endpointCoordinate_odd P hQ hQ₁ hH Y hY t,map_neg]
  rfl

end Euler.CylinderDirichlet.Coefficients
