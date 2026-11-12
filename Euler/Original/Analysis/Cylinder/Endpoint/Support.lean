/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Endpoint.Fields.Forcing
import Euler.Original.Analysis.Cylinder.Dirichlet.Support
public import Euler.Original.Analysis.Cylinder.Dirichlet.Symmetry.Mean

/-!
# Support and zero mean of the endpoint inverse

Spatial support and zero angular mean of the affine-terminal inverse are inherited from the L²
terminal datum through the explicit forced reduction.

## Main results

* `endpointForcing_supported`: supported terminal data give a supported endpoint forcing
* `endpointCoordinate_supported`: supported terminal data give a supported endpoint coordinate
* `endpointVelocity_supported`: supported terminal data give a supported endpoint velocity

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.LpCylinderPaths Euler.CylinderAngleAverage

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

section Support

variable (S : Set ℝ^3) (hS : MeasurableSet S)

variable (Y : CylinderL2 P U) (hY : Y ∈ Supported P U S hS)

include hY

omit [CompleteSpace U] [CompleteSpace E] in
/-- Supported terminal data give a supported endpoint forcing. -/
private theorem endpointForcing_supported (t : Icc (0 : ℝ) T) :
    D.endpointForcing P Y t ∈ Supported P E S hS := by
  rw [D.endpointForcing_apply P Y t]
  exact (Supported P E S hS).smul_mem _
    (fullOperator_supported P S hS (D.Q₁ t) _ ((Supported P U S hS).smul_mem _ hY))

/-- Supported terminal data give a supported endpoint coordinate. -/
theorem endpointCoordinate_supported (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t ∈ Supported P U S hS := by
  rw [D.endpointCoordinate_eq_const_sub P Y t]
  exact (Supported P U S hS).sub_mem ((Supported P U S hS).smul_mem _ hY)
    (D.velocityPath_supported P S hS (D.endpointForcing P Y)
      (D.endpointForcing_supported P S hS Y hY) t)

/-- Supported terminal data give a supported endpoint velocity. -/
theorem endpointVelocity_supported (t : Icc (0 : ℝ) T) :
    D.endpointVelocity P Y t ∈ Supported P E S hS :=
  fullOperator_supported P S hS (D.Q t) _ (D.endpointCoordinate_supported P S hS Y hY t)

end Support

section Mean

variable (Y : CylinderL2 P U) (hY : average P Y = 0)

include hY

/-- Mean-zero terminal data give a mean-zero endpoint forcing. -/
private theorem endpointForcing_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointForcing P Y t) = 0 := by
  rw [D.endpointForcing_apply P Y t,map_smul]
  change (2 : ℝ) • average P (fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y)) = 0
  rw [average_fullOperator,map_smul,hY,smul_zero,map_zero,smul_zero]

/-- Mean-zero terminal data give a mean-zero endpoint coordinate. -/
theorem endpointCoordinate_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointCoordinate P Y t) = 0 := by
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub,map_smul,hY,smul_zero,
    D.velocityPath_mean_zero P (D.endpointForcing P Y)
        (D.endpointForcing_mean_zero P Y hY) t,sub_zero]

/-- Mean-zero terminal data give a mean-zero endpoint velocity. -/
theorem endpointVelocity_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointVelocity P Y t) = 0 := by
  change average P (fullOperatorMap P (D.Q t) (D.endpointCoordinate P Y t)) = 0
  rw [average_fullOperator,D.endpointCoordinate_mean_zero P Y hY t,map_zero]

end Mean

end Euler.CylinderDirichlet.Coefficients
