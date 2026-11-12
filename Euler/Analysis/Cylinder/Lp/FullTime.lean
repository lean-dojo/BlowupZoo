/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Bounded.Field.TimeDerivative

public import Euler.Analysis.Cylinder.Lp.Coefficients.CoefficientTime

/-! # Time derivatives of full-cylinder rectangular products

A continuous path of angle-independent coefficient fields acts on continuous paths of cylinder L²
fields by pointwise multiplication. When the coefficient path and the field path have derivatives
within `[0, T]`, so does their product, by the product rule, including at the endpoints.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap Euler.LpCylinderTranslation Euler.VolterraConvolution
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T)
  (A A₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ E →L[ℝ] F))

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 P F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 P F) := inferInstance

variable
  (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := ℝ^3 →ᵇ E →L[ℝ] F) T hT A s x)
      (extendPath (Y := ℝ^3 →ᵇ E →L[ℝ] F) T hT A₁ t x) (Icc (0 : ℝ) T) t)

include hA

/-- The multiplication operator path has the derivative induced by the coefficient derivative. -/
theorem fullPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (fullPathMap P A))
      (fullPathMap P A₁ t) (Icc (0 : ℝ) T) t := by
  have hfield := Euler.BoundedFieldTimeDerivative.hasDerivWithinAt T hT A A₁ hA t t.property
  have hlinear : HasFDerivAt
      (fun B : ℝ^3 →ᵇ E →L[ℝ] F ↦ fullOperatorMap P B)
      (fullOperatorMap P) (extendPath T hT A t) :=
    (fullOperatorMap P).hasFDerivAt
  have hd := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s ↦ fullOperatorMap P (A (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s ↦ fullOperatorMap P (A (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

/-- Product rule for a coefficient path applied to a field path, within `[0, T]`. -/
theorem fullProduct_hasDerivWithinAt
    (u u₁ : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hu : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT u) (u₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (fullMultiplierMap P A u))
      (fullMultiplierMap P A₁ u t + fullMultiplierMap P A u₁ t)
      (Icc (0 : ℝ) T) t := by
  have hd := (fullPath_hasDerivWithinAt P T hT A A₁ hA t).clm_apply (hu t)
  change HasDerivWithinAt
    (fun s ↦ fullOperatorMap P (A (projIcc 0 T hT s)) (u (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t) (u t) + fullOperatorMap P (A t) (u₁ t))
    (Icc (0 : ℝ) T) t
  change HasDerivWithinAt
    (fun s ↦ fullOperatorMap P (A (projIcc 0 T hT s)) (u (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t) (u (projIcc 0 T hT t)) +
      fullOperatorMap P (A (projIcc 0 T hT t)) (u₁ t))
    (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

end Euler.LpCylinderRectangular
