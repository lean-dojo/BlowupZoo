/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Bounded.Field.TimeDerivative

public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic
public import Euler.Analysis.Cylinder.Lp.Coefficients.Basic

/-!
# Coefficient time derivatives on the cylinder

The rectangular multipliers agree with the square operators used in the constructed Duhamel
evolution. Derivatives within `[0, T]` of the coefficient fields induce derivatives of the operator
paths and product rules for their action on field paths.

## Main results

* `supportedOperator_eq_square`: the rectangular and square constructions give the same supported L²
  operator
* `supportedPath_eq_square`: the rectangular and square constructions give the same operator path
* `supportedPath_hasDerivWithinAt`: the derivative within `[0, T]` of the supported coefficient
  operator path
* `supportedProduct_hasDerivWithinAt`: product rule within `[0, T]`, including at the endpoints

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap Euler.LpCylinderPaths Euler.LpCylinderCoefficients
  Euler.VolterraConvolution
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

section Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- The rectangular and square constructions give the same supported L² operator. -/
theorem supportedOperator_eq_square (A : ℝ^3 →ᵇ V →L[ℝ] V) :
    supportedOperatorMap period S hS A = liftedOperator period S hS A := by rfl

/-- The rectangular and square constructions give the same operator path. -/
theorem supportedPath_eq_square (T : ℝ) (A : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V)) :
    supportedPathMap period S hS A = liftedOperatorPath period S hS T A := by rfl

end Square

section Time

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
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
private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) :=
  inferInstance

variable (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
  HasDerivWithinAt (fun s ↦ extendPath (Y := ℝ^3 →ᵇ E →L[ℝ] F) T hT A s x)
    (extendPath (Y := ℝ^3 →ᵇ E →L[ℝ] F) T hT A₁ t x) (Icc (0 : ℝ) T) t)

include hA in
/-- The derivative within `[0, T]` of the supported coefficient operator path. -/
private theorem supportedPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (supportedPathMap period S hS A))
      (supportedPathMap period S hS A₁ t) (Icc (0 : ℝ) T) t := by
  have hfield := Euler.BoundedFieldTimeDerivative.hasDerivWithinAt T hT A A₁ hA t t.property
  have hlinear : HasFDerivAt
      (fun B : ℝ^3 →ᵇ E →L[ℝ] F ↦ supportedOperatorMap period S hS B)
      (supportedOperatorMap period S hS) (extendPath T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ^3 →ᵇ E →L[ℝ] F)
      (F := Supported period E S hS →L[ℝ] Supported period F S hS)
      (supportedOperatorMap period S hS)
  have hd := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s ↦ supportedOperatorMap period S hS (A (projIcc 0 T hT s)))
    (supportedOperatorMap period S hS (A₁ t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s ↦ supportedOperatorMap period S hS (A (projIcc 0 T hT s)))
    (supportedOperatorMap period S hS (A₁ (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

include hA in
/-- Product rule within `[0, T]`, including at the endpoints. -/
theorem supportedProduct_hasDerivWithinAt
    (u u₁ : C(Icc (0 : ℝ) T, Supported period E S hS))
    (hu : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT u) (u₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (supportedMultiplierMap period S hS A u))
      (supportedMultiplierMap period S hS A₁ u t + supportedMultiplierMap period S hS A u₁ t)
      (Icc (0 : ℝ) T) t := by
  have hd := (supportedPath_hasDerivWithinAt period S hS T hT A A₁ hA t).clm_apply (hu t)
  dsimp only [extendPath] at hd
  simp only [projIcc_of_mem hT t.property] at hd
  exact hd

end Time

end Euler.LpCylinderRectangular
