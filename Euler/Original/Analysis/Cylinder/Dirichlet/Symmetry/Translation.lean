/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Dirichlet.Symmetry.Naturality

/-!
# Translation covariance of the history inverse

Translating the forcing by a covering vector `a` gives the history solution of the coefficients
translated by the spatial part of `a`, translated by `a`. Angle-independent multipliers commute with
the adjoint of translation, and the translated coefficients keep the coercivity constants.

## Main definitions

* `Euler.CylinderDirichlet.Coefficients.shifted`: the coefficient fields translated by `a`, with the
  translated time derivatives and the same coercivity constants

## Main results

* `fullOperator_translation_back`: angle-independent multipliers commute with the adjoint of
  translation
* `Euler.CylinderDirichlet.Coefficients.continuousVelocity_translation`: translated forcing gives
  the translated velocity for translated coefficients
* `Euler.CylinderDirichlet.Coefficients.accelerationPath_translation`: translated forcing gives the
  translated acceleration for translated coefficients
* `Euler.CylinderDirichlet.Coefficients.physicalVelocity_translation`: translated forcing gives the
  translated physical velocity for translated coefficients
* `Euler.CylinderDirichlet.Coefficients.physicalDerivative_translation`: translated forcing gives
  the translated physical derivative for translated coefficients

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.MeanCoefficients
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Angle-independent multipliers commute with the adjoint of translation. -/
private theorem fullOperator_translation_back (a : LiftTangent) (Q : ℝ^3 →ᵇ U →L[ℝ] E)
    (u : CylinderL2 P U) :
    fullOperatorMap P Q (((translate P a).toContinuousLinearMap).adjoint u) =
      ((translate P a).toContinuousLinearMap).adjoint
        (fullOperatorMap P (translated Q a.1) u) := by
  rw [translate_adjoint,translate_adjoint]
  change fullOperatorMap P Q (translate P (-a) u) =
    translate P (-a) (fullOperatorMap P (translated Q a.1) u)
  have he := congrArg (translate (V := E) P (-a))
    (fullOperator_translation P a Q (translate P (-a) u))
  simpa only [translate_add,add_neg_cancel,neg_add_cancel,translate_zero] using he.symm

end Euler.LpCylinderRectangular

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.TimeLp Euler.MeanCoefficients
open scoped BoundedContinuousFunction

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- The coefficient fields translated by `a`, with the translated time derivatives and the same
coercivity constants. -/
@[expose] def shifted (a : ℝ^3) : Coefficients T U E where
  time_pos := D.time_pos
  Q := translateCoefficientPath D.Q a
  Q₁ := translateCoefficientPath D.Q₁ a
  Q₂ := translateCoefficientPath D.Q₂ a
  H := translateCoefficientPath D.H a
  lower := D.lower
  lower_pos := D.lower_pos
  lower_bound t x v := D.lower_bound t (x+a) v
  derivative t ht x := D.derivative t ht (x+a)
  second_derivative t ht x := D.second_derivative t ht (x+a)
  jacobi t x v := D.jacobi t (x+a) v
  potential := D.potential
  potential_nonneg := D.potential_nonneg
  potential_bound t x v := D.potential_bound t (x+a) v
  small := D.small

variable (P : ℝ) [Fact (0 < P)]

/-- Translated forcing gives the translated velocity for translated coefficients. -/
theorem continuousVelocity_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).velocityPath P (pathLp T D.time_pos.le (pathTranslate P a f)) t =
      translate P a (D.velocityPath P (pathLp T D.time_pos.le f) t) :=
  D.continuousVelocity_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (fun t ↦ fullOperator_translation P a (D.Q t))
    (fun t ↦ fullOperator_translation P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation_back P a (D.Q t))
    (fun t ↦ fullOperator_translation_back P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation P a (D.H t)) f t

/-- Translated forcing gives the translated acceleration for translated coefficients. -/
theorem accelerationPath_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).accelerationPath P (pathTranslate P a f) t =
      translate P a (D.accelerationPath P f t) :=
  D.accelerationPath_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (fun t ↦ fullOperator_translation P a (D.Q t))
    (fun t ↦ fullOperator_translation P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation_back P a (D.Q t))
    (fun t ↦ fullOperator_translation_back P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation P a (D.H t)) f t

/-- Translated forcing gives the translated physical velocity for translated coefficients. -/
theorem physicalVelocity_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).physicalVelocity P (pathTranslate P a f) t =
      translate P a (D.physicalVelocity P f t) :=
  D.physicalVelocity_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (fun t ↦ fullOperator_translation P a (D.Q t))
    (fun t ↦ fullOperator_translation P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation_back P a (D.Q t))
    (fun t ↦ fullOperator_translation_back P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation P a (D.H t)) f t

/-- Translated forcing gives the translated physical derivative for translated coefficients. -/
theorem physicalDerivative_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).physicalDerivative P (pathTranslate P a f) t =
      translate P a (D.physicalDerivative P f t) :=
  D.physicalDerivative_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (fun t ↦ fullOperator_translation P a (D.Q t))
    (fun t ↦ fullOperator_translation P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation_back P a (D.Q t))
    (fun t ↦ fullOperator_translation_back P a (D.Q₁ t))
    (fun t ↦ fullOperator_translation P a (D.H t)) f t

end Euler.CylinderDirichlet.Coefficients
