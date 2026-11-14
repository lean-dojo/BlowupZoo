/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Time.Regularity

/-!
# Derivatives of the covering field

The pullback of a cylinder field to the cover `ℝ³ × ℝ` is the local lift at the origin, so its
Fréchet derivative is the cylinder field derivative, and smooth local lifts give a smooth cover
field.

## Main results

* `coverField_eq_local`: the covering field is the local lift at the origin
* `coverField_fderiv`: the derivative of the covering field is the cylinder field derivative
* `coverField_contDiff`: smooth local lifts give a smooth covering field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.LiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The covering field is the local lift at the origin. -/
theorem coverField_eq_local (f : LiftDomain P → V) :
    (fun z : LiftTangent ↦ f (z.1,(z.2 : AddCircle P))) = localFieldLift P f 0 := by
  funext z
  simp only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add]

omit [Fact (0 < P)] in
/-- The derivative of the covering field is the cylinder field derivative. -/
theorem coverField_fderiv (f : LiftDomain P → V) (z : LiftTangent) :
    fderiv ℝ (fun y : LiftTangent ↦ f (y.1,(y.2 : AddCircle P))) z =
      fieldFDeriv P f (z.1,(z.2 : AddCircle P)) := by
  rw [coverField_eq_local]
  exact (fderiv_localFieldLift_cover P f z).symm

omit [Fact (0 < P)] in
/-- Smooth local lifts give a smooth covering field. -/
theorem coverField_contDiff (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) :
    ContDiff ℝ ∞ (fun z : LiftTangent ↦ f (z.1,(z.2 : AddCircle P))) := by
  rw [coverField_eq_local]
  exact hf 0

end Euler.CylinderSmoothOrbit
