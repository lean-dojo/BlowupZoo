/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Scalar.Classical
import Euler.Analysis.Cylinder.Angle.Primitive.Parity

/-! # Parity of the scalar angular primitive

The scalar angular primitive maps jointly odd fields, `f(-y, -θ) = -f(y, θ)`, to jointly even ones.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory Euler.LiftedGradientSpace Euler.AngleMeanZeroPrimitive

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y, (s : AddCircle P))) = 0)

/-- A jointly odd field has a jointly even primitive. -/
theorem classicalPrimitive_joint_even
    (hodd : ∀ y θ, f (-y, ((-θ : ℝ) : AddCircle P)) = -f (y, (θ : AddCircle P)))
    (y : ℝ^3) (θ : ℝ) :
    classicalPrimitive P f hf hmean (-y,((-θ : ℝ) : AddCircle P)) =
      classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) := by
  rw [classicalPrimitive_cover,classicalPrimitive_cover]
  have he : (fun s : ℝ ↦ f (-y,(s : AddCircle P))) = fun s ↦ -f (y,((-s : ℝ) : AddCircle P)) := by
    funext s
    simpa only [neg_neg] using hodd y (-s)
  rw [he,primitive_reflection P (Fact.out : 0 < P).ne'
    (fun s : ℝ ↦ f (y,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f y) (hmean y)]
  simp only [neg_neg]

end Euler.CylinderScalarPrimitive
