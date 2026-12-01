/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Primitive.SpatialRegularity
public import Euler.Analysis.Cylinder.Time.Regularity

/-!
# The classical scalar angular primitive

For a continuous scalar field `f` with zero angular mean over every circle, the mean-zero primitive
along each circle descends to a function on the cylinder. It has angular derivative `f`, zero
angular mean, and smooth local lifts when `f` does.

## Main definitions

* `classicalPrimitive`: the mean-zero angular primitive of `f`, descended to the cylinder

## Main results

* `scalarAngle_periodic`: along each circle the scalar field is `P`-periodic in the angle
* `classicalPrimitive_cover`: on the cover the descended primitive is the mean-zero primitive along
  the circle
* `classicalPrimitive_angle`: the angular derivative of the primitive is `f`
* `classicalPrimitive_smooth`: the primitive is smooth in all cylinder variables when `f` is

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y, (s : AddCircle P))) = 0)

omit [Fact (0 < P)] in
/-- Along each circle the scalar field is `P`-periodic in the angle. -/
theorem scalarAngle_periodic (y : ℝ^3) :
    Function.Periodic (fun s : ℝ ↦ f (y,(s : AddCircle P))) P := by norm_num

/-- The mean-zero angular primitive of `f`, descended to the cylinder. -/
@[expose] def classicalPrimitive (x : LiftDomain P) : ℝ :=
  (Euler.AngleMeanZeroPrimitive.primitive_periodic P (fun s ↦ f (x.1,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f x.1) (hmean x.1)).lift x.2

omit [Fact (0 < P)] in
/-- On the cover the descended primitive is the mean-zero primitive along the circle. -/
theorem classicalPrimitive_cover (y : ℝ^3) (θ : ℝ) :
    classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) =
      Euler.AngleMeanZeroPrimitive.primitive P (fun s ↦ f (y,(s : AddCircle P))) θ :=
  Function.Periodic.lift_coe _ θ

omit [Fact (0 < P)] in
/-- The angular derivative of the primitive is `f`. -/
theorem classicalPrimitive_angle (y : ℝ^3) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ classicalPrimitive P f hf hmean (y,(s : AddCircle P)))
      (f (y,(θ : AddCircle P))) θ := by
  have he : (fun s : ℝ ↦ classicalPrimitive P f hf hmean (y,(s : AddCircle P))) =
      Euler.AngleMeanZeroPrimitive.primitive P (fun s ↦ f (y,(s : AddCircle P))) :=
    funext (classicalPrimitive_cover P f hf hmean y)
  rw [he]
  exact Euler.AngleMeanZeroPrimitive.primitive_hasDerivAt P _
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ

omit [Fact (0 < P)] in
/-- The primitive is smooth in all cylinder variables when `f` is. -/
theorem classicalPrimitive_smooth
    (hfs : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (classicalPrimitive P f hf hmean) x) := by
  let F : ℝ^3 × ℝ → ℝ := localFieldLift P f 0
  have hF : ContDiff ℝ ∞ F := hfs 0
  have hq := Euler.AngleMeanZeroPrimitive.primitive_joint_contDiff P F hF
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1,θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx,localFieldLift_cover]
  have he : localFieldLift P (classicalPrimitive P f hf hmean) 0 =
      fun z : LiftTangent ↦ Euler.AngleMeanZeroPrimitive.primitive P (fun s ↦ F (z.1,s)) z.2 := by
    funext z
    simp only [localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,classicalPrimitive_cover,F]
  rw [he]
  exact hq.comp (contDiff_const.add contDiff_id)

omit [Fact (0 < P)] in
/-- Angular integration does not spread spatial support. -/
theorem classicalPrimitive_zero (y : ℝ^3) (hy : ∀ θ : AddCircle P, f (y,θ) = 0)
    (θ : AddCircle P) :
    classicalPrimitive P f hf hmean (y,θ) = 0 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [classicalPrimitive_cover]
  have he : (fun r : ℝ ↦ f (y,(r : AddCircle P))) = fun _ ↦ 0 := funext (fun r ↦ hy r)
  simp only [he,Euler.AngleMeanZeroPrimitive.primitive,Euler.AngleMeanZeroPrimitive.rawPrimitive,
    intervalIntegral.integral_zero,smul_zero,sub_zero]

end Euler.CylinderScalarPrimitive
