/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Scalar.Primitive
public import Euler.Analysis.Cylinder.Scalar.Classical
import Euler.Analysis.Cylinder.Angle.Representative
import Euler.Analysis.Cylinder.Angle.MeanZeroPrimitive

/-!
# The scalar L² primitive represents the classical integral

The scalar embedding has a norm-one left inverse, so the vector H³ evaluation theorem applies to
embedded scalar fields. For a mean-zero scalar field with smooth orbit, the scalar L² primitive
agrees almost everywhere with the classical mean-zero primitive of its representative.

## Main results

* `embed_smooth`: embedded scalar fields with smooth orbit have smooth orbit
* `primitive_ae_classical`: the scalar primitive agrees almost everywhere with the classical
  primitive of the representative
* `primitive_ae_constructed`: the scalar primitive agrees almost everywhere with the descended
  classical primitive

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.CylinderSmoothOrbit Euler.CylinderSobolevSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- Embedded scalar fields with smooth orbit have smooth orbit. -/
theorem embed_smooth (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a u)) : SmoothOrbit P (embed P u) := by
  have he : (fun a : LiftTangent ↦ translate P a (embed P u)) =
      (fun a ↦ embed P (translate P a u)) :=
    funext (fun a ↦ (map_translation P scalarEmbed a u).symm)
  change ContDiff ℝ ∞ _
  rw [he]
  exact (embed P).contDiff.comp hu

/-- The scalar primitive agrees almost everywhere with the classical primitive of the
representative. -/
private theorem primitive_ae_classical (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a u))
    (f q : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)
    (hq : ∀ (y : ℝ^3) (θ : ℝ), q (y,(θ : AddCircle P)) =
      Euler.AngleMeanZeroPrimitive.primitive P (fun s ↦ f (y,(s : AddCircle P))) θ) :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] q := by
  let J := Euler.CylinderSmoothOrbit.sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hval : value P J = embed P u :=
    Euler.CylinderSmoothOrbit.sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hrepE : (value P J : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun x ↦ scalarEmbed (f x) := by
    rw [hval]
    filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
    exact he.trans (congrArg scalarEmbed hx)
  have hmeanE (y : ℝ^3) : (∫ s in (0 : ℝ)..P, scalarEmbed (f (y,(s : AddCircle P)))) = 0 := by
    have hcont : Continuous (fun s : ℝ ↦ f (y,(s : AddCircle P))) :=
      hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
    rw [scalarEmbed.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 P),hmean,map_zero]
  have hqE (y : ℝ^3) (θ : ℝ) : scalarEmbed (q (y,(θ : AddCircle P))) =
      Euler.AngleMeanZeroPrimitive.primitive P
          (fun s ↦ scalarEmbed (f (y,(s : AddCircle P)))) θ := by
    rw [hq]
    exact Euler.AngleMeanZeroPrimitive.primitive_map scalarEmbed P _
      (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ
  have hr := Euler.CylinderAnglePrimitive.primitive_ae_classical P J
    (fun x ↦ scalarEmbed (f x)) (fun x ↦ scalarEmbed (q x)) (scalarEmbed.continuous.comp hf)
    hrepE hmeanE hqE
  rw [hval] at hr
  filter_upwards [hr,map_ae P scalarProject (Euler.CylinderAnglePrimitive.primitive P (embed P u))]
    with x hq' hp
  exact hp.trans ((congrArg scalarProject hq').trans (project_embed (q x)))

/-- The scalar primitive agrees almost everywhere with the descended classical primitive. -/
theorem primitive_ae_constructed (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a u))
    (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0) :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] classicalPrimitive P f hf hmean :=
  primitive_ae_classical P u hu f (classicalPrimitive P f hf hmean) hf hrep hmean
    (classicalPrimitive_cover P f hf hmean)

end Euler.CylinderScalarPrimitive
