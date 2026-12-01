/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Scalar.Representative
public import Euler.Analysis.Cylinder.Angle.Average.Representative

/-! # Zero angular mean of scalar representatives

A scalar cylinder field with zero L² angular average and a smooth orbit has a continuous
representative whose angular integral vanishes over every circle.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.CylinderSmoothOrbit Euler.CylinderSobolevSpace
  Euler.CylinderAngleAverage
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- Zero L² average gives zero angular mean of the continuous representative at every label; no
pointwise condition is assumed. -/
theorem scalar_mean_zero (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a u))
    (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hz : average P u = 0) (y : ℝ^3) :
    (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0 := by
  let J := Euler.CylinderSmoothOrbit.sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hval : value P J = embed P u :=
    Euler.CylinderSmoothOrbit.sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hrepE : (value P J : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun x ↦ scalarEmbed (f x) := by
    rw [hval]
    filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
    exact he.trans (congrArg scalarEmbed hx)
  have havg : average P (value P J) = 0 := by
    rw [hval,average_intertwines P (embed P)
      (fun s v ↦ map_translation P scalarEmbed (0,s) v),hz,map_zero]
  have hmean := (average_eq_zero_iff P J (fun x ↦ scalarEmbed (f x))
    (scalarEmbed.continuous.comp hf) hrepE).1 havg y
  have hcont : Continuous (fun s : ℝ ↦ f (y,(s : AddCircle P))) :=
    hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  rw [scalarEmbed.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 P)] at hmean
  have h := congrArg scalarProject hmean
  simpa only [project_embed,map_zero] using h

end Euler.CylinderScalarPrimitive
