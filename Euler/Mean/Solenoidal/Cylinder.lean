/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Embedding.SpatialEmbedding
public import Euler.Mean.Classical.Constraints

/-!
# Solenoidal fields on the cylinder

A smooth divergence-free field on ℝ³, viewed as an angle-independent field on the periodic
cylinder, stays divergence free for the cylinder derivatives, since the angular direction does
not act on it. The cylinder embedding of an L² field is represented by the spatial
representative.

## Main results

* `fieldDerivative_spatial`: the cylinder derivative of an angle-independent field.
* `lift_classical_divergence`: divergence-free fields stay divergence free on the cylinder.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCylinderSolenoidal

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit Euler.LiftedGradientSpace
  Euler.MetricTransport Euler.TransportDerivatives EulerMeanSolenoidal
  Euler.CylinderSpatialEmbedding
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
/-- The cylinder derivative of an angle-independent field is its spatial derivative. -/
private theorem fieldDerivative_spatial (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (a : LiftTangent) (z : LiftDomain P) :
    fieldDerivative P a (fun x : LiftDomain P ↦ f x.1) z = fderiv ℝ f z.1 a.1 := by
  have hi : HasFDerivAt (fun h : LiftTangent ↦ z.1+h.1)
      (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) 0 :=
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : LiftTangent → ℝ^3)
      (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) 0).const_add z.1
  have hd := (hf.differentiable (by simp) (z.1+(0 : LiftTangent).1)).hasFDerivAt.comp
    (0 : LiftTangent) hi
  have he := congrArg (fun L : LiftTangent →L[ℝ] ℝ^3 ↦ L a) hd.fderiv
  change (fderiv ℝ (fun h : LiftTangent ↦ f (z.1+h.1)) 0) a = _
  simpa only [Function.comp_def,Prod.fst_zero,add_zero,
    comp_apply,ContinuousLinearMap.coe_fst'] using he

omit [Fact (0 < P)] in
/-- A divergence-free spatial field stays divergence free on the cylinder. -/
theorem lift_classical_divergence (κ : ℝ) (m : ℝ^3) (f : ℝ^3 → ℝ^3)
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0) (z : LiftDomain P) :
    (∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i)
      (fun x : LiftDomain P ↦ f x.1) z) i) = 0 := by
  simp_rw [fieldDerivative_spatial P f hf]
  change (∑ i : Fin 3, (fderiv ℝ f z.1 (κ • EuclideanSpace.single i 1)) i) = 0
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [← divergence_eq_coordinate_sum,hd,mul_zero]

/-- The cylinder embedding of an L² field is represented by any spatial representative. -/
theorem embedding_representative (u : L2) (f : ℝ^3 → ℝ^3)
    (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f) :
    (embedding P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun z ↦ f z.1 := by
  filter_upwards [lift_ae P u,
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
      (ν := (volume : Measure (AddCircle P)))).ae hrep] with z hl hr
  exact hl.trans hr

end Euler.MeanCylinderSolenoidal
