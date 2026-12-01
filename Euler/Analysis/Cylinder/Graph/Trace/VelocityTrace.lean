/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.InvariantFlow
public import Mathlib.LinearAlgebra.Trace

/-! # Divergence of graph-tangent velocities

A lifted velocity tangent to the graph has the same divergence as its three-dimensional restriction,
so a divergence-free lifted velocity restricts to a divergence-free physical velocity. This is the
volume-preservation hypothesis for the physical label flow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GraphInvariantFlow

open ContinuousLinearMap Euler.LiftedGradientSpace

variable (k : ℝ) (m : ℝ^3) (f : LiftTangent → LiftTangent)

/-- The physical velocity on the graph. -/
@[expose] def graphVelocity (x : ℝ^3) : ℝ^3 := (f (graphLinear k m x)).1

/-- The divergence of the graph velocity equals the lifted divergence on the graph. -/
private theorem graphVelocity_trace (hf : Differentiable ℝ f)
    (hgraph : ∀ z, graphConstraint k m (f z) = 0) (x : ℝ^3) :
    LinearMap.trace ℝ (ℝ^3) (fderiv ℝ (graphVelocity k m f) x).toLinearMap =
      LinearMap.trace ℝ LiftTangent (fderiv ℝ f (graphLinear k m x)).toLinearMap := by
  let J := graphLinear k m
  let F := fst ℝ (ℝ^3) ℝ
  let D := fderiv ℝ f (J x)
  have hfun : (J.comp F) ∘ f = f := by
    funext z
    apply Prod.ext
    · rfl
    · exact (sub_eq_zero.mp (hgraph z)).symm
  have hD : D = J.comp (F.comp D) := by
    have hd := ((J.comp F).hasFDerivAt.comp (J x) (hf (J x)).hasFDerivAt).fderiv
    rw [hfun] at hd
    exact hd
  have hg := (F.hasFDerivAt.comp x ((hf (J x)).hasFDerivAt.comp x J.hasFDerivAt)).fderiv
  change fderiv ℝ (graphVelocity k m f) x = F.comp (D.comp J) at hg
  rw [hg]
  calc
    _ = LinearMap.trace ℝ LiftTangent (J.comp (F.comp D)).toLinearMap :=
      LinearMap.trace_comp_comm' J.toLinearMap (F.comp D).toLinearMap
    _ = LinearMap.trace ℝ LiftTangent D.toLinearMap := by rw [← hD]

/-- A divergence-free graph-tangent velocity restricts to a divergence-free velocity. -/
theorem graphVelocity_trace_zero (hf : Differentiable ℝ f)
    (hgraph : ∀ z, graphConstraint k m (f z) = 0)
    (hdiv : ∀ z, LinearMap.trace ℝ LiftTangent (fderiv ℝ f z).toLinearMap = 0)
    (x : ℝ^3) :
    LinearMap.trace ℝ (ℝ^3) (fderiv ℝ (graphVelocity k m f) x).toLinearMap=0 := by
  rw [graphVelocity_trace k m f hf hgraph]
  exact hdiv _

end Euler.GraphInvariantFlow
