/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.Trace.VelocityTrace
public import Euler.Analysis.Smooth.TimeField.Calculus.Precomp
public import Euler.Analysis.Smooth.TimeField.Calculus.Linear
public import Euler.Analysis.Smooth.Flow.Derivatives.Jets

/-!
# The graph flow of a lifted velocity

A lifted velocity tangent to the graph `z ↦ (z, κz, m₀·z)` restricts to a smooth velocity on `R³`,
and the lifted flow maps the graph to itself by the flow of the restriction. This is the particle
map of §3.8 for `b = (κz, m₀·z)`. When the lifted velocity has zero trace, so does the restriction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.GraphInvariantFlow

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.SmoothBanachFlow
open scoped ContDiff

variable (k : ℝ) (m : ℝ^3) (T : ℝ) (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)

/-- The restriction of the lifted velocity to the graph, as a velocity on `R³`. -/
@[expose] def graphCoefficient : SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3) :=
  (A.precompLinear (graphLinear k m)).map (fst ℝ (ℝ^3) ℝ)

/-- The graph coefficient is the first component of the lifted velocity on the graph. -/
@[simp] theorem graphCoefficient_apply (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (graphCoefficient k m T A).field t x = (A.field t (graphLinear k m x)).1 := by rfl

/-- Time derivatives pass to the graph coefficient. -/
theorem graphCoefficient_timeDerivative
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (graphCoefficient k m T A) (graphCoefficient k m T A₁) :=
  (htime.precompLinear (graphLinear k m)).map (fst ℝ (ℝ^3) ℝ)

variable (hgraph : ∀ t z, graphConstraint k m (A.field t z) = 0)

include hgraph in
/-- The lifted velocity is tangent to the graph constraint. -/
private theorem flowData_tangent (r : ℝ) (z : LiftTangent) :
    graphConstraint k m ((flowData T hT A).velocity r z) = 0 :=
  hgraph (projIcc 0 T hT r) z

include hgraph in
/-- The graph restriction of the lifted flow is the flow of the graph coefficient. -/
private theorem graph_flow_eq (s t : ℝ) (x : ℝ^3) :
    graphFlow k m (flowData T hT A) s t x =
      (flowData T hT (graphCoefficient k m T A)).flow s t x := by
  let V := flowData T hT (graphCoefficient k m T A)
  have hd (r : ℝ) : HasDerivAt (fun q ↦ graphFlow k m (flowData T hT A) s q x)
      (V.velocity r (graphFlow k m (flowData T hT A) s r x)) r :=
    graphFlow_hasDerivAt k m (flowData T hT A) (flowData_tangent k m T hT A hgraph) s r x
  exact congrFun (V.flow_unique s x (fun q ↦ graphFlow k m (flowData T hT A) s q x)
    hd (graphFlow_initial k m (flowData T hT A) s x)) t

include hgraph in
/-- The lifted flow maps the graph to itself by the flow of the graph coefficient. -/
theorem graph_flow_cover (s t : ℝ) (x : ℝ^3) :
    (flowData T hT A).flow s t (graphLinear k m x) =
      graphLinear k m ((flowData T hT (graphCoefficient k m T A)).flow s t x) := by
  rw [graphFlow_invariant k m (flowData T hT A) (flowData_tangent k m T hT A hgraph),
    graph_flow_eq k m T hT A hgraph]

include hgraph in
/-- The graph displacement is the first component of the lifted displacement. -/
theorem graph_displacement_eq (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (displacement T hT A t (graphLinear k m x)).1 =
      displacement T hT (graphCoefficient k m T A) t x := by
  rw [displacement_eq, displacement_eq]
  change ((flowData T hT A).flow 0 t (graphLinear k m x) - graphLinear k m x).1 = _
  rw [graph_flow_cover k m T hT A hgraph]
  rfl

variable (hdiv : ∀ t z,
  LinearMap.trace ℝ LiftTangent
      (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap = 0)

include hgraph hdiv in
/-- The graph coefficient is trace free. -/
theorem graphCoefficient_trace_zero (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    LinearMap.trace ℝ (ℝ^3)
      (fderiv ℝ ((graphCoefficient k m T A).field t : ℝ^3 → ℝ^3) x).toLinearMap = 0 :=
  graphVelocity_trace_zero k m (A.field t) ((A.smooth t).differentiable (by simp))
    (hgraph t) (hdiv t) x

end Euler.GraphInvariantFlow
