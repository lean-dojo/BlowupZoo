/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Geometry.Volume

public import Euler.Analysis.Smooth.Flow.Geometry.Graph
public import Euler.Analysis.Smooth.Flow.Regularity.Scaled

/-!
# The physical graph flow

The physical graph flow and its first two time derivatives. The change of labels is an ODE
conjugacy, and the resulting three-dimensional flow preserves ordinary Lebesgue volume.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GraphInvariantFlow

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.SmoothBanachFlow
  Euler.SmoothFlowGevrey
open scoped ContDiff

variable (k : ℝ) (m : ℝ^3) (T : ℝ) (hT : 0 ≤ T)
  (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hgraph : ∀ t z, graphConstraint k m (A.field t z) = 0)

include hgraph in
/-- The graph material velocity is the first component of the lifted one. -/
private theorem graph_materialVelocity_eq (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    materialVelocity T hT (graphCoefficient k m T A) t x =
      (materialVelocity T hT A t (graphLinear k m x)).1 := by
  change (A.field t (graphLinear k m
    ((flowData T hT (graphCoefficient k m T A)).flow 0 t x))).1 = _
  rw [← graph_flow_cover k m T hT A hgraph]
  rfl

/-- The physical velocity `ℓ · A(t, graph(ℓ⁻¹ x))₁` at length scale `ℓ`. -/
@[expose] def physicalCoefficient (ell : ℝ) : SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3) :=
  scaledCoefficient T (graphCoefficient k m T A) ell

/-- The physical coefficient unfolds to its defining formula. -/
@[simp] theorem physicalCoefficient_apply (ell : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (physicalCoefficient k m T A ell).field t x =
      ell • (A.field t (graphLinear k m (ell⁻¹ • x))).1 := by rfl

/-- Time derivatives pass to the physical coefficient. -/
theorem physicalCoefficient_timeDerivative (ell : ℝ)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (physicalCoefficient k m T A ell)
      (physicalCoefficient k m T A₁ ell) :=
  scaledCoefficient_timeDerivative T hT (graphCoefficient k m T A) ell
    (graphCoefficient k m T A₁) (graphCoefficient_timeDerivative k m T hT A A₁ htime)

include hgraph in
/-- The physical displacement is the dilated graph displacement. -/
theorem physical_displacement_eq (ell : ℝ) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    displacement T hT (physicalCoefficient k m T A ell) t x =
      ell • (displacement T hT A t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient, scaled_displacement_eq T hT (graphCoefficient k m T A) ell hell,
    ← graph_displacement_eq k m T hT A hgraph]

include hgraph in
/-- The physical material velocity is the dilated graph material velocity. For `ℓ = 0` both
sides vanish. -/
theorem physical_materialVelocity_eq (ell : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    materialVelocity T hT (physicalCoefficient k m T A ell) t x =
      ell • (materialVelocity T hT A t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient, scaled_materialVelocity_eq T hT (graphCoefficient k m T A) ell,
    graph_materialVelocity_eq k m T hT A hgraph]

variable (hdiv : ∀ t z,
  LinearMap.trace ℝ LiftTangent
      (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap = 0)

include hgraph hdiv in
/-- The physical coefficient is trace free. -/
theorem physicalCoefficient_trace_zero (ell : ℝ)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    LinearMap.trace ℝ (ℝ^3)
      (fderiv ℝ ((physicalCoefficient k m T A ell).field t : ℝ^3 → ℝ^3)
          x).toLinearMap = 0 :=
  scaledCoefficient_trace_zero T (graphCoefficient k m T A) ell
    (graphCoefficient_trace_zero k m T A hgraph hdiv) t x

include hgraph hdiv in
/-- The physical flow preserves Lebesgue measure. -/
theorem physical_forward_measurePreserving (ell : ℝ) (t : Icc (0 : ℝ) T) :
    MeasurePreserving ((flowData T hT (physicalCoefficient k m T A ell)).forward t) volume
      volume := by
  exact forward_measurePreserving T hT (physicalCoefficient k m T A ell)
    (physicalCoefficient_trace_zero k m T A hgraph hdiv ell) volume t

end Euler.GraphInvariantFlow
