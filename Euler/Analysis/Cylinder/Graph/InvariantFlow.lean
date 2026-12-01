/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Analysis.Bounded.LipschitzFlow
public import Euler.Analysis.Transport.L2.Metric
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Flows tangent to the oscillating graph

The graph `{(x, k ⟪m, x⟫)}` is the kernel of the functional `z ↦ z₂ - k ⟪m, z₁⟫`. A lifted flow
whose velocity is annihilated by it conserves the functional, so it preserves the graph and induces
a three-dimensional flow with the projected differential equation.

## Main definitions

* `graphLinear`: the graph parametrization `x ↦ (x, k ⟪m, x⟫)`
* `graphConstraint`: the graph constraint `z ↦ z₂ - k ⟪m, z₁⟫`
* `graphFlow`: the induced flow on ℝ³

## Main results

* `graphConstraint_transport`: with `k κ = 1`, transport directions satisfy the constraint
* `graphConstraint_flow`: the lifted flow conserves the graph constraint
* `graphFlow_invariant`: the lifted flow maps the graph to itself through the induced flow
* `graphFlow_hasDerivAt`: the induced flow solves the projected differential equation

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
-/

public section

noncomputable section

namespace Euler.GraphInvariantFlow

open Set InnerProductSpace ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport

/-- The graph parametrization `x ↦ (x, k ⟪m, x⟫)`. -/
@[expose] def graphLinear (k : ℝ) (m : ℝ^3) : ℝ^3 →L[ℝ] LiftTangent :=
  (ContinuousLinearMap.id ℝ (ℝ^3)).prod (k • toDual ℝ (ℝ^3) m)

/-- Formula for the graph parametrization. -/
@[simp] theorem graphLinear_apply (k : ℝ) (m x : ℝ^3) :
    graphLinear k m x = (x,k*inner ℝ m x) := by rfl

/-- The graph constraint `z ↦ z₂ - k ⟪m, z₁⟫`. -/
@[expose] def graphConstraint (k : ℝ) (m : ℝ^3) : LiftTangent →L[ℝ] ℝ :=
  snd ℝ (ℝ^3) ℝ - k • (toDual ℝ (ℝ^3) m).comp (fst ℝ (ℝ^3) ℝ)

/-- Formula for the graph constraint. -/
@[simp] private theorem graphConstraint_apply (k : ℝ) (m : ℝ^3) (z : LiftTangent) :
    graphConstraint k m z = z.2-k*inner ℝ m z.1 := rfl

/-- The graph satisfies the constraint. -/
private theorem graphConstraint_graph (k : ℝ) (m x : ℝ^3) :
    graphConstraint k m (graphLinear k m x)=0 := by simp

/-- With `k κ = 1`, transport directions satisfy the constraint. -/
theorem graphConstraint_transport (k κ : ℝ) (hk : k * κ = 1) (m v : ℝ^3) :
    graphConstraint k m (transportDirection κ m v)=0 := by
  change inner ℝ m v-k*inner ℝ m (κ • v)=0
  rw [inner_smul_right]
  simp only [← mul_assoc,hk,one_mul,sub_self]

variable (k : ℝ) (m : ℝ^3) (V : Euler.BoundedLipschitzFlow.Data LiftTangent)
  (hV : ∀ t z, graphConstraint k m (V.velocity t z) = 0)

include hV in
/-- The lifted flow conserves the graph constraint. -/
private theorem graphConstraint_flow (s t : ℝ) (z : LiftTangent) :
    graphConstraint k m (V.flow s t z)=graphConstraint k m z := by
  have hd (r : ℝ) : HasDerivAt (fun q ↦ graphConstraint k m (V.flow s q z)) 0 r := by
    have h := (graphConstraint k m).hasFDerivAt.comp_hasDerivAt r (V.flow_hasDerivAt s r z)
    rw [hV] at h
    convert! h using 1
  have he := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t s
  simpa only [V.flow_initial] using he

/-- The induced flow on ℝ³. -/
def graphFlow (s t : ℝ) (x : ℝ^3) : ℝ^3 := (V.flow s t (graphLinear k m x)).1

include hV in
/-- The lifted flow maps the graph to itself through the induced flow. -/
theorem graphFlow_invariant (s t : ℝ) (x : ℝ^3) :
    V.flow s t (graphLinear k m x)=graphLinear k m (graphFlow k m V s t x) := by
  have he := graphConstraint_flow k m V hV s t (graphLinear k m x)
  rw [graphConstraint_graph,graphConstraint_apply,sub_eq_zero] at he
  apply Prod.ext
  · rfl
  · exact he

/-- The induced flow from `s` to `s` is the identity. -/
@[simp] theorem graphFlow_initial (s : ℝ) (x : ℝ^3) : graphFlow k m V s s x=x := by
  simp [graphFlow]

include hV in
/-- The induced flow solves the projected differential equation. -/
theorem graphFlow_hasDerivAt (s t : ℝ) (x : ℝ^3) :
    HasDerivAt (fun r ↦ graphFlow k m V s r x)
      (V.velocity t (graphLinear k m (graphFlow k m V s t x))).1 t := by
  have hd := (V.flow_hasDerivAt s t (graphLinear k m x)).fst
  rwa [graphFlow_invariant k m V hV] at hd

end Euler.GraphInvariantFlow
