/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Analysis.Energy.Coordinates.GraphPullback
public import Euler.Packets.Cylinder.Recursion.PressureLocality
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The pressure gradient on the packet graph

An oscillatory pressure on the lifted space `ℝ³ × ℝ` is read on physical space through the graph
`y ↦ (y, k⟪m,y⟫)`. This is the first step of the pressure bound (3.14) in §3.7 of the paper. The
chain rule writes the physical gradient as the spatial gradient plus `k` times the angular
derivative along `m`. After the inverse flow `Y` the phase direction becomes the transported
normal `(DY)ᵀm`.

## Main definitions

* `spatialGradient`: the gradient in the spatial variables of the lifted space.
* `angularDerivative`: the derivative in the angle variable.
* `transportedNormal`: the normal `(DY)ᵀm` carried by the inverse flow.

## Main results

* `angularDerivative_eq_deriv`, `angularSecond_eq_deriv`: the angular derivatives as one variable
  derivatives in `θ`.
* `gradient_graph`: the chain rule on the graph.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10.7 and 10.8.
-/

public section

noncomputable section

namespace Euler.PacketGraphHessian

open Set InnerProductSpace ContinuousLinearMap Euler.GraphPullback Euler.LiftedGradientSpace
open scoped ContDiff Gradient

/-- The gradient of `q` in the spatial variables of the lifted space, taken
at `z`. -/
@[expose] def spatialGradient (q : LiftTangent → ℝ) (z : LiftTangent) : ℝ^3 :=
  (toDual ℝ ℝ^3).symm ((fderiv ℝ q z).comp (inl ℝ ℝ^3 ℝ))

/-- The derivative of `q` in the angular variable of the lifted space, taken
at `z`. -/
@[expose] def angularDerivative (q : LiftTangent → ℝ) (z : LiftTangent) : ℝ :=
  fderiv ℝ q z (0, 1)

/-- The angular derivative of a smooth function is smooth. -/
theorem angularDerivative_contDiff {q : LiftTangent → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (angularDerivative q) :=
  (contDiff_infty_iff_fderiv.mp hq).2.clm_apply contDiff_const

/-- The angular derivative is the one variable derivative in `θ` with the
spatial point frozen. -/
private theorem angularDerivative_eq_deriv {q : LiftTangent → ℝ} {z : LiftTangent}
    (hq : DifferentiableAt ℝ q z) :
    angularDerivative q z = deriv (fun θ ↦ q (z.1, θ)) z.2 := by
  exact ((hq.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv).symm

/-- The iterated angular derivative is the second derivative in `θ` of the
angular derivative, with the spatial point frozen. -/
theorem angularSecond_eq_deriv {q : LiftTangent → ℝ} (hq : ContDiff ℝ ∞ q)
    (z : LiftTangent) :
    angularDerivative (angularDerivative q) z =
      deriv (deriv (fun θ ↦ q (z.1, θ))) z.2 := by
  rw [angularDerivative_eq_deriv ((angularDerivative_contDiff hq).differentiable (by simp) z)]
  congr 1
  funext θ
  exact angularDerivative_eq_deriv (hq.differentiable (by simp) (z.1, θ))

/-- The graph map splits into the spatial inclusion plus `k⟪m,v⟫` in the
angular direction. -/
theorem graph_decomposition (k : ℝ) (m v : ℝ^3) :
    graphMap k m v = (v, 0)+(k*⟪m, v⟫_ℝ) • (0, 1) := by
  ext i <;> simp [graphMap_apply]

/-- The chain rule on the graph: the gradient of `q ∘ graphMap k m` is the
spatial gradient plus `k` times the angular derivative along `m`. -/
theorem gradient_graph {q : LiftTangent → ℝ} (k : ℝ) (m x : ℝ^3)
    (hq : DifferentiableAt ℝ q (graphMap k m x)) :
    ∇ (fun y ↦ q (graphMap k m y)) x =
      spatialGradient q (graphMap k m x)+
        (k*angularDerivative q (graphMap k m x)) • m := by
  apply ext_inner_right ℝ
  intro v
  have hd : fderiv ℝ (fun y ↦ q (graphMap k m y)) x =
      (fderiv ℝ q (graphMap k m x)).comp (graphMap k m) :=
    (hq.hasFDerivAt.comp x (graphMap k m).hasFDerivAt).fderiv
  rw [inner_gradient_left, hd]
  simp only [comp_apply, inner_add_left, real_inner_smul_left, spatialGradient, toDual_symm_apply,
    inl_apply, graph_decomposition, map_add, map_smul, smul_eq_mul, angularDerivative]
  ring

/-- The transported normal `(DY)ᵀm`, the direction of the phase gradient
after the inverse flow. -/
@[expose] def transportedNormal (m : ℝ^3) (J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) : ℝ^3 :=
  (J x).adjoint m

end Euler.PacketGraphHessian
