/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ResidualGradient.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Energy
public import Euler.Torus.Statement
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The identity (4.3): the Hessian of the endpoint problem is `D²p - ∇R` along the flow

Along a particle path `X` of `u`, the operator `-(Mₜ + M²)` with `M = ∇u(t, X(t))` is the pressure
Hessian minus the gradient of the residual `R = ∂ₜu + (u·∇)u + ∇p`.
`TorusEuler.endpointHessian_eq_pressureHessian_sub_residualGradient` proves `-(Mₜ + M²) = D²p - ∇R`
at `(t, X(t))` for `u` of class `C²` on `[0, T] × ℝ³` and `∇p(t)` differentiable at `X(t)`, with no
equation assumed. `Euler.Torus.Hierarchy.ParentGeometry` uses it to turn a bound `D²p - ∇R ≤ Id` for
a parent into the hypothesis of the endpoint solve.

## Motivation

Theorem 4.2 of the paper assumes `H# ≤ Id` for `H# = -(Mₜ + M²)`, where `M = (∇u) ∘ X` is the
velocity gradient along the flow of the parent. The construction controls other quantities: the
Hessian of a pressure and the gradient of the residual `R = uₜ + u·∇u + ∇p`, as in the
hypothesis (5.2), `D²p - ∇R ≤ Id`. Are the two conditions the same? This module proves the
identity (4.3) of the paper (Section 4), `H# = (D²p - ∇R) ∘ X`, for a velocity that is not
assumed to solve any equation. With it the stages of the induction verify the hypothesis of the
endpoint problem from their bounds for the pressure and the residual.

## The idea

Differentiate `R = uₜ + (u·∇)u + ∇p` in space. With `(∇u)ᵢⱼ = ∂ⱼuᵢ` the derivative of the
advection term is `(∇u)² + (u·∇)∇u`, because second derivatives in space commute. So
`∇R = (∂ₜ + u·∇)∇u + (∇u)² + D²p`. Along a particle path `X(t)` with `X' = u(t, X)` the chain
rule turns `(∂ₜ + u·∇)∇u` into the derivative in time of `M(t) = ∇u(t, X(t))`. Hence
`∇R ∘ X = Mₜ + M² + D²p ∘ X`, which is (4.3). The time derivatives are taken within the closed
interval `[0, T]`, so the identity holds at both end times as well; there the symmetry of the
second derivative of `u` in time and space is obtained from the interior of the slab.

## Main results

* **definition** `TorusEuler.materialAcceleration`: the field `∂ₜu + (u·∇)u`, with the time
  derivative taken within a set `I` of times.
* **definition** `TorusEuler.momentumResidual`: the residual `R = ∂ₜu + (u·∇)u + ∇p` of a
  velocity and a pressure in the momentum equation.
* **lemma** `TorusEuler.hasFDerivAt_selfAdvection`: for a field `u` on `ℝ³` whose gradient is
  differentiable at `x` with a symmetric second derivative `D`, the derivative of `(u·∇)u` at
  `x` is `(∇u)² + D (u x)`.
* **all** `TorusEuler.hasFDerivAt_materialAcceleration_alongTrajectory`: let `u` be of class
  `C²` in time and space on `I × ℝ³`, where the set `I` of times has unique derivatives and lies
  in the closure of its interior, and let `X` be a path with `X' = u(t, X(t))` at a time `t` of
  `I`. Then the derivative in space of the material acceleration at `X(t)` is
  `d/dt [∇u(t, X(t))] + (∇u(t, X(t)))²`.
* **all** `TorusEuler.endpointHessian_eq_pressureHessian_sub_residualGradient`: let `T > 0`, `t`
  in `[0, T]`, `u` of class `C²` on `[0, T] × ℝ³`, `X' = u(t, X(t))` at `t`, and `∇p(t)`
  differentiable at `X(t)`. Then `-(Mₜ + M²) = D²p - ∇R` at the point `(t, X(t))`, with
  `M = ∇u(t, X(t))` and `Mₜ` its derivative along the path.

## Relations

The operator `TorusEuler.endpointHessian` is defined in `Euler.Torus.Endpoint.Energy`, and the
types of a velocity and a pressure in `Euler.Torus.Statement`. The last theorem is a corollary
of `hasFDerivAt_materialAcceleration_alongTrajectory`, which uses `hasFDerivAt_selfAdvection`.
`TorusEuler.HierarchyTwistedProfile.exists_parentGeometry_withBounds`
(`Euler.Torus.Hierarchy.ParentGeometry`) uses it to turn the bound `D²p - ∇R ≤ Id` of a parent
into the hypothesis of the endpoint solve. The two definitions are the residual of a parent
throughout the folders `Hierarchy/`, `Fourier/`, `Induction/` and `Paper/`.

## What stays open

The inequality `D²p - ∇R ≤ Id` is not proved here. For the stages of the construction it comes
from the pressure bound of the induction
(`TorusEuler.inductionPressure_eulerianCoercivity`, `Euler.Torus.Hierarchy.ParentGeometry`). The
identity is stated at one point of one particle path. The path enters only through its
derivative at the time `t`; that it is a flow line on all of `[0, T]` is not needed. No
periodicity and no divergence condition are used.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped Topology

namespace TorusEuler

/-- The Eulerian material acceleration on a time slab.

It is `∂ₜu + (u·∇)u` at the time `t` and the point `x`, with the derivative in time taken within
the set `I` of times, so that it is one-sided at an end point of an interval. It is the part of
the momentum equation that does not contain the pressure. -/
noncomputable def materialAcceleration (I : Set ℝ) (u : Velocity) (t : ℝ) (x : Vec3) : Vec3 :=
  derivWithin (fun r => u r x) I t + fderiv ℝ (u t) x (u t x)

/-- The momentum residual for a parent velocity and pressure.

It is `R = ∂ₜu + (u·∇)u + ∇p`, the amount by which a velocity `u` and a pressure `p` fail to
solve the Euler equations without a force. The paper writes it `R = uₜ + u·∇u + ∇p` in Section 4
and uses it as the residual of a parent from Section 5.1 on. The stages of the construction are
parents whose residuals tend to zero, and all bounds for a residual in the library are bounds
for this field. -/
noncomputable def momentumResidual (I : Set ℝ) (u : Velocity) (p : Pressure) : Velocity :=
  fun t x => materialAcceleration I u t x + gradient (p t) x

/-- The spatial derivative of self-advection is the gradient squared plus the directional
derivative of the gradient. The latter uses symmetry of the spatial second derivative.

Let `u` be a field on `ℝ³` that is differentiable at `x` and whose gradient has the derivative
`D` at `x`, with `D v w = D w v` for all `v`, `w`. Then `y ↦ ∇u(y) u(y)`, the field `(u·∇)u`,
has at `x` the derivative `(∇u)² + D (u x)`; the second term is `(u·∇)∇u`. This is the spatial
gradient of the advection term in the identity (4.3) of the paper. The proof is the product
rule for the bilinear map of application. -/
theorem hasFDerivAt_selfAdvection {u : Vec3 → Vec3} {x : Vec3}
    {D : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3} (hu : DifferentiableAt ℝ u x)
    (hD : HasFDerivAt (fderiv ℝ u) D x) (hSym : ∀ v w, D v w = D w v) :
    HasFDerivAt (fun y => fderiv ℝ u y (u y))
      ((fderiv ℝ u x).comp (fderiv ℝ u x) + D (u x)) x := by
  refine (hD.clm_apply hu.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, flip_apply, hSym v (u x)]

/-- The derivative of the material acceleration is the trajectory derivative of the
velocity gradient plus its square. `I` may include its time endpoints.

Let `I` be a set of times with unique derivatives that lies in the closure of its interior,
for instance a closed interval, and let `u` be of class `C²` in `(t, x)` on `I × ℝ³`. Let `t`
be in `I` and let `X` be a path with the derivative `u(t, X(t))` at `t` within `I`. Then the
material acceleration `∂ₜu + (u·∇)u` at the time `t` has at the point `X(t)` the spatial
derivative `Mₜ + M²`, where `M = ∇u(t, X(t))` and `Mₜ` is the derivative of
`r ↦ ∇u(r, X(r))` at `t` within `I`. This is the identity `∇(uₜ + u·∇u) ∘ X = Mₜ + M²` behind
(4.3) of the paper. The proof writes all derivatives through the second derivative of `u` in
`(t, x)`, uses its symmetry, and recognizes `Mₜ` by the chain rule along the path. -/
theorem hasFDerivAt_materialAcceleration_alongTrajectory {I : Set ℝ} {u : Velocity}
    {X : ℝ → Vec3} {t : ℝ} (ht : t ∈ I) (hI : UniqueDiffOn ℝ I)
    (hInterior : I ⊆ closure (interior I))
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ univ))
    (hX : HasDerivWithinAt X (u t (X t)) I t) :
    HasFDerivAt (materialAcceleration I u t)
      (derivWithin (fun r => fderiv ℝ (u r) (X r)) I t +
        (fderiv ℝ (u t) (X t)).comp (fderiv ℝ (u t) (X t))) (X t) := by
  -- the first and second derivatives of `u` in `(t, x)` on the slab, and the two directions
  let S := I ×ˢ (univ : Set Vec3)
  let dU := fderivWithin ℝ (Function.uncurry u) S
  let d₂U := fderivWithin ℝ dU S (t, X t)
  let timeDirection : ℝ × Vec3 := (1, 0)
  let spaceDirections := inr ℝ ℝ Vec3
  let timePart := ContinuousLinearMap.apply ℝ Vec3 timeDirection
  let spacePart := (compL ℝ Vec3 (ℝ × Vec3) Vec3).flip spaceDirections
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hpt : (t, X t) ∈ S := ⟨ht, mem_univ _⟩
  have hAccum : (t, X t) ∈ closure (interior S) := by
    rw [show S = I ×ˢ (univ : Set Vec3) from rfl, interior_prod_eq, closure_prod_eq,
      interior_univ, closure_univ]
    exact ⟨hInterior ht, mem_univ _⟩
  -- the second derivative is symmetric, also at an end time of `I`
  have hSym : ∀ v w, d₂U v w = d₂U w v :=
    (hu _ hpt).isSymmSndFDerivWithinAt (by rw [minSmoothness_of_isRCLikeNormedField]) hS hAccum hpt
  have hdu (r : ℝ) (hr : r ∈ I) (y : Vec3) :
      HasFDerivWithinAt (Function.uncurry u) (dU (r, y)) S (r, y) :=
    (hu.differentiableOn (by norm_num) _ (mem_prod.mpr ⟨hr, mem_univ y⟩)).hasFDerivWithinAt
  have h₂u : HasFDerivWithinAt dU d₂U S (t, X t) :=
    DifferentiableWithinAt.hasFDerivWithinAt
      ((hu.fderivWithin hS (m := 1) (by norm_num)).differentiableOn (by norm_num) _ hpt)
  -- the gradient in space and the derivative in time of `u`, read from the joint derivative
  have hspace (r : ℝ) (hr : r ∈ I) (y : Vec3) :
      HasFDerivAt (u r) (spacePart (dU (r, y))) y :=
    (hdu r hr y).comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) r y)
      (Eventually.of_forall fun z => mem_prod.mpr ⟨hr, mem_univ z⟩)
  have htime (y : Vec3) : derivWithin (fun r => u r y) I t = timePart (dU (t, y)) := by
    have h := (hdu t ht y).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I y))
      (fun _ hr => mem_prod.mpr ⟨hr, mem_univ y⟩)
    exact h.derivWithin (hI t ht)
  -- the derivatives in space of `∂ₜu` and of `∇u` at the point `X t`
  have h₂space := h₂u.comp_hasFDerivAt (X t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (X t))
    (Eventually.of_forall fun y => mem_prod.mpr ⟨ht, mem_univ y⟩)
  have hdxTime : HasFDerivAt (fun y => derivWithin (fun r => u r y) I t)
      (timePart.comp (d₂U.comp spaceDirections)) (X t) :=
    (timePart.hasFDerivAt.comp (X t) h₂space).congr_of_eventuallyEq
      (Eventually.of_forall htime)
  have hdxSpace : HasFDerivAt (fderiv ℝ (u t))
      (spacePart.comp (d₂U.comp spaceDirections)) (X t) :=
    (spacePart.hasFDerivAt.comp (X t) h₂space).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (hspace t ht y).fderiv)
  -- the derivative in time of `∇u` along the path
  have htrajectory := h₂u.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I).prodMk hX)
    (fun r hr => mem_prod.mpr ⟨hr, mem_univ (X r)⟩)
  have hM : HasDerivWithinAt (fun r => fderiv ℝ (u r) (X r))
      (spacePart (d₂U (1, u t (X t)))) I t :=
    (spacePart.hasFDerivAt.comp_hasDerivWithinAt t htrajectory).congr_of_mem
      (fun r hr => (hspace r hr (X r)).fderiv) ht
  let M := fderiv ℝ (u t) (X t)
  have hx : HasFDerivAt (u t) M (X t) := (hspace t ht (X t)).differentiableAt.hasFDerivAt
  -- add the derivative of the advection term and compare, using the symmetry
  have hAdv := hasFDerivAt_selfAdvection hx.differentiableAt hdxSpace
    (fun v w => hSym (0, v) (0, w))
  refine (hdxTime.add hAdv).congr_fderiv ?_
  rw [hM.derivWithin (hI t ht)]
  apply ContinuousLinearMap.ext
  intro v
  change d₂U (0, v) (1, 0) + ((M.comp M) v + d₂U (0, u t (X t)) (0, v)) =
    d₂U (1, u t (X t)) (0, v) + (M.comp M) v
  rw [hSym (0, v) (1, 0), add_left_comm, ← add_apply, ← map_add, add_comm]
  simp

/-- Equation (4.3) along a supplied parent trajectory on the closed time slab.

Let `T > 0` and `t` in `[0, T]`. Let `u` be of class `C²` in `(t, x)` on `[0, T] × ℝ³`, let `X`
be a path with the derivative `u(t, X(t))` at `t` within `[0, T]`, and let the gradient of
`p(t)` be differentiable at `X(t)`. Then `H# = D²p - ∇R` at the point `(t, X(t))`: here
`H# = -(Mₜ + M²)` with `M = ∇u(t, X(t))` and `Mₜ` the derivative of `r ↦ ∇u(r, X(r))` at `t`
within `[0, T]`, and `R = ∂ₜu + (u·∇)u + ∇p`. No equation for `u` and `p` is assumed. The
hypothesis `H# ≤ Id` of Theorem 4.2 of the paper is in this way the bound `D²p - ∇R ≤ Id` of
(5.2), which the induction controls; `Euler.Torus.Hierarchy.ParentGeometry` uses the identity
for that. The proof adds the Hessian of `p` to
`hasFDerivAt_materialAcceleration_alongTrajectory`. -/
theorem endpointHessian_eq_pressureHessian_sub_residualGradient {T t : ℝ} {u : Velocity}
    {p : Pressure} {X : ℝ → Vec3} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hX : HasDerivWithinAt X (u t (X t)) (Icc 0 T) t)
    (hp : DifferentiableAt ℝ (gradient (p t)) (X t)) :
    endpointHessian (fderiv ℝ (u t) (X t))
        (derivWithin (fun r => fderiv ℝ (u r) (X r)) (Icc 0 T) t) =
      fderiv ℝ (gradient (p t)) (X t) - fderiv ℝ (momentumResidual (Icc 0 T) u p t) (X t) := by
  have hInterior : Icc 0 T ⊆ closure (interior (Icc 0 T)) := by
    rw [interior_Icc, closure_Ioo hT.ne]
  have ha := hasFDerivAt_materialAcceleration_alongTrajectory ht (uniqueDiffOn_Icc hT)
    hInterior hu hX
  have hr := (ha.add hp.hasFDerivAt).fderiv
  change fderiv ℝ (momentumResidual (Icc 0 T) u p t) (X t) = _ at hr
  rw [hr, endpointHessian]
  abel

end TorusEuler
