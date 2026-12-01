/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EulerJointRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The joint derivative in time and space of a curve of bounded continuous maps

A curve `t ↦ J(t)` of bounded continuous maps that is differentiable in `t` for the supremum norm,
with `J(t)` differentiable at a point `x`, is differentiable as a function of the pair `(t, x)`.
This is `TorusEuler.hasFDerivWithinAt_eval_of_time_and_space`: with time derivative `d` and spatial
derivative `D`, the joint derivative is `(τ, v) ↦ τ d(x) + D v`.
`Euler.Torus.Endpoint.JointWordRegularity` and `Euler.Torus.Limit.EulerJointRegularity` use it for
joint smoothness in time and space.

## Motivation

Theorem A.1 of the paper (Appendix A) ends with the assertion that smooth data give a solution
that is smooth on `I × 𝕋³`, and Theorem 1.1 asks for a solution that is smooth in time and space
together. In the Lean proof such a field first appears as a curve `t ↦ J(t)` in a space of
functions of `x`: differentiable in `t` for the supremum norm, with values that are
differentiable in `x`. Is the field then differentiable as a function of the pair `(t, x)`, and
what is its derivative? This module proves that one step.

## The idea

Let `d` be the time derivative of the curve at `t`, in the supremum norm, and `D` the derivative
in `x` of the map `J(t)` at the point `x`. The increment `J(s)(y) - J(t)(x)` minus the candidate
`(s - t) d(x) + D (y - x)` splits into three terms. The first,
`J(s)(y) - J(t)(y) - (s - t) d(y)`, is small compared with `|s - t|` uniformly in `y`, because
the time derivative is taken in the supremum norm. The second, `(s - t) (d(y) - d(x))`, is small
because `d` is continuous at `x`. The third, `J(t)(y) - J(t)(x) - D (y - x)`, is small compared
with `|y - x|` by the spatial derivative at time `t`. So the joint derivative is
`(τ, v) ↦ τ d(x) + D v`.

## Main results

* **lemma** `TorusEuler.hasFDerivWithinAt_eval_of_time_and_space`: let `J` be a curve of bounded
  continuous maps between real normed spaces `E` and `F`, and `I` a set of times. If `J` has the
  derivative `d` at `t` within `I` for the supremum norm, and `J(t)` has the derivative `D` at
  `x`, then `(s, y) ↦ J(s)(y)` has the derivative `(τ, v) ↦ τ d(x) + D v` at `(t, x)` within
  `I × E`.

## Relations

The module uses only Mathlib. `Euler.Torus.Endpoint.JointWordRegularity` uses the statement to
obtain joint smoothness on a closed time slab from curves of label derivatives, for the smooth
solution of the endpoint problem. `Euler.Torus.Limit.EulerJointRegularity` uses it for the
joint smoothness of the limit velocity in the proof of Proposition 8.1.

## What stays open

The statement gives one derivative at one point. Smoothness of every order is obtained in the
two modules above by applying it to towers of curves of spatial derivatives. The time derivative
must exist in the supremum norm over the whole space `E`, and the time derivative is taken
within the set `I`, so at an end point of a closed interval it is one-sided.
-/

@[expose] public section

open Asymptotics BoundedContinuousFunction ContinuousLinearMap Filter Set
open scoped Topology

namespace TorusEuler

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A curve of bounded continuous maps that has a time derivative in the uniform norm, and
whose map at that time has a spatial derivative at a point, has the joint derivative
`(τ, v) ↦ τ • d x + D v` there, within the product of the time set and the whole space. Here `J`
is a curve of bounded continuous maps between real normed spaces, `d` is its derivative at `t`
within a set `I` of times, and `D` is the Fréchet derivative of `J t` at `x`. The statement is
the step from regularity in time and in space separately to regularity in `(t, x)`;
`Euler.Torus.Endpoint.JointWordRegularity` and `Euler.Torus.Limit.EulerJointRegularity` iterate
it. The proof splits the remainder into three terms, each at most a third of `ε` times the
distance to `(t, x)`: the remainder of the time derivative, uniform in space; the variation of
`d` near `x`; and the remainder of the spatial derivative. -/
theorem hasFDerivWithinAt_eval_of_time_and_space
    {I : Set ℝ} {J : ℝ → E →ᵇ F} {t : ℝ} {x : E}
    {d : E →ᵇ F} {D : E →L[ℝ] F}
    (ht : HasDerivWithinAt J d I t)
    (hx : HasFDerivAt (fun y => J t y) D x) :
    HasFDerivWithinAt (fun p : ℝ × E => J p.1 p.2)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (d x)).coprod D) (I ×ˢ univ) (t, x) := by
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let l := 𝓝[I ×ˢ (univ : Set E)] (t, x)
  have h₁ : Tendsto Prod.fst l (𝓝[I] t) := by
    change Tendsto Prod.fst (𝓝[I ×ˢ (univ : Set E)] (t, x)) (𝓝[I] t)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝 x) := by
    change Tendsto Prod.snd (𝓝[I ×ˢ (univ : Set E)] (t, x)) (𝓝 x)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact tendsto_snd
  have hδ : 0 < ε / 3 := by positivity
  -- the time derivative `d` is continuous at `x`
  have hct : Tendsto (fun y => ‖d y - d x‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((d.continuous.continuousAt (x := x)).tendsto.sub
      (tendsto_const_nhds (x := d x))).norm
  filter_upwards [h₁.eventually (isLittleO_iff.mp ht.isLittleO hδ),
    h₂.eventually (isLittleO_iff.mp hx.isLittleO hδ),
    h₂.eventually (hct.eventually (gt_mem_nhds hδ))] with p hp₁ hp₂ hp₃
  -- the remainder of the time derivative, bounded uniformly in space
  let r := J p.1 - J t - (p.1 - t) • d
  have hrem : ‖r p.2‖ ≤ ε / 3 * ‖p.1 - t‖ :=
    (r.norm_coe_le_norm p.2).trans hp₁
  have hcross : ‖(p.1 - t) • (d p.2 - d x)‖ ≤ ε / 3 * ‖p.1 - t‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hp₃.le (norm_nonneg _)
  have hfst : ‖p.1 - t‖ ≤ ‖p - (t, x)‖ := norm_fst_le (p - (t, x))
  have hsnd : ‖p.2 - x‖ ≤ ‖p - (t, x)‖ := norm_snd_le (p - (t, x))
  -- the three terms: time remainder, variation of `d`, spatial remainder
  calc
    _ = ‖r p.2 + (p.1 - t) • (d p.2 - d x) +
        (J t p.2 - J t x - D (p.2 - x))‖ := by
      rw [coprod_apply]
      simp only [r, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, Prod.fst_sub, Prod.snd_sub, smul_sub]
      abel_nf
    _ ≤ ‖r p.2‖ + ‖(p.1 - t) • (d p.2 - d x)‖ + ‖J t p.2 - J t x - D (p.2 - x)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε / 3 * ‖p.1 - t‖ + ε / 3 * ‖p.1 - t‖ + ε / 3 * ‖p.2 - x‖ :=
      add_le_add (add_le_add hrem hcross) hp₂
    _ ≤ ε / 3 * ‖p - (t, x)‖ + ε / 3 * ‖p - (t, x)‖ + ε / 3 * ‖p - (t, x)‖ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfst hδ.le)
        (mul_le_mul_of_nonneg_left hfst hδ.le)) (mul_le_mul_of_nonneg_left hsnd hδ.le)
    _ = _ := by ring

end TorusEuler
