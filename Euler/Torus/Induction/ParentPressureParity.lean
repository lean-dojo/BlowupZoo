/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ParentPressureParity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ResidualGradient
public import Euler.Torus.Limit.EulerAdvectionBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The pressure of an odd velocity with an odd residual is even

The acceleration `∂ₜU + (U·∇)U` of a velocity that is odd in `x` is odd, so if the residual
`∂ₜU + (U·∇)U + ∇p` is odd, then `∇p` is odd and `p(-x) - p(x)` is constant, hence zero. The main
result is `TorusEuler.even_pressure_of_odd_momentumResidual`: if `U r` is odd for every `r` in a set
of times `I`, the residual at `t ∈ I` is odd and `p t` is differentiable, then `p t` is even.
`Euler.Torus.Hierarchy.PhysicalApproximation` uses the version on a closed time interval,
`TorusEuler.even_pressure_on_closedSlab_of_odd_momentumResidual`.

## Motivation

All velocities of the construction are odd in `x`. The expansion of Section 5 of the paper
keeps this symmetry: by the remark before Proposition 5.4, every velocity profile of the
expansion changes sign under the reflection `(a, s) ↦ (-a, -s)` of the label and the phase.
The Lean proof carries the pressures of the expansion along as even profiles, and the
approximate pressure of a step is the pressure of the parent plus these. Is the pressure of a
parent even? In the paper `p_U` is the solution of mean zero of `Δp_U = -tr((∇U)²)`, and its
parity is not discussed. Here a parent is given with its velocity, its pressure and its
residual `R = ∂ₜU + (U·∇)U + ∇p`, and this module derives that the pressure is even from the
oddness of `U` and of `R`. With it the approximate pressure of the next step is even.

## The idea

The acceleration `∂ₜU + (U·∇)U` of an odd velocity is odd: the time derivative of an odd field
is odd, the gradient of an odd field is even, and an even matrix field applied to an odd vector
field is odd. The residual is the acceleration plus `∇p`. So if the residual is odd, `∇p` is
odd. Then the function `q(x) = p(-x) - p(x)` has gradient zero, so it is constant, and
`q(0) = 0`. Hence `p(-x) = p(x)`.

## Main results

* **all** `TorusEuler.even_pressure_of_odd_momentumResidual`: for every velocity `U`, pressure
  `p`, set of times `I` and time `t ∈ I`: if `U r` is odd for every `r ∈ I`, the residual of
  `(U, p)` at the time `t`, with the time derivative taken within `I`, is odd, and `p t` is
  differentiable, then `p t` is even.
* **all** `TorusEuler.even_pressure_on_closedSlab_of_odd_momentumResidual`: for a pressure that
  is smooth on `[l, r] × ℝ³`, an odd velocity and an odd residual on `[l, r]`, the pressure is
  even at every time of `[l, r]`.

## Relations

The parity of the gradient is `TorusEuler.even_fderiv_of_odd`
(`Euler.Torus.Limit.EulerAdvectionBounds`). The acceleration and the residual are
`TorusEuler.materialAcceleration` and `TorusEuler.momentumResidual`
(`Euler.Torus.Endpoint.ResidualGradient`). The second statement is a corollary of the first.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.assemble_of_parent`
(`Euler.Torus.Hierarchy.PhysicalApproximation`) uses it to give the approximate pressure of a
step its parity.

## What stays open

That the residual is odd is a hypothesis. For a stage of the induction the residual is the
Leray projection of the acceleration of an odd field, and its oddness is proved in
`Euler.Torus.Induction.TruncatedChildStage` and `Euler.Torus.Induction.ParentGeometry`. No
periodicity and no normalization of the pressure are used.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

/-- Odd velocity and momentum residual on a time slice force the pressure to be even. Let `t`
be a time of a set `I`. If `U r` is odd for every `r ∈ I`, the residual
`∂ₜU + (U·∇)U + ∇p` at the time `t`, with the time derivative taken within `I`, is odd, and
`p t` is differentiable, then `p t` is even. The expansion over a parent needs the parity of
the pressure of the parent, and the stages of the induction are given with an odd velocity and
an odd residual. In the proof the acceleration of an odd velocity is odd, so `∇p` is odd; then
`x ↦ p(-x) - p(x)` has derivative zero, hence is constant, and it vanishes at the origin. -/
theorem even_pressure_of_odd_momentumResidual {I : Set ℝ} {U : Velocity} {p : Pressure}
    {t : ℝ} (ht : t ∈ I) (hU : ∀ r ∈ I, Function.Odd (U r))
    (hR : Function.Odd (momentumResidual I U p t)) (hp : Differentiable ℝ (p t)) :
    Function.Even (p t) := by
  -- the acceleration of an odd velocity is odd
  have hacc : Function.Odd (materialAcceleration I U t) := by
    intro x
    have htime : derivWithin (fun r => U r (-x)) I t = -derivWithin (fun r => U r x) I t :=
      (derivWithin_congr (fun r hr => hU r hr x) (hU t ht x)).trans derivWithin.neg
    simp only [materialAcceleration, htime, even_fderiv_of_odd (hU t ht) x, hU t ht x,
      map_neg, neg_add]
  -- so the gradient of the pressure is odd, and so is its derivative
  have hgrad (x : Vec3) : gradient (p t) (-x) = -gradient (p t) x := by
    have h := hR x
    change materialAcceleration I U t (-x) + gradient (p t) (-x) =
      -(materialAcceleration I U t x + gradient (p t) x) at h
    rw [hacc x, neg_add] at h
    exact add_left_cancel h
  have hD (x : Vec3) : fderiv ℝ (p t) (-x) = -fderiv ℝ (p t) x := by
    apply (InnerProductSpace.toDual ℝ Vec3).symm.injective
    simpa only [gradient, map_neg] using hgrad x
  -- the difference `q` of the reflected pressure and the pressure has derivative zero
  let N : Vec3 ≃L[ℝ] Vec3 :=
    (LinearIsometryEquiv.neg ℝ : Vec3 ≃ₗᵢ[ℝ] Vec3).toContinuousLinearEquiv
  have hneg : Differentiable ℝ (fun x => p t (-x)) := hp.comp N.differentiable
  let q : Vec3 → ℝ := fun x => p t (-x) - p t x
  have hq : Differentiable ℝ q := hneg.sub hp
  have hqD (x : Vec3) : fderiv ℝ q x = 0 := by
    change fderiv ℝ (fun y => p t (-y) - p t y) x = 0
    rw [fderiv_fun_sub (hneg x) (hp x)]
    have h := N.comp_right_fderiv (f := p t) (x := x)
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    change fderiv ℝ (fun y => p t (-y)) x v = fderiv ℝ (p t) (-x) (-v) at hv
    simp only [_root_.sub_apply, hv, hD x, map_neg, neg_apply, neg_neg, sub_self, zero_apply]
  -- so `q` is constant, and it vanishes at the origin
  intro x
  have hx := is_const_of_fderiv_eq_zero hq hqD x 0
  change p t (-x) - p t x = p t (-(0 : Vec3)) - p t 0 at hx
  simpa only [neg_zero, sub_self, sub_eq_zero] using hx

/-- Pressure parity holds throughout a closed slab when the actual residual and velocity are
odd. If the pressure is smooth on `[l, r] × ℝ³`, and at every time of `[l, r]` the velocity is
odd and the residual of the pair, with the time derivative taken within `[l, r]`, is odd, then
the pressure is even at every time of `[l, r]`. This is the form in which the expansion over a
parent uses the parity. It is `even_pressure_of_odd_momentumResidual` at each time, with the
differentiability of the pressure read from its smoothness on the slab. -/
theorem even_pressure_on_closedSlab_of_odd_momentumResidual {l r : ℝ} {U : Velocity} {p : Pressure}
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (Icc l r ×ˢ (univ : Set Vec3)))
    (hU : ∀ t ∈ Icc l r, Function.Odd (U t))
    (hR : ∀ t ∈ Icc l r, Function.Odd (momentumResidual (Icc l r) U p t))
    (t : ℝ) (ht : t ∈ Icc l r) : Function.Even (p t) := by
  apply even_pressure_of_odd_momentumResidual ht hU (hR t ht)
  have hs := hp.comp (contDiffOn_const.prodMk contDiffOn_id :
    ContDiffOn ℝ ∞ (fun x : Vec3 => (t, x)) univ) (fun x _ => ⟨ht, mem_univ x⟩)
  exact (contDiffOn_univ.mp hs).differentiable (by simp)

end TorusEuler
