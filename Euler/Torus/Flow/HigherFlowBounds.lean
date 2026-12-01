/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HigherFlowBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.ReferenceComparison
public import Euler.Torus.Flow.LabelFlowGeometry

/-!
# The forced variational equation along a particle path

Along the path of a label `a`, a solution of the forced linearized flow equation `z' = ∇U z + N`
with `z(0) = 0` has norm at most `D² ∫₀ᵗ |N|`, where `D` bounds the Jacobian of the flow at `a` and
its inverse. `TorusEuler.IsLabelFlowOn.norm_forcedVariation_le` proves this on `[0, T]` for the flow
of a `C²` periodic velocity `U`, with `N` and `∇U` along the path continuous in time. The bound has
no exponential of `∇U`. `Euler.Torus.Flow.HigherVariations` applies it to the higher label
derivatives of the flow.

## Motivation

How large is a solution of the linearized flow equation with a force? In the proof of
Proposition 5.1 of the paper (Subsection 5.2, label `cc:uf:trunc:prop:parent`) every label
derivative `∂^β X` of order at least two of the parent flow solves
`∂ₜz = (∇U ∘ X) z + N_β` with `z(0) = 0`. Duhamel's formula writes it with the propagator
`D_aX(t) (D_aX(σ))⁻¹`, whose norm is at most `D²` by (5.1). This module proves the bound
`|z(t)| ≤ D² ∫₀ᵗ |N|` that follows. It is the estimate that turns the recursion (5.9) for the
derivatives of the flow into bounds.

## The idea

A solution `x` of the equation without a force, `x' = (∇U ∘ X) x` along the path of a label `a`,
is the Jacobian of the flow applied to a fixed vector: `x(u) = D_aX(u) (D_aX(s))⁻¹ x(s)`, because
both sides solve the same linear equation and agree at the time `s`. So `|x(u)| ≤ D² |x(s)|` for
`s ≤ u` when the Jacobian and its inverse are at most `D`. Variation of constants then bounds
the solution with a force and with initial value zero by the integral of `D² |N|`. No
exponential of the gradient of `U` appears.

## Main results

* **all** `TorusEuler.IsLabelFlowOn.norm_forcedVariation_le`: for every flow `X` on `[0, T]`,
  `T > 0`, of a velocity `U` that is `C²` and periodic on `[0, T] × ℝ³`, every label `a` and every
  force `N` that is continuous on `[0, T]`: if the Jacobian of `X 0 t` at `a` and its inverse have
  norm at most `D` for all `t ∈ [0, T]`, the gradient of `U` along the path of `a` is continuous
  in time, and `z` solves `z' = ∇U(t, X 0 t a) z + N(t)` on `[0, T]` with `z(0) = 0`, then
  `|z(t)| ≤ ∫₀ᵗ D² |N(s)| ds` for `t ∈ [0, T]`.

## Relations

The theorem uses the equation for the Jacobian and the inverse Jacobian of a label flow,
`TorusEuler.IsLabelFlowOn.labelDerivative_evolves` and
`TorusEuler.IsLabelFlowOn.labelDerivative_inverse` (`Euler.Torus.Flow.LabelFlowGeometry`),
uniqueness for linear equations, `TorusEuler.linearODE_unique_of_mem`
(`Euler.Torus.Affine.LinearFlow`), and the bound for a forced linear equation,
`TorusEuler.linearODE_forced_norm_le` (`Euler.Torus.Amplification.ReferenceComparison`).
`TorusEuler.IsLabelFlowOn.norm_multilinear_forcedVariation_le`
(`Euler.Torus.Flow.HigherVariations`) applies it to every value of a multilinear derivative of
the flow, on the way to the bounds `TorusEuler.exists_forward_flowJetBounds` for all label
derivatives of the flow.

## What stays open

The equation for `z`, the bound `D` for the two Jacobians, and the continuity in time of the
force and of the gradient along the path are hypotheses. `Euler.Torus.Flow.HigherVariations`
derives the equation for the label derivatives of the flow and bounds its force. The module
consists of this one estimate, for a general force. The bound uses `T` only through the
integral: no smallness of `T` is needed here.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set

namespace TorusEuler

/-- The parent variational equation has a propagator bounded by the product of
the bounds for the forward and inverse label Jacobians. A forced equation
with zero initial data therefore gains the same factor in its integral bound. Precisely, let
`X` be a flow on `[0, T]`, `T > 0`, of a velocity `U` that is `C²` and periodic on
`[0, T] × ℝ³`, and fix a label `a`. Suppose that the Jacobian of `X 0 t` at `a` and its inverse,
the derivative of `X t 0` at `X 0 t a`, have norm at most `D` for all `t ∈ [0, T]`, that the
gradient of `U` along the path of `a` and the force `N` are continuous on `[0, T]`, and that `z`
solves `z' = ∇U(t, X 0 t a) z + N(t)` within `[0, T]` with `z 0 = 0`. Then
`‖z t‖ ≤ ∫₀ᵗ D ^ 2 * ‖N s‖ ds` for every `t ∈ [0, T]`. This is the Duhamel estimate in the proof
of Proposition 5.1 of the paper, and `IsLabelFlowOn.norm_multilinear_forcedVariation_le` applies
it to the label derivatives of the flow. In the proof a solution of the equation without a
force equals the Jacobian at the later time applied to the inverse Jacobian at the earlier
time, by uniqueness, so it grows by at most `D ^ 2`, and `linearODE_forced_norm_le` passes this
bound to the forced equation. -/
theorem IsLabelFlowOn.norm_forcedVariation_le
    {U : Velocity} {X : ℝ → Velocity} {T : ℝ} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (a : Vec3) {z N : ℝ → Vec3} {D t : ℝ}
    (hM : ContinuousOn (fun t => fderiv ℝ (U t) (X 0 t a)) (Icc 0 T))
    (hN : ContinuousOn N (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (X 0 t) a‖ ≤ D)
    (hG : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D)
    (hz₀ : z 0 = 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z
      (fderiv ℝ (U t) (X 0 t a) (z t) + N t) (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) :
    ‖z t‖ ≤ ∫ s in (0 : ℝ)..t, D ^ 2 * ‖N s‖ := by
  let M (s : ℝ) := fderiv ℝ (U s) (X 0 s a)
  let F (s : ℝ) := fderiv ℝ (X 0 s) a
  let G (s : ℝ) := fderiv ℝ (X s 0) (X 0 s a)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hFderiv (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt F ((M s).comp (F s)) (Icc 0 T) s :=
    (hX.labelDerivative_evolves hT hU hper h₀ a).2 s hs
  have hD : 0 ≤ D := (norm_nonneg _).trans (hF 0 h₀)
  have hStable (x : ℝ → Vec3)
      (hx : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (M s (x s)) (Icc 0 T) s)
      (s : ℝ) (hs : s ∈ Icc 0 T) (u : ℝ) (hu : u ∈ Icc s T) :
      ‖x u‖ ≤ D ^ 2 * ‖x s‖ := by
    have hu' : u ∈ Icc 0 T := ⟨hs.1.trans hu.1, hu.2⟩
    let y (v : ℝ) := F v (G s (x s))
    have hy (v : ℝ) (hv : v ∈ Icc 0 T) :
        HasDerivWithinAt y (M v (y v)) (Icc 0 T) v := by
      simpa [y] using (hFderiv v hv).clm_apply
        (hasDerivWithinAt_const v (Icc 0 T) (G s (x s)))
    have hInv : (F s).comp (G s) = .id ℝ Vec3 :=
      (hX.labelDerivative_inverse hT hU hper h₀ hs a).2
    have hxy : x s = y s :=
      (congrArg (fun L : Vec3 →L[ℝ] Vec3 => L (x s)) hInv).symm
    rw [linearODE_unique_of_mem ordConnected_Icc hs hM hx hy hxy hu']
    calc
      ‖y u‖ ≤ ‖F u‖ * ‖G s (x s)‖ := (F u).le_opNorm _
      _ ≤ D * (D * ‖x s‖) := mul_le_mul (hF u hu')
        (((G s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hG s hs) (norm_nonneg _)))
        (norm_nonneg _) hD
      _ = D ^ 2 * ‖x s‖ := by ring
  simpa only [hz₀, norm_zero, mul_zero, zero_add] using
    linearODE_forced_norm_le hM hN hStable hz ht

end TorusEuler
