/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalHierarchyResidual.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ResidualGradient
public import Euler.Torus.Flow.Piola
public import Euler.Torus.Flow.TransportedPhase

/-!
# The Euler residual of a parent plus a transported profile

For the reading `W^♮` of a profile `W(t, a, s)` at the label `a = A t x` and the phase `k · a`, the
Euler residual of `U + W^♮` is that of the parent `U` plus four terms.
`TorusEuler.momentumResidual_transportedHierarchy` proves this at a point, if `U` transports the
labels: the time derivative of `W`, the stretching `(∇U) W^♮`, the self-advection and the gradient
of the profile pressure. `TorusEuler.divergence_transportedHierarchy` computes the divergence of
`W^♮`, and `Euler.Torus.Hierarchy.PhysicalGraph` applies both identities to the profiles of the
expansion.

## Motivation

What is the residual in the Euler equations of `U + W^♮`, where `U` is the parent and `W^♮` is
the Eulerian reading of a profile `W(t, a, s)` at the label `a = A t x` and the phase `k · a`?
This module carries the first step of the proof of Lemma 5.8 of the paper (Section 5.6): the
Eulerian momentum of the profile expansion, evaluated on the transported graph, is the profile
expression on the left of (5.29) plus the residual of the parent. With the identity (5.29) this
gives the equation (5.46) of the approximate solution, and the divergence rule gives that the
new velocity is divergence free. In the proof of Theorem 1.1 the new velocity of each step is
such an approximate solution, and the residuals tend to zero along the sequence.

## The idea

Along the parent flow the label and the phase of a particle do not change, so the material
derivative of the reading is the reading of the time derivative of the profile:
`(∂ₜ + U·∇) W^♮ = (W_t)^♮`. A spatial derivative of the reading is a label derivative pushed by
the derivative `Ax` of the inverse label map, plus the phase derivative times the wave vector
`κ = Axᵀ k`. These are the two chain rules (3.1) of the paper. Expanding the residual of the sum
with them leaves the residual of the parent, the time derivative `W_t`, the stretching
`(∇U) W^♮`, the advection of the profile by itself, and the gradient of the profile pressure.
Nothing is estimated: the statements are identities at one point of space-time. The time
derivatives are taken inside the time slab, so the identities hold at its two ends as well.

## Main results

* **all** `TorusEuler.momentumResidual_transportedHierarchy`: let `t` be a time of a set `I` that
  has unique derivatives at `t`, and `x` a point. Assume that the inverse label map `A` is
  differentiable at `(t, x)` inside `I × ℝ³` with time derivative `At` and space derivative `Ax`,
  and that `At + Ax (U t x) = 0` (the labels are transported by `U`); that `U` has a time
  derivative inside `I` and a space derivative at `(t, x)` and `p t` is differentiable at `x`;
  and that the velocity profile `W` and the pressure profile `Q` are differentiable at the graph
  point `(t, A t x, k · A t x)`, with partial derivatives `Wt`, `Wa`, `Ws` and `Qa`, `Qs`. Then
  the residual of `(U + W^♮, p + Q^♮)` at `(t, x)` is
  `Wt + (∇U) w + Dw w + (Axᵀ Qa + Qs Axᵀ k)` plus the residual of `(U, p)`, where `w = W^♮(t, x)`
  and `Dw = Wa ∘ Ax + (Axᵀ k) ⊗ Ws` is the spatial derivative of `W^♮`. In the notation of the
  paper the four terms are `W_t + M W + (W·d̃) W + d̃ P`.
* **lemma** `TorusEuler.divergence_transportedHierarchy`: if `A t` is differentiable at `x` with
  derivative `Ax` and `W t` is differentiable at the graph point with partial derivatives `Wa`,
  `Ws`, then `div W^♮ (x) = tr (Wa ∘ Ax) + (Axᵀ k) · Ws`, the reading of `d̃ · W`.
* **lemma** `TorusEuler.hasGradientAt_transportedPressure`: under the same hypotheses for a
  scalar profile `p` with label gradient `pa` and phase derivative `ps`, the reading of `p` has
  the gradient `Axᵀ pa + ps Axᵀ k` at `x`, the reading of `d̃ p`.

## Relations

The chain rules are `TorusEuler.transportedProfile_chainRule` and
`TorusEuler.hasFDerivAt_transportedProfile` of `Euler.Torus.Flow.TransportedPhase`. The residual
`TorusEuler.momentumResidual` is defined in `Euler.Torus.Endpoint.ResidualGradient`, and
`TorusEuler.divergence_eq_trace_fderiv` is in `Euler.Torus.Flow.Piola`.
`momentumResidual_transportedHierarchy` uses `hasGradientAt_transportedPressure` for its pressure
term. The module `Euler.Torus.Hierarchy.PhysicalGraph` applies the two identities to the smooth
profiles of the expansion and to its concrete operators, in
`TorusEuler.HierarchySmoothProfile.momentumResidual_graphRead` and
`TorusEuler.HierarchySmoothProfile.divergence_transportedSmoothProfile`.

## What stays open

The module does not prove (5.29), the identity for the profile expression itself: that is the
algebra of the expansion in `Euler.Torus.Hierarchy.Cancellation` and
`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`. The differentiability of the inverse label
map and its transport equation are hypotheses here. For the label flow of a smooth periodic
parent they are supplied in `Euler.Torus.Hierarchy.PhysicalGraph`
(`TorusEuler.HierarchySmoothProfile.momentumResidual_graphRead_parent`).
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace TorusEuler

/-- The spatial pressure gradient on the transported graph is the label
gradient pushed by the coframe plus the fast phase derivative. If `A t` has the derivative `Ax`
at `x` and the scalar profile `p t` is differentiable at `(A t x, k · A t x)` with label gradient
`pa` and phase derivative `ps`, then `transportedProfile A k p t` has the gradient
`Axᵀ pa + ps • Axᵀ k` at `x`. In the notation of the paper this is `∇ₓ p^♮ = (d p + κ ∂ₛp)^♮`
with `κ = Axᵀ k`, the first chain rule of (3.1) for a pressure.
`momentumResidual_transportedHierarchy` uses it for its pressure term. The proof writes the
derivative given by `hasFDerivAt_transportedProfile` as an inner product. -/
theorem hasGradientAt_transportedPressure {t : ℝ} {x k : Vec3}
    {A : Velocity} {p : ℝ → Vec3 → ℝ → ℝ} {Ax : Vec3 →L[ℝ] Vec3} {pa : Vec3} {ps : ℝ}
    (hA : HasFDerivAt (A t) Ax x)
    (hp : HasFDerivAt (fun q : Vec3 × ℝ => p t q.1 q.2)
      ((innerSL ℝ pa).coprod (toSpanSingleton ℝ ps)) (A t x, ⟪k, A t x⟫_ℝ)) :
    HasGradientAt (transportedProfile A k p t) (Ax.adjoint pa + ps • Ax.adjoint k) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_transportedProfile hA hp).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.adjoint_inner_left, mul_comm]

/-- The Eulerian residual of the sum is the parent residual plus the four
terms of the profile momentum equation. This uses within-slab time
derivatives at both ends. Hypotheses: `t` is a time of `I` at which `I` has unique derivatives;
the inverse label map `A` is differentiable at `(t, x)` inside `I × ℝ³` with time derivative `At`
and space derivative `Ax`, and `At + Ax (U t x) = 0`; `U` has a time derivative inside `I` and a
space derivative at `(t, x)`; `p t` is differentiable at `x`; the profiles `W` and `Q` are
differentiable at `(t, A t x, k · A t x)` with partial derivatives `Wt`, `Wa`, `Ws` and `Qa`,
`Qs`. Conclusion: with `w` the reading of `W` at `(t, x)` and `Dw = Wa ∘ Ax + (Axᵀ k) ⊗ Ws` its
spatial derivative, the residual of `(U + W^♮, p + Q^♮)` at `(t, x)` is
`Wt + (∇U) w + Dw w + (Axᵀ Qa + Qs • Axᵀ k)` plus the residual of `(U, p)`. These are the terms
`W_t + M W + (W·d̃) W + d̃ P` on the left of (5.29) of the paper, so the residual of the parent is
carried over unchanged; this is the first step of the proof of Lemma 5.8, used in
`Euler.Torus.Hierarchy.PhysicalGraph`. The proof applies the chain rules
`transportedProfile_chainRule` to `W` and `hasGradientAt_transportedPressure` to `Q`, and
expands the residual of the sum. -/
theorem momentumResidual_transportedHierarchy
    {I : Set ℝ} {t : ℝ} {x k At : Vec3} {Ax : Vec3 →L[ℝ] Vec3}
    {U A : Velocity} {p : Pressure} {W : ℝ → Vec3 → ℝ → Vec3}
    {Q : ℝ → Vec3 → ℝ → ℝ} {Ut Wt Ws Qa : Vec3} {Wa : Vec3 →L[ℝ] Vec3}
    {Qs : ℝ}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hA : HasFDerivWithinAt (Function.uncurry A) ((toSpanSingleton ℝ At).coprod Ax)
      (I ×ˢ univ) (t, x))
    (htransport : At + Ax (U t x) = 0)
    (hUt : HasDerivWithinAt (fun r => U r x) Ut I t)
    (hUx : DifferentiableAt ℝ (U t) x) (hp : DifferentiableAt ℝ (p t) x)
    (hW : HasFDerivWithinAt (fun q : ℝ × Vec3 × ℝ => W q.1 q.2.1 q.2.2)
      ((toSpanSingleton ℝ Wt).coprod (Wa.coprod (toSpanSingleton ℝ Ws)))
      (I ×ˢ univ) (t, A t x, ⟪k, A t x⟫_ℝ))
    (hQ : HasFDerivAt (fun q : Vec3 × ℝ => Q t q.1 q.2)
      ((innerSL ℝ Qa).coprod (toSpanSingleton ℝ Qs)) (A t x, ⟪k, A t x⟫_ℝ)) :
    let w := transportedProfile A k W t x
    let Dw := Wa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight Ws
    momentumResidual I (U + transportedProfile A k W) (p + transportedProfile A k Q) t x =
      Wt + fderiv ℝ (U t) x w + Dw w + (Ax.adjoint Qa + Qs • Ax.adjoint k) +
        momentumResidual I U p t x := by
  let w := transportedProfile A k W t x
  let Dw := Wa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight Ws
  -- the two chain rules for the reading of `W`: its spatial derivative and its material derivative
  obtain ⟨hWx, hMaterial⟩ := transportedProfile_chainRule ht hI hA hW htransport
  -- the spatial derivative of the inverse label map at the fixed time `t`
  have hAx : HasFDerivAt (A t) Ax x := by
    have h := hA.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      (Filter.Eventually.of_forall fun y => mem_prod.mpr ⟨ht, mem_univ y⟩)
    have hd : ((toSpanSingleton ℝ At).coprod Ax).comp (inr ℝ ℝ Vec3) = Ax := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    rw [hd] at h
    exact h
  -- time and space derivatives of the sum `U + W^♮`
  have hWt :=
    (hasFDerivWithinAt_transportedProfile hA hW).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x))
      (fun _ hr => mem_prod.mpr ⟨hr, mem_univ x⟩)
  change HasDerivWithinAt (fun r => transportedProfile A k W r x) _ I t at hWt
  have hdt :
      derivWithin (fun r => U r x + transportedProfile A k W r x) I t =
        derivWithin (fun r => U r x) I t + derivWithin (fun r => transportedProfile A k W r x) I t := by
    exact derivWithin_fun_add hUt.differentiableWithinAt hWt.differentiableWithinAt
  have hdx : fderiv ℝ (fun y => U t y + transportedProfile A k W t y) x =
      fderiv ℝ (U t) x + Dw :=
    (hUx.hasFDerivAt.add hWx).fderiv
  -- the gradient of the sum `p + Q^♮`
  have hGrad := hasGradientAt_transportedPressure hAx hQ
  have hGradAdd : HasGradientAt (fun y => p t y + transportedProfile A k Q t y)
      (gradient (p t) x + (Ax.adjoint Qa + Qs • Ax.adjoint k)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hp.hasGradientAt.hasFDerivAt.add hGrad.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hMaterial' :
      derivWithin (fun r => transportedProfile A k W r x) I t + Dw (U t x) = Wt := by
    rwa [hWx.fderiv] at hMaterial
  -- expand the residual of the sum and collect the terms
  change derivWithin (fun r => U r x + transportedProfile A k W r x) I t +
    fderiv ℝ (fun y => U t y + transportedProfile A k W t y) x (U t x + w) +
    gradient (fun y => p t y + transportedProfile A k Q t y) x =
    Wt + fderiv ℝ (U t) x w + Dw w + (Ax.adjoint Qa + Qs • Ax.adjoint k) +
      momentumResidual I U p t x
  rw [hdt, hdx, hGradAdd.gradient, ← hMaterial']
  simp only [momentumResidual, materialAcceleration, add_apply, map_add]
  abel

/-- The graph divergence is the trace of the coframe label derivative plus
the fast covector contracted with the phase derivative. If `A t` has the derivative `Ax` at `x`
and the profile `W t` is differentiable at `(A t x, k · A t x)` with label derivative `Wa` and
phase derivative `Ws`, then the divergence of `transportedProfile A k W t` at `x` is
`tr (Wa ∘ Ax) + (Axᵀ k) · Ws`, the reading of `d̃ · W = d · W + κ · ∂ₛW` in the notation of the
paper. With `d̃ · W = 0` from Proposition 5.4 this gives that the new velocity is divergence free
(Lemma 5.8); `Euler.Torus.Hierarchy.PhysicalGraph` applies it to the profiles of the expansion.
The proof takes the trace of the derivative given by `hasFDerivAt_transportedProfile`. -/
theorem divergence_transportedHierarchy {t : ℝ} {x k : Vec3} {A : Velocity}
    {W : ℝ → Vec3 → ℝ → Vec3} {Ax Wa : Vec3 →L[ℝ] Vec3} {Ws : Vec3}
    (hA : HasFDerivAt (A t) Ax x)
    (hW : HasFDerivAt (fun q : Vec3 × ℝ => W t q.1 q.2)
      (Wa.coprod (toSpanSingleton ℝ Ws)) (A t x, ⟪k, A t x⟫_ℝ)) :
    divergence (transportedProfile A k W t) x =
      LinearMap.trace ℝ Vec3 (Wa.comp Ax).toLinearMap + ⟪Ax.adjoint k, Ws⟫_ℝ := by
  rw [divergence_eq_trace_fderiv, (hasFDerivAt_transportedProfile hA hW).fderiv]
  change LinearMap.trace ℝ Vec3 ((Wa.comp Ax).toLinearMap +
    (innerSL ℝ (Ax.adjoint k)).toLinearMap.smulRight Ws) = _
  rw [map_add, LinearMap.trace_smulRight]
  rfl

end TorusEuler
