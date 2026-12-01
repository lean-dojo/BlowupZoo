/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.WeightedForcing
public import PDE.Hyperbolic.Transport.Bootstrap
import BoussinesqBlowup.Boundary.Analysis.HolderGapRate

/-!
# The weighted components along the characteristics

## Motivation

Lemma A.2 compares along characteristics. How does the weighted equation of a component of the
energy, written with derivatives in space and time, become an equation along the characteristics
of the transport field? This module proves the passage for the one-point components (step 3 of
the outline, the energy; question `bb-steps`).

## The idea

Lemma A.2 of Chen and Hou, Part I, needs every component of `E₄` in characteristic form
(`PDE.Hyperbolic.Transport.SolvesAlongPaths`). For a one-point component `W₁ᵢ ρ` with a
time-independent weight `ρ` (the decaying weights `φᵢ`, the axis weight `φ₄`, the growing weights
`φ_{g,i}`), the weighted modified equation (5.104)-(5.106)
`∂_t (W₁ᵢ ρ) + (c̄_l x + ū^N + U)·∇(W₁ᵢ ρ) = d^num_{i,L}(ρ) W₁ᵢ ρ + Fᵢ(ρ)`
(`FrozenProfile.hasDerivWithinAt_mul_weight`, with right time derivatives) turns into the
characteristic form with the damping `-d^num_{i,L}(ρ)` and the forcing `Fᵢ(ρ)`
(`FrozenProfile.weightedForcing`) along the characteristics of the transport `c̄_l x + ū^N + U`
(`FrozenProfile.modifiedTransport`), once the component has a joint derivative in space and right
time derivative and the transport is a Lipschitz field tangent to the faces of the quadrant.

The mechanism is the chain rule: along a characteristic the derivative of the component is its
joint derivative applied to the direction `(c̄_l x + ū^N + U, 1)`, and the equation says what
that is.

## Main results

* `FrozenProfile.weightedDerivative_apply`: the joint derivative applied to `(c̄_l x + ū^N + U, 1)`
  is `d^num_{i,L}(ρ) W₁ᵢ ρ + Fᵢ(ρ)` (all histories with the weighted equation at the point).
* `FrozenProfile.solvesAlongPaths_weighted`: the characteristic form on the open quadrant, the
  hypothesis on the equations of Lemma A.2 for the one-point components (all histories with a
  tangent Lipschitz transport field, a jointly regular component and the weighted equation with
  right time derivatives).

## Relations

The weighted forcing, the transport field and the weighted equation are from
`Stability/WeightedForcing.lean`. The passage from a tangent Lipschitz field to the
characteristic form is `PDE.Hyperbolic.Transport.IsTangentLipschitzField.solvesAlongPaths` of
PDEAtlas.

`SplitHistory.IsSplit.solvesAlongPaths_weighted` (`Stability/TransportComponents.lean`) applies
`FrozenProfile.solvesAlongPaths_weighted` along a split. The two-point components are treated in
`Stability/HolderEstimate.lean`.

## What stays open

The regularity of the component, the Lipschitz bound and the tangency of the transport field,
and the weighted equation are hypotheses here; along a split they are proved in
`Stability/SolutionTransport.lean`, `Stability/SplitEvolution.lean` and
`Stability/TransportComponents.lean`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.104)-(5.106) and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Hyperbolic.Transport
open PDE (advectiveDerivative)
open scoped NNReal

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile) (A : VelocityApproximation)

/-- **The weighted equation in differential form.** Let the one-point component
`(x, τ) ↦ W₁ᵢ(τ, x) ρ(x)` have the derivative `L` within `ℝ²₊₊ × [t, ∞)` at `(p, t)`, `p` in the
open quadrant, and let its time slice at `p` have the right derivative of the weighted modified
equation (5.104)-(5.106). Then
`L (c̄_l p + ū^N(p) + U(p), 1) = d^num_{i,L}(ρ)(p) W₁ᵢ(t, p) ρ(p) + Fᵢ(ρ)(p)`. Proof: `L(0, 1)`
is the right time derivative and `L(v, 0)` is the spatial derivative along `v`; the transport
terms cancel. -/
theorem weightedDerivative_apply {W₁ : ℝ → PerturbationState} {W W₂ R : PerturbationState}
    {ψ₁ ψ ρ : ℝ^2 → ℝ} {i : Fin 3} {p : ℝ^2} {t : ℝ} {L : ℝ^2 × ℝ →L[ℝ] ℝ}
    (hp : p ∈ quadrant)
    (hf : HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (W₁ q.2).component i q.1 * ρ q.1) L
      (quadrant ×ˢ Ici t) (p, t))
    (ht : HasDerivWithinAt (fun τ ↦ (W₁ τ).component i p * ρ p)
      (-advectiveDerivative (P.modifiedTransport ψ) (fun y ↦ (W₁ t).component i y * ρ y) p +
        P.dampingCoefficient i ρ p * ((W₁ t).component i p * ρ p) +
        P.weightedForcing A (W₁ t) W W₂ R ψ₁ ψ ρ i p) (Ici t) t) :
    L (P.modifiedTransport ψ p, 1) =
      P.dampingCoefficient i ρ p * ((W₁ t).component i p * ρ p) +
        P.weightedForcing A (W₁ t) W W₂ R ψ₁ ψ ρ i p := by
  have hq : IsOpen quadrant :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  -- the time slice
  have hτ : HasDerivWithinAt (fun τ ↦ (W₁ τ).component i p * ρ p) (L (0, 1)) (Ici t) t := by
    have hg : HasDerivWithinAt (fun τ : ℝ ↦ (p, τ)) ((0 : ℝ^2), (1 : ℝ)) (Ici t) t :=
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    exact hf.comp_hasDerivWithinAt t hg fun τ hτ ↦ ⟨hp, hτ⟩
  have h01 : L (0, 1) =
      -advectiveDerivative (P.modifiedTransport ψ) (fun y ↦ (W₁ t).component i y * ρ y) p +
        P.dampingCoefficient i ρ p * ((W₁ t).component i p * ρ p) +
        P.weightedForcing A (W₁ t) W W₂ R ψ₁ ψ ρ i p :=
    (uniqueDiffWithinAt_Ici t).eq_deriv _ hτ ht
  -- the space slice
  have hx : HasFDerivAt (fun y ↦ (W₁ t).component i y * ρ y)
      (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) p := by
    have hg : HasFDerivAt (fun y : ℝ^2 ↦ (y, t)) ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
    have hmaps : MapsTo (fun y : ℝ^2 ↦ (y, t)) quadrant (quadrant ×ˢ Ici t) :=
      fun y hy ↦ ⟨hy, mem_Ici.2 le_rfl⟩
    have h := hf.comp p hg.hasFDerivWithinAt hmaps
    exact h.hasFDerivAt (hq.mem_nhds hp)
  have hv0 : L (P.modifiedTransport ψ p, 0) =
      advectiveDerivative (P.modifiedTransport ψ) (fun y ↦ (W₁ t).component i y * ρ y) p := by
    rw [advectiveDerivative, hx.fderiv]
    simp
  have hsplit : ((P.modifiedTransport ψ p, (1 : ℝ)) : ℝ^2 × ℝ) =
      (P.modifiedTransport ψ p, 0) + (0, 1) := by
    ext <;> simp
  rw [hsplit, map_add, hv0, h01]
  ring

/-- **The one-point components along the characteristics.** Let the transport
`c̄_l x + ū^N + U(t)` be a Lipschitz field on the closed quadrant tangent to its faces on
`[0, T]`, and let the one-point component `W₁ᵢ ρ` be continuous on `ℝ²₊₊ × [0, T]`, have a joint
derivative within `ℝ²₊₊ × [t, ∞)` at every `(p, t)` with `t ∈ [0, T)`, and satisfy the weighted
modified equation (5.104)-(5.106) with right time derivatives there. Then `W₁ᵢ ρ` solves
`∂_t f + (c̄_l x + ū^N + U)·∇f = -a f + B` along the characteristics in the open quadrant, with the
damping `a = -d^num_{i,L}(ρ)` and the forcing `B = Fᵢ(ρ)` of the bootstrap of Lemma A.2. Proof:
the characteristic form of a tangent Lipschitz field, with `weightedDerivative_apply` for the
derivative along the field. -/
theorem solvesAlongPaths_weighted {W₁ W W₂ R : ℝ → PerturbationState}
    {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {ρ : ℝ^2 → ℝ} {i : Fin 3} {T : ℝ} {K : ℝ≥0}
    (hv : IsTangentLipschitzField univ (fun t ↦ P.modifiedTransport (ψ t)) 0 T K)
    (hcont : ContinuousOn (fun q : ℝ^2 × ℝ ↦ (W₁ q.2).component i q.1 * ρ q.1)
      (quadrant ×ˢ Icc 0 T))
    {f' : ℝ^2 → ℝ → ℝ^2 × ℝ →L[ℝ] ℝ}
    (hf : ∀ t ∈ Ico 0 T, ∀ p ∈ quadrant,
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (W₁ q.2).component i q.1 * ρ q.1) (f' p t)
        (quadrant ×ˢ Ici t) (p, t))
    (ht : ∀ t ∈ Ico 0 T, ∀ p ∈ quadrant, HasDerivWithinAt (fun τ ↦ (W₁ τ).component i p * ρ p)
      (-advectiveDerivative (P.modifiedTransport (ψ t)) (fun y ↦ (W₁ t).component i y * ρ y) p +
        P.dampingCoefficient i ρ p * ((W₁ t).component i p * ρ p) +
        P.weightedForcing A (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) ρ i p) (Ici t) t) :
    SolvesAlongPaths quadrant (fun p _ ↦ -P.dampingCoefficient i ρ p)
      (fun p t ↦ P.weightedForcing A (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) ρ i p)
      (fun p t ↦ (W₁ t).component i p * ρ p) 0 T := by
  refine hv.solvesAlongPaths (Or.inl quadrant_eq_openOrthant) hcont hf fun t htT p hp ↦ ?_
  rw [P.weightedDerivative_apply A hp (hf t htT p hp) (ht t htT p hp)]
  ring

end FrozenProfile

end Boussinesq.BoundaryBlowup
