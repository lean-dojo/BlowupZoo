/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarForward
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonlinearity.TransportCompact

/-!
# Transport after the free self-similar evolution is compact on `L²`

## Motivation

Let `e^{sL₀}`, `L₀ = Δ + ½(1 + ξ·∇)`, be the free self-similar evolution and `B` a first-order
operator `v ↦ (b·∇) v + c v` whose bounded coefficients vanish at infinity. Is `B e^{sL₀}`
compact on `L²` for every `s > 0`? Hou, Wang and Yang (arXiv:2509.25116v3, p. 17): "For each
`s > 0`, `B e^{sL₀}` is compact on `L²_σ`, by parabolic smoothing, local Rellich compactness, and
decay of these coefficients."

## The idea

The free evolution for the time `s` gains one derivative in the first half of the time and one
more in the second half, so it maps `L²` into `H²` boundedly. From `H²` to `L²` the transport is
compact (`CoefficientsVanishAtInfinity.isCompactOperator_transport_comp_vectorLower`).

## Main results

* `HeatEquation.WholeSpace.vectorSelfsimilarHeatGainKernel_add_left` (**all** dimensions and
  orders): the gain for the time `τ + σ` is the gain for `σ` followed by the free evolution for
  `τ` on the smaller space.
* `HeatEquation.WholeSpace.vectorSelfsimilarHeatGainKernel_eq_vectorLower` (**all**): the gain
  of one derivative for the time `s` is two gains for the time `s/2`, with the second
  derivative forgotten.
* `NavierStokes.Selfsimilar.isCompactOperator_transport_comp_gainKernel` (**all** dimensions,
  all coefficients that vanish at infinity, all `s > 0`): `B e^{sL₀}` is compact on `L²`, before
  the Leray projection.

## Relations

Uses `vectorSelfsimilarHeatGain_add` and `vectorLower_vectorSelfsimilarHeatGainKernel`.
PDEAtlas's `isCompactOperator_profileSemigroup_sub` does not use this statement: it localizes
after the free evolution and takes an adjoint. Used by
`NavierStokes.Nonuniqueness.Exact.isCompactOperator_perturbationFree`.

## What stays open

Nothing in this file.
-/

@[expose] public noncomputable section

open Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev

namespace HeatEquation.WholeSpace

variable {n k : ℕ}

/-- **The gain for the time `τ + σ` is the gain for `σ` followed by the free evolution for
`τ`**, on the space with one more derivative. -/
theorem vectorSelfsimilarHeatGainKernel_add_left {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ)
    (u : VectorH n k) :
    vectorSelfsimilarHeatGainKernel n k (τ + σ) u =
      vectorSelfsimilarHeat n (k + 1) τ.toNNReal (vectorSelfsimilarHeatGainKernel n k σ u) := by
  have hτσ : 0 < τ + σ := by linarith
  rw [vectorSelfsimilarHeatGainKernel_eq_toNNReal hτσ,
    vectorSelfsimilarHeatGainKernel_eq_toNNReal hσ, ← vectorSelfsimilarHeatGain_add]
  rw [vectorSelfsimilarHeatGain_congr (Real.toNNReal_add hτ hσ.le)]

/-- **Two gains in two halves of the time.** For `s > 0`, the free evolution for the time `s`
as a map from order `k` to order `k + 1` is the gain from `k` to `k + 1` for the time `s/2`,
then the gain from `k + 1` to `k + 2` for the time `s/2`, with the last derivative forgotten.
So it factors through the space of order `k + 2`. -/
theorem vectorSelfsimilarHeatGainKernel_eq_vectorLower {s : ℝ} (hs : 0 < s) (u : VectorH n k) :
    vectorSelfsimilarHeatGainKernel n k s u =
      vectorLower n (k + 1) (vectorSelfsimilarHeatGainKernel n (k + 1) (s / 2)
        (vectorSelfsimilarHeatGainKernel n k (s / 2) u)) := by
  have h2 : 0 < s / 2 := by positivity
  rw [vectorLower_vectorSelfsimilarHeatGainKernel h2,
    ← vectorSelfsimilarHeatGainKernel_add_left h2.le h2, add_halves]

end HeatEquation.WholeSpace

namespace NavierStokes.Selfsimilar

open HeatEquation.WholeSpace NavierStokes.BoundedTransport

variable {n : ℕ}

/-- **`B e^{sL₀}` is compact on `L²`** (before the Leray projection): for bounded coefficients
`b`, `c` that vanish at infinity and every `s > 0`, the transport `v ↦ (b·∇) v + c v` after the
free self-similar evolution for the time `s` is a compact operator on vector `L²`. The evolution
maps `L²` into `H²`, and the transport is compact from `H²` to `L²`. -/
theorem isCompactOperator_transport_comp_gainKernel {b : Fin n → DerivLp n ∞ Set.univ}
    {c : Fin n → Fin n → DerivLp n ∞ Set.univ} (h : CoefficientsVanishAtInfinity b c) {s : ℝ}
    (hs : 0 < s) :
    IsCompactOperator ((transport b c).comp (vectorSelfsimilarHeatGainKernel n 0 s)) := by
  have heq : (transport b c).comp (vectorSelfsimilarHeatGainKernel n 0 s) =
      ((transport b c).comp (vectorLower n 1)).comp
        ((vectorSelfsimilarHeatGainKernel n 1 (s / 2)).comp
          (vectorSelfsimilarHeatGainKernel n 0 (s / 2))) :=
    ContinuousLinearMap.ext fun u ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      rw [vectorSelfsimilarHeatGainKernel_eq_vectorLower hs]
  rw [heq]
  exact h.isCompactOperator_transport_comp_vectorLower.comp_clm
    ((vectorSelfsimilarHeatGainKernel n 1 (s / 2)).comp
      (vectorSelfsimilarHeatGainKernel n 0 (s / 2)))

end NavierStokes.Selfsimilar
