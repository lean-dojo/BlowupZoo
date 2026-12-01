/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Evolution.Semigroup.Duhamel.AncientWeighted

/-!
# A decoded ancient path tends to zero at `-∞`

## Motivation

A path `u` on `(-∞, a]` in the backwards weight `β > 0` decodes to `U(s) = e^{βs} u(s)`. Does
`U(s)` tend to zero as `s → -∞`? The fixed points of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 18) are such paths: their space `X` has the norm
`sup_{τ ≤ 0} R^{(p-3)/(2p)} e^{-δτ} ‖U(·, τ)‖_{H³}`.

## The idea

`‖U(s)‖ ≤ ‖u‖ e^{βs}` (`norm_ancientLift_le`), and `e^{βs} → 0`.

## Main results

* `tendsto_norm_ancientLift_atBot` (**all** `β > 0`, all bounded continuous paths on
  `(-∞, a]`): `‖U(s)‖ → 0` as `s → -∞`.

## Relations

Uses `norm_ancientLift_le`. Used by `NavierStokes.Nonuniqueness.Exact.Leray.ExistingRoute`
(`not_isProdiSerrin_physicalVelocity`) and `NavierStokes.Nonuniqueness.Exact.Leray.Family`
(`IsLocalization.not_isProdiSerrin_velocity`) for the lower bound of the mixed norms of (1.3).

## What stays open

Nothing in this file.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace PDE.Analysis.Evolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A decoded ancient path tends to zero at `-∞`**: for a weight `β > 0` and a bounded
continuous path `u` on `(-∞, a]`, `‖e^{βs} u(s)‖ → 0` as `s → -∞`. -/
theorem tendsto_norm_ancientLift_atBot {β : ℝ} (hβ : 0 < β) {a : ℝ} (u : Iic a →ᵇ F) :
    Tendsto (fun s ↦ ‖ancientLift β u s‖) atBot (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_ancientLift_le β u) ?_
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hβ)).const_mul ‖u‖

end PDE.Analysis.Evolution
