/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Existence
public import EulerBlowup.Boundary.Support

/-!
# The global solution near the truncated profile

## Motivation

What does the closing of the Euler bootstrap deliver, in one statement that both the stability
theorem and the blowup theorem can read? (step 5 of the Euler outline, the interface between the
closing and the two theorems; questions `bb-steps` and `bb-euler`)

## The idea

`IsGlobalWallSolution` collects what the closing of the bootstrap (Part I, Section 6.5) gives for
the normalized rescaling of a solution `Q` of the physical system near the wall
(`IsWallNormalizationSetting`) from rescaled data `(ω₀, θ₀)` at the initial scale `C₀`: the
rescaled times are all of `[0, ∞)`; the dilation rate is `c̄_l`; the total vorticity rate stays
within `100 E_*` of the rate `c̄_ω` of the two-dimensional profile; the rescaled vorticity and
temperature gradient stay within `200 E_*` of the truncated profile on the rescaled domain; and
the supports obey Assumption 1, `C_l (1 + S) < 4⁻⁶`. The stability theorem and the physical
blowup are read off from it.

## Main results

* `IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J` (a structure of ten statements, a definition):
  the global solution of the closing, for a profile `P`, a truncation `(χ, ν)`, rescaled data
  and the normalized rescaling of the physical solution `Q` with particle field `v`, life span
  `Tp` and physical times `J`.

## Relations

The setting `IsWallNormalizationSetting`, the rescaling `wallRescaling` and the rescaled
solution `wallRescaledSolution` are in `Normalization/Rescaling.lean`; the support size
`supportSize` is in `Support.lean`. `exists_isGlobalWallSolution` and
`exists_closing_of_certificates` (`Closing.lean`) produce the structure;
`stability_of_certificates` reads Theorem 5 off it, and `Blowup/Physical.lean` and
`Blowup/FiniteTime.lean` derive the finite-time blowup from it
(`finiteTimeBlowup_of_isGlobalWallSolution`).

## What stays open

Nothing in this module: it has a definition only.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open Boussinesq.HalfPlane (lifeSpan)
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- **The global solution of the closing** for the profile `P`, the truncation `(χ, ν)`, rescaled
data `(ω₀, θ₀)` at the initial scale `C₀` and the normalized rescaling of the physical solution
`Q` with particle field `v`, life span `Tp` and physical times `J`. -/
structure IsGlobalWallSolution (P : FrozenProfile) (χ : ℝ → ℝ) (ν C₀ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ)
    (Q : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (J : Set ℝ) : Prop where
  /-- The setting of the normalized rescaling. -/
  setting : IsWallNormalizationSetting Q v Tp J
  /-- The initial scale is positive. -/
  scale_pos : 0 < C₀
  /-- The rescaled data. -/
  initial : HasInitialData (wallRescaledSolution Q J C₀) ω₀ θ₀
  /-- Every nonnegative time is a rescaled time. -/
  global : ∀ σ, 0 ≤ σ → σ ∈ wallRescaledTimes Q J
  /-- The dilation rate is `c̄_l`. -/
  spatialRate : ∀ σ, 0 ≤ σ → (wallRescaling Q J C₀).spatialRate σ = P.spatialRate
  /-- The vorticity rate stays within `100 E_*` of `c̄_ω`. -/
  vorticityRate : ∀ σ, 0 ≤ σ →
    |(wallRescaling Q J C₀).vorticityRate σ - P.vorticityRate| < 100 * (energyThreshold : ℝ)
  /-- The vorticity stays within `200 E_*` of the truncated profile. -/
  vorticity : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- The horizontal temperature gradient stays within `200 E_*` of the truncated profile. -/
  temperature_x : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (∂[(0 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- The vertical temperature gradient stays within `200 E_*` of the truncated profile. -/
  temperature_y : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (∂[(1 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- Assumption 1: `C_l (1 + S) < 4⁻⁶`. -/
  support : ∀ σ, 0 ≤ σ → (wallRescaling Q J C₀).spatialScale σ *
    (1 + supportSize (wallRescaledSolution Q J C₀) 2 (wallRescaling Q J C₀).spatialScale σ) <
      1 / 4 ^ 6

end Euler.BoundaryBlowup
