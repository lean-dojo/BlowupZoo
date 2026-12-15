/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import BoussinesqBlowup.Boundary.Interfaces.Perturbation
public import BoussinesqBlowup.Boundary.Interfaces.Weights

/-!
# The energies `E₁ ≤ E₂ ≤ E₃ ≤ E₄`

## Motivation

In which energy is the perturbation measured? Theorem 4 assumes `E_in < E_*` on the data and
concludes `E₄(W₁, W) < E_*` at all times for its split, so the meaning of both is the definition
of this module (question `bb-assumed`).

## The idea

The energies of Chen and Hou, Part I, Section 5, are defined as extended reals. All norms are
over the open quadrant `ℝ²₊₊`; `‖·‖` below is `supNormOn quadrant` and `[·]_{g}` is
`HolderSpace.weightedSeminorm g quadrant`. Each energy is the maximum of the previous one and of
a new group of weighted quantities:

* `energy₁ W₁ = max(maxᵢ ‖W₁ᵢ φᵢ‖, τ₁⁻¹ max([ω₁ ψ₁]_{g₁}, √2 ‖ω₁ φ₄‖))`, Part I (5.25).
* `energy₂ W₁ = max(E₁, maxᵢ μ_{h,i} [W₁ᵢ ψᵢ]_{gᵢ})`, Part I (5.32), `μ_h = τ₁⁻¹ (1, μ₁, μ₂)`.
* `energy₃ W₁ = max(E₂, maxᵢ μ_{g,i} ‖W₁ᵢ φ_{g,i}‖)`, Part I (5.59), `μ_g = (τ₂ μ₄, τ₂, τ₂)`.
* `energy₄ W₁ W = max(E₃(W₁), E_{4,0}(W₁, W))`, Part I (5.81), where `E_{4,0}` is the maximum of
  the six scalar quantities `|scalarFunctional W₁ W k| / scalarScale k`:
  `|c_ω(ω₁ χ_ode)|/μ₅₁`, `|c_ω(η₁ χ_ode)|/μ₅₂`, `|c_ω(ω)|/μ₆`, `|c_ω(η₁)|/μ₆₂`,
  `|θ_xxy(0)|/μ₇` and `|ω_xy(0)|/μ₈`. The functionals `c_ω(ω)`, `θ_xxy(0) = η_xy(0)` and
  `ω_xy(0)` are those of the full perturbation `W = W₁ + Ŵ₂`; the others are those of `W₁`.

The strain functionals are Bochner integrals, which vanish for integrands that are not
integrable. So a finite value of these expressions does not by itself show that a state is
admissible; the analysis works on states for which the integrals converge.

The initial energy `E_in` of Part I (5.125) (the hypothesis of Theorem 4) is `energy₄ f f`: with
`W₁ = W = f` the four groups `P₁, …, P₄` of (5.125) are the terms of `energy₄`.

## Main results

* `weightedNorm`, `weightedHolder`: the weighted sup norm `‖f ρ‖` over the quadrant and the
  weighted Hölder seminorm `[f ψᵢ]_{gᵢ}` (definitions).
* `energy₁`, `energy₂`, `energy₃`: the energies of `W₁` (definitions).
* `scalarFunctional`, `scalarEnergy`: the six scalar functionals and the scalar part `E_{4,0}`
  (definitions).
* `energy₄`: the energy of the bootstrap, and with `W₁ = W` the initial energy `E_in`
  (definition).

## Relations

The states `PerturbationState` are defined in `Interfaces/Perturbation.lean`, the weights in
`Interfaces/Weights.lean`, the scales `holderCoupling`, `holderScale`, `growScale`, `scalarScale`
in `Interfaces/Parameters.lean`, and `quadrant`, `supNormOn`, `strainAtOrigin` in
`Interfaces/Norms.lean`.

`Interfaces/Statements.lean` states the stability of Theorems 3 and 4 with `energy₄`. Almost
every module of `Analysis/`, `Stability/` and `Blowup/` uses these definitions; `energy₄_eq_iSup`
(`Analysis/EnergyBootstrap.lean`) writes `energy₄` as the supremum of sixteen components.

## What stays open

This module has definitions only.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

set_option linter.missingDocs true

/-- The weighted sup norm `‖f ρ‖_{L^∞(ℝ²₊₊)}`. -/
def weightedNorm (f ρ : ℝ^2 → ℝ) : ℝ≥0∞ :=
  supNormOn quadrant (fun x ↦ f x * ρ x)

/-- The weighted Hölder seminorm `[f ψ_i]_{C^{1/2}_{g_i}(ℝ²₊₊)}` of Part I (2.82) with the
weight `ψ_i` and the gap weight `g_i`. -/
def weightedHolder (i : Fin 3) (f : ℝ^2 → ℝ) : ℝ≥0∞ :=
  HolderSpace.weightedSeminorm (holderGap i) quadrant (fun x ↦ f x * holderWeight i x)

/-- The energy `E₁(W₁) = max(maxᵢ ‖W₁ᵢ φᵢ‖, τ₁⁻¹ max([ω₁ ψ₁]_{g₁}, √2 ‖ω₁ φ₄‖))` of Part I
(5.25). -/
def energy₁ (W₁ : PerturbationState) : ℝ≥0∞ :=
  max (⨆ i : Fin 3, weightedNorm (W₁.component i) (decayWeight i))
    (ENNReal.ofReal (1 / holderCoupling) *
      max (weightedHolder 0 W₁.omega) (ENNReal.ofReal √2 * weightedNorm W₁.omega axisWeight))

/-- The energy `E₂(W₁) = max(E₁(W₁), maxᵢ μ_{h,i} [W₁ᵢ ψᵢ]_{gᵢ})` of Part I (5.32). -/
def energy₂ (W₁ : PerturbationState) : ℝ≥0∞ :=
  max (energy₁ W₁)
    (⨆ i : Fin 3, ENNReal.ofReal (holderScale i) * weightedHolder i (W₁.component i))

/-- The energy `E₃(W₁) = max(E₂(W₁), maxᵢ μ_{g,i} ‖W₁ᵢ φ_{g,i}‖)` of Part I (5.59). -/
def energy₃ (W₁ : PerturbationState) : ℝ≥0∞ :=
  max (energy₂ W₁)
    (⨆ i : Fin 3, ENNReal.ofReal (growScale i) * weightedNorm (W₁.component i) (growWeight i))

/-- The six scalar functionals of `E₄`, Part I (5.81), in the order of `scalarScale`:
`c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)`, `c_ω(η₁)`, `θ_xxy(0) = η_xy(0)` and `ω_xy(0)`. The
third, fifth and sixth belong to the full perturbation `W`, the others to `W₁`. -/
def scalarFunctional (W₁ W : PerturbationState) : Fin 6 → ℝ :=
  ![strainAtOrigin (fun x ↦ W₁.omega x * odeCutoff x),
    strainAtOrigin (fun x ↦ W₁.eta x * odeCutoff x),
    strainAtOrigin W.omega,
    strainAtOrigin W₁.eta,
    mixedDerivAtOrigin W.eta,
    mixedDerivAtOrigin W.omega]

/-- The scalar part `E_{4,0}(W₁, W) = max_k |scalarFunctional W₁ W k| / scalarScale k` of
Part I (5.81). -/
def scalarEnergy (W₁ W : PerturbationState) : ℝ≥0∞ :=
  ⨆ k : Fin 6, ENNReal.ofReal (|scalarFunctional W₁ W k| / scalarScale k)

/-- The energy `E₄(W₁, W) = max(E₃(W₁), E_{4,0}(W₁, W))` of Part I (5.81). With `W₁ = W = f`
it is the initial energy `E_in(f)` of Part I (5.125). -/
def energy₄ (W₁ W : PerturbationState) : ℝ≥0∞ :=
  max (energy₃ W₁) (scalarEnergy W₁ W)

end Boussinesq.BoundaryBlowup
