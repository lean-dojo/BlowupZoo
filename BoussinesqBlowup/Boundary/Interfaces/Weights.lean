/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Common.Euclidean
public import BoussinesqBlowup.Boundary.Interfaces.Parameters
public import BoussinesqBlowup.Boundary.Analysis.AnisotropicWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weights of the energy estimates

## Motivation

With which weights are the perturbation, the velocity and the Poisson error measured? The
energy and every hypothesis on tables are stated with them (question `bb-assumed`).

## The idea

These are the weights of Chen and Hou, Part I, Appendix C.1, as functions on `ℝ^2` with the
Euclidean norm. Each is a sum of powers of `|x|`, some of them times `|x₁|^(-1/2)`, with the
coefficients and exponents of `Interfaces/Parameters.lean`. Powers are real powers; Mathlib
extends `t ^ a` by `0 ^ a = 0` for `a ≠ 0`, so the singular weights are meaningful only off the
axes, and every norm built from them is taken over the open quadrant (`Interfaces/Norms.lean`).

* Hölder estimates: `holderWeight i` (`ψ_i`, (C.1a)) and `holderGap i` (`g_i`, (C.1b)).
* Decaying and growing weighted sup norms: `decayWeight i` (`φ_i`, (C.3)), `growWeight i`
  (`φ_{g,i}`, (C.4)), `axisWeight` (`φ₄ = ψ₁ |x₁|^(-1/2)`, (5.25)) and `functionalWeight`
  (`φ_{M,1} = max(φ₁, τ₂ μ₄ φ_{g,1})`, (5.65)).
* Nonlocal terms and the Poisson error: `ellipticWeight` (`φ_elli`), `velocityHolderWeight`
  (`ψ_u`, with the exponent `-5/2` of Part I (C.2) and of Part II (A.1)) and
  `velocityWeight` (`ρ₁₀ = ρ₀₁`), from (C.2). The weights `ρ_{ij}` with `i + j = 2` equal
  `ψ₁ = holderWeight 0`.
* `nearCutoff ν₁ ν₂`: the cutoff `κ(·; ν₁, ν₂)` of (C.6), and `odeCutoff`: the cutoff `χ_ode`
  of the functionals `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)` of `E₄`.

The cutoff `χ_e` of Part I (C.6) is `Real.smoothTransition` of Mathlib: both equal
`(1 + exp(1/x + 1/(x - 1)))⁻¹` on `(0, 1)`, `0` for `x ≤ 0` and `1` for `x ≥ 1`.

`odeCutoff` is `χ_ode = 1 - (1 - χ_e((x - ν₃₁)/ν₃₁)) (1 - χ_e((y - ν₃₂)/ν₃₂))` as the version
of 9 December 2026 of Part I displays it in (5.71) and (C.9d), which on the quadrant vanishes on
`[0, 80] × [0, 1200]` and equals `1` outside `[0, 160] × [0, 2400]`: the text requires `χ_ode` to
be supported away from the origin and `(1 - χ_ode) f_*` to be supported near it.

## Main results

* `holderWeight`, `holderGap`: the Hölder weights `ψ_i` and the gap weights `g_i` (definitions).
* `decayWeight`, `growWeight`, `axisWeight`: the weights `φ_i`, `φ_{g,i}` and `φ₄` of the sup
  norms (definitions).
* `functionalWeight`: the weight `φ_{M,1}` of the bounds of the velocity functionals
  (definition).
* `ellipticWeight`, `velocityHolderWeight`, `velocityWeight`: the weights `φ_elli`, `ψ_u` and
  `ρ₁₀` of the Poisson error and of the velocity remainder (definitions).
* `nearCutoff`, `odeCutoff`: the cutoffs `κ(·; ν₁, ν₂)` and `χ_ode` (definitions).
* `energyThreshold_pos`, `energyThreshold_nonneg`, `holderScale_pos`, `holderScale_nonneg`: the
  signs of `E_*` and of the Hölder scales `μ_{h,j}`.

## Relations

The coefficients and exponents are from `Interfaces/Parameters.lean`; the gap weight is the
family `anisotropicWeight` of `Analysis/AnisotropicWeight.lean` with the parameters of (C.1b).

`Interfaces/Energy.lean` builds the energies from these weights. `Analysis/EnergyControl.lean`,
`Analysis/HolderGap.lean` and `Analysis/EnergyBootstrap.lean` prove their positivity,
`Analysis/WeightPowerBounds.lean` their size as powers, and `Stability/FarFieldWeights.lean`
their behaviour far from the origin. Almost every module of the library uses them.

## What stays open

This module has definitions and four sign lemmas.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The Hölder weight `ψ_i` of Part I (C.1a) and (5.9): `ψ₁ = |x|⁻² + 0.5 |x|^(-1/2) +
0.2 |x|^(-1/6)` and `ψ₂ = ψ₃ = 0.46 |x|^(-5/2) + 0.245 |x|⁻¹ + 0.3 |x|^(-1/2) + 0.112 |x|^(1/6)`. -/
def holderWeight (i : Fin 3) (x : ℝ^2) : ℝ :=
  ∑ k : Fin 4, (holderWeightCoeff i k : ℝ) * ‖x‖ ^ (holderWeightExponent i k : ℝ)

/-- The Hölder gap weight `g_i(h) = g_{i0}(h) / g_{i0}(1, 0)` of Part I (C.1b), with
`g_{i0}(h) = (√(|h₁| + q_{i1} |h₂|) + q_{i3} √(|h₂| + q_{i2} |h₁|))⁻¹`: the anisotropic weight
with the parameters `holderGapCoeff i`. It is `-1/2`-homogeneous, `g_i(h₁, 0) = |h₁|^(-1/2)`, and
`g₃ = g₂`. The value at `h = 0` is the junk value `0`; the seminorms take it on the diagonal
too, where the difference quotient is `0` and adds nothing. -/
def holderGap (i : Fin 3) : ℝ^2 → ℝ :=
  anisotropicWeight fun j ↦ (holderGapCoeff i j : ℝ)

/-- The decaying weight `φ_i` of Part I (C.3):
`φ₁ = |x₁|^(-1/2) (|x|^(-2.4) + 0.6 |x|^(-1/2)) + 0.3 |x|^(-1/6)` and, for `i = 2, 3`,
`φ_i = |x₁|^(-1/2) (p₁ |x|^(-5/2) + p₂ |x|^(-3/2) + p₃ |x|^(-1/6)) + p₄ |x|^(-1/4) + p₅ |x|^(1/7)`
with `p = p₅` and `p = p₆` respectively. -/
def decayWeight (i : Fin 3) (x : ℝ^2) : ℝ :=
  |x 0| ^ (-(1 / 2) : ℝ) *
      ∑ k : Fin 3, (decayCoeff i (Fin.castLE (by norm_num) k) : ℝ) *
        ‖x‖ ^ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) +
    ∑ k : Fin 2, (decayCoeff i (Fin.natAdd 3 k) : ℝ) *
      ‖x‖ ^ (decayExponent i (Fin.natAdd 3 k) : ℝ)

/-- The growing weight `φ_{g,i}` of Part I (C.4): `φ_{g,1} = φ₁ + |x|^(1/16)`,
`φ_{g,2} = φ₂ + 0.07 |x|^(1/4) + 0.002 |x|^(α_{g,n})` and
`φ_{g,3} = φ₃ + 0.154 |x|^(1/4) + p₉₂ |x|^(α_{g,n})`, `α_{g,n} = 1/3 + 10⁻⁸`. -/
def growWeight (i : Fin 3) (x : ℝ^2) : ℝ :=
  decayWeight i x +
    ∑ k : Fin 2, (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ)

/-- The weight `φ_{M,1} = max(φ₁, τ₂ μ₄ φ_{g,1})` of the pointwise control of the vorticity by the
energy `E₃`, Part I (5.65): `|ω₁| ≤ φ_{M,1}⁻¹ E₃` on the quadrant. -/
def functionalWeight (x : ℝ^2) : ℝ :=
  max (decayWeight 0 x) (growScale 0 * growWeight 0 x)

/-- The weight `φ₄ = ψ₁ |x₁|^(-1/2)` of the axis term `τ₁⁻¹ √2 ‖ω₁ φ₄‖` of `E₁`, Part I
(5.25). -/
def axisWeight (x : ℝ^2) : ℝ :=
  holderWeight 0 x * |x 0| ^ (-(1 / 2) : ℝ)

/-- The weight `φ_elli = |x₁|^(-1/2) (|x|⁻² + 0.6 |x|^(-1/2)) + 0.3 |x|^(-1/6)` of the Poisson
error and of the localized velocity estimates, Part I (C.2) and Part II (A.2). -/
def ellipticWeight (x : ℝ^2) : ℝ :=
  |x 0| ^ (-(1 / 2) : ℝ) * (‖x‖ ^ (-2 : ℝ) + 6 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ)) +
    3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ)

/-- The weight `ψ_u = |x|^(-5/2) + 0.2 |x|^(-7/6)` of the Hölder estimate of the velocity
remainder, Part I (C.2) and Part II (A.1). -/
def velocityHolderWeight (x : ℝ^2) : ℝ :=
  ‖x‖ ^ (-(5 / 2) : ℝ) + 2 / 10 * ‖x‖ ^ (-(7 / 6) : ℝ)

/-- The weight `ρ₁₀ = ρ₀₁ = |x|⁻³ + |x|^(-7/6)` of the sup estimate of the velocity remainder,
Part I (C.2). The weights `ρ_{ij}` with `i + j = 2` of the velocity gradient equal `ψ₁`. -/
def velocityWeight (x : ℝ^2) : ℝ :=
  ‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ)

/-- The one-dimensional cutoff `κ(t; ν₁, ν₂) = κ₁(t/ν₁) (1 - χ_e(t/ν₂))`, `κ₁(t) = 1/(1 + t⁴)`,
of Part I (C.6), evaluated at `|t|`, the even extension from `t ≥ 0`: read literally for `t < 0`,
(C.6) gives `κ₁(t/ν₁)`, not zero for `t ≤ -ν₂`. It is `1 + O(t⁴)` at `0`, zero for `|t| ≥ ν₂`. -/
def nearCutoff (ν₁ ν₂ t : ℝ) : ℝ :=
  (1 + (|t| / ν₁) ^ 4)⁻¹ * (1 - Real.smoothTransition (|t| / ν₂))

/-- The cutoff `χ_ode` of Part I (5.71) and (C.9d):
`1 - (1 - χ_e((x₁ - 80)/80)) (1 - χ_e((x₂ - 1200)/1200))`; on the quadrant it is zero on
`[0, 80] × [0, 1200]` and one outside `[0, 160] × [0, 2400]`. -/
def odeCutoff (x : ℝ^2) : ℝ :=
  1 - (1 - Real.smoothTransition ((x 0 - odeCutoffScale 0) / odeCutoffScale 0)) *
    (1 - Real.smoothTransition ((x 1 - odeCutoffScale 1) / odeCutoffScale 1))

/-! ### The signs of the parameters -/

/-- The bootstrap threshold `E_*` is positive. Proof: evaluation of the rational number. -/
theorem energyThreshold_pos : (0 : ℝ) < energyThreshold := by
  norm_num [energyThreshold]

/-- The bootstrap threshold `E_*` is nonnegative. Proof: `energyThreshold_pos`. -/
theorem energyThreshold_nonneg : (0 : ℝ) ≤ energyThreshold :=
  energyThreshold_pos.le

/-- The Hölder scales `μ_{h,j}` are positive. Proof: by cases, evaluation of the rational
numbers. -/
theorem holderScale_pos (j : Fin 3) : (0 : ℝ) < holderScale j := by
  fin_cases j <;> norm_num [holderScale]

/-- The Hölder scales `μ_{h,j}` are nonnegative. Proof: `holderScale_pos`. -/
theorem holderScale_nonneg (j : Fin 3) : (0 : ℝ) ≤ holderScale j :=
  (holderScale_pos j).le

end Boussinesq.BoundaryBlowup
