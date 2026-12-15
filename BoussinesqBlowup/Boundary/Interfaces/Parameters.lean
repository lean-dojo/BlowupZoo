/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# Parameters of the stability argument

## Motivation

Which numbers are fixed in the statements: the threshold `E_*`, the couplings of the energy,
and the coefficients and exponents of the weights? (question `bb-assumed`)

## The idea

These are the weights, the energy couplings and the bootstrap threshold of Chen and Hou, Part I,
Appendix C.1, equations (C.1)-(C.5) and (C.9), and equation (5.122). Every parameter is the
decimal number printed in the paper, as a rational number. The footnote to (C.1a) says that the
computations of the authors use the double-precision values of these parameters, which can
differ from the printed values by the machine precision; the definitions here are the printed
decimals, and every hypothesis of the library is stated with them. Parameters of the numerical
profile are not part of this module.

## Main results

* `energyThreshold`: the bootstrap threshold `E_* = 5 · 10⁻⁶` (definition).
* `holderCoupling`, `holderScale`, `growScale`, `scalarScale`, `vorticityStrainScale`: the
  couplings `τ₁`, `μ_h`, `μ_g`, `(μ₅₁, μ₅₂, μ₆, μ₆₂, μ₇, μ₈)` and `μ₅` of (C.5) (definitions).
* `holderWeightCoeff`, `holderWeightExponent`, `holderGapCoeff`, `decayCoeff`, `decayExponent`,
  `growCoeff`, `growWeightExponent`, `growExponent`: the coefficients and exponents of the
  weights (C.1)-(C.4) (definitions).
* `odeCutoffScale`, `nonlinearCutoffScale`, `modeErrorCutoffScale`: the cutoff parameters
  `ν₃₁, ν₃₂`, `(2, 10)` and `(1/3, 3/2)` (definitions).

## Relations

The module uses only Mathlib. `Interfaces/Weights.lean` builds the weights from the
coefficients and exponents, `Interfaces/Energy.lean` the energies from the couplings, and
`Interfaces/Statements.lean` states the theorems with `energyThreshold`. The values enter proofs
through evaluation of the rational numbers, for example in `Analysis/EnergyBootstrap.lean`
(`EnergyComponent.scale_pos`) and `Blowup/EnergyBound.lean` (`exponents_mem`).

## What stays open

This module has definitions only. The values are those of the paper; the theorems of the
library are proved for these values, not for other choices of the weights.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix C.1.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The bootstrap threshold `E_* = 5 · 10⁻⁶` of Part I (5.122) and Theorems 3 and 4. -/
def energyThreshold : ℚ := 5 / 1000000

/-- The coupling `τ₁ = 5` between the weighted sup norms and the Hölder seminorms, Part I
(C.5). It enters the energy `E₁` through `τ₁⁻¹ [ω₁ ψ₁]` and `τ₁⁻¹ √2 ‖ω₁ φ₄‖`. -/
def holderCoupling : ℚ := 5

/-- The Hölder couplings `μ_h = τ₁⁻¹ (1, μ₁, μ₂)` with `μ₁ = 0.668` and `μ₂ = 2 μ₁ = 1.336`,
Part I (C.5) and (5.32). -/
def holderScale : Fin 3 → ℚ :=
  ![1 / 5, 668 / 5000, 1336 / 5000]

/-- The couplings of the growing-weight norms `μ_g = (τ₂ μ₄, τ₂, τ₂)` with `τ₂ = 0.23` and
`μ₄ = 0.065`, Part I (C.5) and (5.59). -/
def growScale : Fin 3 → ℚ :=
  ![23 / 100 * (65 / 1000), 23 / 100, 23 / 100]

/-- The scales of the six scalar functionals of `E₄`, Part I (5.81) and (C.5):
`(μ₅₁, μ₅₂, μ₆, μ₆₂, μ₇, μ₈) = (61.6, 15, 61, 35.88, 9.5, 4.5)`, dividing in turn
`c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)`, `c_ω(η₁)`, `θ_xxy(0)` and `ω_xy(0)`. -/
def scalarScale : Fin 6 → ℚ :=
  ![308 / 5, 15, 61, 3588 / 100, 95 / 10, 45 / 10]

/-- The constant `μ₅ = 76` of the bound `|c_ω(ω₁)| < μ₅ E₄`, Part I (5.82) and (C.5). -/
def vorticityStrainScale : ℚ := 76

/-- The coefficients of the Hölder weights `ψ₁ = |x|⁻² + 0.5 |x|^(-1/2) + 0.2 |x|^(-1/6)` and
`ψ₂ = ψ₃ = 0.46 |x|^(-5/2) + 0.245 |x|⁻¹ + 0.3 |x|^(-1/2) + 0.112 |x|^(1/6)`, Part I (C.1a) and
(5.9). The first row lists the three coefficients of `ψ₁` followed by a zero. -/
def holderWeightCoeff : Fin 3 → Fin 4 → ℚ :=
  ![![1, 1 / 2, 1 / 5, 0],
    ![46 / 100, 245 / 1000, 3 / 10, 112 / 1000],
    ![46 / 100, 245 / 1000, 3 / 10, 112 / 1000]]

/-- The exponents of the four terms of `ψ_i`, matching `holderWeightCoeff`: `(-2, -1/2, -1/6)`
for `ψ₁` (the unused fourth exponent is zero) and `(-5/2, -1, -1/2, 1/6)` for `ψ₂ = ψ₃`. -/
def holderWeightExponent : Fin 3 → Fin 4 → ℚ :=
  ![![-2, -1 / 2, -1 / 6, 0],
    ![-5 / 2, -1, -1 / 2, 1 / 6],
    ![-5 / 2, -1, -1 / 2, 1 / 6]]

/-- The parameters `q_i = (q_{i1}, q_{i2}, q_{i3})` of the Hölder gap weights
`g_{i0}(h) = (√(|h₁| + q_{i1} |h₂|) + q_{i3} √(|h₂| + q_{i2} |h₁|))⁻¹`, Part I (C.1b):
`q₁ = (0.12, 0.01, 0.25)` and `q₂ = q₃ = (0.14, 0.005, 0.27)`. -/
def holderGapCoeff : Fin 3 → Fin 3 → ℚ :=
  ![![12 / 100, 1 / 100, 25 / 100],
    ![14 / 100, 5 / 1000, 27 / 100],
    ![14 / 100, 5 / 1000, 27 / 100]]

/-- The coefficients of the decaying weights, Part I (C.3). Row `i` lists, for `φ_{i+1}`, the
three coefficients inside the factor `|x₁|^(-1/2)` and the two outside it:
`φ₁ = |x₁|^(-1/2) (|x|^(-2.4) + 0.6 |x|^(-1/2)) + 0.3 |x|^(-1/6)` (third inner and second outer
coefficient zero), `φ₂` with `p₅ = (0.42, 0.144, 0.198, 0.172, 0.0383) μ₀`, `μ₀ = 0.917`, and
`φ₃` with `p₆ = (2.5 p₅₁, 2 p₅₂, 3.8 p₅₃, 1.71 p₅₄, 2.39 p₅₅)`. -/
def decayCoeff : Fin 3 → Fin 5 → ℚ :=
  ![![1, 6 / 10, 0, 3 / 10, 0],
    ![42 / 100 * (917 / 1000), 144 / 1000 * (917 / 1000), 198 / 1000 * (917 / 1000),
      172 / 1000 * (917 / 1000), 383 / 10000 * (917 / 1000)],
    ![25 / 10 * (42 / 100 * (917 / 1000)), 2 * (144 / 1000 * (917 / 1000)),
      38 / 10 * (198 / 1000 * (917 / 1000)), 171 / 100 * (172 / 1000 * (917 / 1000)),
      239 / 100 * (383 / 10000 * (917 / 1000))]]

/-- The exponents of the five terms of `φ_i`, matching `decayCoeff`: `(-2.4, -1/2)` inside and
`-1/6` outside for `φ₁` (unused exponents zero), and `(-5/2, -3/2, -1/6)` inside and
`(-1/4, 1/7)` outside for `φ₂` and `φ₃`. -/
def decayExponent : Fin 3 → Fin 5 → ℚ :=
  ![![-12 / 5, -1 / 2, 0, -1 / 6, 0],
    ![-5 / 2, -3 / 2, -1 / 6, -1 / 4, 1 / 7],
    ![-5 / 2, -3 / 2, -1 / 6, -1 / 4, 1 / 7]]

/-- The coefficients of the growing parts of the weights, Part I (C.4):
`φ_{g,1} = φ₁ + p₇₁ |x|^(1/16)`, `φ_{g,2} = φ₂ + p₈₁ |x|^(1/4) + p₈₂ |x|^(α_{g,n})` and
`φ_{g,3} = φ₃ + p₉₁ |x|^(1/4) + p₉₂ |x|^(α_{g,n})`, with `p₇₁ = 1`, `p₈₁ = 0.07`, `p₈₂ = 0.002`,
`p₉₁ = 0.154` and `p₉₂ = p₈₂ p₉₁ / p₈₁` exactly. Row `i` lists the two coefficients of
`φ_{g,i+1}`; for `φ_{g,1}` the second is zero. -/
def growCoeff : Fin 3 → Fin 2 → ℚ :=
  ![![1, 0],
    ![7 / 100, 2 / 1000],
    ![154 / 1000, 2 / 1000 * (154 / 1000) / (7 / 100)]]

/-- The last exponent `α_{g,n} = 1/3 + 10⁻⁸` of the growing weights, Part I (C.4). -/
def growExponent : ℚ := 1 / 3 + 1 / 100000000

/-- The exponents of the growing parts, matching `growCoeff`: `1/16` for `φ_{g,1}` (the unused
second exponent is zero) and `(1/4, α_{g,n})` for `φ_{g,2}` and `φ_{g,3}`. -/
def growWeightExponent : Fin 3 → Fin 2 → ℚ :=
  ![![1 / 16, 0],
    ![1 / 4, growExponent],
    ![1 / 4, growExponent]]

/-- The parameters `(ν₃₁, ν₃₂) = (80, 1200)` of the cutoff `χ_ode`, Part I (5.71) and (C.9d). -/
def odeCutoffScale : Fin 2 → ℚ := ![80, 1200]

/-- The parameters `(ν₁, ν₂) = (2, 10)` of the one-dimensional factors of `χ_NF`, Part I (C.9b). -/
def nonlinearCutoffScale : Fin 2 → ℚ := ![2, 10]

/-- The parameters `(1/3, 3/2)` of the one-dimensional factors `κ_* = κ(·; 1/3, 3/2)` of the
cutoff `χ_ε̂ = κ_*(x₁) κ_*(x₂)` of the Poisson errors of the modes, Part I (C.7) and (C.9a). -/
def modeErrorCutoffScale : Fin 2 → ℚ := ![1 / 3, 3 / 2]

end Boussinesq.BoundaryBlowup
