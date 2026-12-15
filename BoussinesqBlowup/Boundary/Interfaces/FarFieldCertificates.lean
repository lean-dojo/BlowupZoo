/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.DecayingWeightLinks
public import BoussinesqBlowup.Boundary.Interfaces.GrowingWeightLinks

/-!
# The far-field certificates of the pointwise stability conditions

## Motivation

The cells of the mesh cover a bounded box. What is assumed beyond it, so that the pointwise
stability conditions hold on the whole quadrant? (question `bb-assumed`)

## The idea

The pointwise stability conditions (D.4), (D.6) and (D.10) of Chen and Hou, Part I, Appendix D.1,
are stated on the whole open quadrant, and their tables must dominate the bounds (D.2)-(D.3),
(D.5), (D.7)-(D.9) at every point (`DecayingWeightLinks`, `GrowingWeightLinks`). The cells of the
mesh of the profile cover only the box `[0, y_{N-1}]²`, with `y_{N-1} > 10^{15}`. Outside it,
Supplementary material I, Section 8.6, uses the asymptotics of the weights, the profile and the
velocity. This module states what that far-field argument needs as a finite list of numbers and
of inequalities between them.

The weights are sums of powers, so far from the origin their logarithmic derivatives are bounded
by constants (the slopes) and the damping of a weight is controlled by its largest degree `d`:
`FrozenProfile.limitDamping i d = c̄_l d + cᵢ c̄_ω^N`, `c = (1, 2, 2)`, the damping `d_{i,M}` of
Supplement I (8.64). The ratios of the weights are bounded by constants beyond the radius
`2^{45}`. The profile velocity has angular bounds; residuals enter at the observation.
At each exterior point the test adds local and nonlocal forcing, transport and stretching.
Its upper damping is bounded below independently of the angle. The strict margin thus gives a
uniform allowance for the whole cost, not a sum of separate suprema.

## Main results

* `boxRegion`, `farRegion`: the points of the quadrant in the box `[0, Y]²` and outside it
  (definitions).
* `FrozenProfile.limitDamping`, and the degrees and slope bounds of the weights of `E₄`:
  `decayDegree`, `growDegree`, `axisDegree`, `holderDegree`, `decaySlope`, `axisSlope`,
  `holderSlope` (definitions).
* `decayRatioBound`, `axisRatioBound`, `growRatioBound`: the constants that bound the ratios of
  the weights in the far field (definitions).
* `FarFieldBudget`: bounds on the far region of the profile velocity (`|ū^N₁/x₁|`, `|v̄^N|/|x|`,
  `|ū^N_x|`, `|v̄^N_x|`, `|ū^N_y|`) (definition).
* `FarFieldBudget.decayDamping`, `FarFieldBudget.angularLinear`, `ResidualBudget.nonlinearDecay`:
  prices at the observation. `FrozenProfile.exteriorAllowance` bounds the total unscaled cost.
* `FrozenProfile.strainBound`: the bound `μ₆ E_* + |u_x(ε̄)(0)|` of `|U_x(0)|` (definition).
* `FarFieldBudget.IsVelocityBound`: the five bounds of the profile velocity on `farRegion Y`
  (definition; proved from the stored bounds of the numerical stream in
  `Stability/FarFieldGlue.lean`).
* `FarFieldCertificates`: the bounds hold on `farRegion Y`, `Y ≥ 2^{45}`, `c̄_l ≥ 0`, and the
  far-field stability conditions hold with margin `λ E_*` (definition; fields `radius`,
  `spatialRate_nonneg`, `decay`, `axis`, `grow`).

## Relations

The bound formulas and `ForcingBudget.remainderBound` are from `Interfaces/ForcingBounds.lean`,
`Interfaces/DecayingWeightLinks.lean` and `Interfaces/GrowingWeightLinks.lean`; the residual
tables `ResidualBudget` are from `Interfaces/Certificates.lean`.

`Interfaces/Bundle.lean` has `FarFieldCertificates` as the field `NumericalBounds.farField`.
`Stability/FarFieldInequalities.lean` proves (D.4), (D.6) and (D.10) on `farRegion Y` for the
bound formulas themselves (`FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le`,
`FarFieldCertificates.grow_le`), with the properties of the weights of
`Stability/FarFieldWeights.lean`, and `Stability/FarFieldGlue.lean` puts the conditions of the
whole quadrant together from the box and the far field (`inequalityCertificates_glue`).
`Interfaces/BoxCertificates.lean` uses the far-field values in the glued tables.

## What stays open

`FarFieldCertificates` is a hypothesis: no field is proved here for a profile. The paper prints
no values for the far-field numbers. The threshold `2^{45}` belongs to the formalization; the
paper works beyond the last knot of the mesh.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, (D.2)-(D.11), and
  Supplementary material I, (8.4) and Section 8.6.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Regions -/

/-- The points of the open quadrant in the box `[0, Y]²`. -/
def boxRegion (Y : ℝ) : Set (ℝ^2) :=
  {x | x ∈ quadrant ∧ x 0 ≤ Y ∧ x 1 ≤ Y}

/-- The points of the open quadrant outside the box `[0, Y]²`: `|x|_∞ > Y`. -/
def farRegion (Y : ℝ) : Set (ℝ^2) :=
  {x | x ∈ quadrant ∧ (Y < x 0 ∨ Y < x 1)}

/-! ### Degrees and slopes of the weights -/

/-- The damping `d_{i,M} = c̄_l d + cᵢ c̄_ω^N`, `c = (1, 2, 2)`, of a weight of largest degree `d`
in the `i`-th equation, Supplement I (8.64). For `c̄_l ≥ 0` it bounds the main part of
`d^num_{i,L}` at every point (Euler's identity,
`FrozenProfile.dampingCoefficient_le_of_axialPowerSum`); along a fixed ray off the axis on which
the top term dominates, it is the limit at infinity. -/
def FrozenProfile.limitDamping (P : FrozenProfile) (i : Fin 3) (d : ℝ) : ℝ :=
  P.spatialRate * d + ![1, 2, 2] i * P.numericalVorticityRate

/-- The largest degrees `(-1/6, 1/7, 1/7)` of the decaying weights `φᵢ` of (C.3). -/
def decayDegree : Fin 3 → ℝ :=
  ![-(1 / 6), 1 / 7, 1 / 7]

/-- The largest degrees `(1/16, α_{g,n}, α_{g,n})` of the growing weights `φ_{g,i}` of (C.4). -/
def growDegree : Fin 3 → ℝ :=
  ![1 / 16, growExponent, growExponent]

/-- The largest degree `-2/3` of the axis weight `φ₄ = ψ₁ |x₁|^{-1/2}`. -/
def axisDegree : ℝ :=
  -(2 / 3)

/-- The largest degrees `(-1/6, 1/6, 1/6)` of the Hölder weights `ψᵢ` of (C.1a). -/
def holderDegree : Fin 3 → ℝ :=
  ![-(1 / 6), 1 / 6, 1 / 6]

/-- Bounds `M₁ ≥ |x₁ ∂₁ φ/φ|` and `M₂ ≥ |x| |∂₂ φ|/φ` for the decaying weights `φᵢ`, which
also hold for the growing weights `φ_{g,i}`: the largest `|a_k| + |b_k|` and `|b_k|` over the
terms `|x₁|^{a_k} |x|^{b_k}`. -/
def decaySlope : Fin 3 → Fin 2 → ℝ :=
  ![![29 / 10, 12 / 5], ![3, 5 / 2], ![3, 5 / 2]]

/-- Bounds `M₁ ≥ |x₁ ∂₁ φ₄/φ₄|` and `M₂ ≥ |x| |∂₂ φ₄|/φ₄` for the axis weight. -/
def axisSlope : Fin 2 → ℝ :=
  ![5 / 2, 2]

/-- A bound of `|x_j ∂_j ψᵢ/ψᵢ|` and `|x| |∂_j ψᵢ|/ψᵢ` for the radial Hölder weights. -/
def holderSlope : Fin 3 → ℝ :=
  ![2, 5 / 2, 5 / 2]

/-- Bounds of the ratios `φᵢ/φⱼ` that enter the decaying-weight bounds (D.2)-(D.3) in the far
field `|x| ≥ 2^{45}` (row `i`, column `j`; unused entries are zero): `φ₁/φ₂ ≤ 1.2 · 10⁻³`,
`φ₂/φ₃ ≤ 1/1.71`, `φ₃/φ₂ ≤ 3.8`. -/
def decayRatioBound : Fin 3 → Fin 3 → ℝ :=
  ![![1, 12 / 10000, 0], ![0, 1, 100 / 171], ![0, 38 / 10, 1]]

/-- The bound `1.1017` of `φ₄/φ₂` in the far field `|x| ≥ 2^{45}`. -/
def axisRatioBound : ℝ :=
  11017 / 10000

/-- Bounds of the transfer weights `W_{j,g,i}` of (D.8) that enter the growing-weight bounds
(D.7), (D.9) in the far field `|x| ≥ 2^{45}` (row `i` the weight, column `j` the component;
unused entries are zero): `1/μ_{g,i}` on the diagonal, `W_{2,g,1} ≤ 0.008/μ_{g,1}`,
`W_{3,g,2} ≤ (1/1.71)/μ_{g,2}`, `W_{2,g,3} ≤ 3.8/μ_{g,3}`. -/
def growRatioBound : Fin 3 → Fin 3 → ℝ :=
  ![![1 / growScale 0, 8 / 1000 / growScale 0, 0],
    ![0, 1 / growScale 1, 100 / 171 / growScale 1],
    ![0, 38 / 10 / growScale 2, 1 / growScale 2]]

/-! ### The far-field budget -/

/-- The numbers of the far-field certificate: bounds on `farRegion Y` of the profile velocity. -/
structure FarFieldBudget where
  /-- Number of interior cuts of the finite exterior angular partition. -/
  angularCuts : ℕ
  /-- Cell used for the angle of the observation, including angles at interior knots. -/
  angularBin : ℝ → Fin (angularCuts + 1)
  /-- Bound of `|ū^N₁/x₁|`. -/
  velocityRatio : Fin (angularCuts + 1) → ℝ
  /-- Bound of `|v̄^N|/|x|`. -/
  velocityRadial : Fin (angularCuts + 1) → ℝ
  /-- Bound of `|ū^N_x|` in each exterior angular cell. -/
  velocityStrain : Fin (angularCuts + 1) → ℝ
  /-- Bounds of `|v̄^N_x|` and `|ū^N_y|`. -/
  velocityShear : Fin 2 → Fin (angularCuts + 1) → ℝ

namespace FarFieldBudget

variable (P : FrozenProfile) (b : FarFieldBudget)

/-- All local terms at an observation use this one angular cell. -/
def binAt (x : ℝ^2) : Fin (b.angularCuts + 1) := b.angularBin (Real.arctan (x 1 / x 0))

/-- The local linear coupling at the observation's own component heights and angular cell. -/
def localCoupling (i : Fin 3) (x : ℝ^2) (X : Fin 3 → ℝ) : ℝ :=
  ![X 1, b.velocityShear 0 (b.binAt x) * X 2, b.velocityShear 1 (b.binAt x) * X 1] i

/-- The sum priced at one observation before taking an exterior angular maximum. -/
def angularLinear (ρ : ℝ^2 → ℝ) (X : Fin 3 → ℝ) (K : VelocityComponent → ℝ)
    (i : Fin 3) (x : ℝ^2) : ℝ :=
  b.localCoupling i x X + P.badTermBound ρ 0 K i x

/-- The far-field bound of the damping `d^num_{i,L}(φᵢ)`:
`d_{i,M} + |ū^N₁/x₁| M₁ + (|v̄^N|/|x|) M₂ + [i ≠ 1] |ū^N_x|`, Supplement I (8.57)-(8.58). -/
def decayDamping (i : Fin 3) (x : ℝ^2) : ℝ :=
  P.limitDamping i (decayDegree i) + b.velocityRatio (b.binAt x) * decaySlope i 0 +
    b.velocityRadial (b.binAt x) * decaySlope i 1 +
      (if i = 0 then 0 else b.velocityStrain (b.binAt x))

/-- The far-field bound of the damping `d^num_{1,L}(φ₄)`. -/
def axisDamping (x : ℝ^2) : ℝ :=
  P.limitDamping 0 axisDegree + b.velocityRatio (b.binAt x) * axisSlope 0 +
      b.velocityRadial (b.binAt x) * axisSlope 1

/-- The far-field bound of the damping `d^num_{i,L}(φ_{g,i})`. -/
def growDamping (i : Fin 3) (x : ℝ^2) : ℝ :=
  P.limitDamping i (growDegree i) + b.velocityRatio (b.binAt x) * decaySlope i 0 +
    b.velocityRadial (b.binAt x) * decaySlope i 1 +
      (if i = 0 then 0 else b.velocityStrain (b.binAt x))

end FarFieldBudget

namespace ResidualBudget

variable (br : ResidualBudget)

/-- The three decaying residual charges at one observation. -/
def exteriorDecayRest (bf : ForcingBudget) (i : Fin 3) (x : ℝ^2) : ℝ :=
  bf.finiteRankNonlinear i x + br.decay i x + bf.residualOperator i x

/-- The frozen axis residual and the two converted decaying charges at the same point. -/
def exteriorAxisRest (bf : ForcingBudget) (x : ℝ^2) : ℝ :=
  br.axis x + axisWeight x / decayWeight 0 x *
    (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)

/-- The growing residual plus the two charges converted at the observation, before scaling. -/
def exteriorGrowRest (bf : ForcingBudget) (i : Fin 3) (x : ℝ^2) : ℝ :=
  growWeight i x / decayWeight i x * (bf.finiteRankNonlinear i x + bf.residualOperator i x) +
    br.grow i x

/-- The far-field bound of `NFᵢ(φᵢ)` at the energy level `E` with `a ≥ |U_x(0)|`, (D.3). -/
def nonlinearDecay (bf : ForcingBudget) (x : ℝ^2) (a E : ℝ) (i : Fin 3) : ℝ :=
  (bf.transportRatio 0 x * decaySlope i 0 + bf.transportRatio 1 x * decaySlope i 1) * E +
    stretchBound a (fun j ↦ bf.strainFreeGradient j x) (fun j ↦ decayRatioBound i j * E) i +
      br.exteriorDecayRest bf i x

/-- The far-field bound of the unscaled `NF₁(φ₄)` at the energy level `E`, (D.5). -/
def nonlinearAxis (bf : ForcingBudget) (x : ℝ^2) (a E : ℝ) : ℝ :=
  (bf.transportRatio 0 x * axisSlope 0 + bf.transportRatio 1 x * axisSlope 1) *
      (holderCoupling / √2 * E) + a * (holderCoupling / √2 * E) + br.exteriorAxisRest bf x

/-- The far-field bound of the scaled `μ_{g,i} NFᵢ(φ_{g,i})` at the energy level `E`, (D.9). -/
def nonlinearGrow (bf : ForcingBudget) (x : ℝ^2) (a E : ℝ) (i : Fin 3) : ℝ :=
  (bf.transportRatio 0 x * decaySlope i 0 + bf.transportRatio 1 x * decaySlope i 1) * E +
    growScale i * (stretchBound a (fun j ↦ bf.strainFreeGradient j x)
      (fun j ↦ growRatioBound i j * E) i + br.exteriorGrowRest bf i x)

end ResidualBudget

namespace FarFieldBudget

variable (P : FrozenProfile) (b : FarFieldBudget)

/-- At every point of `farRegion Y` five numbers of `b` bound the profile velocity: `|ū^N₁/x₁|`,
`|v̄^N|/|x|`, `|ū^N_x|`, `|v̄^N_x|` and `|ū^N_y|`. Supplementary material I, (8.52)-(8.58). This is
not a hypothesis: `ProfileVelocityBounds.farField` (`Stability/FarFieldGlue.lean`) proves it from
the stored bounds (8.52) of the numerical stream and the comparisons of
`NumericalBounds.profileVelocity`. -/
def IsVelocityBound (Y : ℝ) : Prop :=
  ∀ x ∈ farRegion Y,
    |P.numericalVelocity x 0 / x 0| ≤ b.velocityRatio (b.binAt x) ∧
      |P.numericalVelocity x 1| / ‖x‖ ≤ b.velocityRadial (b.binAt x) ∧
      |P.numericalVelocityDeriv 0 0 x| ≤ b.velocityStrain (b.binAt x) ∧
      |P.numericalVelocityDeriv 0 1 x| ≤ b.velocityShear 0 (b.binAt x) ∧
      |P.numericalVelocityDeriv 1 0 x| ≤ b.velocityShear 1 (b.binAt x)

end FarFieldBudget

/-- The bound `a = μ₆ E_* + |u_x(ε̄)(0)|` of `|U_x(0)|` under the bootstrap assumption, Part I
(5.113). -/
def FrozenProfile.strainBound (P : FrozenProfile) : ℝ :=
  scalarScale 2 * energyThreshold + |P.poissonStrain|

namespace FarFieldBudget

/-- A uniform allowance for the unscaled linear price, extracted from a normalized exterior
margin. It is used for finiteness, never as the price in a strict test. -/
def linearAllowance (limit rate scale other : ℝ) : ℝ :=
  (-(limit + rate) * energyThreshold - other) / scale

end FarFieldBudget

/-- The finite bound on the whole unscaled cost that the normalized exterior margin implies. -/
def FrozenProfile.exteriorAllowance (P : FrozenProfile) (i : Fin 3) (degree rate scale : ℝ) : ℝ :=
  FarFieldBudget.linearAllowance (P.limitDamping i degree) rate scale 0

/-- The far-field certificate of Supplement I, Section 8.6. Beyond the box the three
pointwise tests (D.4), (D.6) and (D.10) use the same observation for every residual charge.
The box edge is at least `2^{45}` and the profile spatial rate is nonnegative. Angular bounds
for the profile velocity follow from `ProfileVelocityBounds.farField`, not a separate input. -/
structure FarFieldCertificates (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (b : FarFieldBudget) (rate Y : ℝ) : Prop where
  /-- The edge `Y` of the box is at least `2^{45}`. Beyond this radius the bounds of the ratios of
  the weights that the far-field argument uses hold; the threshold belongs to the formalization. The
  paper works beyond the last knot of the mesh, `y_{N-1} > 10^{15}`, Supplementary material I
  (8.4). -/
  radius : 2 ^ 45 ≤ Y
  /-- The rate `c̄_l` of the profile is nonnegative. The paper prints `c̄_l ≈ 3.00649798`, Part I
  (2.14). -/
  spatialRate_nonneg : 0 ≤ P.spatialRate
  /-- The final inequality (D.4) with the far-field numbers, for each component:
  `λ E_* ≤ -d E_* - L - NF`, where `d` bounds the damping from the largest degree of `φᵢ` and the
  bounds of the profile velocity, and `L`, `NF` are the far-field bounds of the linear and nonlinear
  terms. Part I (D.4) and its limit (D.11); Supplementary material I, (8.57) and (8.58). The paper
  prints no value of the margin. -/
  decay : ∀ i, ∀ x ∈ farRegion Y, rate * energyThreshold ≤
    -b.decayDamping P i x * energyThreshold -
      b.angularLinear P (decayWeight i) (decayCoupling i energyThreshold x)
        (bf.remainderBound energyThreshold x) i x -
      br.nonlinearDecay bf x P.strainBound energyThreshold i
  /-- The final inequality (D.6) with the far-field numbers, for the axis weight `φ₄`. Part I (D.6);
  Supplementary material I, Section 8.6. The paper prints no inequality of this form. -/
  axis : ∀ x ∈ farRegion Y, rate * energyThreshold ≤ -b.axisDamping P x * energyThreshold -
    √2 / holderCoupling * (b.angularLinear P axisWeight (axisCoupling energyThreshold x)
      (bf.remainderBound energyThreshold x) 0 x +
      br.nonlinearAxis bf x P.strainBound energyThreshold)
  /-- The final inequality (D.10) with the far-field numbers, for each growing weight. Part I (D.10)
  and its limit (D.11), `-(c̄_l α_{g,n} + 2 c̄_ω^N) - 3 (μ₆ E_* + |u_x(ε̄)(0)|) ≥ λ`. The paper
  prints `α_{g,n} = 1/3 + 10⁻⁸`, Part I (C.4), and no value of the margin. -/
  grow : ∀ i, ∀ x ∈ farRegion Y, rate * energyThreshold ≤
    -b.growDamping P i x * energyThreshold - growScale i *
      b.angularLinear P (growWeight i) (fun j ↦ growRatio j i x * energyThreshold)
        (bf.remainderBound energyThreshold x) i x -
      br.nonlinearGrow bf x P.strainBound energyThreshold i

end Boussinesq.BoundaryBlowup
