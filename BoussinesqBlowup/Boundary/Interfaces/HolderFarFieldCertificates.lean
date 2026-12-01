/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates
public import BoussinesqBlowup.Boundary.Interfaces.HolderBounds

/-!
# The two-point stability condition at large distance and in the far field

## Motivation

The cell pairs of the mesh cover the pairs of points that are close and in the box. What is
assumed for the pairs at large distance and for the pairs far from the origin, so that the
two-point condition (D.16) holds for all pairs? (question `bb-assumed`)

## The idea

The two-point stability condition (D.16) of Chen and Hou, Part I, Appendix D.1, is stated for all
pairs `x₁ ≤ z₁` of the open quadrant. Supplementary material I, Section 8 splits the pairs into
those with one point in the bulk and `|x - z| ≤ R₁ = 5000`, which the cell pairs of the mesh check
((a.1)-(a.2)), and the others: pairs at distance at least `R₁` with one point in the box
`[0, y_{N₂-1}]²`, `N₂ = 730`, `y_{N₂-1} > 10^{12}` (case (c), Section 8.8), and pairs with both
points outside that box (case (b), Section 8.7). This module states the hypotheses of the last
two classes as finitely many numbers and tables at single points.

At distance at least `ρ` the gap weight is small, `gⱼ(h) ≤ Gⱼ |h|^{-1/2}`, so the two-point
forcing is bounded by the sup bounds at the two points, and (D.16) reduces to a condition at
each point with sup bounds of the quantities of the partner. Far from the origin the dampings
tend to their limits `d_{j,M}`, and (D.16) reduces to an inequality between numbers.

* Quantities at one point of the linear bound `linearHolderBound`:
  `FrozenProfile.holderPointBound` (the sup alternatives of the nonlocal and local terms at one
  point, (D.15)), `FrozenProfile.holderDampingGap` (`|d^num_{j,L}(ψⱼ) - d_{j,M}|`) and
  `holderWeightRatio` (`ψⱼ/φⱼ`, which grows like `|x|^{1/42}` for `j = 2, 3`).
* `holderGapBound j ≥ gⱼ(h) |h|^{1/2}` and `holderGapLipschitz j`, the constants of
  `|h| κⱼ(h, e) ≤ K₁ |e₁| + K₂ |e₂|` for the modulus `holderGapRateModulus` of the gap rate.
* `SeparatedPairCertificates`: for pairs at distance at least `ρ` (for case (c), `ρ = R₁`; the same
  statement serves case (a.3) and the far block pairs of the cell-pair checks with their own gap),
  a Lipschitz bound of `ū^N` at that distance, sup bounds of the quantities at one point on the
  box `[0, Y]²` and, normalized by `|y|^{1/2}`, beyond it, and one inequality per point of the box
  and one scalar inequality for the far points.
* `FarPairCertificates`: for pairs outside the box `[0, Y₂]²`, bounds of the profile velocity and
  of its gradient there, a bound of the linear two-point coefficient (Supplement I, Section 8.7),
  the nonlinear far-field table, and the far-field (D.16) with margin `λ E_*`.

The nonlinear two-point budget enters through tables `N j y` at single points (separated pairs)
and a constant (far pairs). That they bound the nonlinear Hölder forcing is not part of these
two structures.

## Main results

* `FrozenProfile.holderPointBound`, `FrozenProfile.holderDampingGap`, `holderWeightRatio`,
  `holderGapBound`, `holderGapLipschitz`: the quantities at one point and the constants of the gap
  weight (definitions).
* `separatedNonlinearHolder`: the nonlinear two-point table for pairs at a positive distance
  (definition).
* `SeparatedPairBudget`, with `baseTotal`, `pointTotal`, `farFactor`, `gapDamping`, `otherTerm`,
  `crossRatio`, `BoxCondition`, `FarCondition`, `offDiagonal`: the numbers and tables of the
  separated pairs and the formulas of the conditions (definitions).
* `IsSeparatedPair`: distance at least `ρ` and one point in the box `[0, Y₂]²` (definition).
* `SeparatedPairCertificates`: the hypotheses on the separated pairs (definition; fields
  `separation_pos`, `cover`, `farFactor_pos`, `inner_nonneg`, `velocityLipschitz`, `nonneg`, `box`,
  `far`, `boxCondition`, `farCondition`).
* `FarPairBudget`, with `damping` and `gapDamping`, and `FarPairCertificates`: the numbers and
  the hypotheses on the pairs outside `[0, Y₂]²` (definitions; fields `spatialRate_nonneg`,
  `velocity`, `velocityGradient`, `linear`, `holder`).

## Relations

`FrozenProfile.linearHolderBound`, `FrozenProfile.nonlocalSupBound` and
`FrozenProfile.couplingCoefficient` are from `Interfaces/HolderBounds.lean`; `boxRegion`,
`farRegion`, `FrozenProfile.limitDamping`, `holderDegree` and `holderSlope` from
`Interfaces/FarFieldCertificates.lean`.

`Interfaces/Bundle.lean` has the two structures as the fields `NumericalBounds.separatedPair`
and `NumericalBounds.farPair`, and the domination of the nonlinear Hölder forcing by the tables
as the fields `NumericalBounds.nonlinearHolder_separated` and `NumericalBounds.nonlinearHolder_far`.
`Stability/HolderLargeDistance.lean` proves (D.16) on the separated pairs
(`SeparatedPairCertificates.holder_le`) and `Stability/HolderFarPairs.lean` on the far pairs
(`FarPairCertificates.holder_le`); `Stability/FarFieldGlue.lean` puts them together with the box.
`Interfaces/BoxCertificates.lean` uses the budgets in the glued tables. Modules of
`EulerBlowup/Boundary/Stability/` use `holderGapBound`.

## What stays open

The two structures are hypotheses: no field is proved here for a profile, and the paper prints
no values for these numbers.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1, (D.12)-(D.16), and
  Supplementary material I, Section 8 (cases (a.1)-(c)) and Sections 8.7-8.8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Per-point quantities of the linear two-point bound -/

namespace FrozenProfile

variable (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)

/-- The per-point part of the sup alternatives of `linearHolderBound` at `y`: the nonlocal sup
bound `Σ_f |ψ_f U_{f,A}(y)| |p_{j,f}(y)|` and the local coupling `|κⱼ(y)| (ψ_π/φ_π)(y) E`,
Part I (D.15). -/
def holderPointBound (j : Fin 3) (y : ℝ^2) (E : ℝ) : ℝ :=
  P.nonlocalSupBound A v j y E +
    |P.couplingCoefficient j y| *
      (holderWeight (couplingIndex j) y / decayWeight (couplingIndex j) y) * E

/-- The distance `|d^num_{j,L}(ψⱼ)(y) - d_{j,M}|` of the damping from its limit
`d_{j,M} = c̄_l dⱼ + cⱼ c̄_ω^N`, Supplement I (8.64). -/
def holderDampingGap (j : Fin 3) (y : ℝ^2) : ℝ :=
  |P.dampingCoefficient j (holderWeight j) y - P.limitDamping j (holderDegree j)|

end FrozenProfile

/-- The ratio `ψⱼ/φⱼ` of the Hölder weight to the decaying weight. -/
def holderWeightRatio (j : Fin 3) (y : ℝ^2) : ℝ :=
  holderWeight j y / decayWeight j y

/-- The constant `Gⱼ = gⱼ(0, 1)` of `gⱼ(h) |h|^{1/2} ≤ Gⱼ` (the supremum over the directions). -/
def holderGapBound (j : Fin 3) : ℝ :=
  holderGap j (EuclideanSpace.single 1 1)

/-- The constants `(K₁, K₂)` of `|h| κⱼ(h, e) ≤ K₁ |e₁| + K₂ |e₂|` for the modulus of the gap
rate: `(4.4, 1.75)` for `g₁` and `(3.9, 2.5)` for `g₂ = g₃`. -/
def holderGapLipschitz : Fin 3 → Fin 2 → ℝ :=
  ![![44 / 10, 175 / 100], ![39 / 10, 25 / 10], ![39 / 10, 25 / 10]]

/-! ### Separated pairs -/

/-- The nonlinear two-point table for pairs at a positive distance: `μ_{h,j} gⱼ(x - z)
(N(x) + N(z)) + Θⱼ E_*`, from per-point bounds `N j y` of `|T_{d,N}(ψⱼ) W₁ⱼψⱼ| + |R_N ψⱼ|` and a
bound `Θⱼ` of the modulus of the gap rate by the perturbative velocity, (D.15) and (D.16). -/
def separatedNonlinearHolder (N : Fin 3 → ℝ^2 → ℝ) (Θ : Fin 3 → ℝ) (j : Fin 3) (x z : ℝ^2) :
    ℝ :=
  holderScale j * holderGap j (x - z) * (N j x + N j z) + Θ j * energyThreshold

/-- The numbers and tables of the separated-pair certificate: the Lipschitz bound `Λ` of `ū^N`
at the separation, the per-point nonlinear tables `N`, the bounds `Θ` of the modulus of the gap
rate, and sup bounds over the box and (normalized by `|y|^{1/2}`) beyond it of the per-point
quantities. -/
structure SeparatedPairBudget where
  /-- The separation `ρ` (`R₁ = 5000` for case (c)). -/
  separation : ℝ
  /-- A Lipschitz bound `Λ` of `ū^N` on separated pairs. -/
  velocityLipschitz : ℝ
  /-- The per-point nonlinear tables `N`. -/
  nonlinearPoint : Fin 3 → ℝ^2 → ℝ
  /-- The bounds `Θ` of the modulus of the gap rate by `U`. -/
  gapModulus : Fin 3 → ℝ
  /-- Bound on the box of `S + N + D Q E` (the other point's contribution). -/
  boxPoint : Fin 3 → ℝ
  /-- Bound on the box of `Q = ψ/φ`. -/
  boxRatio : Fin 3 → ℝ
  /-- Bound on the box of the damping gap `D`. -/
  boxDampingGap : Fin 3 → ℝ
  /-- Bound beyond the box of `(S + N + D Q E)/|y|^{1/2}`. -/
  farPoint : Fin 3 → ℝ
  /-- Bound beyond the box of `Q/|y|^{1/2}`. -/
  farRatio : Fin 3 → ℝ
  /-- Bound beyond the box of `(S + N)/|y|^{1/2}`. -/
  farBase : Fin 3 → ℝ
  /-- Bound beyond the box of the damping `d^num_{j,L}(ψⱼ)`. -/
  farDamping : Fin 3 → ℝ
  /-- Bound beyond the box of the damping gap `D`. -/
  farDampingGap : Fin 3 → ℝ

namespace SeparatedPairBudget

variable (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
  (b : SeparatedPairBudget)

/-- The per-point total `S + N` at `y` with the energy level `E_*`. -/
def baseTotal (j : Fin 3) (y : ℝ^2) : ℝ :=
  P.holderPointBound A v j y energyThreshold + b.nonlinearPoint j y

/-- The per-point total `S + N + D Q E_*` at `y`. -/
def pointTotal (j : Fin 3) (y : ℝ^2) : ℝ :=
  b.baseTotal P A v j y + P.holderDampingGap j y * holderWeightRatio j y * energyThreshold

/-- The factor `Y/(Y - √2 Y₂)` of Supplement I (8.67): a point beyond the box `[0, Y]²` is at
distance at least `|z|(Y - √2 Y₂)/Y` from the box `[0, Y₂]²`. -/
def farFactor (Y Y₂ : ℝ) : ℝ :=
  Y / (Y - √2 * Y₂)

/-- The bound `-c̄_l/2 + Γⱼ` of the gap rate of the numerical transport on separated pairs,
`Γⱼ = (K₁ + K₂) Λ`. -/
def gapDamping (j : Fin 3) : ℝ :=
  -(P.spatialRate / 2) + (holderGapLipschitz j 0 + holderGapLipschitz j 1) * b.velocityLipschitz

/-- The bound `max(box/√ρ, √c far)` of the contribution of the other point, before the factor
`μ_{h,j} Gⱼ`, with `c = farFactor Y Y₂`. -/
def otherTerm (Y Y₂ : ℝ) (j : Fin 3) : ℝ :=
  max (b.boxPoint j / √b.separation) (√(farFactor Y Y₂) * b.farPoint j)

/-- The cross factor `max(boxRatio/√ρ, √c farRatio)` of the damping gap of the base point. -/
def crossRatio (Y Y₂ : ℝ) (j : Fin 3) : ℝ :=
  max (b.boxRatio j / √b.separation) (√(farFactor Y Y₂) * b.farRatio j)

/-- The per-point condition at a base point `p` of the box: (D.16) for every separated partner,
in terms of the per-point quantities at `p` and the sup bounds of the partner. -/
def BoxCondition (rate Y Y₂ : ℝ) (j : Fin 3) (p : ℝ^2) : Prop :=
  rate * energyThreshold ≤
    -(P.dampingCoefficient j (holderWeight j) p + b.gapDamping P j) * energyThreshold -
      holderScale j * holderGapBound j *
        (b.baseTotal P A v j p / √b.separation + b.otherTerm Y Y₂ j +
          P.holderDampingGap j p * b.crossRatio Y Y₂ j * energyThreshold) -
      b.gapModulus j * energyThreshold

/-- The scalar condition for a base point beyond the box, whose partner lies in `[0, Y₂]²`. -/
def FarCondition (rate Y Y₂ : ℝ) (j : Fin 3) : Prop :=
  rate * energyThreshold ≤
    -(b.farDamping j + b.gapDamping P j) * energyThreshold -
      holderScale j * holderGapBound j *
        (√(farFactor Y Y₂) * b.farBase j + b.boxPoint j / √b.separation +
          b.farDampingGap j * (b.boxRatio j / √b.separation) * energyThreshold) -
      b.gapModulus j * energyThreshold

/-- The bound of `linear + nonlinear` on separated pairs that the per-point sups give. -/
def offDiagonal (Y Y₂ : ℝ) (j : Fin 3) : ℝ :=
  holderScale j * holderGapBound j *
      (max (b.boxPoint j / √b.separation) (√(farFactor Y Y₂) * b.farBase j) +
        b.otherTerm Y Y₂ j + max (b.boxDampingGap j) (b.farDampingGap j) *
          b.crossRatio Y Y₂ j * energyThreshold) +
    b.gapModulus j * energyThreshold

end SeparatedPairBudget

/-- The pairs of case (c) of Supplement I, Section 8: distance at least `ρ` and one point in the box
`[0, Y₂]²`. -/
def IsSeparatedPair (ρ Y₂ : ℝ) (x z : ℝ^2) : Prop :=
  x ∈ quadrant ∧ z ∈ quadrant ∧ ρ ≤ ‖x - z‖ ∧ (x ∈ boxRegion Y₂ ∨ z ∈ boxRegion Y₂)

/-- **The separated-pair certificate** (Supplement I, Section 8.8): the geometry `ρ > 0`,
`Y₂ + ρ ≤ Y`, `√2 Y₂ < Y`; a Lipschitz bound of `ū^N` on separated pairs; the sup bounds of the
per-point quantities on the box `[0, Y]²` and beyond it; the per-point condition at every point of
the box and the scalar condition for the far points. -/
structure SeparatedPairCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : SeparatedPairBudget) (rate Y Y₂ : ℝ) : Prop where
  /-- The separation `ρ` is positive. The paper takes `ρ = R₁ = 5000`, Supplementary material I
  (8.4). -/
  separation_pos : 0 < b.separation
  /-- A point within distance `ρ` of the inner box `[0, Y₂]²` lies in the box `[0, Y]²`:
  `Y₂ + ρ ≤ Y`. Then the pairs at distance below `ρ` with a point in the inner box are box pairs. In
  the paper `Y₂ = y_{N₂-1}` and `Y = y_{N-1}` with `N = 748`, `N₂ = 730`, Supplementary material I
  (8.4). -/
  cover : Y₂ + b.separation ≤ Y
  /-- The edge of the box exceeds `√2` times the edge of the inner box, `√2 Y₂ < Y`, so that the
  factor `Y/(Y - √2 Y₂)` of Supplementary material I (8.67) is defined. The paper prints
  `y_{N-1} > 10^{15}`, (8.4), and `y_{N₂-1} > 10^{12}`, Section 8, case (b). -/
  farFactor_pos : √2 * Y₂ < Y
  /-- The edge of the inner box is nonnegative: `Y₂ ≥ 0`. The paper prints `y_{N₂-1} > 10^{12}`,
  Supplementary material I, Section 8, case (b). -/
  inner_nonneg : 0 ≤ Y₂
  /-- On the separated pairs one number `Λ` bounds the difference quotients of both components of
  the profile velocity: `|ū^N_k(x) - ū^N_k(z)| ≤ Λ |x - z|`. Supplementary material I (8.68). The
  paper prints no value. -/
  velocityLipschitz : ∀ x z, IsSeparatedPair b.separation Y₂ x z → ∀ k,
    |P.numericalVelocity x k - P.numericalVelocity z k| ≤ b.velocityLipschitz * ‖x - z‖
  /-- The per-point table `N` of the nonlinear terms is nonnegative at every point of the quadrant.
  The papers do not state it: the table bounds absolute values, as in the second line of Part I
  (D.15). -/
  nonneg : ∀ j, ∀ y ∈ quadrant, 0 ≤ b.nonlinearPoint j y
  /-- At every point of the box three numbers per component bound the per-point quantities: the
  total `S + N + D Q E_*` of the sup bounds of the linear and nonlinear terms and of the damping
  gap, the ratio `Q = ψⱼ/φⱼ`, and the damping gap `D = |d^num_{j,L}(ψⱼ) - d_{j,M}|`. This is the
  bound of `B̃_{ad,i}` on `[0, y_{N-1}]²` in Supplementary material I, Section 8.8, with `d_{j,M}`
  of (8.64). The paper prints no values. -/
  box : ∀ j, ∀ y ∈ boxRegion Y, b.pointTotal P A v j y ≤ b.boxPoint j ∧
    holderWeightRatio j y ≤ b.boxRatio j ∧ P.holderDampingGap j y ≤ b.boxDampingGap j
  /-- At every point beyond the box five numbers per component bound the per-point quantities: the
  total `S + N + D Q E_*`, the ratio `Q` and the total `S + N` without the damping gap, each divided
  by `|y|^{1/2}`, the damping `d^num_{j,L}(ψⱼ)` and the damping gap `D`. This is the bound of
  `|B̃_{ad,i}(z)|/|z|^{1/2}` for `|z| ≥ y_{N-1}` in Supplementary material I, Section 8.8. The paper
  prints no values. -/
  far : ∀ j, ∀ y ∈ farRegion Y, b.pointTotal P A v j y / √‖y‖ ≤ b.farPoint j ∧
    holderWeightRatio j y / √‖y‖ ≤ b.farRatio j ∧ b.baseTotal P A v j y / √‖y‖ ≤ b.farBase j ∧
    P.dampingCoefficient j (holderWeight j) y ≤ b.farDamping j ∧
    P.holderDampingGap j y ≤ b.farDampingGap j
  /-- At every base point `p` of the box, the final inequality (D.16) for all separated partners:
  the damping of `ψⱼ` at `p` and the bound `-c̄_l/2 + (K₁ + K₂) Λ` of the gap rate leave the margin
  `λ E_*` after the sup bounds of the forcing at `p` and at the partner, the cross term of the
  damping gap, and the bound `Θⱼ E_*` of the change of the gap rate by the perturbation velocity.
  Part I (D.15) and (D.16); Supplementary material I, (8.65)-(8.69). The paper prints no inequality
  of this form. -/
  boxCondition : ∀ j, ∀ p ∈ boxRegion Y, b.BoxCondition P A v rate Y Y₂ j p
  /-- The same inequality for a base point beyond the box, whose partner then lies in the inner box:
  one inequality per component between the far-field numbers, with the factor `Y/(Y - √2 Y₂)` of
  Supplementary material I (8.67). The paper prints no values. -/
  farCondition : ∀ j, b.FarCondition P rate Y Y₂ j

/-! ### Far pairs -/

/-- The numbers of the far-pair certificate on the region outside `[0, Y₂]²`. -/
structure FarPairBudget where
  /-- Bound of `|ū^N₁/x₁|`. -/
  velocityRatio : ℝ
  /-- Bound of `|v̄^N|/|x|`. -/
  velocityRadial : ℝ
  /-- Bound of `|ū^N_x|`. -/
  velocityStrain : ℝ
  /-- Bound of the coordinate derivatives `|∂ᵢ ū^N_k|`. -/
  velocityGradient : ℝ
  /-- Bounds of the linear two-point coefficient `linearHolderBound`. -/
  linear : Fin 3 → ℝ
  /-- The nonlinear two-point table on far pairs. -/
  nonlinear : Fin 3 → ℝ

namespace FarPairBudget

variable (P : FrozenProfile) (b : FarPairBudget)

/-- The far-field bound of the damping `d^num_{j,L}(ψⱼ)` outside `[0, Y₂]²`. -/
def damping (j : Fin 3) : ℝ :=
  P.limitDamping j (holderDegree j) + (b.velocityRatio + b.velocityRadial) * holderSlope j +
    (if j = 0 then 0 else b.velocityStrain)

/-- The far-field bound `-c̄_l/2 + √2 (K₁ + K₂) Λ` of the gap rate of the numerical transport. -/
def gapDamping (j : Fin 3) : ℝ :=
  -(P.spatialRate / 2) +
    √2 * (holderGapLipschitz j 0 + holderGapLipschitz j 1) * b.velocityGradient

end FarPairBudget

/-- **The far-pair certificate** (Supplement I, Section 8.7, case (b)): outside the box
`[0, Y₂]²`, bounds of the profile velocity and of its coordinate derivatives, a bound of the
linear two-point coefficient (with any base point) on the ordered far pairs, and the far-field
(D.16) with margin `λ E_*`: the damping tends to `d_{j,M} - c̄_l/2`. -/
structure FarPairCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : FarPairBudget) (rate Y₂ : ℝ) : Prop where
  /-- The rate `c̄_l` of the profile is nonnegative. The paper prints `c̄_l ≈ 3.00649798`, Part I
  (2.14). -/
  spatialRate_nonneg : 0 ≤ P.spatialRate
  /-- At every point outside the inner box three numbers bound `|ū^N₁/x₁|`, `|v̄^N|/|x|` and
  `|ū^N_x|`. Supplementary material I, (8.52) and Section 8.7.3. The paper prints no values. -/
  velocity : ∀ x ∈ farRegion Y₂,
    |P.numericalVelocity x 0 / x 0| ≤ b.velocityRatio ∧
      |P.numericalVelocity x 1| / ‖x‖ ≤ b.velocityRadial ∧
      |P.numericalVelocityDeriv 0 0 x| ≤ b.velocityStrain
  /-- At every point outside the inner box both components of the profile velocity are
  differentiable and one number bounds their four coordinate derivatives. It bounds the gap rate of
  the numerical transport, `d_{gᵢ,lin}` in Supplementary material I, Section 8.7.3. The paper prints
  no value. -/
  velocityGradient : ∀ x ∈ farRegion Y₂, ∀ k : Fin 2,
    DifferentiableAt ℝ (fun y ↦ P.numericalVelocity y k) x ∧
      ∀ i : Fin 2, |(∂[i] (fun y ↦ P.numericalVelocity y k)) x| ≤ b.velocityGradient
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant outside the inner box and
  for either base point, one number per component bounds the linear two-point coefficient at the
  level `E_*`. Part I (D.12), (D.13) and the first line of (D.15); Supplementary material I,
  Sections 8.7.1-8.7.3. The paper prints no values. -/
  linear : ∀ j, ∀ x ∈ farRegion Y₂, ∀ z ∈ farRegion Y₂, x 0 ≤ z 0 → x ≠ z → ∀ base,
    P.linearHolderBound A v j base x z energyThreshold ≤ b.linear j
  /-- The final inequality (D.16) with the far-field numbers, for each component: the damping
  `d_{j,M} = a_{n,j} c̄_l + cⱼ c̄_ω^N`, `c = (1, 2, 2)`, of `ψⱼ` and the bound of the gap rate,
  `-c̄_l/2` up to the velocity gradient, leave the margin `λ E_*` after the linear and nonlinear
  far-pair numbers. Part I (D.16); Supplementary material I, (8.60) and (8.64). The paper prints no
  value of the margin. -/
  holder : ∀ j, rate * energyThreshold ≤ -(b.damping P j + b.gapDamping P j) * energyThreshold -
    b.linear j - b.nonlinear j

end Boussinesq.BoundaryBlowup
