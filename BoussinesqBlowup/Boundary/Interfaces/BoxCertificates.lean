/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates

/-!
# The stability conditions on the box of the mesh

## Motivation

Which inequalities are assumed on the bounded part of the quadrant, where the papers check the
stability conditions cell by cell, and how are the tables of the whole quadrant made from the
tables on the box? (question `bb-assumed`)

## The idea

`BoxCertificates` states what the cell checks of Chen and Hou, Part I, Appendix D.1 and
Supplementary material I, Section 8 (cases (a.1)-(a.3)) must establish on a bounded region: the
fields of `InequalityCertificates`, `DecayingWeightLinks`, `GrowingWeightLinks` and
`HolderLinearCertificates` restricted to the points of the box `[0, Y]²` (`boxRegion Y`) and to
the ordered pairs of the box at distance less than `ρ` (`IsBoxPair Y ρ`). Beyond the box the
tables are not free: the glued tables `StabilityTables.glue` are the tables on the box and on its
pairs at distance below `ρ`, and the bound formulas themselves elsewhere. With the far-field
hypotheses `FarFieldCertificates` (points beyond the box), `SeparatedPairCertificates` and
`FarPairCertificates` (pairs at large distance and pairs beyond `[0, Y₂]²`), the conditions of
the whole quadrant for the glued tables are theorems (`inequalityCertificates_glue` and the glued
link theorems).

In the papers the box is the box of the mesh, `Y = y_{N-1}` with `N = 748` knots and
`y_{N-1} > 10^{15}`, the inner box of the separated pairs is `[0, Y₂]²` with `Y₂ = y_{N₂-1}`,
`N₂ = 730`, and `ρ = R₁ = 5000`, Supplementary material I (8.4). In Lean `Y` and `Y₂` are the
fields `boxEdge` and `innerEdge` of `Budgets`. The pairs of the box at distance below `R₁` are
the cell pairs of cases (a.1)-(a.2) (one cell in `[0, y_{N₁}]²`, `N₁ = 706`, and index differences
at most `n_{R₁}`, or neighbouring cells), and of case (a.3) (cells at least two apart outside
`[0, y_{N₁-2}]²`), for which the reduction of the separated pairs with the cell gap as separation
applies.

## Main results

* `IsBoxPair`: the pairs of the box `[0, Y]²` at distance less than `ρ` (definition).
* `BoxCertificates`: the hypotheses on the box (definition). Its fields are the upper bounds of
  the four dampings by their tables (`dampDecay_le`, `dampAxis_le`, `dampGrow_le`,
  `dampHolder_le`), the final inequalities (D.4), (D.6), (D.10), (D.16) over the tables (`decay`,
  `axis`, `grow`, `holder`), the bound of the off-diagonal sums (`bounded`), and the links between
  the tables and the bound formulas of Part I, Section 5 (`linearDecay`, `nonlinearDecay`,
  `linearAxis`, `nonlinearAxis`, `linearGrow`, `nonlinearGrow`, `linearHolder`).
* `max3`, `farOffDiagonal`: the largest of three numbers, and the bound of the off-diagonal sums
  beyond the box (definitions).
* `StabilityTables.glue`: the glued tables (definition).

## Relations

The tables `StabilityTables` and the budgets are defined in `Interfaces/Certificates.lean`. The
bound formulas are those of `Interfaces/DecayingWeightLinks.lean`,
`Interfaces/GrowingWeightLinks.lean` and `Interfaces/HolderBounds.lean`; `boxRegion` and the
far-field budgets are from `Interfaces/FarFieldCertificates.lean` and
`Interfaces/HolderFarFieldCertificates.lean`.

`Interfaces/Bundle.lean` has `BoxCertificates` as the field `NumericalBounds.box`, and the field
`FiniteRankData.Spec.stability_eq` says that the tables of the whole quadrant are the glued
tables. `Stability/FarFieldGlue.lean` proves the conditions on the whole quadrant from the box
and the far field (`Certificates.inequality`, `Certificates.decayingWeight`,
`Certificates.growingWeight`, `Certificates.holderLinear`).

## What stays open

`BoxCertificates` is a hypothesis: no field is proved here for a profile and for tables. The
paper prints no table.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1 and Supplementary
  material I, (8.4) and Section 8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The pairs of the box `[0, Y]²` at distance less than `ρ`. -/
def IsBoxPair (Y ρ : ℝ) (x z : ℝ^2) : Prop :=
  x ∈ boxRegion Y ∧ z ∈ boxRegion Y ∧ ‖x - z‖ < ρ

/-- **The certificates on the box**: the fields of `InequalityCertificates` and of the link
structures `DecayingWeightLinks`, `GrowingWeightLinks`, `HolderLinearCertificates` (its
`linear_le`) for the tables `b` at the points of `boxRegion Y` and the ordered pairs of
`IsBoxPair Y ρ`. -/
structure BoxCertificates (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (A : VelocityApproximation) (v : VelocityBudget A) (rate : ℝ) (b : StabilityTables)
    (Y ρ : ℝ) : Prop where
  /-- At every point of the box the table `dampDecay` bounds the damping coefficient of the `i`-th
  equation in the decaying weight from above: `d^num_{i,L}(φᵢ) ≤ dampDecay`. The coefficient is that
  of Part I (5.105) and enters (D.4). The paper prints no table. -/
  dampDecay_le : ∀ i, ∀ x ∈ boxRegion Y,
    P.dampingCoefficient i (decayWeight i) x ≤ b.dampDecay i x
  /-- At every point of the box the table `dampAxis` bounds the damping coefficient of the vorticity
  equation in the axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` from above: `d^num_{1,L}(φ₄) ≤ dampAxis`. The
  coefficient is that of Part I (5.105) and enters (D.6). The paper prints no table. -/
  dampAxis_le : ∀ x ∈ boxRegion Y, P.dampingCoefficient 0 axisWeight x ≤ b.dampAxis x
  /-- At every point of the box the table `dampGrow` bounds the damping coefficient of the `i`-th
  equation in the growing weight from above: `d^num_{i,L}(φ_{g,i}) ≤ dampGrow`. The coefficient is
  that of Part I (5.105) and enters (D.10). The paper prints no table. -/
  dampGrow_le : ∀ i, ∀ x ∈ boxRegion Y,
    P.dampingCoefficient i (growWeight i) x ≤ b.dampGrow i x
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the box at distance below `ρ`, the
  table `dampHolder` bounds the two-point damping from above: the damping coefficient of the Hölder
  weight `ψᵢ` at the base point (`x` or `z`, as the table `basePoint` says) plus the rate of the gap
  weight `gᵢ` along the numerical transport `c̄_l x + ū^N`. Part I, Lemma 2.4 and the first line of
  (D.12). The paper prints no table; it takes `ρ = R₁ = 5000`, Supplementary material I (8.4). -/
  dampHolder_le : ∀ i x z, IsBoxPair Y ρ x z → x 0 ≤ z 0 → x ≠ z →
    P.holderDampingCoefficient i (if b.basePoint i x z then x else z) x z ≤ b.dampHolder i x z
  /-- The final inequality of the sup estimate with the decaying weights, at every point of the box:
  `λ E_* ≤ -dampDecay E_* - linearDecay - nonlinearDecay`. Part I (D.4), over the tables. The paper
  prints `E_* = 5 · 10⁻⁶`, Part I (5.121), and no value of `λ`. -/
  decay : ∀ i, ∀ x ∈ boxRegion Y, rate * energyThreshold ≤
    -b.dampDecay i x * energyThreshold - b.linearDecay i x - b.nonlinearDecay i x
  /-- The final inequality of the sup estimate of `ω₁` in the axis weight `φ₄`, at every point of
  the box: `λ E_* ≤ -dampAxis E_* - (√2/τ₁) (linearAxis + nonlinearAxis)`. Part I (D.6), over the
  tables. The paper prints `τ₁ = 5`, Part I (C.5), and states that this estimate has a stability
  margin of at least `1.5 E_*`, Appendix D.1. -/
  axis : ∀ x ∈ boxRegion Y, rate * energyThreshold ≤
    -b.dampAxis x * energyThreshold -
      √2 / holderCoupling * (b.linearAxis x + b.nonlinearAxis x)
  /-- The final inequality of the sup estimate with the growing weights, at every point of the box:
  `λ E_* ≤ -dampGrow E_* - μ_{g,i} (linearGrow + nonlinearGrow)`. Part I (D.10), over the tables.
  The paper prints `μ_g = (τ₂ μ₄, τ₂, τ₂)` with `τ₂ = 0.23` and `μ₄ = 0.065`, Part I (C.5). -/
  grow : ∀ i, ∀ x ∈ boxRegion Y, rate * energyThreshold ≤
    -b.dampGrow i x * energyThreshold - growScale i * (b.linearGrow i x + b.nonlinearGrow i x)
  /-- The final inequality of the Hölder estimate, for every ordered pair `x₁ ≤ z₁` of distinct
  points of the box at distance below `ρ`:
  `λ E_* ≤ -dampHolder E_* - linearHolder - nonlinearHolder`. Part I (D.16), over the tables. The
  change of the gap rate by the perturbation velocity, which (D.16) has inside the damping
  `d_{gᵢ,U}`, is part of the nonlinear table. The paper prints no table. -/
  holder : ∀ i x z, IsBoxPair Y ρ x z → x 0 ≤ z 0 → x ≠ z →
    rate * energyThreshold ≤
      -b.dampHolder i x z * energyThreshold - b.linearHolder i x z - b.nonlinearHolder i x z
  /-- One number `offDiagonalBound` bounds the sums `linear + nonlinear` of the tables: at every
  point of the box for the decaying, growing and axis tables, and at every ordered box pair for the
  Hölder tables. This is the second inequality of (A.11) in Part I, Lemma A.2, which the paper calls
  only qualitative. The paper prints no value. -/
  bounded : (∀ i, ∀ x ∈ boxRegion Y,
      b.linearDecay i x + b.nonlinearDecay i x ≤ b.offDiagonalBound ∧
      b.linearGrow i x + b.nonlinearGrow i x ≤ b.offDiagonalBound) ∧
    (∀ x ∈ boxRegion Y, b.linearAxis x + b.nonlinearAxis x ≤ b.offDiagonalBound) ∧
    ∀ i x z, IsBoxPair Y ρ x z → x 0 ≤ z 0 → x ≠ z →
      b.linearHolder i x z + b.nonlinearHolder i x z ≤ b.offDiagonalBound
  /-- At every point of the box the table `linearDecay` dominates the bound of the weighted bad term
  `|B_mod,i φᵢ|` at the energy level `E_*`: the coupling term with the ratio of the weights and the
  nonlocal terms with the velocity remainder `U_A`. Part I (D.2), with (5.95) for `U_A`. The paper
  prints no table. -/
  linearDecay : ∀ i, ∀ x ∈ boxRegion Y,
    P.decayLinearBound bf energyThreshold i x ≤ b.linearDecay i x
  /-- At every point of the box the table `nonlinearDecay` dominates the bound of the nonlinear and
  error terms in the weight `φᵢ` at the level `E_*`: the transport of the weight by `U`, the terms
  `N_{W₁,i}`, and the tables of `|N_{Ŵ₂,i} φᵢ|`, `|F̄_loc,i φᵢ|` and `|R_loc,i φᵢ|`, with
  `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|`. Part I (D.3) and (5.112). The paper prints `μ₆ = 61`, Part I
  (C.5), and no table. -/
  nonlinearDecay : ∀ i, ∀ x ∈ boxRegion Y,
    decayNonlinearBound br bf P.strainBound energyThreshold i x ≤ b.nonlinearDecay i x
  /-- At every point of the box the table `linearAxis` dominates the bound of the bad term of the
  vorticity equation in the axis weight `φ₄` at the level `E_*`, without the factor `√2/τ₁` of
  (D.6). Part I (D.5), first line. The paper prints no table. -/
  linearAxis : ∀ x ∈ boxRegion Y, P.axisLinearBound bf energyThreshold x ≤ b.linearAxis x
  /-- At every point of the box the table `nonlinearAxis` dominates the bound of the nonlinear and
  error terms of the vorticity equation in the axis weight `φ₄` at the level `E_*`, divided by the
  factor `√2/τ₁` of (D.6). Part I (D.5), second line, and (5.112). The paper prints no table. -/
  nonlinearAxis : ∀ x ∈ boxRegion Y,
    axisNonlinearBound br bf P.strainBound energyThreshold x ≤ b.nonlinearAxis x
  /-- At every point of the box the table `linearGrow` dominates the bound of the bad term in the
  growing weight `φ_{g,i}` at the level `E_*`, without the factor `μ_{g,i}` of (D.10). Part I (D.7),
  with the transfer weights of (D.8). The paper prints no table. -/
  linearGrow : ∀ i, ∀ x ∈ boxRegion Y,
    P.growLinearBound bf energyThreshold i x ≤ b.linearGrow i x
  /-- At every point of the box `μ_{g,i}` times the table `nonlinearGrow` dominates the bound of the
  nonlinear and error terms in the growing weight `φ_{g,i}` at the level `E_*`. Part I (D.9), with
  (D.8) and (5.112). The paper prints no table. -/
  nonlinearGrow : ∀ i, ∀ x ∈ boxRegion Y,
    growNonlinearBound br bf P.strainBound energyThreshold i x ≤ growScale i * b.nonlinearGrow i x
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the box at distance below `ρ`, the
  table `linearHolder` dominates the linear coefficient of the two-point estimate at the level
  `E_*`: `μ_{h,i}` times the sum of the damping-difference term, the nonlocal terms with the
  velocity remainder and the local coupling terms. Part I (D.12), (D.13) and the first line of
  (D.15). The paper prints no table. -/
  linearHolder : ∀ i x z, IsBoxPair Y ρ x z → x 0 ≤ z 0 → x ≠ z →
    P.linearHolderBound A v i (b.basePoint i x z) x z energyThreshold ≤ b.linearHolder i x z

/-! ### The glued tables -/

/-- The largest of three numbers. -/
def max3 (f : Fin 3 → ℝ) : ℝ :=
  max (f 0) (max (f 1) (f 2))

/-- Each of the three numbers is at most `max3`. -/
theorem le_max3 (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ max3 f := by
  unfold max3
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The bound of the off-diagonal sums beyond the box: the far-field values of the one-point
bounds, the bound on separated pairs and the bound on far pairs. -/
def farOffDiagonal (P : FrozenProfile) (Y Y₂ : ℝ) (bF : FarFieldBudget)
    (bS : SeparatedPairBudget) (bP : FarPairBudget) : ℝ :=
  max (max3 fun i ↦ bF.linearDecay energyThreshold i +
      bF.nonlinearDecay P.strainBound energyThreshold i)
    (max (max3 fun i ↦ bF.linearGrow energyThreshold i +
        bF.nonlinearGrow P.strainBound energyThreshold i / growScale i)
      (max (bF.linearAxis energyThreshold + bF.nonlinearAxis P.strainBound energyThreshold)
        (max (max3 fun i ↦ bS.offDiagonal Y Y₂ i) (max3 fun i ↦ bP.linear i + bP.nonlinear i))))

open Classical in
/-- **The glued tables**: the tables `b` on the box `[0, Y]²` and on its pairs at distance below
the separation `ρ` of `bS`; elsewhere the actual bound formulas, the base point `x`, the separated
nonlinear table on separated pairs and the far-pair constant on far pairs; the off-diagonal bound
is the larger of the box bound and `farOffDiagonal`. -/
def StabilityTables.glue (b : StabilityTables) (P : FrozenProfile) (br : ResidualBudget)
    (bf : ForcingBudget) (A : VelocityApproximation) (v : VelocityBudget A) (Y Y₂ : ℝ)
    (bF : FarFieldBudget) (bS : SeparatedPairBudget) (bP : FarPairBudget) : StabilityTables where
  dampDecay i x := if x ∈ boxRegion Y then b.dampDecay i x else
    P.dampingCoefficient i (decayWeight i) x
  linearDecay i x := if x ∈ boxRegion Y then b.linearDecay i x else
    P.decayLinearBound bf energyThreshold i x
  nonlinearDecay i x := if x ∈ boxRegion Y then b.nonlinearDecay i x else
    decayNonlinearBound br bf P.strainBound energyThreshold i x
  dampAxis x := if x ∈ boxRegion Y then b.dampAxis x else P.dampingCoefficient 0 axisWeight x
  linearAxis x := if x ∈ boxRegion Y then b.linearAxis x else
    P.axisLinearBound bf energyThreshold x
  nonlinearAxis x := if x ∈ boxRegion Y then b.nonlinearAxis x else
    axisNonlinearBound br bf P.strainBound energyThreshold x
  dampGrow i x := if x ∈ boxRegion Y then b.dampGrow i x else
    P.dampingCoefficient i (growWeight i) x
  linearGrow i x := if x ∈ boxRegion Y then b.linearGrow i x else
    P.growLinearBound bf energyThreshold i x
  nonlinearGrow i x := if x ∈ boxRegion Y then b.nonlinearGrow i x else
    growNonlinearBound br bf P.strainBound energyThreshold i x / growScale i
  basePoint i x z := if IsBoxPair Y bS.separation x z then b.basePoint i x z else true
  dampHolder i x z := if IsBoxPair Y bS.separation x z then b.dampHolder i x z else
    P.holderDampingCoefficient i x x z
  linearHolder i x z := if IsBoxPair Y bS.separation x z then b.linearHolder i x z else
    P.linearHolderBound A v i true x z energyThreshold
  nonlinearHolder i x z := if IsBoxPair Y bS.separation x z then b.nonlinearHolder i x z else
    if IsSeparatedPair bS.separation Y₂ x z then
      separatedNonlinearHolder bS.nonlinearPoint bS.gapModulus i x z
    else bP.nonlinear i
  offDiagonalBound := max b.offDiagonalBound (farOffDiagonal P Y Y₂ bF bS bP)

end Boussinesq.BoundaryBlowup
