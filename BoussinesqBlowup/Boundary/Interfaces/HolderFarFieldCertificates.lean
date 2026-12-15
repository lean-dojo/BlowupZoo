/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates
public import BoussinesqBlowup.Boundary.Interfaces.HolderBounds
public import BoussinesqBlowup.Boundary.Analysis.PolarStreamJet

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
two classes as joint margins; endpoint estimates provide one sufficient test.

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
* The separated row uses one allowance on the ordered pair at its first endpoint. The optional
  four endpoint tests imply this allowance, not conversely. They are not four archive receipts.
* `FarPairCertificates`: for pairs outside the box `[0, Y₂]²`, a bound of the linear two-point
  coefficient (Supplement I, Section 8.7), the nonlinear far-field table, and the far-field (D.16)
  with margin `λ E_*`.
* The bounds of the profile velocity that both use, a Lipschitz bound of `ū^N` on the separated
  pairs (Supplement I (8.68)) and bounds of `ū^N` and of its gradient outside `[0, Y₂]²` (8.52),
  are not fields: `SeparatedPairBudget.IsVelocityLipschitz` and `FarPairBudget.IsVelocityBound`
  state them, and `Stability/FarFieldGlue.lean` proves them from `ProfileVelocityBounds`, the
  stored bounds of the numerical stream and the comparisons of the numbers.

Both regional margins take the nonlinear price at the observed pair. Tables at single points
are needed only for the optional endpoint proof.

## Main results

* `FrozenProfile.holderPointBound`, `FrozenProfile.holderDampingGap`, `holderWeightRatio`,
  `holderGapBound`, `holderGapLipschitz`: the quantities at one point and the constants of the gap
  weight (definitions).
* `separatedNonlinearHolder`: the nonlinear two-point table for pairs at a positive distance
  (definition).
* `SeparatedPairCertificates` (all): the geometry and one
  joint comparison on separated ordered pairs. `SeparatedEndpointTables` optionally supplies it
  using the additional numbers of `SeparatedEndpointBudget`.
* `IsSeparatedPair`: distance at least `ρ` and one point in the inner square (definition).
* `FarPairBudget`, with `damping` and `gapDamping`, and `FarPairCertificates`: the numbers and
  the hypotheses on the pairs outside `[0, Y₂]²` (definitions; fields `linear`, `holder`).
* `SeparatedPairBudget.IsVelocityLipschitz`, `FarPairBudget.IsVelocityBound`: the bounds of the
  profile velocity on the separated pairs and outside `[0, Y₂]²` (definitions).
* `ProfileVelocityBudget`, with `angularValue`, `angularSlope`, `angularGradient`, and
  `ProfileVelocityBounds`: the polar form (8.51) of the numerical stream outside the inner box,
  the stored bounds of its angular profile and near the origin, the comparisons at each angle
  that give the coefficients of (8.52), and the comparisons of these numbers with the numbers of
  the three budgets (definitions).

## Relations

`FrozenProfile.linearHolderBound`, `FrozenProfile.nonlocalSupBound` and
`FrozenProfile.couplingCoefficient` are from `Interfaces/HolderBounds.lean`; `boxRegion`,
`farRegion`, `FrozenProfile.limitDamping`, `holderDegree` and `holderSlope` from
`Interfaces/FarFieldCertificates.lean`.

`Interfaces/Bundle.lean` has the two structures as the fields `NumericalBounds.separatedPair`
and `NumericalBounds.farPair`, and the domination of the nonlinear Hölder forcing by the tables
through the joint charge at each observed pair.
`Stability/HolderLargeDistance.lean` proves (D.16) on the separated pairs
(`SeparatedPairCertificates.holder`) and `Stability/HolderFarPairs.lean` on the far pairs
(`FarPairCertificates.holder_le`); `Stability/FarFieldGlue.lean` puts them together with the box.
`Interfaces/BoxCertificates.lean` uses the budgets in the glued tables. Modules of
`EulerBlowup/Boundary/Stability/` use `holderGapBound`.

## What stays open

The two structures are hypotheses: no field is proved here for a profile, and the paper prints
no values for these numbers. `ProfileVelocityBounds` is a hypothesis of stored data, the polar
form (8.51) of the numerical stream outside the inner box, the bounds of its angular profile
(Part II, Appendices C.2 and C.3) and of the velocity on the squares of (8.68), and of
comparisons of numbers; the decay bounds (8.52) and the bounds of the velocity of the three
budgets are proved from it (`Stability/FarFieldPolar.lean`, `Stability/FarFieldGlue.lean`).

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, (D.12)-(D.16), and
  Supplementary material I, Section 8 (cases (a.1)-(c)) and Sections 8.7-8.8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

open Classical in
/-- On a tested ordered pair include the assembled forcing; keep the raw value elsewhere. -/
def chargeOnOrderedPairs (region : ℝ^2 → ℝ^2 → Prop)
    (raw charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (j : Fin 3) (x z : ℝ^2) : ℝ :=
  if region x z ∧ x 0 ≤ z 0 ∧ x ≠ z then max (raw j x z) (charge j x z) else raw j x z

/-- The allocated cost covers the whole forcing at each retained observation. -/
theorem le_chargeOnOrderedPairs {region : ℝ^2 → ℝ^2 → Prop}
    (raw charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (j : Fin 3) {x z : ℝ^2}
    (used : region x z) (ordered : x 0 ≤ z 0) (distinct : x ≠ z) :
    charge j x z ≤ chargeOnOrderedPairs region raw charge j x z := by
  rw [chargeOnOrderedPairs, ite_eq_left ⟨used, ordered, distinct⟩]
  exact le_max_right _ _

/-- A valid raw allocation is preserved as a function, not just on tested pairs. -/
theorem chargeOnOrderedPairs_eq {region : ℝ^2 → ℝ^2 → Prop}
    (raw charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (paid : ∀ j x z, region x z →
      x 0 ≤ z 0 → x ≠ z → charge j x z ≤ raw j x z) :
    chargeOnOrderedPairs region raw charge = raw := by
  funext j x z
  unfold chargeOnOrderedPairs
  split_ifs with used
  · exact max_eq_left (paid j x z used.1 used.2.1 used.2.2)
  · rfl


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

/-- The separation and velocity bounds shared by the pair margin and its endpoint proof. -/
structure SeparatedPairGeometry where
  /-- The separation `ρ` (`R₁ = 5000` for case (c)). -/
  separation : ℝ
  /-- Lipschitz bounds for the two components of `ū^N` on separated pairs. -/
  velocityLipschitz : ℝ^2

/-- The tested pair has one nonlinear price, not two independently maximized endpoints. -/
structure SeparatedPairBudget where
  /-- The separation and the two directional velocity allowances of the pair. -/
  toSeparatedPairGeometry : SeparatedPairGeometry
  /-- The raw nonlinear price at the same component and ordered pair as the principal. -/
  nonlinear : Fin 3 → ℝ^2 → ℝ^2 → ℝ

section

variable (self : SeparatedPairBudget)

@[inherit_doc SeparatedPairGeometry.separation]
abbrev SeparatedPairBudget.separation :=
  self.toSeparatedPairGeometry.separation

@[inherit_doc SeparatedPairGeometry.velocityLipschitz]
abbrev SeparatedPairBudget.velocityLipschitz :=
  self.toSeparatedPairGeometry.velocityLipschitz

end

/-- Optional pointwise data for the sufficient proof through endpoint suprema. -/
structure SeparatedEndpointBudget extends SeparatedPairGeometry where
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

/-- The largest logarithmic gap-rate charge of the component caps along one direction. -/
def separatedGapPrice (j : Fin 3) (L : ℝ^2) : ℝ :=
  ⨆ h : {h : ℝ^2 // h ≠ 0}, holderGapRateModulus j h L * ‖h.val‖

namespace SeparatedEndpointBudget

variable (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
  (b : SeparatedEndpointBudget)

/-- The per-point total `S + N` at `y` with the energy level `E_*`. -/
def baseTotal (j : Fin 3) (y : ℝ^2) : ℝ :=
  P.holderPointBound A v j y energyThreshold + b.nonlinearPoint j y

/-- The per-point total `S + N + D Q E_*` at `y`. -/
def pointTotal (j : Fin 3) (y : ℝ^2) : ℝ :=
  b.baseTotal P A v j y + P.holderDampingGap j y * holderWeightRatio j y * energyThreshold

/-- Embed the endpoint proof by evaluating its nonlinear price on the observed pair. -/
def toSeparatedPairBudget (b : SeparatedEndpointBudget) : SeparatedPairBudget where
  toSeparatedPairGeometry := b.toSeparatedPairGeometry
  nonlinear := separatedNonlinearHolder b.nonlinearPoint b.gapModulus

end SeparatedEndpointBudget

namespace SeparatedPairBudget

/-- The factor `Y/(Y - √2 Y₂)` of Supplement I (8.67): a point beyond the box `[0, Y]²` is at
distance at least `|z|(Y - √2 Y₂)/Y` from the box `[0, Y₂]²`. -/
def farFactor (Y Y₂ : ℝ) : ℝ :=
  Y / (Y - √2 * Y₂)

end SeparatedPairBudget

namespace SeparatedPairGeometry

variable (P : FrozenProfile) (b : SeparatedPairGeometry)

/-- The bound `-c̄_l/2 + Γⱼ` of the gap rate of the numerical transport on separated pairs,
Both component caps are charged on the same displacement direction. -/
def gapDamping (j : Fin 3) : ℝ :=
  -(P.spatialRate / 2) + separatedGapPrice j b.velocityLipschitz

end SeparatedPairGeometry

namespace SeparatedEndpointBudget

open SeparatedPairBudget (farFactor)

variable (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
  (b : SeparatedEndpointBudget)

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

end SeparatedEndpointBudget

/-- The pairs of case (c) of Supplement I, Section 8: distance at least `ρ` and one point in the box
`[0, Y₂]²`. -/
def IsSeparatedPair (ρ Y₂ : ℝ) (x z : ℝ^2) : Prop :=
  x ∈ quadrant ∧ z ∈ quadrant ∧ ρ ≤ ‖x - z‖ ∧ (x ∈ boxRegion Y₂ ∨ z ∈ boxRegion Y₂)

/-- On separated pairs each component has its own bound on the velocity difference quotient,
`|ū^N_k(x) - ū^N_k(z)| ≤ b.velocityLipschitz k |x - z|`. Supplementary material I
(8.68). This is not a hypothesis: `ProfileVelocityBounds.separatedPair`
(`Stability/FarFieldGlue.lean`) proves it, by (8.68), from the stored bounds of the numerical
stream and the comparisons of `NumericalBounds.profileVelocity`. -/
def SeparatedPairBudget.IsVelocityLipschitz (P : FrozenProfile) (b : SeparatedPairBudget)
    (Y₂ : ℝ) : Prop :=
  ∀ x z, IsSeparatedPair b.separation Y₂ x z → ∀ k,
    |P.numericalVelocity x k - P.numericalVelocity z k| ≤ b.velocityLipschitz k * ‖x - z‖

/-- The separation geometry used in case (c). -/
structure SeparatedPairDomain (b : SeparatedPairBudget) (Y Y₂ : ℝ) : Prop where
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
  /-- The edge of the inner box is positive: `Y₂ > 0`. The paper prints `y_{N₂-1} > 10^{12}`,
  Supplementary material I, Section 8, case (b). -/
  inner_pos : 0 < Y₂

/-- Optional separate per-point envelopes. Their box and far comparisons imply the joint
observation, but they are not inputs of the bootstrap. -/
structure SeparatedEndpointTables (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : SeparatedEndpointBudget) (rate Y Y₂ : ℝ) : Prop where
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
  `|B̃_{ad,i}(z)|/|z|^{1/2}` for `|z|_∞ ≥ y_{N-1}` in Supplementary material I, Section 8.8.
  The paper prints no values. -/
  far : ∀ j, ∀ y ∈ farRegion Y, b.pointTotal P A v j y / √‖y‖ ≤ b.farPoint j ∧
    holderWeightRatio j y / √‖y‖ ≤ b.farRatio j ∧ b.baseTotal P A v j y / √‖y‖ ≤ b.farBase j ∧
    P.dampingCoefficient j (holderWeight j) y ≤ b.farDamping j ∧
    P.holderDampingGap j y ≤ b.farDampingGap j
  /-- At every base point `p` of the box, the final inequality (D.16) for all separated partners:
  the damping of `ψⱼ` at `p` and the bound `gapDamping` leave the margin
  `λ E_*` after the sup bounds of the forcing at `p` and at the partner, the cross term of the
  damping gap, and the bound `Θⱼ E_*` of the change of the gap rate by the perturbation velocity.
  Part I (D.15) and (D.16); Supplementary material I, (8.65)-(8.69). The paper prints no inequality
  of this form. -/
  boxCondition : ∀ j, ∀ p ∈ boxRegion Y, b.BoxCondition P A v rate Y Y₂ j p
  /-- The same inequality for a base point beyond the box, whose partner then lies in the inner box:
  one inequality per component between the far-field numbers, with the factor `Y/(Y - √2 Y₂)` of
  Supplementary material I (8.67). The paper prints no values. -/
  farCondition : ∀ j, b.FarCondition P rate Y Y₂ j

/-- On an ordered separated pair the actual first-base damping pays the two costs together.
Only the first base is observed by the glue. -/
structure SeparatedPairCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : SeparatedPairBudget) (rate Y Y₂ : ℝ) : Prop where
  /-- The geometric inequalities placing the separated pair relative to the two boxes. -/
  toSeparatedPairDomain : SeparatedPairDomain b Y Y₂
  /-- The sum uses the same component and endpoints before applying the rate test. -/
  holder : ∀ j x z, IsSeparatedPair b.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
    rate * energyThreshold ≤ -P.holderDampingCoefficient j x x z * energyThreshold
      - P.linearHolderBound A v j true x z energyThreshold -
      b.nonlinear j x z

/-- Largest off-diagonal allowance left by any nominal pair damping at the selected base.
Zero handles the empty observation domain. H1 proves finiteness. -/
def FrozenProfile.holderAllowance (P : FrozenProfile) (rate : ℝ) : ℝ :=
  sSup (insert 0 {c | ∃ (j : Fin 3) (x z : ℝ^2), x ∈ quadrant ∧ z ∈ quadrant ∧ x ≠ z ∧
    c = (-P.holderDampingCoefficient j x x z - rate) * energyThreshold})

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
  velocityGradient : Fin 2 → Fin 2 → ℝ
  /-- Bounds of the linear two-point coefficient `linearHolderBound`. -/
  linear : Fin 3 → ℝ
  /-- The nonlinear two-point table on far pairs. -/
  nonlinear : Fin 3 → ℝ^2 → ℝ^2 → ℝ

namespace FarPairBudget

variable (P : FrozenProfile) (b : FarPairBudget)

/-- The far-field bound of the damping `d^num_{j,L}(ψⱼ)` outside `[0, Y₂]²`. -/
def damping (j : Fin 3) : ℝ :=
  P.limitDamping j (holderDegree j) + (b.velocityRatio + b.velocityRadial) * holderSlope j +
    (if j = 0 then 0 else b.velocityStrain)

/-- The two component increments obtained by following coordinate legs outside the square. -/
def matrixIncrement (gradient : Fin 2 → Fin 2 → ℝ) (h : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 fun k ↦ gradient 0 k * |h 0| + gradient 1 k * |h 1|

/-- Dilation plus the joint gradient price on the actual displacement direction. -/
def gapDamping (j : Fin 3) (h : ℝ^2) : ℝ :=
  -(P.spatialRate / 2) + holderGapRateModulus j h (matrixIncrement b.velocityGradient h)

/-- At every point outside the inner box three numbers of `b` bound `|ū^N₁/x₁|`, `|v̄^N|/|x|` and
`|ū^N_x|`, both components of the profile velocity are differentiable, and each entry bounds
its coordinate derivative (the matrix bounds the gap rate of the numerical transport,
`d_{gᵢ,lin}`). Supplementary material I, (8.52) and Section 8.7.3. This is not a hypothesis:
`ProfileVelocityBounds.farPair` (`Stability/FarFieldGlue.lean`) proves it from the stored bounds
of the numerical stream and the comparisons of `NumericalBounds.profileVelocity`. -/
def IsVelocityBound (Y₂ : ℝ) : Prop :=
  (∀ x ∈ farRegion Y₂,
    |P.numericalVelocity x 0 / x 0| ≤ b.velocityRatio ∧
      |P.numericalVelocity x 1| / ‖x‖ ≤ b.velocityRadial ∧
      |P.numericalVelocityDeriv 0 0 x| ≤ b.velocityStrain) ∧
    ∀ x ∈ farRegion Y₂, ∀ k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ P.numericalVelocity y k) x ∧
        ∀ i : Fin 2, |(∂[i] (fun y ↦ P.numericalVelocity y k)) x| ≤ b.velocityGradient i k

end FarPairBudget

/-- The exterior observation used by the glue: base `x`, the nominal damping, and both costs. -/
def FrozenProfile.ExteriorPairMargin (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : FarPairBudget) (rate edge : ℝ) : Prop :=
  ∀ j, ∀ x ∈ farRegion edge, ∀ z ∈ farRegion edge, x 0 ≤ z 0 → x ≠ z →
    rate * energyThreshold ≤ -P.holderDampingCoefficient j x x z * energyThreshold -
      P.linearHolderBound A v j true x z energyThreshold - b.nonlinear j x z

/-- All exterior costs that can be selected at the first base, together with zero. -/
def FrozenProfile.exteriorPairCosts (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : FarPairBudget) (edge : ℝ) : Set ℝ :=
  insert 0 {c | ∃ j, ∃ x ∈ farRegion edge, ∃ z ∈ farRegion edge, x 0 ≤ z 0 ∧ x ≠ z ∧
    c = P.linearHolderBound A v j true x z energyThreshold + b.nonlinear j x z}

/-- The exterior (D.16) test at the base actually selected by the glued two-point table. -/
structure FarPairCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : FarPairBudget) (rate Y₂ : ℝ) : Prop where
  /-- At each ordered exterior pair the nominal damping pays both costs together. -/
  holder : P.ExteriorPairMargin A v b rate Y₂

/-! ### The stored bounds of the profile velocity -/

/-- The stored data of the profile velocity `ū^N = (-∂₂φ̄^N, ∂₁φ̄^N)`: the angular profile `f̄`
of the numerical stream outside the inner box, Supplementary material I (8.51), the signed
Cartesian derivative heights on each angular cell, the decay coefficients outside the inner box
in (8.52), and the sup bounds on the inner box,
which the Lipschitz bound (8.68) uses. -/
structure ProfileVelocityBudget where
  /-- The angular profile `f̄` of `φ̄^N = r^{2+ᾱ} f̄(β)` outside `[0, Y₂]²`, (8.51). -/
  angularProfile : ℝ → ℝ
  /-- Angular cell heights for the signed first Cartesian derivatives of the stream. -/
  angularValueCap : Fin 2 → ℝ → ℝ
  /-- Angular cell heights for the signed second Cartesian derivatives of the stream. -/
  angularGradientCap : Fin 2 → Fin 2 → ℝ → ℝ
  /-- The coefficients `aₖ` of `|ū^N_k(x)| ≤ aₖ |x|^{1+ᾱ}` outside `[0, Y₂]²`. -/
  value : Fin 2 → ℝ
  /-- The coefficients `a_{jk}` of `|∂ⱼū^N_k(x)| ≤ a_{jk} |x|^{ᾱ}` outside `[0, Y₂]²`. -/
  gradient : Fin 2 → Fin 2 → ℝ
  /-- Upper endpoint of the common cut used by the height and derivative prefix searches. -/
  smallSide : ℝ
  /-- Multiplier on the radial quotient in the separated partner price. -/
  partnerFactor : ℝ
  /-- Component heights on the closed small square. -/
  near : Fin 2 → ℝ
  /-- Componentwise radial quotient caps retained by the mesh calculation. -/
  ratio : Fin 2 → ℝ
  /-- Directional derivative caps on the mesh outside the open small square. -/
  boxGradient : Fin 2 → Fin 2 → ℝ

/-- Polar bounds of the numerical velocity and its Cartesian derivatives at the outer edge.
`ProfileVelocityBounds.farField` derives the one-point velocity estimates from these angular
comparisons. The separate mesh construction for a separated-pair secant is optional. -/
structure ProfileVelocityBounds (P : FrozenProfile) (a : ProfileVelocityBudget)
    (bF : FarFieldBudget) (Y Y₂ : ℝ) : Prop where
  /-- Outside the inner box, `φ̄^N(x) = |x|^{2+ᾱ} f̄(β)`, `β = arctan(x₂/x₁)`: the piecewise
  polynomial part of the profile is `0` there. Supplementary material I (8.51). -/
  polar : ∀ x ∈ farRegion Y₂, P.numericalStream x =
    ‖x‖ ^ (2 + P.farFieldExponent) * a.angularProfile (Real.arctan (x 1 / x 0))
  /-- Bounds of the signed velocity and derivative factors on angular cells, (8.51)–(8.52). -/
  angular_le : ∀ β ∈ Set.Ioo 0 (Real.pi / 2),
    (∀ k, |PolarStream.velocityFactor a.angularProfile P.farFieldExponent k β| ≤
      a.angularValueCap k β) ∧ ∀ j k,
        |PolarStream.gradientFactor a.angularProfile P.farFieldExponent j k β| ≤
          a.angularGradientCap j k β
  /-- At each angle of the open quadrant, the bound of the angular factor of `ū^N_k` is at most
  `aₖ`: the supremum over the angle of the bounds of (8.52) for the first derivatives of `φ̄^N`,
  Supplementary material I, Section 8.6. The paper prints no values of the coefficients. -/
  value_ge : ∀ β ∈ Set.Ioo 0 (Real.pi / 2), ∀ k,
    a.angularValueCap k β ≤ a.value k
  /-- At each angle of the open quadrant, the bound of the angular factor of `∂ⱼū^N_k` is at most
  `a_{jk}`: the supremum over the angle of the bounds of (8.52) for the second derivatives of
  `φ̄^N`, Supplementary material I, Section 8.6. The paper prints no values of the
  coefficients. -/
  gradient_ge : ∀ β ∈ Set.Ioo 0 (Real.pi / 2), ∀ j k,
    a.angularGradientCap j k β ≤ a.gradient j k
  /-- Horizontal angular factor divided by its direction cosine, scaled at the outer edge.
  A value bound or the integrated angular slope from the zero trace gives this quotient. -/
  farField_ratio : ∀ β ∈ Set.Ioo 0 (Real.pi / 2),
    |PolarStream.velocityFactor a.angularProfile P.farFieldExponent 0 β| / Real.cos β *
      Y ^ P.farFieldExponent ≤ bF.velocityRatio (bF.angularBin β)
  /-- The vertical component divided by the radius uses its own cell height at the outer edge. -/
  farField_radial : ∀ β ∈ Set.Ioo 0 (Real.pi / 2),
    a.angularValueCap 1 β * Y ^ P.farFieldExponent ≤ bF.velocityRadial (bF.angularBin β)
  /-- The nominal strain height in the observation cell, scaled at the outer cutoff `Y`, (8.52). -/
  farField_strain : ∀ β ∈ Set.Ioo 0 (Real.pi / 2),
    a.angularGradientCap 0 0 β * Y ^ P.farFieldExponent ≤ bF.velocityStrain (bF.angularBin β)
  /-- The two nominal shear heights on that same cell, scaled at the outer cutoff `Y`, (8.52). -/
  farField_shear : ∀ β ∈ Set.Ioo 0 (Real.pi / 2),
    a.angularGradientCap 0 1 β * Y ^ P.farFieldExponent ≤ bF.velocityShear 0 (bF.angularBin β) ∧
    a.angularGradientCap 1 0 β * Y ^ P.farFieldExponent ≤ bF.velocityShear 1 (bF.angularBin β)

/-- Optional mesh witnesses of the upper separated secant estimate in Supplement I (8.68).
The bootstrap tests the actual nominal damping, not a componentwise velocity modulus. -/
structure ProfileVelocityMesh (P : FrozenProfile) (a : ProfileVelocityBudget)
    (bS : SeparatedPairBudget) (Y Y₂ : ℝ) : Prop where
  /-- The height prefix covers the closed square up to the observed switch. -/
  near_le : ∀ y ∈ quadrant, y 0 ≤ a.smallSide → y 1 ≤ a.smallSide →
    ∀ k, |P.numericalVelocity y k| ≤ a.near k
  /-- A small endpoint uses the partner's price per unit gap or a direct increment bound. -/
  ratio_le : ∀ p q, IsSeparatedPair bS.separation Y₂ p q → p 0 < a.smallSide → p 1 < a.smallSide →
    ∀ k, |P.numericalVelocity q k| ≤
      (a.partnerFactor * max (a.ratio k) (a.value k * Y ^ P.farFieldExponent)) * ‖p - q‖ ∨
      |P.numericalVelocity p k - P.numericalVelocity q k| ≤ bS.velocityLipschitz k * ‖p - q‖
  /-- The derivative prefix omits only points strictly inside the observed switch square. -/
  boxGradient_le : ∀ y ∈ boxRegion Y, (a.smallSide ≤ y 0 ∨ a.smallSide ≤ y 1) → ∀ j k,
      |P.numericalVelocityDeriv j k y| ≤ a.boxGradient j k
  /-- The Lipschitz price in (8.68) keeps the two coordinate derivative caps of component `k`
  distinct before taking their Euclidean norm. The height and radial ratio use that same `k`,
  switching at the last mesh knot. -/
  separated : ∀ k,
    let cap := fun j ↦ max (a.boxGradient j k) (a.gradient j k * Y ^ P.farFieldExponent)
    max (√((cap 0) ^ 2 + (cap 1) ^ 2))
      (a.near k / bS.separation + a.partnerFactor *
        max (a.ratio k) (a.value k * Y ^ P.farFieldExponent)) ≤
        bS.velocityLipschitz k

/-- The nominal component price at the last common mesh knot includes twice the radial ratio.
Any smaller multiplier, in particular the ideal three halves, also fits this budget. -/
theorem ProfileVelocityBudget.separated_of_nominal_price (a : ProfileVelocityBudget)
    (b : SeparatedPairBudget) {edge exponent : ℝ} (k : Fin 2) (hEdge : 0 < edge)
    (hValue : 0 ≤ a.value k) (factor : a.partnerFactor ≤ 2)
    (price : let cap := fun j ↦ max (a.boxGradient j k) (a.gradient j k * edge ^ exponent)
             max (√((cap 0) ^ 2 + (cap 1) ^ 2))
               (a.near k / b.separation + 2 * max (a.ratio k) (a.value k * edge ^ exponent)) ≤
                 b.velocityLipschitz k) :
    let cap := fun j ↦ max (a.boxGradient j k) (a.gradient j k * edge ^ exponent)
    max (√((cap 0) ^ 2 + (cap 1) ^ 2))
      (a.near k / b.separation + a.partnerFactor *
        max (a.ratio k) (a.value k * edge ^ exponent)) ≤
        b.velocityLipschitz k := by
  dsimp only at price ⊢
  have hV := le_max_of_le_right (b := a.ratio k)
    (mul_nonneg hValue (Real.rpow_pos_of_pos hEdge exponent).le)
  exact (max_le_max_left _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right factor hV))).trans price

section

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
  {b : SeparatedPairBudget} {rate Y Y₂ : ℝ} (self : SeparatedPairCertificates P A v b rate Y Y₂)

@[inherit_doc SeparatedPairDomain.separation_pos]
abbrev SeparatedPairCertificates.separation_pos :=
  self.toSeparatedPairDomain.separation_pos

@[inherit_doc SeparatedPairDomain.cover]
abbrev SeparatedPairCertificates.cover :=
  self.toSeparatedPairDomain.cover

@[inherit_doc SeparatedPairDomain.farFactor_pos]
abbrev SeparatedPairCertificates.farFactor_pos :=
  self.toSeparatedPairDomain.farFactor_pos

@[inherit_doc SeparatedPairDomain.inner_pos]
abbrev SeparatedPairCertificates.inner_pos := self.toSeparatedPairDomain.inner_pos

include self in
/-- The inner radius is nonnegative because the separated-pair domain requires it to be positive. -/
theorem SeparatedPairCertificates.inner_nonneg : 0 ≤ Y₂ := self.toSeparatedPairDomain.inner_pos.le

end

end Boussinesq.BoundaryBlowup
