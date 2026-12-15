/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.FarFieldRatios

/-!
# The pointwise stability conditions in the far field

## Motivation

Why do the pointwise stability conditions (D.4), (D.6) and (D.10) hold at the points beyond the
box `[0, Y]²`, where no table is given? This module derives them at every such point from finitely
many far-field numbers (step 4 of the outline, the bootstrap; question `bb-steps`).

## The idea

Chen and Hou, Supplementary material I, Section 8.6: outside the box of the mesh, here `[0, Y]²`,
the stability conditions (D.4), (D.6) and (D.10) of Part I, Appendix D.1 follow from finitely many
numbers. Each condition has three terms; for example (D.4) is
`λ E_* ≤ -d^num_{i,L}(φᵢ) E_* - Lᵢ(φᵢ) - NFᵢ(φᵢ)`. With `FarFieldCertificates P br bf b rate Y`,
the strain and the off-diagonal shear have bounds in the angular cell containing the point.

* The damping. Each weight of the energy is a sum of terms `c |x₁|^a |x|^b` with `c ≥ 0`, so by
  Euler's identity, for `c̄_l ≥ 0`, its damping is at most the limit damping `d_{i,M}` of
  Supplement I (8.64) plus terms with the profile velocity, at every point of the quadrant. Beyond
  the box the profile velocity terms are bounded by numbers.
* The linear bounds (D.2), (D.5), (D.7). Split the bad term into its local coupling and its
  nonlocal part at the same point. The former uses the shear bound for this angular cell; the
  latter enters the sum unchanged. Gluing needs a uniform bound only on the total cost.
  The joint margin supplies it because its upper damping has an angle-independent lower bound.
* The nonlinear bounds (D.3), (D.5), (D.9). The transport of the weight is bounded through the
  exponents of the terms of the weight, the stretching through the weight ratios, and the tables
  of the finite-rank nonlinearity, of the local residual and of the residual operator by a number.

The condition for the actual bound formulas, with the margin `λ E_*`, then follows from one
comparison per component at each exterior point. A cell envelope for the combined price suffices.

In the far field the bound of the damping is the limit damping `d_{i,M}` of Supplement I (8.64)
plus the profile velocity terms, and the stretching `3 |U_x(0)|` of `ξ₁` enters with coefficient
one; with all other far-field numbers zero, the margin conditions reduce to the limits (D.11). So
a far-field inequality of the third component implies its limit in (D.11) at a finite radius,
without a limit along a ray. This is proved here for the growing weights
(`FarFieldCertificates.farField_grow`).

## Main results

All results below are for all profiles, budgets, rates and edges `Y` with the hypothesis
`FarFieldCertificates P br bf b rate Y`. The first three groups hold at all points of
`farRegion Y`.

* `FarFieldCertificates.dampingCoefficient_decayWeight_le`,
  `FarFieldCertificates.dampingCoefficient_axisWeight_le`,
  `FarFieldCertificates.dampingCoefficient_growWeight_le`: the damping of each weight is at most
  its far-field bound `b.decayDamping P i x`, `b.axisDamping P x`, `b.growDamping P i x` (all far
  points).
* `FarFieldCertificates.decayTotal_le`, `FarFieldCertificates.axisTotal_le`,
  `FarFieldCertificates.growTotal_le`: the three unscaled sums have finite uniform bounds (all
  exterior points). `FarFieldCertificates.exists_exteriorGradient_le` bounds all three gradient
  tables using just the two decaying temperature rows.
* `FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le`, `FarFieldCertificates.grow_le`:
  (D.4), (D.6) and (D.10) for the actual bound formulas, with the margin `λ E_*` (all far points,
  nonnegative forcing tables).
* `FarFieldCertificates.farField_grow`: the inequality of (D.11) for the growing weights, between
  the rates of the profile and `λ` (all profiles and budgets with the hypothesis, nonnegative
  forcing tables and a nonnegative growing-weight residual table of the third component).

## Relations

The hypothesis `FarFieldCertificates`, the regions `boxRegion`, `farRegion`, the numbers
`FarFieldBudget` with their far-field values (`FarFieldBudget.decayDamping`,
`FarFieldBudget.angularLinear`, `ResidualBudget.nonlinearDecay` and the axis and growing versions)
and the constants `decayRatioBound`, `axisRatioBound`, `growRatioBound` are defined in
`Interfaces/FarFieldCertificates.lean`. The bounds of the damping and of the transport of a weight
at every point of the quadrant are `FrozenProfile.dampingCoefficient_decayWeight_le`,
`weightTransportBound_decayWeight_le` and their axis and growing versions
(`Stability/FarFieldWeights.lean`). The ratios of the weights are bounded in
`Stability/FarFieldRatios.lean`, and `μ_{g,i} W_{i,g,i} ≤ 1` is
`growScale_mul_growRatio_self_le_one` (`Stability/GrowingWeights.lean`).

`inequalityCertificates_glue` (`Stability/FarFieldGlue.lean`) uses
`FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le` and `FarFieldCertificates.grow_le`
for the glued tables at the points beyond the box, and the three total allowances
for the common bound of the tables; it gives `Certificates.inequality`, which the bootstrap
uses. The three bounds of the damping are used only in this module. `lt_norm_of_mem_farRegion` is
also used in `Stability/HolderLargeDistance.lean`, `FrozenProfile.decayLinearBound_nonneg` in
`Stability/BudgetNonneg.lean`, and `FrozenProfile.strainBound_nonneg` there and in
`Stability/RelaxedTables.lean`.

For 3D Euler, `farDampingMargin_pos` (`EulerBlowup/Boundary/Stability/NonlinearStability.lean`)
uses `FarFieldCertificates.farField_grow`.

## What stays open

The hypothesis `FarFieldCertificates` is not proved here; in the bundle it is the field
`NumericalBounds.farField`, with `Y = B.boxEdge`. The three
combined inequalities are not verified here. The bounds of the profile velocity beyond the box
(`FarFieldBudget.IsVelocityBound`) are a hypothesis of the theorems here;
`ProfileVelocityBounds.farField` (`Stability/FarFieldGlue.lean`) proves them from the stored
bounds of the numerical stream. The forcing tables
are assumed nonnegative (`ForcingBudget.Nonneg`, for the bundle `Certificates.forcing_nonneg`).
The radius `2^{45}`, beyond which the ratios of the weights have the constants used here, belongs
to this formalization; the papers do not print it. Of the two inequalities (D.11) only the one for
the growing weights is stated here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, (D.2)-(D.11), and
  Supplementary material I, Section 8.6.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- A point outside the box `[0, Y]²` has `|x| > Y`. -/
theorem lt_norm_of_mem_farRegion {Y : ℝ} {x : ℝ^2} (hx : x ∈ farRegion Y) : Y < ‖x‖ := by
  have h₀ : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h₁ : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  rcases hx.2 with h | h
  · exact h.trans_le ((le_abs_self _).trans h₀)
  · exact h.trans_le ((le_abs_self _).trans h₁)

/-- The bad term splits into its coupling part and its nonlocal part (`X = 0`). -/
theorem FrozenProfile.badTermBound_eq_add (P : FrozenProfile) (ρ : ℝ^2 → ℝ) (X : Fin 3 → ℝ)
    (K : VelocityComponent → ℝ) (i : Fin 3) (x : ℝ^2) :
    P.badTermBound ρ X K i x = P.badTermBound ρ 0 K i x +
      ![X 1, |P.numericalVelocityDeriv 0 1 x| * X 2, |P.numericalVelocityDeriv 1 0 x| * X 1] i := by
  fin_cases i <;> simp [FrozenProfile.badTermBound] <;> ring

/-- The linear bound `Lᵢ(φᵢ)` of (D.2) is nonnegative on the quadrant for nonnegative forcing tables
and `E ≥ 0`. -/
theorem FrozenProfile.decayLinearBound_nonneg (P : FrozenProfile) {bf : ForcingBudget}
    (hbf : bf.Nonneg) {E : ℝ} (hE : 0 ≤ E) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ P.decayLinearBound bf E i x := by
  obtain ⟨hvv, hpv, -⟩ := hbf x hx
  have hφ := (decayWeight_pos i hx).le
  have hX : ∀ j, 0 ≤ decayCoupling i E x j := fun j ↦
    mul_nonneg (div_nonneg hφ (decayWeight_pos j hx).le) hE
  exact P.badTermBound_nonneg hx hφ hX (fun f ↦ add_nonneg (mul_nonneg (hvv f) hE) (hpv f)) i

/-- The bound `a = μ₆ E_* + |u_x(ε̄)(0)|` is nonnegative. -/
theorem FrozenProfile.strainBound_nonneg (P : FrozenProfile) : 0 ≤ P.strainBound := by
  unfold FrozenProfile.strainBound
  have : (0 : ℝ) ≤ scalarScale 2 := by norm_num [scalarScale]
  have : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  positivity

private theorem decaySlope_nonneg (i : Fin 3) (j : Fin 2) : 0 ≤ decaySlope i j := by
  fin_cases i <;> fin_cases j <;> norm_num [decaySlope]

private theorem axisSlope_nonneg (j : Fin 2) : 0 ≤ axisSlope j := by
  fin_cases j <;> norm_num [axisSlope]

/-- The bound `stretchBound a k X` is nonnegative for nonnegative inputs. -/
theorem stretchBound_nonneg {a : ℝ} {k X : Fin 3 → ℝ} (ha : 0 ≤ a) (hk : ∀ j, 0 ≤ k j)
    (hX : ∀ j, 0 ≤ X j) (i : Fin 3) : 0 ≤ stretchBound a k X i := by
  have := hk 0
  have := hk 1
  have := hk 2
  have := hX 0
  have := hX 1
  have := hX 2
  fin_cases i
  · change 0 ≤ a * X 0
    positivity
  · change 0 ≤ (a + k 0) * X 1 + k 1 * X 2
    positivity
  · change 0 ≤ k 2 * X 1 + (3 * a + k 0) * X 2
    positivity

namespace FarFieldCertificates

variable {P : FrozenProfile} {br : ResidualBudget} {bf : ForcingBudget} {b : FarFieldBudget}
  {rate Y : ℝ}

/-- The far region lies beyond `2^{45}`. -/
theorem le_norm (hF : FarFieldCertificates P br bf b rate Y) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    2 ^ 45 ≤ ‖x‖ :=
  hF.radius.trans (lt_norm_of_mem_farRegion hx).le

/-! ### The damping -/

/-- The three far velocity budgets bound the correction to any leading damping term. -/
theorem velocityCorrection_le (hv : b.IsVelocityBound P Y) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ farRegion Y) (d : ℝ) :
    d + |P.numericalVelocity x 0 / x 0| * decaySlope i 0 +
        |P.numericalVelocity x 1| / ‖x‖ * decaySlope i 1 +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) ≤
      d + b.velocityRatio (b.binAt x) * decaySlope i 0 +
      b.velocityRadial (b.binAt x) * decaySlope i 1 +
        (if i = 0 then 0 else b.velocityStrain (b.binAt x)) := by
  obtain ⟨h₀, h₁, h₂, -, -⟩ := hv x hx
  have e₀ := mul_le_mul_of_nonneg_right h₀ (decaySlope_nonneg i 0)
  have e₁ := mul_le_mul_of_nonneg_right h₁ (decaySlope_nonneg i 1)
  have e₂ : (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) ≤
      if i = 0 then 0 else b.velocityStrain (b.binAt x) := by
    split_ifs
    · exact le_rfl
    · exact h₂
  linarith

/-- The damping of `φᵢ` on the far region is at most `b.decayDamping P i x`: the limit damping
`d_{i,M}` of the largest degree of `φᵢ` plus the far-field bounds of the profile velocity terms.
This is the first of the three terms of (D.4) beyond the box. Proof: the bound of the damping at
every point of the quadrant (`FrozenProfile.dampingCoefficient_decayWeight_le`), in which
`|ū^N₁/x₁|`, `|v̄^N|/|x|` and `|ū^N_x|` are replaced by their far-field bounds
(`FarFieldBudget.IsVelocityBound`). -/
theorem dampingCoefficient_decayWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    (hv : b.IsVelocityBound P Y) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient i (decayWeight i) x ≤ b.decayDamping P i x :=
  (P.dampingCoefficient_decayWeight_le hF.spatialRate_nonneg i hx.1).trans
    (velocityCorrection_le hv i hx _)

/-- The damping of `φ_{g,i}` on the far region is at most `b.growDamping P i x`: the limit damping
`d_{i,M}` of the largest degree of `φ_{g,i}` plus the far-field bounds of the profile velocity
terms. This is the first of the three terms of (D.10) beyond the box. Proof: the bound of the
damping at every point of the quadrant (`FrozenProfile.dampingCoefficient_growWeight_le`), in
which `|ū^N₁/x₁|`, `|v̄^N|/|x|` and `|ū^N_x|` are replaced by their far-field bounds
(`FarFieldBudget.IsVelocityBound`). -/
theorem dampingCoefficient_growWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    (hv : b.IsVelocityBound P Y) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient i (growWeight i) x ≤ b.growDamping P i x :=
  (P.dampingCoefficient_growWeight_le hF.spatialRate_nonneg i hx.1).trans
    (velocityCorrection_le hv i hx _)

/-- The damping of `φ₄` on the far region is at most `b.axisDamping P x`: the limit damping of the
largest degree `-2/3` of `φ₄` plus the far-field bounds of the profile velocity terms. This is the
first of the three terms of (D.6) beyond the box. Proof: the bound of the damping at every point
of the quadrant (`FrozenProfile.dampingCoefficient_axisWeight_le`), in which `|ū^N₁/x₁|` and
`|v̄^N|/|x|` are replaced by their far-field bounds (`FarFieldBudget.IsVelocityBound`). -/
theorem dampingCoefficient_axisWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    (hv : b.IsVelocityBound P Y) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient 0 axisWeight x ≤ b.axisDamping P x := by
  obtain ⟨h₀, h₁, -, -, -⟩ := hv x hx
  have h := P.dampingCoefficient_axisWeight_le hF.spatialRate_nonneg hx.1
  have e₀ := mul_le_mul_of_nonneg_right h₀ (axisSlope_nonneg 0)
  have e₁ := mul_le_mul_of_nonneg_right h₁ (axisSlope_nonneg 1)
  unfold FarFieldBudget.axisDamping
  linarith

/-! ### The weight ratios as multipliers -/

private theorem div_mul_le_of_le {u v c E : ℝ} (hv : 0 < v) (hE : 0 ≤ E) (h : u ≤ c * v) :
    u / v * E ≤ c * E :=
  mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).2 h) hE

private theorem le_div_of_mul_le' {u μ c : ℝ} (hμ : 0 < μ) (h : μ * u ≤ c) : u ≤ c / μ := by
  rw [le_div_iff₀ hμ]; linarith

/-- For either energy weight, the shear and the component height are charged at the same point. -/
theorem badTermBound_le_localCoupling (hv : b.IsVelocityBound P Y) {x : ℝ^2} (hx : x ∈ farRegion Y)
    (ρ : ℝ^2 → ℝ) (X : Fin 3 → ℝ) (hX : ∀ k, 0 ≤ X k) (K : VelocityComponent → ℝ)
    (i : Fin 3) {cap : ℝ} (hn : P.badTermBound ρ 0 K i x ≤ cap) :
    P.badTermBound ρ X K i x ≤ b.localCoupling i x X + cap := by
  obtain ⟨-, -, -, h₃, h₄⟩ := hv x hx
  rw [P.badTermBound_eq_add, add_comm (b.localCoupling ..)]
  refine add_le_add hn ?_
  fin_cases i
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right h₃ (hX 2)
  · exact mul_le_mul_of_nonneg_right h₄ (hX 1)

/-! ### The decaying weights -/

private theorem le_linearAllowance {limit damping scale linear other : ℝ} (hs : 0 < scale)
    (hd : limit ≤ damping)
    (h : rate * energyThreshold ≤ -damping * energyThreshold - scale * linear - other) :
    linear ≤ FarFieldBudget.linearAllowance limit rate scale other := by
  apply (le_div_iff₀ hs).2
  linarith only [h, mul_le_mul_of_nonneg_right hd energyThreshold_pos.le]

private theorem limit_le_regularDamping (hv : b.IsVelocityBound P Y) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ farRegion Y) (d : ℝ) :
    d ≤ d + b.velocityRatio (b.binAt x) * decaySlope i 0 +
      b.velocityRadial (b.binAt x) * decaySlope i 1 +
      (if i = 0 then 0 else b.velocityStrain (b.binAt x)) := by
  obtain ⟨hu, hv, hs, -, -⟩ := hv x hx
  have hu₀ := mul_nonneg ((abs_nonneg _).trans hu) (decaySlope_nonneg i 0)
  have hv₀ := mul_nonneg ((div_nonneg (abs_nonneg _) (norm_nonneg _)).trans hv)
    (decaySlope_nonneg i 1)
  have hs₀ := (abs_nonneg _).trans hs
  split_ifs <;> linarith

private theorem localCoupling_nonneg (hv : b.IsVelocityBound P Y) {x : ℝ^2}
    (hx : x ∈ farRegion Y) (i : Fin 3) {X : Fin 3 → ℝ} (hX : ∀ j, 0 ≤ X j) :
    0 ≤ b.localCoupling i x X := by
  obtain ⟨-, -, -, h₀, h₁⟩ := hv x hx
  fin_cases i
  · exact hX 1
  · exact mul_nonneg ((abs_nonneg _).trans h₀) (hX 2)
  · exact mul_nonneg ((abs_nonneg _).trans h₁) (hX 1)

private theorem decayLinearBound_le_angularLinear (hv : b.IsVelocityBound P Y) (i : Fin 3)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.decayLinearBound bf energyThreshold i x ≤ b.angularLinear P (decayWeight i)
      (decayCoupling i energyThreshold x) (bf.remainderBound energyThreshold x) i x :=
  badTermBound_le_localCoupling hv hx _ _ (fun k ↦ mul_nonneg
    (div_nonneg (decayWeight_pos i hx.1).le (decayWeight_pos k hx.1).le) energyThreshold_pos.le)
    _ i le_rfl

/-- The two temperature rows control all three gradient prices because their off-diagonal
transfer coefficients are strictly positive. No lower bound on a spatial weight ratio enters. -/
theorem gradient_le_of_decay_stretch {a : ℝ} {k : Fin 3 → ℝ} {price : Fin 3 → ℝ}
    (ha : 0 ≤ a) (hk : ∀ j, 0 ≤ k j)
    (hs : ∀ i, stretchBound a k (fun j ↦ decayRatioBound i j * energyThreshold) i ≤ price i)
    (j : Fin 3) : k j ≤ max (price 1 / energyThreshold)
      (max (price 1 / (decayRatioBound 1 2 * energyThreshold))
        (price 2 / (decayRatioBound 2 1 * energyThreshold))) := by
  have h₁ := hs 1
  have h₂ := hs 2
  have he := energyThreshold_pos
  have hp : 0 < decayRatioBound 1 2 := by norm_num [decayRatioBound]
  have hq : 0 < decayRatioBound 2 1 := by norm_num [decayRatioBound]
  change (a + k 0) * (1 * energyThreshold) + k 1 * (decayRatioBound 1 2 * energyThreshold) ≤
    price 1 at h₁
  change k 2 * (decayRatioBound 2 1 * energyThreshold) + (3 * a + k 0) * (1 * energyThreshold) ≤
    price 2 at h₂
  simp only [one_mul] at h₁ h₂
  have hdiag := mul_nonneg (add_nonneg ha (hk 0)) he.le
  fin_cases j
  · refine le_trans ((le_div_iff₀ he).2 ?_) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) he.le).trans
      ((le_add_of_nonneg_right (mul_nonneg (hk 1) (mul_nonneg hp.le he.le))).trans h₁)
  · refine le_trans ((le_div_iff₀ (mul_pos hp he)).2 ?_)
      ((le_max_left _ _).trans (le_max_right _ _))
    exact (le_add_of_nonneg_left hdiag).trans h₁
  · refine le_trans ((le_div_iff₀ (mul_pos hq he)).2 ?_)
      ((le_max_right _ _).trans (le_max_right _ _))
    exact (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ 3 * a + k 0 by linarith [hk 0])
      he.le)).trans h₂

/-- A pointwise exterior comparison also bounds the perturbation gradient uniformly in
space. Nonnegative decaying residuals can be dropped in this finiteness estimate. -/
theorem exists_exteriorGradient_le (hF : FarFieldCertificates P br bf b rate Y)
    (hv : b.IsVelocityBound P Y) (hbf : bf.Nonneg)
    (hr : ∀ i, ∀ x ∈ quadrant, 0 ≤ br.decay i x) :
    ∃ M : ℝ, ∀ x ∈ farRegion Y, ∀ j, bf.strainFreeGradient j x ≤ M := by
  let price (i : Fin 3) := -(P.limitDamping i (decayDegree i) + rate) * energyThreshold
  refine ⟨max (price 1 / energyThreshold) (max (price 1 / (decayRatioBound 1 2 * energyThreshold))
    (price 2 / (decayRatioBound 2 1 * energyThreshold))), fun x hx j ↦ ?_⟩
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  apply gradient_le_of_decay_stretch (price := price) P.strainBound_nonneg hsg _ j
  intro i
  have hd := mul_le_mul_of_nonneg_right (limit_le_regularDamping hv i hx
    (P.limitDamping i (decayDegree i))) energyThreshold_pos.le
  have hl := (P.decayLinearBound_nonneg hbf energyThreshold_pos.le i hx.1).trans
    (decayLinearBound_le_angularLinear hv i hx)
  have ht := mul_nonneg (add_nonneg (mul_nonneg (htr 0) (decaySlope_nonneg i 0))
    (mul_nonneg (htr 1) (decaySlope_nonneg i 1))) energyThreshold_pos.le
  have hm := hF.decay i x hx
  unfold ResidualBudget.nonlinearDecay FarFieldBudget.decayDamping at hm
  dsimp only [price]
  obtain ⟨hf, ho⟩ := (hbf x hx.1).2.2.2.2 i
  have hrest : 0 ≤ br.exteriorDecayRest bf i x := add_nonneg (add_nonneg hf (hr i x hx.1)) ho
  linarith only [hd, hl, ht, hm, hrest]

/-- **(D.3) in the far field**: `NFᵢ(φᵢ) ≤ br.nonlinearDecay bf x a E_* i` on `farRegion Y`, with
`a = μ₆ E_* + |u_x(ε̄)(0)|`, for nonnegative forcing tables. This is the third of the three terms
of (D.4) beyond the box. Proof: the transport of the weight is bounded by the slopes of `φᵢ` and
the far-field bounds of the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_decayWeight_le`);
the stretching by the gradient prices at the observation and the ratios `φ₂/φ₃ ≤ 1/1.71`,
`φ₃/φ₂ ≤ 3.8`; all residual terms are evaluated at the observation. -/
theorem decayNonlinearBound_le (hbf : bf.Nonneg)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    decayNonlinearBound br bf P.strainBound energyThreshold i x ≤
      br.nonlinearDecay bf x P.strainBound energyThreshold i := by
  have hE := energyThreshold_pos
  have ha := P.strainBound_nonneg
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  have hw₀ := decayWeight_pos 0 hx.1
  have hw₁ := decayWeight_pos 1 hx.1
  have hw₂ := decayWeight_pos 2 hx.1
  -- the transport of the weight
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) (decayWeight i) x *
      energyThreshold ≤ (bf.transportRatio 0 x * decaySlope i 0 + bf.transportRatio 1 x *
        decaySlope i 1) * energyThreshold := by
    exact mul_le_mul_of_nonneg_right (weightTransportBound_decayWeight_le i htr hx.1) hE.le
  -- the stretching
  have hS : stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
      (decayCoupling i energyThreshold x) i ≤
      stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
        (fun j ↦ decayRatioBound i j * energyThreshold) i := by
    fin_cases i
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.zero_eta,
        Matrix.cons_val_zero, div_self hw₀.ne', one_mul, le_refl]
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        div_self hw₁.ne', one_mul]
      have h₂ := div_mul_le_of_le hw₂ hE.le (decayWeight_one_le hx.1)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (hsg 1))
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
        Matrix.cons_val_zero, div_self hw₂.ne', one_mul]
      have h₁ := div_mul_le_of_le hw₁ hE.le (decayWeight_two_le hx.1)
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (hsg 2)) le_rfl
  unfold decayNonlinearBound ResidualBudget.nonlinearDecay ResidualBudget.exteriorDecayRest
  linarith

/-- **(D.4) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{i,L}(φᵢ) E_* - Lᵢ(φᵢ) - NFᵢ(φᵢ)` for the actual bound formulas, for nonnegative
forcing tables. `inequalityCertificates_glue` uses it for the glued tables at the points beyond
the box.
Proof: use the damping and nonlinear bounds and charge the local and nonlocal linear terms
at this very point. -/
theorem decay_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient i (decayWeight i) x * energyThreshold -
      P.decayLinearBound bf energyThreshold i x -
      decayNonlinearBound br bf P.strainBound energyThreshold i x := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_decayWeight_le hv i hx) hE.le
  have := hF.decay i x hx
  have hlin := decayLinearBound_le_angularLinear (bf := bf) hv i hx
  have := decayNonlinearBound_le (P := P) (br := br) hbf i hx
  linarith

/-! ### The axis weight -/

/-- Separate upper bounds on the two prices are sufficient if their sum fits the same row. -/
theorem angularLinear_le_of_caps {ρ : ℝ^2 → ℝ} {X : Fin 3 → ℝ} {K : VelocityComponent → ℝ}
    {i : Fin 3} {x : ℝ^2} {localCap nonlocalCap paid : ℝ}
    (hl : b.localCoupling i x X ≤ localCap) (hn : P.badTermBound ρ 0 K i x ≤ nonlocalCap)
    (hs : localCap + nonlocalCap ≤ paid) : b.angularLinear P ρ X K i x ≤ paid :=
  (add_le_add hl hn).trans hs

/-- The former scalar axis price dominates the joint observation beyond the ratio threshold. -/
theorem angularLinear_axis_le_of_cap {x : ℝ^2} (hx : x ∈ quadrant) (hr : 2 ^ 45 ≤ ‖x‖)
    {K : VelocityComponent → ℝ} {cap : ℝ} (hn : P.badTermBound axisWeight 0 K 0 x ≤ cap) :
    b.angularLinear P axisWeight (axisCoupling energyThreshold x) K 0 x ≤
      axisRatioBound * energyThreshold + cap := by
  apply angularLinear_le_of_caps (nonlocalCap := cap) _ hn le_rfl
  exact div_mul_le_of_le (decayWeight_pos 1 hx) energyThreshold_pos.le (axisWeight_le_far hx hr)

private theorem axisLinearBound_eq_angularLinear (x : ℝ^2) :
    P.axisLinearBound bf energyThreshold x = b.angularLinear P axisWeight
      (axisCoupling energyThreshold x) (bf.remainderBound energyThreshold x) 0 x := by
  unfold FrozenProfile.axisLinearBound FarFieldBudget.angularLinear
  rw [P.badTermBound_eq_add]
  exact add_comm ..

private theorem limit_le_axisDamping (hv : b.IsVelocityBound P Y) {x : ℝ^2}
    (hx : x ∈ farRegion Y) : P.limitDamping 0 axisDegree ≤ b.axisDamping P x := by
  obtain ⟨hu, hv, -, -, -⟩ := hv x hx
  unfold FarFieldBudget.axisDamping
  have hu₀ := mul_nonneg ((abs_nonneg _).trans hu) (axisSlope_nonneg 0)
  have hv₀ := mul_nonneg ((div_nonneg (abs_nonneg _) (norm_nonneg _)).trans hv)
    (axisSlope_nonneg 1)
  linarith

/-- **(D.5), nonlinear part, in the far field**: `NF₁(φ₄) ≤ br.nonlinearAxis bf x a E_*` on
`farRegion Y`, for nonnegative forcing tables. This is the nonlinear term of (D.6) beyond the box.
Proof: the transport of the weight is bounded by the slopes of `φ₄` and the far-field bounds of
the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_axisWeight_le`); the stretching term
`a (τ₁/√2) E_*` does not depend on the point; the residual table and the tables of the
finite-rank nonlinearity and of the residual operator are charged at the observation. -/
theorem axisNonlinearBound_le (hbf : bf.Nonneg)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    axisNonlinearBound br bf P.strainBound energyThreshold x ≤
      br.nonlinearAxis bf x P.strainBound energyThreshold := by
  have hE := energyThreshold_pos
  obtain ⟨-, -, htr, -, -⟩ := hbf x hx.1
  have hτ : (0 : ℝ) ≤ holderCoupling / √2 * energyThreshold := by
    have : (0 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
    positivity
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) axisWeight x *
      (holderCoupling / √2 * energyThreshold) ≤ (bf.transportRatio 0 x * axisSlope 0 +
        bf.transportRatio 1 x * axisSlope 1) * (holderCoupling / √2 * energyThreshold) := by
    exact mul_le_mul_of_nonneg_right (weightTransportBound_axisWeight_le htr hx.1) hτ
  unfold axisNonlinearBound ResidualBudget.nonlinearAxis ResidualBudget.exteriorAxisRest
  simp only [stretchBound, axisCoupling, Matrix.cons_val_zero]
  linarith

/-- **(D.6) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{1,L}(φ₄) E_* - (√2/τ₁)(L₁(φ₄) + NF₁(φ₄))` for the actual bound formulas, for
nonnegative forcing tables. `inequalityCertificates_glue` uses it for the glued tables at the
points beyond the box.
Proof: use the damping and nonlinear bounds and charge the local and nonlocal linear terms
at this very point. -/
theorem axis_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient 0 axisWeight x * energyThreshold -
      √2 / holderCoupling * (P.axisLinearBound bf energyThreshold x +
        axisNonlinearBound br bf P.strainBound energyThreshold x) := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_axisWeight_le hv hx) hE.le
  have hc : (0 : ℝ) ≤ √2 / holderCoupling := by
    have : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
    positivity
  have h₁ := le_of_eq (axisLinearBound_eq_angularLinear (P := P) (b := b) (bf := bf) x)
  have h₂ := axisNonlinearBound_le (P := P) (br := br) hbf hx
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc
  have := hF.axis x hx
  linarith

/-! ### The growing weights -/

private theorem growLinearBound_le_angularLinear (hv : b.IsVelocityBound P Y) (i : Fin 3)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.growLinearBound bf energyThreshold i x ≤ b.angularLinear P (growWeight i)
      (fun j ↦ growRatio j i x * energyThreshold) (bf.remainderBound energyThreshold x) i x :=
  badTermBound_le_localCoupling hv hx _ _
    (fun j ↦ mul_nonneg (growRatio_nonneg j i hx.1) energyThreshold_pos.le) _ i le_rfl

/-- **(D.9) in the far field**: `μ_{g,i} NFᵢ(φ_{g,i}) ≤ br.nonlinearGrow bf x a E_* i` on
`farRegion Y`, for nonnegative forcing tables. This is the nonlinear term of (D.10) beyond the
box. Proof: the transport of the weight is bounded by the slopes of `φ_{g,i}` and the far-field
bounds of the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_growWeight_le`); in the
stretching the transfer weights satisfy `μ_{g,j} W_{j,g,j} ≤ 1`, `μ_{g,2} W_{3,g,2} ≤ 1/1.71` and
`μ_{g,3} W_{2,g,3} ≤ 3.8`; the remaining tables are charged at the observation. -/
theorem growNonlinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    growNonlinearBound br bf P.strainBound energyThreshold i x ≤
      br.nonlinearGrow bf x P.strainBound energyThreshold i := by
  have hE := energyThreshold_pos
  have ha := P.strainBound_nonneg
  have hR := hF.le_norm hx
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  -- the transport of the weight
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) (growWeight i) x *
      energyThreshold ≤ (bf.transportRatio 0 x * decaySlope i 0 + bf.transportRatio 1 x *
        decaySlope i 1) * energyThreshold := by
    exact mul_le_mul_of_nonneg_right (weightTransportBound_growWeight_le i htr hx.1) hE.le
  -- the diagonal transfer weights: `W_{j,g,j} ≤ 1/μ_{g,j}`
  have hW : ∀ j, growRatio j j x * energyThreshold ≤ 1 / growScale j * energyThreshold :=
    fun j ↦ mul_le_mul_of_nonneg_right
      (le_div_of_mul_le' (growScale_pos j) (growScale_mul_growRatio_self_le_one j hx.1)) hE.le
  -- the stretching, with the far-field bounds of the transfer weights and of the gradient tables
  have hS : stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
      (fun j ↦ growRatio j i x * energyThreshold) i ≤
      stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
        (fun j ↦ growRatioBound i j * energyThreshold) i := by
    fin_cases i
    · simp only [stretchBound, growRatioBound, Fin.zero_eta, Matrix.cons_val_zero]
      exact mul_le_mul_of_nonneg_left (hW 0) ha
    · simp only [stretchBound, growRatioBound, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 1) (growScale_mul_growRatio_two_one_le hx.1)) hE.le
      exact add_le_add (mul_le_mul_of_nonneg_left (hW 1) (add_nonneg ha (hsg 0)))
        (mul_le_mul_of_nonneg_left hg (hsg 1))
    · simp only [stretchBound, growRatioBound, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 2) (growScale_mul_growRatio_one_two_le hx.1)) hE.le
      exact add_le_add (mul_le_mul_of_nonneg_left hg (hsg 2))
        (mul_le_mul_of_nonneg_left (hW 2) (by linarith [hsg 0]))
  -- the stretching and the remainder carry the factor `μ_{g,i}`, the transport does not
  have hμ := growScale_pos i
  unfold growNonlinearBound ResidualBudget.nonlinearGrow
  unfold ResidualBudget.exteriorGrowRest
  nlinarith only [hT, mul_le_mul_of_nonneg_left hS hμ.le]

/-- **(D.10) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{i,L}(φ_{g,i}) E_* - μ_{g,i} Lᵢ(φ_{g,i}) - μ_{g,i} NFᵢ(φ_{g,i})` for the actual
bound formulas (`growNonlinearBound` is the scaled bound), for nonnegative forcing tables.
`inequalityCertificates_glue` uses it for the glued tables at the points beyond the box.
Proof: use the damping and nonlinear bounds and charge the local and nonlocal linear terms
at this very point. -/
theorem grow_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient i (growWeight i) x * energyThreshold -
      growScale i * P.growLinearBound bf energyThreshold i x -
      growNonlinearBound br bf P.strainBound energyThreshold i x := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_growWeight_le hv i hx) hE.le
  have hlin := growLinearBound_le_angularLinear (bf := bf) hv i hx
  have h₁ := mul_le_mul_of_nonneg_left hlin (growScale_pos i).le
  have := hF.grow i x hx
  have := hF.growNonlinearBound_le hbf i hx
  linarith

/-- A uniform bound on the whole physical price for the decaying weight. It need not be
split into sharp uniform bounds on the two terms. -/
theorem decayTotal_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.decayLinearBound bf energyThreshold i x +
      decayNonlinearBound br bf P.strainBound energyThreshold i x ≤
      P.exteriorAllowance i (decayDegree i) rate 1 := by
  refine le_linearAllowance (by norm_num : (0 : ℝ) < 1) (limit_le_regularDamping hv i hx _) ?_
  have hm := hF.decay i x hx
  unfold FarFieldBudget.decayDamping at hm
  linarith only [hm, decayLinearBound_le_angularLinear (bf := bf) hv i hx,
    decayNonlinearBound_le (P := P) (br := br) hbf i hx]

/-- The same finite allowance for the axis quantity, with its own normalization. -/
theorem axisTotal_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.axisLinearBound bf energyThreshold x +
      axisNonlinearBound br bf P.strainBound energyThreshold x ≤
      P.exteriorAllowance 0 axisDegree rate (√2 / holderCoupling) := by
  have hs : (0 : ℝ) < √2 / holderCoupling := div_pos (Real.sqrt_pos.2 (by norm_num))
    (by norm_num [holderCoupling])
  refine le_linearAllowance hs (limit_le_axisDamping hv hx) ?_
  rw [axisLinearBound_eq_angularLinear (b := b)]
  linarith only [hF.axis x hx, mul_le_mul_of_nonneg_left
    (axisNonlinearBound_le (P := P) (br := br) hbf hx) hs.le]

/-- Gluing uses the unscaled growing table, not the scaled nonlinear price of (D.9). -/
theorem growTotal_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.growLinearBound bf energyThreshold i x +
      growNonlinearBound br bf P.strainBound energyThreshold i x / growScale i ≤
      P.exteriorAllowance i (growDegree i) rate (growScale i) := by
  have hs := growScale_pos i
  refine le_linearAllowance hs (limit_le_regularDamping hv i hx _) ?_
  rw [mul_add, mul_div_cancel₀ _ hs.ne']
  have hm := hF.grow i x hx
  unfold FarFieldBudget.growDamping at hm
  linarith only [hm, mul_le_mul_of_nonneg_left (growLinearBound_le_angularLinear (bf := bf) hv i hx)
    hs.le, hF.growNonlinearBound_le hbf i hx]

/-- In the Euler tail only the nonlocal growing term is needed. The transport, stretching and
local linear charges are nonnegative; retain the residual at the observation. -/
theorem growNonlocal_add_rest_le (hF : FarFieldCertificates P br bf b rate Y)
    (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.badTermBound (growWeight i) 0 (bf.remainderBound energyThreshold x) i x +
        br.exteriorGrowRest bf i x ≤ P.exteriorAllowance i (growDegree i) rate (growScale i) := by
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  have he := energyThreshold_pos.le
  have hs := growScale_pos i
  have hT := mul_nonneg (add_nonneg (mul_nonneg (htr 0) (decaySlope_nonneg i 0))
    (mul_nonneg (htr 1) (decaySlope_nonneg i 1))) he
  have hX (j : Fin 3) : 0 ≤ growRatioBound i j * energyThreshold := by
    apply mul_nonneg _ he
    fin_cases i <;> fin_cases j <;> norm_num [growRatioBound, growScale]
  have hS := mul_nonneg hs.le (stretchBound_nonneg P.strainBound_nonneg hsg hX i)
  have hL := mul_nonneg hs.le (localCoupling_nonneg hv hx i fun j ↦
    mul_nonneg (growRatio_nonneg j i hx.1) he)
  refine le_linearAllowance hs (limit_le_regularDamping hv i hx _) ?_
  have hm := hF.grow i x hx
  unfold FarFieldBudget.growDamping FarFieldBudget.angularLinear ResidualBudget.nonlinearGrow at hm
  linarith only [hm, hT, hS, hL]

/-- The growing margin bounds each of its two nonnegative tail charges by the same number. -/
theorem growPieces_le (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hb : bf.Nonneg) (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) (hr : 0 ≤ br.grow i x) :
    let cap := P.exteriorAllowance i (growDegree i) rate (growScale i)
    P.badTermBound (growWeight i) 0 (bf.remainderBound energyThreshold x) i x ≤ cap ∧
      br.exteriorGrowRest bf i x ≤ cap := by
  have joint := hF.growNonlocal_add_rest_le hv hb i hx
  obtain ⟨hvv, hpv, -, -, hfo⟩ := hb x hx.1
  have hn := P.badTermBound_nonneg hx.1 (growWeight_pos i hx.1).le (fun _ ↦ le_rfl)
    (fun f ↦ add_nonneg (mul_nonneg (hvv f) energyThreshold_pos.le) (hpv f)) i
  have hq : 0 ≤ br.exteriorGrowRest bf i x := add_nonneg (mul_nonneg
    (div_nonneg (growWeight_pos i hx.1).le (decayWeight_pos i hx.1).le)
    (add_nonneg (hfo i).1 (hfo i).2)) hr
  exact ⟨(le_add_of_nonneg_right hq).trans joint, (le_add_of_nonneg_left hn).trans joint⟩

private theorem stretch_le_of_gradient_le {a : ℝ} {k l X : Fin 3 → ℝ}
    (hk : ∀ j, k j ≤ l j) (hX : ∀ j, 0 ≤ X j) (i : Fin 3) :
    stretchBound a k X i ≤ stretchBound a l X i := by
  fin_cases i
  · exact le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hk 0)) (hX 1))
      (mul_le_mul_of_nonneg_right (hk 1) (hX 2))
  · exact add_le_add (mul_le_mul_of_nonneg_right (hk 2) (hX 1))
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hk 0)) (hX 2))

/-- Larger transport and gradient prices give sufficient exterior tests. In particular the
old caps suffice if they also dominate the three joint residual charges. -/
theorem nonlinearPrices_le_of_caps {p q : ResidualBudget} {f g : ForcingBudget} {x z : ℝ^2}
    {a E : ℝ} (hE : 0 ≤ E) (ht : ∀ j, f.transportRatio j x ≤ g.transportRatio j z)
    (hk : ∀ j, f.strainFreeGradient j x ≤ g.strainFreeGradient j z) (i : Fin 3)
    (rd : p.exteriorDecayRest f i x ≤ q.exteriorDecayRest g i z)
    (ra : p.exteriorAxisRest f x ≤ q.exteriorAxisRest g z)
    (rg : p.exteriorGrowRest f i x ≤ q.exteriorGrowRest g i z) :
    p.nonlinearDecay f x a E i ≤ q.nonlinearDecay g z a E i ∧
    p.nonlinearAxis f x a E ≤ q.nonlinearAxis g z a E ∧
    p.nonlinearGrow f x a E i ≤ q.nonlinearGrow g z a E i := by
  have transport (slope : Fin 2 → ℝ) (hs : ∀ j, 0 ≤ slope j) :
      f.transportRatio 0 x * slope 0 + f.transportRatio 1 x * slope 1 ≤
        g.transportRatio 0 z * slope 0 + g.transportRatio 1 z * slope 1 :=
    add_le_add (mul_le_mul_of_nonneg_right (ht 0) (hs 0))
      (mul_le_mul_of_nonneg_right (ht 1) (hs 1))
  have hd := mul_le_mul_of_nonneg_right (transport _ (decaySlope_nonneg i)) hE
  have ha := mul_le_mul_of_nonneg_right (transport _ axisSlope_nonneg)
    (mul_nonneg (div_nonneg (show 0 ≤ (holderCoupling : ℝ) by norm_num [holderCoupling])
      (Real.sqrt_nonneg 2)) hE)
  have dpos (j : Fin 3) : 0 ≤ decayRatioBound i j * E := by
    apply mul_nonneg _ hE
    fin_cases i <;> fin_cases j <;> norm_num [decayRatioBound]
  have gpos (j : Fin 3) : 0 ≤ growRatioBound i j * E := by
    apply mul_nonneg _ hE
    fin_cases i <;> fin_cases j <;> norm_num [growRatioBound, growScale]
  exact ⟨add_le_add (add_le_add hd (stretch_le_of_gradient_le hk dpos i)) rd,
    add_le_add (add_le_add ha le_rfl) ra,
    add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add (stretch_le_of_gradient_le hk gpos i)
      rg) (growScale_pos i).le)⟩

/-! ### The limits (D.11) -/

/-- A point of the far region: `(Y + 1, 1)`. -/
private theorem exists_mem_farRegion (hF : FarFieldCertificates P br bf b rate Y) :
    ∃ x, x ∈ farRegion Y := by
  have hY : (0 : ℝ) < Y := lt_of_lt_of_le (by positivity) hF.radius
  exact ⟨!₂[Y + 1, 1], ⟨⟨by simp; linarith, by simp⟩, Or.inl (by simp)⟩⟩

/-- **(D.11) for the growing weights from the far-field certificate**: the far-field (D.10) for
`ξ₁ φ_{g,3}` at a finite radius implies
`λ ≤ -(c̄_l α_{g,n} + 2 c̄_ω^N) - 3 (μ₆ E_* + |u_x(ε̄)(0)|)`, for nonnegative forcing tables and a
nonnegative growing-weight residual table of `ξ`. Part I derives this inequality from (D.10) on
the whole quadrant by a limit along a ray; here no limit is needed. (The log-derivative of
`φ_{g,3}` is below its largest degree `α_{g,n}` at every point of the quadrant and tends to it
along a ray only at infinity; the far-field certificate uses Euler's bound instead, which holds at
every point.) The 3D Euler estimate takes the positivity of its far damping margin from this
inequality (`farDampingMargin_pos`). Proof: in the far-field inequality of the third component the
bound of the damping is at least the limit damping `c̄_l α_{g,n} + 2 c̄_ω^N`, the linear bound is
nonnegative, and the scaled nonlinear bound is at least `3 (μ₆ E_* + |u_x(ε̄)(0)|) E_*`, because
the far-field bound of `μ_{g,3} W_{3,g,3}` is `1`. -/
theorem farField_grow (hF : FarFieldCertificates P br bf b rate Y) (hv : b.IsVelocityBound P Y)
    (hbf : bf.Nonneg) (hres : ∀ x ∈ quadrant, 0 ≤ br.grow 2 x) :
    rate ≤ -(P.spatialRate * growExponent + 2 * P.numericalVorticityRate) -
      3 * (scalarScale 2 * energyThreshold + |P.poissonStrain|) := by
  have hE := energyThreshold_pos
  have hμ := growScale_pos 2
  have ha := P.strainBound_nonneg
  -- the bounds of the far-field numbers are read at one point of the far region
  obtain ⟨x, hx⟩ := hF.exists_mem_farRegion
  obtain ⟨hvv, hpv, htr, hsg, hfr⟩ := hbf x hx.1
  have hnl0 : 0 ≤ P.badTermBound (growWeight 2) 0 (bf.remainderBound energyThreshold x) 2 x :=
    P.badTermBound_nonneg hx.1 (growWeight_pos 2 hx.1).le (fun _ ↦ le_rfl)
      (fun f ↦ add_nonneg (mul_nonneg (hvv f) hE.le) (hpv f)) 2
  -- the far-field damping is at least the limit damping: the velocity terms are nonnegative
  have hd := limit_le_regularDamping hv 2 hx (P.limitDamping 2 (growDegree 2))
  change P.spatialRate * growExponent + 2 * P.numericalVorticityRate ≤ b.growDamping P 2 x at hd
  have hl : 0 ≤ b.angularLinear P (growWeight 2) (fun j ↦ growRatio j 2 x * energyThreshold)
      (bf.remainderBound energyThreshold x) 2 x :=
    add_nonneg (localCoupling_nonneg hv hx 2 fun j ↦
      mul_nonneg (growRatio_nonneg j 2 hx.1) hE.le) hnl0
  -- the scaled far-field nonlinear bound contains `3 a E_*`: `μ_{g,3}` cancels in the stretching
  have hn : 3 * P.strainBound * energyThreshold ≤
      br.nonlinearGrow bf x P.strainBound energyThreshold 2 := by
    unfold ResidualBudget.nonlinearGrow stretchBound
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, growRatioBound,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have t₀ := htr 0
    have t₁ := htr 1
    have k₀ := hsg 0
    have k₂ := hsg 2
    have hfr2 := hfr 2
    have hr0 : 0 ≤ br.exteriorGrowRest bf 2 x := by
      have := div_nonneg (growWeight_pos 2 hx.1).le (decayWeight_pos 2 hx.1).le
      exact add_nonneg (mul_nonneg this (add_nonneg hfr2.1 hfr2.2)) (hres x hx.1)
    have e : growScale 2 * ((3 * P.strainBound + bf.strainFreeGradient 0 x) *
        (1 / growScale 2 * energyThreshold)) =
        (3 * P.strainBound + bf.strainFreeGradient 0 x) * energyThreshold := by
      field_simp
    have : 0 ≤ (bf.transportRatio 0 x * decaySlope 2 0 + bf.transportRatio 1 x * decaySlope 2 1) *
        energyThreshold := by
      have := decaySlope_nonneg 2 0; have := decaySlope_nonneg 2 1; positivity
    have : 0 ≤ growScale 2 * (bf.strainFreeGradient 2 x * (38 / 10 / growScale 2 *
        energyThreshold) + br.exteriorGrowRest bf 2 x) := by positivity
    nlinarith
  -- the far-field inequality (D.10) of the third component, then division by `E_*`
  have h := hF.grow 2 x hx
  have key : rate * energyThreshold ≤ (-(P.spatialRate * growExponent +
      2 * P.numericalVorticityRate) - 3 * P.strainBound) * energyThreshold := by
    nlinarith [mul_nonneg hμ.le hl]
  have := le_of_mul_le_mul_right key hE
  unfold FrozenProfile.strainBound at this
  exact this

end FarFieldCertificates

end Boussinesq.BoundaryBlowup
