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
each term has a bound that is the same at every point of `farRegion Y`.

* The damping. Each weight of the energy is a sum of terms `c |x₁|^a |x|^b` with `c ≥ 0`, so by
  Euler's identity, for `c̄_l ≥ 0`, its damping is at most the limit damping `d_{i,M}` of
  Supplement I (8.64) plus terms with the profile velocity, at every point of the quadrant. Beyond
  the box the profile velocity terms are bounded by numbers.
* The linear bounds (D.2), (D.5), (D.7). The bound of the bad term is the sum of a coupling part
  and a nonlocal part (`FrozenProfile.badTermBound_eq_add`). The coupling part contains ratios of
  the weights, which are bounded by constants for `|x| ≥ 2^{45}` (`decayWeight_zero_le_far`,
  `axisWeight_le_far` and the transfer-weight bounds). The nonlocal part is bounded by a number.
* The nonlinear bounds (D.3), (D.5), (D.9). The transport of the weight is bounded through the
  exponents of the terms of the weight, the stretching through the weight ratios, and the tables
  of the finite-rank nonlinearity, of the local residual and of the residual operator by a number.

The condition for the actual bound formulas, with the margin `λ E_*`, then follows from one
inequality between the far-field numbers for each component.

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
  its far-field bound `b.decayDamping P i`, `b.axisDamping P`, `b.growDamping P i` (all far
  points).
* `FarFieldCertificates.decayLinearBound_le`, `FarFieldCertificates.decayNonlinearBound_le`,
  `FarFieldCertificates.axisLinearBound_le`, `FarFieldCertificates.axisNonlinearBound_le`,
  `FarFieldCertificates.growLinearBound_le`, `FarFieldCertificates.growNonlinearBound_le`: the
  bounds (D.2), (D.3), (D.5), (D.7), (D.9) at the level `E_*` are at most their far-field values
  (all far points; the nonlinear bounds need nonnegative forcing tables).
* `FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le`, `FarFieldCertificates.grow_le`:
  (D.4), (D.6) and (D.10) for the actual bound formulas, with the margin `λ E_*` (all far points,
  nonnegative forcing tables).
* `FarFieldCertificates.farField_grow`: the inequality of (D.11) for the growing weights, between
  the rates of the profile and `λ` (all profiles and budgets with the hypothesis, nonnegative
  forcing tables and a nonnegative growing-weight residual table of the third component).

## Relations

The hypothesis `FarFieldCertificates`, the regions `boxRegion`, `farRegion`, the numbers
`FarFieldBudget` with their far-field values (`FarFieldBudget.decayDamping`,
`FarFieldBudget.linearDecay`, `FarFieldBudget.nonlinearDecay` and the axis and growing versions)
and the constants `decayRatioBound`, `axisRatioBound`, `growRatioBound` are defined in
`Interfaces/FarFieldCertificates.lean`. The bounds of the damping and of the transport of a weight
at every point of the quadrant are `FrozenProfile.dampingCoefficient_decayWeight_le`,
`weightTransportBound_decayWeight_le` and their axis and growing versions
(`Stability/FarFieldWeights.lean`). The ratios of the weights are bounded in
`Stability/FarFieldRatios.lean`, and `μ_{g,i} W_{i,g,i} ≤ 1` is
`growScale_mul_growRatio_self_le_one` (`Stability/GrowingWeights.lean`).

`inequalityCertificates_glue` (`Stability/FarFieldGlue.lean`) uses
`FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le` and `FarFieldCertificates.grow_le`
for the glued tables at the points beyond the box, and the six bounds of the linear and nonlinear
terms for the common bound of the tables; it gives `Certificates.inequality`, which the bootstrap
uses. The three bounds of the damping are used only in this module. `lt_norm_of_mem_farRegion` is
also used in `Stability/HolderLargeDistance.lean`, `FrozenProfile.decayLinearBound_nonneg` in
`Stability/BudgetNonneg.lean`, and `FrozenProfile.strainBound_nonneg` there and in
`Stability/RelaxedTables.lean`.

For 3D Euler, `farDampingMargin_pos` (`EulerBlowup/Boundary/Stability/NonlinearStability.lean`)
uses `FarFieldCertificates.farField_grow`.

## What stays open

The hypothesis `FarFieldCertificates` is not proved here; in the bundle it is the field
`NumericalBounds.farField`, with `Y = B.boxEdge`. Its numbers are not computed: the bounds of the
profile velocity, of the nonlocal parts of the bad terms, of the forcing tables and of the
remainders beyond the box, and the three families of inequalities between them. The forcing tables
are assumed nonnegative (`ForcingBudget.Nonneg`, in the bundle `NumericalBounds.forcing_nonneg`).
The radius `2^{45}`, beyond which the ratios of the weights have the constants used here, belongs
to this formalization; the papers do not print it. Of the two inequalities (D.11) only the one for
the growing weights is stated here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1, (D.2)-(D.11), and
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
and `E ≥ 0`: both of its bounds are. -/
theorem FrozenProfile.decayLinearBound_nonneg (P : FrozenProfile) {bf : ForcingBudget}
    (hbf : bf.Nonneg) {E : ℝ} (hE : 0 ≤ E) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ P.decayLinearBound bf E i x := by
  obtain ⟨hvv, hpv, -, -, -, hU⟩ := hbf x hx
  have hφ := (decayWeight_pos i hx).le
  have hX : ∀ j, 0 ≤ decayCoupling i E x j := fun j ↦
    mul_nonneg (div_nonneg hφ (decayWeight_pos j hx).le) hE
  exact le_min
    (P.badTermBound_nonneg hx hφ hX (fun f ↦ add_nonneg (mul_nonneg (hvv f) hE) (hpv f)) i)
    (add_nonneg (P.badTermBound_nonneg hx hφ hX hpv i) (mul_nonneg (hU i) hE))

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

namespace FarFieldCertificates

variable {P : FrozenProfile} {br : ResidualBudget} {bf : ForcingBudget} {b : FarFieldBudget}
  {rate Y : ℝ}

/-- The far region lies beyond `2^{45}`. -/
theorem le_norm (hF : FarFieldCertificates P br bf b rate Y) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    2 ^ 45 ≤ ‖x‖ :=
  hF.radius.trans (lt_norm_of_mem_farRegion hx).le

/-! ### The damping -/

/-- The damping of `φᵢ` on the far region is at most `b.decayDamping P i`: the limit damping
`d_{i,M}` of the largest degree of `φᵢ` plus the far-field bounds of the profile velocity terms.
This is the first of the three terms of (D.4) beyond the box. Proof: the bound of the damping at
every point of the quadrant (`FrozenProfile.dampingCoefficient_decayWeight_le`), in which
`|ū^N₁/x₁|`, `|v̄^N|/|x|` and `|ū^N_x|` are replaced by their far-field bounds
(`FarFieldCertificates.velocity`). -/
theorem dampingCoefficient_decayWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient i (decayWeight i) x ≤ b.decayDamping P i := by
  obtain ⟨h₀, h₁, h₂, -, -⟩ := hF.velocity x hx
  have h := P.dampingCoefficient_decayWeight_le hF.spatialRate_nonneg i hx.1
  have e₀ := mul_le_mul_of_nonneg_right h₀ (decaySlope_nonneg i 0)
  have e₁ := mul_le_mul_of_nonneg_right h₁ (decaySlope_nonneg i 1)
  have e₂ : (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) ≤
      if i = 0 then 0 else b.velocityStrain := by
    split_ifs
    · exact le_rfl
    · exact h₂
  unfold FarFieldBudget.decayDamping
  linarith

/-- The damping of `φ_{g,i}` on the far region is at most `b.growDamping P i`: the limit damping
`d_{i,M}` of the largest degree of `φ_{g,i}` plus the far-field bounds of the profile velocity
terms. This is the first of the three terms of (D.10) beyond the box. Proof: the bound of the
damping at every point of the quadrant (`FrozenProfile.dampingCoefficient_growWeight_le`), in
which `|ū^N₁/x₁|`, `|v̄^N|/|x|` and `|ū^N_x|` are replaced by their far-field bounds
(`FarFieldCertificates.velocity`). -/
theorem dampingCoefficient_growWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient i (growWeight i) x ≤ b.growDamping P i := by
  obtain ⟨h₀, h₁, h₂, -, -⟩ := hF.velocity x hx
  have h := P.dampingCoefficient_growWeight_le hF.spatialRate_nonneg i hx.1
  have e₀ := mul_le_mul_of_nonneg_right h₀ (decaySlope_nonneg i 0)
  have e₁ := mul_le_mul_of_nonneg_right h₁ (decaySlope_nonneg i 1)
  have e₂ : (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) ≤
      if i = 0 then 0 else b.velocityStrain := by
    split_ifs
    · exact le_rfl
    · exact h₂
  unfold FarFieldBudget.growDamping
  linarith

/-- The damping of `φ₄` on the far region is at most `b.axisDamping P`: the limit damping of the
largest degree `-2/3` of `φ₄` plus the far-field bounds of the profile velocity terms. This is the
first of the three terms of (D.6) beyond the box. Proof: the bound of the damping at every point
of the quadrant (`FrozenProfile.dampingCoefficient_axisWeight_le`), in which `|ū^N₁/x₁|` and
`|v̄^N|/|x|` are replaced by their far-field bounds (`FarFieldCertificates.velocity`). -/
theorem dampingCoefficient_axisWeight_le (hF : FarFieldCertificates P br bf b rate Y)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.dampingCoefficient 0 axisWeight x ≤ b.axisDamping P := by
  obtain ⟨h₀, h₁, -, -, -⟩ := hF.velocity x hx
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

/-! ### The decaying weights -/

/-- **(D.2) in the far field**: `Lᵢ(φᵢ) ≤ b.linearDecay E_* i` on `farRegion Y`. This is the
second of the three terms of (D.4) beyond the box. Proof: `Lᵢ(φᵢ)` is at most its term-by-term
bound, which is a coupling part plus a nonlocal part (`FrozenProfile.badTermBound_eq_add`). In the
coupling part `φ₁ ≤ 1.2 · 10⁻³ φ₂` for `|x| ≥ 2^{45}`, `φ₂ ≤ φ₃/1.71` and `φ₃ ≤ 3.8 φ₂`
(`decayWeight_zero_le_far`, `decayWeight_one_le`, `decayWeight_two_le`), and `|v̄^N_x|`, `|ū^N_y|`
have far-field bounds. The nonlocal part is at most `b.decayNonlocal i`. -/
theorem decayLinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ farRegion Y) :
    P.decayLinearBound bf energyThreshold i x ≤ b.linearDecay energyThreshold i := by
  have hE := energyThreshold_pos
  have hR := hF.le_norm hx
  obtain ⟨-, -, -, h₃, h₄⟩ := hF.velocity x hx
  have hnl := (hF.nonlocal x hx).1 i
  have hw₀ := decayWeight_pos 0 hx.1
  have hw₁ := decayWeight_pos 1 hx.1
  have hw₂ := decayWeight_pos 2 hx.1
  unfold FrozenProfile.decayLinearBound FarFieldBudget.linearDecay
  refine (min_le_left _ _).trans ?_
  rw [P.badTermBound_eq_add]
  have hc : ![decayCoupling i energyThreshold x 1,
        |P.numericalVelocityDeriv 0 1 x| * decayCoupling i energyThreshold x 2,
        |P.numericalVelocityDeriv 1 0 x| * decayCoupling i energyThreshold x 1] i ≤
      ![decayRatioBound 0 1 * energyThreshold,
        b.velocityShear 0 * (decayRatioBound 1 2 * energyThreshold),
        b.velocityShear 1 * (decayRatioBound 2 1 * energyThreshold)] i := by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, decayCoupling, decayRatioBound,
        Matrix.cons_val_one]
      exact div_mul_le_of_le hw₁ hE.le (decayWeight_zero_le_far hx.1 hR)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, decayCoupling,
        decayRatioBound, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact mul_le_mul h₃ (div_mul_le_of_le hw₂ hE.le (decayWeight_one_le hx.1))
        (by positivity) ((abs_nonneg _).trans h₃)
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        decayCoupling, decayRatioBound, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact mul_le_mul h₄ (div_mul_le_of_le hw₁ hE.le (decayWeight_two_le hx.1))
        (by positivity) ((abs_nonneg _).trans h₄)
  linarith

/-- **(D.3) in the far field**: `NFᵢ(φᵢ) ≤ b.nonlinearDecay a E_* i` on `farRegion Y`, with
`a = μ₆ E_* + |u_x(ε̄)(0)|`, for nonnegative forcing tables. This is the third of the three terms
of (D.4) beyond the box. Proof: the transport of the weight is bounded by the slopes of `φᵢ` and
the far-field bounds of the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_decayWeight_le`);
the stretching by the far-field bounds of the gradient tables and the ratios `φ₂/φ₃ ≤ 1/1.71`,
`φ₃/φ₂ ≤ 3.8`; the tables of the finite-rank nonlinearity, the local residual and the residual
operator by `b.decayRemainder i`. -/
theorem decayNonlinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    decayNonlinearBound br bf P.strainBound energyThreshold i x ≤
      b.nonlinearDecay P.strainBound energyThreshold i := by
  have hE := energyThreshold_pos
  have ha := P.strainBound_nonneg
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  obtain ⟨htr', hsg'⟩ := hF.forcing x hx
  have hrem := (hF.remainder x hx).1 i
  have hw₀ := decayWeight_pos 0 hx.1
  have hw₁ := decayWeight_pos 1 hx.1
  have hw₂ := decayWeight_pos 2 hx.1
  -- the transport of the weight
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) (decayWeight i) x *
      energyThreshold ≤ (b.transportRatio 0 * decaySlope i 0 + b.transportRatio 1 *
        decaySlope i 1) * energyThreshold := by
    refine mul_le_mul_of_nonneg_right ((weightTransportBound_decayWeight_le i htr hx.1).trans ?_)
      hE.le
    exact add_le_add (mul_le_mul_of_nonneg_right (htr' 0) (decaySlope_nonneg i 0))
      (mul_le_mul_of_nonneg_right (htr' 1) (decaySlope_nonneg i 1))
  -- the stretching
  have hS : stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
      (decayCoupling i energyThreshold x) i ≤
      stretchBound P.strainBound b.strainFreeGradient
        (fun j ↦ decayRatioBound i j * energyThreshold) i := by
    have hk := fun j ↦ (hsg j).trans (hsg' j)
    fin_cases i
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.zero_eta,
        Matrix.cons_val_zero, div_self hw₀.ne', one_mul, le_refl]
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        div_self hw₁.ne', one_mul]
      have h₂ := div_mul_le_of_le hw₂ hE.le (decayWeight_one_le hx.1)
      have h₂' : 0 ≤ decayWeight 1 x / decayWeight 2 x * energyThreshold := by positivity
      have := hsg 0; have := hsg 1; have := hsg' 0; have := hsg' 1
      nlinarith [mul_le_mul (hsg' 1) h₂ h₂' (hk 1)]
    · simp only [stretchBound, decayCoupling, decayRatioBound, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
        Matrix.cons_val_zero, div_self hw₂.ne', one_mul]
      have h₁ := div_mul_le_of_le hw₁ hE.le (decayWeight_two_le hx.1)
      have h₁' : 0 ≤ decayWeight 2 x / decayWeight 1 x * energyThreshold := by positivity
      have := hsg 0; have := hsg 2; have := hsg' 0; have := hsg' 2
      nlinarith [mul_le_mul (hsg' 2) h₁ h₁' (hk 2)]
  unfold decayNonlinearBound FarFieldBudget.nonlinearDecay
  linarith

/-- **(D.4) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{i,L}(φᵢ) E_* - Lᵢ(φᵢ) - NFᵢ(φᵢ)` for the actual bound formulas, for nonnegative
forcing tables. `inequalityCertificates_glue` uses it for the glued tables at the points beyond
the box. Proof: the three terms are within their far-field values
(`dampingCoefficient_decayWeight_le`, `decayLinearBound_le`, `decayNonlinearBound_le`), and the
inequality between these numbers is the field `FarFieldCertificates.decay`. -/
theorem decay_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg) (i : Fin 3)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient i (decayWeight i) x * energyThreshold -
      P.decayLinearBound bf energyThreshold i x -
      decayNonlinearBound br bf P.strainBound energyThreshold i x := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_decayWeight_le i hx) hE.le
  have := hF.decay i
  have := hF.decayLinearBound_le i hx
  have := hF.decayNonlinearBound_le hbf i hx
  linarith

/-! ### The axis weight -/

/-- **(D.5), linear part, in the far field**: `L₁(φ₄) ≤ b.linearAxis E_*` on `farRegion Y`. This is
the linear term of (D.6) beyond the box. Proof: `L₁(φ₄)` is a coupling part plus a nonlocal part
(`FrozenProfile.badTermBound_eq_add`). The coupling part is `(φ₄/φ₂) E_*` with `φ₄ ≤ 1.1016 φ₂`
for `|x| ≥ 2^{45}` (`axisWeight_le_far`), and the nonlocal part is at most `b.axisNonlocal`. -/
theorem axisLinearBound_le (hF : FarFieldCertificates P br bf b rate Y) {x : ℝ^2}
    (hx : x ∈ farRegion Y) :
    P.axisLinearBound bf energyThreshold x ≤ b.linearAxis energyThreshold := by
  have hE := energyThreshold_pos
  have hnl := (hF.nonlocal x hx).2.1
  have hw₁ := decayWeight_pos 1 hx.1
  unfold FrozenProfile.axisLinearBound FarFieldBudget.linearAxis
  rw [P.badTermBound_eq_add]
  have hc : axisCoupling energyThreshold x 1 ≤ axisRatioBound * energyThreshold := by
    simp only [axisCoupling, Matrix.cons_val_one, Matrix.cons_val_zero, axisRatioBound]
    exact div_mul_le_of_le hw₁ hE.le (axisWeight_le_far hx.1 (hF.le_norm hx))
  simp only [Matrix.cons_val_zero]
  linarith

/-- **(D.5), nonlinear part, in the far field**: `NF₁(φ₄) ≤ b.nonlinearAxis a E_*` on
`farRegion Y`, for nonnegative forcing tables. This is the nonlinear term of (D.6) beyond the box.
Proof: the transport of the weight is bounded by the slopes of `φ₄` and the far-field bounds of
the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_axisWeight_le`); the stretching term
`a (τ₁/√2) E_*` does not depend on the point; the residual table and the tables of the
finite-rank nonlinearity and of the residual operator are within `b.axisRemainder`. -/
theorem axisNonlinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    axisNonlinearBound br bf P.strainBound energyThreshold x ≤
      b.nonlinearAxis P.strainBound energyThreshold := by
  have hE := energyThreshold_pos
  obtain ⟨-, -, htr, -, -⟩ := hbf x hx.1
  obtain ⟨htr', -⟩ := hF.forcing x hx
  have hrem := (hF.remainder x hx).2.1
  have hτ : (0 : ℝ) ≤ holderCoupling / √2 * energyThreshold := by
    have : (0 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
    positivity
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) axisWeight x *
      (holderCoupling / √2 * energyThreshold) ≤ (b.transportRatio 0 * axisSlope 0 +
        b.transportRatio 1 * axisSlope 1) * (holderCoupling / √2 * energyThreshold) := by
    refine mul_le_mul_of_nonneg_right ((weightTransportBound_axisWeight_le htr hx.1).trans ?_) hτ
    exact add_le_add (mul_le_mul_of_nonneg_right (htr' 0) (axisSlope_nonneg 0))
      (mul_le_mul_of_nonneg_right (htr' 1) (axisSlope_nonneg 1))
  unfold axisNonlinearBound FarFieldBudget.nonlinearAxis
  simp only [stretchBound, axisCoupling, Matrix.cons_val_zero]
  linarith

/-- **(D.6) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{1,L}(φ₄) E_* - (√2/τ₁)(L₁(φ₄) + NF₁(φ₄))` for the actual bound formulas, for
nonnegative forcing tables. `inequalityCertificates_glue` uses it for the glued tables at the
points beyond the box. Proof: the three terms are within their far-field values
(`dampingCoefficient_axisWeight_le`, `axisLinearBound_le`, `axisNonlinearBound_le`), and the
inequality between these numbers is the field `FarFieldCertificates.axis`. -/
theorem axis_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg) {x : ℝ^2}
    (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient 0 axisWeight x * energyThreshold -
      √2 / holderCoupling * (P.axisLinearBound bf energyThreshold x +
        axisNonlinearBound br bf P.strainBound energyThreshold x) := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_axisWeight_le hx) hE.le
  have hc : (0 : ℝ) ≤ √2 / holderCoupling := by
    have : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
    positivity
  have h₁ := hF.axisLinearBound_le hx
  have h₂ := hF.axisNonlinearBound_le hbf hx
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc
  have := hF.axis
  linarith

/-! ### The growing weights -/

/-- **(D.7) in the far field**: `Lᵢ(φ_{g,i}) ≤ b.linearGrow E_* i` on `farRegion Y`. This is the
linear term of (D.10) beyond the box. Proof: as for the decaying weights, with the transfer
weights in place of the weight ratios: `μ_{g,1} W_{2,g,1} ≤ 0.008` for `|x| ≥ 2^{45}`,
`μ_{g,2} W_{3,g,2} ≤ 1/1.71` and `μ_{g,3} W_{2,g,3} ≤ 3.8`
(`growScale_mul_growRatio_one_zero_le_far`, `growScale_mul_growRatio_two_one_le`,
`growScale_mul_growRatio_one_two_le`). The nonlocal part is at most `b.growNonlocal i`. -/
theorem growLinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (i : Fin 3)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    P.growLinearBound bf energyThreshold i x ≤ b.linearGrow energyThreshold i := by
  have hE := energyThreshold_pos
  have hR := hF.le_norm hx
  obtain ⟨-, -, -, h₃, h₄⟩ := hF.velocity x hx
  have hnl := (hF.nonlocal x hx).2.2 i
  unfold FrozenProfile.growLinearBound FarFieldBudget.linearGrow
  rw [P.badTermBound_eq_add]
  have hnl' : P.badTermBound (growWeight i) 0
      (fun f ↦ bf.vorticityVelocity f x * energyThreshold + bf.poissonVelocity f x) i x ≤
      b.growNonlocal i := hnl
  have hc : ![growRatio 1 i x * energyThreshold,
        |P.numericalVelocityDeriv 0 1 x| * (growRatio 2 i x * energyThreshold),
        |P.numericalVelocityDeriv 1 0 x| * (growRatio 1 i x * energyThreshold)] i ≤
      ![growRatioBound 0 1 * energyThreshold,
        b.velocityShear 0 * (growRatioBound 1 2 * energyThreshold),
        b.velocityShear 1 * (growRatioBound 2 1 * energyThreshold)] i := by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, growRatioBound, Matrix.cons_val_one]
      exact mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 0) (growScale_mul_growRatio_one_zero_le_far hx.1 hR))
        hE.le
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, growRatioBound,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 1) (growScale_mul_growRatio_two_one_le hx.1)) hE.le
      exact mul_le_mul h₃ hg (mul_nonneg (growRatio_nonneg 2 1 hx.1) hE.le)
        ((abs_nonneg _).trans h₃)
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        growRatioBound, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 2) (growScale_mul_growRatio_one_two_le hx.1)) hE.le
      exact mul_le_mul h₄ hg (mul_nonneg (growRatio_nonneg 1 2 hx.1) hE.le)
        ((abs_nonneg _).trans h₄)
  linarith

/-- **(D.9) in the far field**: `μ_{g,i} NFᵢ(φ_{g,i}) ≤ b.nonlinearGrow a E_* i` on
`farRegion Y`, for nonnegative forcing tables. This is the nonlinear term of (D.10) beyond the
box. Proof: the transport of the weight is bounded by the slopes of `φ_{g,i}` and the far-field
bounds of the tables of `|U/x₁|`, `|V/x₂|` (`weightTransportBound_growWeight_le`); in the
stretching the transfer weights satisfy `μ_{g,j} W_{j,g,j} ≤ 1`, `μ_{g,2} W_{3,g,2} ≤ 1/1.71` and
`μ_{g,3} W_{2,g,3} ≤ 3.8`; the remaining tables are within `b.growRemainder i`. -/
theorem growNonlinearBound_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y) :
    growNonlinearBound br bf P.strainBound energyThreshold i x ≤
      b.nonlinearGrow P.strainBound energyThreshold i := by
  have hE := energyThreshold_pos
  have ha := P.strainBound_nonneg
  have hR := hF.le_norm hx
  obtain ⟨-, -, htr, hsg, -⟩ := hbf x hx.1
  obtain ⟨htr', hsg'⟩ := hF.forcing x hx
  have hrem := (hF.remainder x hx).2.2 i
  -- the transport of the weight
  have hT : weightTransportBound (fun j ↦ bf.transportRatio j x) (growWeight i) x *
      energyThreshold ≤ (b.transportRatio 0 * decaySlope i 0 + b.transportRatio 1 *
        decaySlope i 1) * energyThreshold := by
    refine mul_le_mul_of_nonneg_right ((weightTransportBound_growWeight_le i htr hx.1).trans ?_)
      hE.le
    exact add_le_add (mul_le_mul_of_nonneg_right (htr' 0) (decaySlope_nonneg i 0))
      (mul_le_mul_of_nonneg_right (htr' 1) (decaySlope_nonneg i 1))
  -- the diagonal transfer weights: `W_{j,g,j} ≤ 1/μ_{g,j}`
  have hW : ∀ j, growRatio j j x * energyThreshold ≤ 1 / growScale j * energyThreshold :=
    fun j ↦ mul_le_mul_of_nonneg_right
      (le_div_of_mul_le' (growScale_pos j) (growScale_mul_growRatio_self_le_one j hx.1)) hE.le
  have hW0 : ∀ j k, 0 ≤ growRatio j k x * energyThreshold :=
    fun j k ↦ mul_nonneg (growRatio_nonneg j k hx.1) hE.le
  have hk := fun j ↦ (hsg j).trans (hsg' j)
  -- the stretching, with the far-field bounds of the transfer weights and of the gradient tables
  have hS : stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
      (fun j ↦ growRatio j i x * energyThreshold) i ≤
      stretchBound P.strainBound b.strainFreeGradient
        (fun j ↦ growRatioBound i j * energyThreshold) i := by
    fin_cases i
    · simp only [stretchBound, growRatioBound, Fin.zero_eta, Matrix.cons_val_zero]
      exact mul_le_mul_of_nonneg_left (hW 0) ha
    · simp only [stretchBound, growRatioBound, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 1) (growScale_mul_growRatio_two_one_le hx.1)) hE.le
      have := hsg 0; have := hsg 1; have := hW0 1 1; have := hW0 2 1
      nlinarith [mul_le_mul (add_le_add_left (hsg' 0) P.strainBound) (hW 1) (hW0 1 1)
        (by linarith [hk 0]), mul_le_mul (hsg' 1) hg (hW0 2 1) (hk 1)]
    · simp only [stretchBound, growRatioBound, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hg := mul_le_mul_of_nonneg_right
        (le_div_of_mul_le' (growScale_pos 2) (growScale_mul_growRatio_one_two_le hx.1)) hE.le
      have := hsg 0; have := hsg 2; have := hW0 1 2; have := hW0 2 2
      nlinarith [mul_le_mul (add_le_add_left (hsg' 0) (3 * P.strainBound)) (hW 2) (hW0 2 2)
        (by linarith [hk 0]), mul_le_mul (hsg' 2) hg (hW0 1 2) (hk 2)]
  -- the stretching and the remainder carry the factor `μ_{g,i}`, the transport does not
  have hμ := growScale_pos i
  unfold growNonlinearBound FarFieldBudget.nonlinearGrow
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hS hrem) hμ.le]

/-- **(D.10) in the far field**: on `farRegion Y`,
`λ E_* ≤ -d^num_{i,L}(φ_{g,i}) E_* - μ_{g,i} Lᵢ(φ_{g,i}) - μ_{g,i} NFᵢ(φ_{g,i})` for the actual
bound formulas (`growNonlinearBound` is the scaled bound), for nonnegative forcing tables.
`inequalityCertificates_glue` uses it for the glued tables at the points beyond the box. Proof:
the three terms are within their far-field values (`dampingCoefficient_growWeight_le`,
`growLinearBound_le`, `growNonlinearBound_le`), and the inequality between these numbers is the
field `FarFieldCertificates.grow`. -/
theorem grow_le (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg) (i : Fin 3)
    {x : ℝ^2} (hx : x ∈ farRegion Y) :
    rate * energyThreshold ≤ -P.dampingCoefficient i (growWeight i) x * energyThreshold -
      growScale i * P.growLinearBound bf energyThreshold i x -
      growNonlinearBound br bf P.strainBound energyThreshold i x := by
  have hE := energyThreshold_pos
  have hd := mul_le_mul_of_nonneg_right (hF.dampingCoefficient_growWeight_le i hx) hE.le
  have h₁ := mul_le_mul_of_nonneg_left (hF.growLinearBound_le i hx) (growScale_pos i).le
  have := hF.grow i
  have := hF.growNonlinearBound_le hbf i hx
  linarith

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
theorem farField_grow (hF : FarFieldCertificates P br bf b rate Y) (hbf : bf.Nonneg)
    (hres : ∀ x ∈ quadrant, 0 ≤ br.grow 2 x) :
    rate ≤ -(P.spatialRate * growExponent + 2 * P.numericalVorticityRate) -
      3 * (scalarScale 2 * energyThreshold + |P.poissonStrain|) := by
  have hE := energyThreshold_pos
  have hμ := growScale_pos 2
  have ha := P.strainBound_nonneg
  -- the bounds of the far-field numbers are read at one point of the far region
  obtain ⟨x, hx⟩ := hF.exists_mem_farRegion
  obtain ⟨h₀, h₁, h₂, -, h₄⟩ := hF.velocity x hx
  obtain ⟨hvv, hpv, htr, hsg, hfr, -⟩ := hbf x hx.1
  obtain ⟨htr', hsg'⟩ := hF.forcing x hx
  have hnl := (hF.nonlocal x hx).2.2 2
  have hrem := (hF.remainder x hx).2.2 2
  have hnl0 : 0 ≤ P.badTermBound (growWeight 2) 0 (bf.remainderBound energyThreshold x) 2 x :=
    P.badTermBound_nonneg hx.1 (growWeight_pos 2 hx.1).le (fun _ ↦ le_rfl)
      (fun f ↦ add_nonneg (mul_nonneg (hvv f) hE.le) (hpv f)) 2
  -- the far-field damping is at least the limit damping: the velocity terms are nonnegative
  have hd : P.spatialRate * growExponent + 2 * P.numericalVorticityRate ≤
      b.growDamping P 2 := by
    unfold FarFieldBudget.growDamping FrozenProfile.limitDamping
    have := mul_nonneg ((abs_nonneg _).trans h₀) (decaySlope_nonneg 2 0)
    have := mul_nonneg ((div_nonneg (abs_nonneg _) (norm_nonneg _)).trans h₁)
      (decaySlope_nonneg 2 1)
    have := (abs_nonneg _).trans h₂
    simp only [growDegree, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.reduceEq, ↓reduceIte]
    linarith
  -- the far-field linear bound is nonnegative
  have hl : 0 ≤ b.linearGrow energyThreshold 2 := by
    unfold FarFieldBudget.linearGrow
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, growRatioBound,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have := (abs_nonneg _).trans h₄
    have : 0 ≤ b.velocityShear 1 * (38 / 10 / growScale 2 * energyThreshold) := by positivity
    linarith
  -- the scaled far-field nonlinear bound contains `3 a E_*`: `μ_{g,3}` cancels in the stretching
  have hn : 3 * P.strainBound * energyThreshold ≤
      b.nonlinearGrow P.strainBound energyThreshold 2 := by
    unfold FarFieldBudget.nonlinearGrow stretchBound
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, growRatioBound,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have t₀ := (htr 0).trans (htr' 0)
    have t₁ := (htr 1).trans (htr' 1)
    have k₀ := (hsg 0).trans (hsg' 0)
    have k₂ := (hsg 2).trans (hsg' 2)
    have hfr2 := hfr 2
    have hr0 : 0 ≤ b.growRemainder 2 := by
      refine le_trans ?_ hrem
      have := div_nonneg (growWeight_pos 2 hx.1).le (decayWeight_pos 2 hx.1).le
      exact add_nonneg (mul_nonneg this (add_nonneg hfr2.1 hfr2.2)) (hres x hx.1)
    have e : growScale 2 * ((3 * P.strainBound + b.strainFreeGradient 0) *
        (1 / growScale 2 * energyThreshold)) =
        (3 * P.strainBound + b.strainFreeGradient 0) * energyThreshold := by
      field_simp
    have : 0 ≤ (b.transportRatio 0 * decaySlope 2 0 + b.transportRatio 1 * decaySlope 2 1) *
        energyThreshold := by
      have := decaySlope_nonneg 2 0; have := decaySlope_nonneg 2 1; positivity
    have : 0 ≤ growScale 2 * (b.strainFreeGradient 2 * (38 / 10 / growScale 2 *
        energyThreshold) + b.growRemainder 2) := by positivity
    nlinarith
  -- the far-field inequality (D.10) of the third component, then division by `E_*`
  have h := hF.grow 2
  have key : rate * energyThreshold ≤ (-(P.spatialRate * growExponent +
      2 * P.numericalVorticityRate) - 3 * P.strainBound) * energyThreshold := by
    nlinarith [mul_nonneg hμ.le hl]
  have := le_of_mul_le_mul_right key hE
  unfold FrozenProfile.strainBound at this
  exact this

end FarFieldCertificates

end Boussinesq.BoundaryBlowup
