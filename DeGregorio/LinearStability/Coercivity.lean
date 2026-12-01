/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Energy
public import DeGregorio.LinearStability.Interaction
public import DeGregorio.LinearStability.WeightedSpace

/-!
# Integrated coercivity for the Chen–Hou–Huang profile

A pointwise upper bound on a coefficient, such as the damping coefficient `D` of (4.8), passes
to its weighted quadratic form by monotonicity of the Bochner integral. The interaction estimate
uses the coefficient `A` in (4.31), with `a₁ = 1/6` and `a₂ = 0.0056`, and the reserve
`R = -D - A - 0.3`. The resulting linear estimate has the paper's damping constant `0.3`.

The sign of the profile combination, the reserve inequality, and the interaction bound
(including its finite-rank contribution) are hypotheses. Integrability hypotheses keep the
totalized Bochner integral from standing in for the energy of a nonintegrable function.

## Main results

* `integral_coefficient_mul_sq_le`: a pointwise coefficient bound passes to the weighted
  quadratic form.
* `linearEnergy_le_of_interaction_bound`: the weighted coercivity (4.35), with the
  interaction estimate as a hypothesis.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.6), (4.8) and (4.31) to (4.35).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- A nonnegative weight makes the square integral nonnegative, even at singular endpoints. -/
theorem integral_weighted_sq_nonneg
    {L : ℝ} {omega phi : ℝ → ℝ} (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x) :
    0 ≤ ∫ x in Ioo 0 L, omega x ^ 2 * phi x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg (sq_nonneg _) (hphi x hx)

/-- A pointwise upper bound on a coefficient passes to its weighted quadratic form. -/
theorem integral_coefficient_mul_sq_le
    {L b : ℝ} {q omega phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hq : ∀ x ∈ Ioo 0 L, q x ≤ b)
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L))
    (hterm : IntegrableOn (fun x ↦ q x * omega x ^ 2 * phi x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, q x * omega x ^ 2 * phi x) ≤
      b * ∫ x in Ioo 0 L, omega x ^ 2 * phi x := by
  rw [← integral_const_mul]
  apply integral_mono_ae hterm (henergy.const_mul b)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (hq x hx) (mul_nonneg (sq_nonneg _) (hphi x hx))

/-- The interior-interaction coefficient `A` from (4.31), with the parameters (4.32).
The support radius `L` is a parameter; the certified profile has `L = 10`. -/
def interiorInteractionCoefficient
    (L : ℝ) (omegaBarX chiOrigin chiRight phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 / 6 : ℝ) / x ^ 4 + (7 / 1250 : ℝ) / (x - L) ^ 2 +
      (7 / 1250 : ℝ) / (x + L) ^ 2) / phi x +
    (x ^ 3 * omegaBarX x * chiOrigin x) ^ 2 * phi x / (100 * (1 / 6 : ℝ)) +
    ((x - L) ^ 2 * omegaBarX x * chiRight x) ^ 2 * phi x /
      (36 * (7 / 1250 : ℝ))

/-- The coefficient reserved for boundary interactions in (4.33). -/
def interactionReserve (L cEll cOmega : ℝ)
    (ubar ubarX omegaBarX chiOrigin chiRight phi phiX : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dampingCoefficient cEll cOmega ubar ubarX phi phiX x -
    interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x - 3 / 10

/-- The nonnegative interior majorant never contributes additional damping. -/
theorem interiorInteractionCoefficient_nonneg
    {L x : ℝ} {omegaBarX chiOrigin chiRight phi : ℝ → ℝ}
    (hphi : 0 ≤ phi x) :
    0 ≤ interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x := by
  unfold interiorInteractionCoefficient
  positivity

/-- The singular kernel is negative in the support for the parameters (4.32). -/
theorem singularKernel_neg {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    singularKernel L (1 / 200) (1 / 250) x < 0 := by
  have hL : 0 < L := hx.1.trans hx.2
  have hden : 0 < L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hx3 : 0 < x ^ (-3 : ℤ) := zpow_pos hx.1 _
  have hx1 : 0 < x ^ (-1 : ℤ) := zpow_pos hx.1 _
  unfold singularKernel
  have hright : 0 < (1 / 250 : ℝ) * (2 * x / (L ^ 2 - x ^ 2)) :=
    mul_pos (by positivity) (div_pos (mul_pos (by positivity) hx.1) hden)
  linarith

/-- A negative profile combination on `(0, L)` makes the energy weight with the parameters (4.32)
nonnegative there. -/
theorem energyWeight_nonneg {L : ℝ} {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0) :
    ∀ x ∈ Ioo 0 L,
      0 ≤ energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX x :=
  fun x hx ↦ (energyWeight_pos (singularKernel_neg hx) (hprofile x hx)).le

section WeightedEnergy

variable {L cEll cOmega Copt : ℝ}
variable {ubar ubarX u uX omegaBar omegaBarX omega chiOrigin chiRight phiX : ℝ → ℝ}

local notation "φ" =>
  energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX
local notation "D" => dampingCoefficient cEll cOmega ubar ubarX φ phiX
local notation "A" => interiorInteractionCoefficient L omegaBarX chiOrigin chiRight φ
local notation "R" =>
  interactionReserve L cEll cOmega ubar ubarX omegaBarX chiOrigin chiRight φ phiX

/-- Equation (4.35), conditional on the profile and interaction certificates (4.31)–(4.34).

The `hinteraction` hypothesis is the nonlocal estimate. `hreserve` and `hopt` are the
numerical coefficient and finite-rank certificates. The conclusion is the paper's weighted
coercivity. -/
theorem linearEnergy_le_of_interaction_bound
    {c : ℝ}
    (hprofile :
      ∀ x ∈ Ioo 0 L,
        profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hreserve : ∀ x ∈ Ioo 0 L, 0 ≤ R x)
    (hopt : Copt ≤ 1)
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * φ x) (Ioo 0 L))
    (hdamping : IntegrableOn (fun x ↦ D x * omega x ^ 2 * φ x) (Ioo 0 L))
    (hinterior : IntegrableOn (fun x ↦ A x * omega x ^ 2 * φ x) (Ioo 0 L))
    (hinteraction :
      interactionTerm L c c u uX omegaBar omegaBarX omega φ ≤
        (∫ x in Ioo 0 L, A x * omega x ^ 2 * φ x) +
          Copt * ∫ x in Ioo 0 L, R x * omega x ^ 2 * φ x) :
    (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
        interactionTerm L c c u uX omegaBar omegaBarX omega φ ≤
      -(3 / 10 : ℝ) *
        weightedEnergy L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX omega := by
  have hphi : ∀ x ∈ Ioo 0 L, 0 ≤ φ x := energyWeight_nonneg hprofile
  have hRint : IntegrableOn (fun x ↦ R x * omega x ^ 2 * φ x) (Ioo 0 L) := by
    refine ((hdamping.neg.sub hinterior).sub (henergy.const_mul (3 / 10 : ℝ))).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply, Pi.neg_apply, interactionReserve]
    ring
  have hRnonneg : 0 ≤ ∫ x in Ioo 0 L, R x * omega x ^ 2 * φ x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg (hreserve x hx) (sq_nonneg _)) (hphi x hx)
  have hsum :
      (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
          (∫ x in Ioo 0 L, A x * omega x ^ 2 * φ x) +
          (∫ x in Ioo 0 L, R x * omega x ^ 2 * φ x) =
        -(3 / 10 : ℝ) * ∫ x in Ioo 0 L, omega x ^ 2 * φ x := by
    have hDA : IntegrableOn
        (fun x ↦ D x * omega x ^ 2 * φ x + A x * omega x ^ 2 * φ x) (Ioo 0 L) :=
      hdamping.add hinterior
    rw [← integral_add hdamping hinterior, ← integral_add hDA hRint,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [interactionReserve]
    ring
  have hoptR := mul_le_mul_of_nonneg_right hopt hRnonneg
  unfold weightedEnergy
  linarith

end WeightedEnergy

end

end DeGregorio.LinearStability
