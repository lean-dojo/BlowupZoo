/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ScalarClosure
public import PDE.Fluid.DeGregorio.DynamicRescaling.Stationary
public import DeGregorio.LinearStability.Estimates.Nonlinear
import CAS.ExactTactic

/-!
# Assembly of the profile-specific De Gregorio energy estimates

We specialize to the parameters `a = 1`, `L = 10`, `e = 0.005`, `f = 0.004` and `μ = 0.02` of
Chen, Hou and Huang. The residual is the model's `stationaryResidual`, with equal scaling rates.
The linear production is the expression after the integration by parts and Hilbert cancellation
steps. `weightedEnergyProduction_le` bounds the production of `E²/2` by
`-(λ/2) E² + C E³ + ε E` from a linear bound, a cubic nonlinear bound and a residual bound.

## Main definitions

* `weightedEnergySquared`: the energy `E² = ⟨ω², φ⟩ + μ ⟨ω_x², ψ⟩` of supplementary (10.3).
* `linearEnergyProduction` and `weightedEnergyProduction`: the linear and the full production.

## Main results

* `linearEnergyProduction_le_energy`: the margins `-0.1 ⟨ω², φ⟩ - 0.2 μ ⟨ω_x², ψ⟩` left in
  supplementary (11.2) strengthen `-0.05 E²` to `-0.15 E²`.
* `weightedEnergyProduction_le`: the assembled bound.

## How it works

We follow the energy estimate of Section 11 of the supplementary material of Chen, Hou and Huang up
to its last step. In `linearEnergyProduction_le_energy_of_spatial_certificates` their (4.35) and
supplementary Lemma 8.1 give the linear bound `(-0.3 + 7.5 μ) ⟨ω², φ⟩ - 0.25 μ ⟨ω_x², ψ⟩` of (11.1);
`damping_decomposition` rewrites it as in (11.2), and `linearEnergyProduction_le_energy` turns it
into `-0.15 E²`. The cubic bound is a hypothesis of `weightedEnergyProduction_le`; the canonical one
comes from the spatial coefficients of (10.21). `weightedEnergyProduction_le` bounds the residual
pairing by `ε E` with weighted Cauchy–Schwarz. Chen, Hou and Huang instead split the residual
pairing by Young's inequality with `τ = 0.05`, as in (9.15), and check the pointwise inequalities
(11.3) at `E = E_*`. We keep the cubic form and close the bootstrap with LeanPDE's energy barrier
and the constants of `Certificates.ScalarClosure`.

## Implementation notes

These estimates take the profile, its coefficient and Gram certificates, the weighted domain
conditions and the embedding constants as hypotheses. The canonical certificates supply them in
`DeGregorio.Outline`, and `EvolvedSpatial.EnergyEvolution` identifies production with the time
derivative of the energy along a solution.

The `Stability` folder follows the energy argument. Linear production comes from `Nonlocal`,
`Refined.Production` and `SpatialEnergy`, the cubic nonlinear bound from `SpatialNonlinear`, and
the forcing budget from `Forcing.Energy`. The pairings of `EvolvedSpatial` give the energy
derivative along a solution, and the barrier of `Bootstrap` and the time-derivative decay of
`TimeDerivative` give continuation and convergence.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Sections 4.2 and 4.4; supplementary material, equation (10.3) and Section 11,
  equations (11.1) to (11.3).
-/

@[expose] public section

namespace DeGregorio.Stability

open MeasureTheory Set
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open DeGregorio.Certificates

noncomputable section

variable (chiOrigin chiRight omegaBar omega : ℝ → ℝ)

local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight omegaBar (deriv omegaBar)
local notation "ψ" => derivativeEnergyWeight 10 omegaBar
local notation "E₀" =>
  weightedEnergy 10 (1 / 200) (1 / 250) chiOrigin chiRight omegaBar (deriv omegaBar) omega
local notation "E₁" => ∫ x in Ioo (0 : ℝ) 10, deriv omega x ^ 2 * ψ x

/-- The squared paper energy `E² = ∫₀¹⁰ ω² φ + μ ∫₀¹⁰ (ω')² ψ`, with the singular
weights `φ`, `ψ` of the paper and `μ = 0.02`. -/
def weightedEnergySquared : ℝ :=
  E₀ + energyMix * E₁

variable (cBar c : ℝ) (ubar u : ℝ → ℝ)

local notation "D" => dampingCoefficient cBar cBar ubar (deriv ubar) φ (deriv φ)
local notation "H₁" =>
  derivativeLinearProduction 10 cBar c ubar (deriv (deriv ubar)) u
    (deriv (deriv omegaBar)) omega (deriv omega) (deriv (deriv omega)) ψ
local notation "N" =>
  nonlinearEnergyProduction 10 energyMix c u (deriv u) (deriv (deriv u))
    omega (deriv omega) φ (deriv φ) ψ (deriv ψ)
local notation "F" => stationaryResidual 1 cBar cBar omegaBar ubar
local notation "E²" => weightedEnergySquared chiOrigin chiRight omegaBar omega

/-- The linear pairings after the cancellations (4.8) and (4.41). -/
def linearEnergyProduction : ℝ :=
  (∫ x in Ioo (0 : ℝ) 10, D x * omega x ^ 2 * φ x) +
    interactionTerm 10 c c u (deriv u) omegaBar (deriv omegaBar) omega φ +
    energyMix * H₁

/-- Linear, nonlinear, and residual production, with the residual taken from the model. -/
def weightedEnergyProduction : ℝ :=
  linearEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u + N +
    ((∫ x in Ioo (0 : ℝ) 10, F x * omega x * φ x) +
      energyMix * ∫ x in Ioo (0 : ℝ) 10, deriv F x * deriv omega x * ψ x)

/-- The profile sign certificates make the paper's squared energy nonnegative. -/
theorem weightedEnergySquared_nonneg
    (hprofile : ∀ x ∈ Ioo (0 : ℝ) 10,
      profileCombination 10 chiOrigin chiRight omegaBar (deriv omegaBar) x < 0)
    (homegaBar : ∀ x ∈ Ioo (0 : ℝ) 10, omegaBar x < 0) :
    0 ≤ E² := by
  have hphi : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ φ x := energyWeight_nonneg hprofile
  have hpsi : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ ψ x := derivativeEnergyWeight_nonneg homegaBar
  exact add_nonneg (integral_weighted_sq_nonneg hphi)
    (mul_nonneg (by norm_num [energyMix]) (integral_weighted_sq_nonneg hpsi))

/-- The remaining spatial margin strengthens `-0.05 E²` to `-0.15 E²`. -/
theorem linearEnergyProduction_le_energy
    (homegaBar : ∀ x ∈ Ioo (0 : ℝ) 10, omegaBar x < 0)
    (hlinear :
      linearEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u ≤
        -youngParameter * E² - (1 / 10 : ℝ) * E₀ - (1 / 5 : ℝ) * energyMix * E₁) :
    linearEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u ≤
      -(energyDecay / 2) * E² := by
  have hE₁ : 0 ≤ E₁ := integral_weighted_sq_nonneg (derivativeEnergyWeight_nonneg homegaBar)
  have hsplit (a b : ℝ) :
      -(1 / 20 : ℝ) * (a + (1 / 50) * b) - (1 / 10) * a -
          (1 / 5) * (1 / 50) * b =
        -(3 / 20 : ℝ) * (a + (1 / 50) * b) - (1 / 10) * (1 / 50) * b := by cas
  unfold weightedEnergySquared energyMix youngParameter energyDecay at *
  rw [hsplit] at hlinear
  linarith

/-- The assembled energy-production bound, with a proved residual pairing estimate.

The nonlinear coefficient is independent of how its bound was obtained.
Both uniform embedding estimates and sharper spatial coefficient estimates
can supply it. `herror` concerns the stationary residual and its derivative. -/
theorem weightedEnergyProduction_le
    {decay C error : ℝ}
    (hprofile : ∀ x ∈ Ioo (0 : ℝ) 10,
      profileCombination 10 chiOrigin chiRight omegaBar (deriv omegaBar) x < 0)
    (homegaBar : ∀ x ∈ Ioo (0 : ℝ) 10, omegaBar x < 0)
    (homega : MemLp (fun x ↦ omega x * √(φ x)) 2 (volume.restrict (Ioo 0 10)))
    (homegaX : MemLp (fun x ↦ deriv omega x * √(ψ x)) 2 (volume.restrict (Ioo 0 10)))
    (hF : MemLp (fun x ↦ F x * √(φ x)) 2 (volume.restrict (Ioo 0 10)))
    (hFX : MemLp (fun x ↦ deriv F x * √(ψ x)) 2 (volume.restrict (Ioo 0 10)))
    (hlinear :
      linearEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u ≤
        -(decay / 2) * E²)
    (hnonlinear : N ≤ C * √E² ^ 3)
    (herror :
      √((∫ x in Ioo (0 : ℝ) 10, F x ^ 2 * φ x) +
        energyMix * ∫ x in Ioo (0 : ℝ) 10, deriv F x ^ 2 * ψ x) ≤ error) :
    weightedEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u ≤
      -(decay / 2) * E² + C * √E² ^ 3 + error * √E² := by
  have hphi : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ φ x := energyWeight_nonneg hprofile
  have hpsi : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ ψ x := derivativeEnergyWeight_nonneg homegaBar
  have hresidual := residual_pairing_le
    (by norm_num [energyMix] : 0 ≤ energyMix) hphi hpsi hF hFX homega homegaX
  have hresidual' :
      (∫ x in Ioo (0 : ℝ) 10, F x * omega x * φ x) +
          energyMix * ∫ x in Ioo (0 : ℝ) 10, deriv F x * deriv omega x * ψ x ≤
        error * √E² :=
    (le_abs_self _).trans
      (hresidual.trans (mul_le_mul_of_nonneg_right herror (Real.sqrt_nonneg _)))
  exact add_le_add (add_le_add hlinear hnonlinear) hresidual'

end

end DeGregorio.Stability
