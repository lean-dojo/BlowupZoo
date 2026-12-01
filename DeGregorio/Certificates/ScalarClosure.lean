/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Order.Interval.Set.Defs
public import PDE.Analysis.Stability.EnergyBarrier
import CAS.CEGA
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Scalar part of the De Gregorio bootstrap

We fix the constants of the energy bootstrap and check its scalar inequalities. The blowup proof
closes the bootstrap with `stabilityBudget` and `stabilityBudget_valid`, described below. The
damping decomposition also records the split between (11.1) and (11.2) in Section 11 of the
supplementary material of Chen, Hou and Huang.

## Main results

* `stabilityBudget_valid`: the canonical constants satisfy the conditions of LeanPDE's energy
  barrier.
* `damping_decomposition`: the damping split between (11.1) and (11.2), with `μ = 0.02` and
  `τ = 0.05`.

## How it works

`stabilityBudget` packages the canonical constants for LeanPDE's energy barrier
`PDE.Analysis.Stability.EnergyBarrier`: decay `λ = 3/10`, cubic coefficient `C = 100`, radius
`R = 1/2000` and squared forcing `forcingEnergyUpper = 29663 / (12 × 10¹²)`. For an energy
with `(E²)' ≤ -λ E² + 2 C E³ + 2 ε E` the barrier keeps `E ≤ R` when `λ/2 - C R > 0` and
`ε² < (R (λ/2 - C R))²`, and that bound is `maxForcingEnergy = 2.5 × 10⁻⁹`. The radius is the
threshold `E_* = 5 * 10⁻⁴` of Chen, Hou and Huang. The residual enters our energy inequality by
weighted Cauchy–Schwarz, as the term `2 ε E`, so the main proof needs neither the Young split
(9.15) nor the numerator `F₀`; the coefficients of `forcingIntegralBudget` come from our own
comparisons of the energy weights with the five residual integrals.

## Implementation notes

The production and trapping statements use these named constants, not copies of their values. A
sharper bound for one of the five residual integrals enters by changing its upper bound here: the
forcing estimate of `Stability.Forcing.Energy` takes arbitrary bounds, and `cega` checks
`stabilityBudget_valid` again. A smaller number helps only once its certificate succeeds.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 9.2, equations (9.14) to (9.16), and Section 11,
  equations (11.1) to (11.3).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Certificates

/-- The coefficient of the weighted derivative energy in supplementary equation (10.3). -/
def energyMix : ℝ := 1 / 50

/-- The Young inequality parameter chosen in supplementary Section 11. -/
def youngParameter : ℝ := 1 / 20

/-- The energy threshold `E_* = 5 * 10⁻⁴` below supplementary equation (11.2). -/
def energyThreshold : ℝ := 1 / 2000

/-- Decay of squared energy obtained from the linear production estimate. -/
def energyDecay : ℝ := 3 / 10

/-- Cubic coefficient obtained from the spatial nonlinear estimate. -/
def nonlinearCoefficient : ℝ := 100

/-- Upper bound for `∫₀⁵ F²/x⁴`, where `F` is the exact reference residual. -/
def leftResidualIntegralUpper : ℝ := 8 / 10 ^ 10

/-- Upper bound for `∫₅¹⁰ F²/(x-10)²`. -/
def rightResidualIntegralUpper : ℝ := 7 / 10 ^ 9

/-- Upper bound for the unweighted residual integral `∫₀¹⁰ F²`. -/
def residualIntegralUpper : ℝ := 2 / 10 ^ 9

/-- Upper bound for the weighted derivative integral `∫₀⁵ F'²/x²`. -/
def leftDerivativeIntegralUpper : ℝ := 3 / 10 ^ 9

/-- Upper bound for the unweighted derivative integral `∫₀¹⁰ F'²`. -/
def derivativeIntegralUpper : ℝ := 2 / 10 ^ 8

/-- Combine residual integral bounds with the proved energy-weight comparisons. -/
def forcingIntegralBudget (B₁ B₂ B₃ B₄ B₅ : ℝ) : ℝ :=
  (7 / 4) * B₁ + (143 / 1200) * B₂ + (1 / 400) * B₃ +
    energyMix * ((49 / 16) * B₄ + (49 / 400) * B₅)

/-- The exact forcing budget derived from the five certified component bounds. -/
def forcingEnergyUpper : ℝ :=
  forcingIntegralBudget leftResidualIntegralUpper rightResidualIntegralUpper
    residualIntegralUpper leftDerivativeIntegralUpper derivativeIntegralUpper

/-- The canonical profile's stability constants, in the shared energy interface. -/
def stabilityBudget : PDE.Analysis.Stability.EnergyBudget where
  decay := energyDecay
  cubic := nonlinearCoefficient
  radius := energyThreshold
  forcingEnergy := forcingEnergyUpper

/-- Largest squared direct forcing norm allowed by the proved decay `3/10`,
nonlinear coefficient `100`, and energy radius `1/2000`. The forcing bound
must be strictly smaller so the energy rate points inward. -/
def maxForcingEnergy : ℝ := stabilityBudget.maxForcingEnergy

/-- The proved canonical constants leave a strict inward energy margin. -/
theorem stabilityBudget_valid : stabilityBudget.IsValid := by
  constructor
  · norm_num [stabilityBudget, energyThreshold]
  · norm_num [stabilityBudget, energyDecay, nonlinearCoefficient, energyThreshold]
  · change forcingEnergyUpper <
      (energyThreshold * (energyDecay / 2 - nonlinearCoefficient * energyThreshold)) ^ 2
    unfold energyDecay nonlinearCoefficient energyThreshold forcingEnergyUpper
      forcingIntegralBudget leftResidualIntegralUpper rightResidualIntegralUpper
      residualIntegralUpper leftDerivativeIntegralUpper derivativeIntegralUpper energyMix
    cega

/-- The damping decomposition from supplementary (11.1) to (11.2). -/
theorem damping_decomposition (l2 h1 : ℝ) :
    (-(3 / 10) + (15 / 2) * energyMix) * l2 - (1 / 4) * energyMix * h1 =
      -youngParameter * (l2 + energyMix * h1) -
        (1 / 10) * l2 - (1 / 5) * energyMix * h1 := by
  cas

end DeGregorio.Certificates
