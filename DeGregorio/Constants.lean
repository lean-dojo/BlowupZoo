/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer
import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral
import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral
import DeGregorio.Certificates.Residual.Canonical.OriginTransfer
import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Assembly
import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral
import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Canonical
import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Transfer
import DeGregorio.Certificates.Residual.Convolution.DerivativeIntegral
import DeGregorio.Certificates.Residual.Convolution.GlobalRemainder
import DeGregorio.Certificates.Residual.Convolution.LeftDerivativeQuadrature
import DeGregorio.Certificates.Residual.Normalization
import DeGregorio.Certificates.ScalarClosure
import DeGregorio.Dynamics.Continuation.GlobalExistence
import DeGregorio.Dynamics.Continuation.GlobalTraces
import DeGregorio.Dynamics.Normalization
import DeGregorio.Dynamics.Physical.Clock
import DeGregorio.Outline
import DeGregorio.Profiles.Approximation.Error
import DeGregorio.Stability.Forcing.Energy
import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The numbers of the De Gregorio blowup in the web of constants

## Motivation

The blowup of level 4 (`DeGregorio.blowup`) rests on a chain of numbers. Five certified integrals
of the residual of the profile `f₀` bound the squared energy `ε²` of that residual. The energy
barrier closes when `ε²` stays below the room `(E_* (λ/2 - C E_*))²` that the decay `λ = 3/10`,
the cubic coefficient `C = 100` and the radius `E_* = 1/2000` leave. The energy of the
perturbation then stays at most `E_*`, which keeps the common rate of the rescaled solution
within `36 E_*` of the rate `c̄ = -u₀(10)/10` of the profile, and a uniformly negative rate makes
the blowup time finite. A sharper value of one number gives sharper values of the numbers after
it. This module registers them in the web of constants of `Constants.Web`, so that
`propagate_constants` proves the best values in Lean.

## The idea

Each number is a registered constant whose meaning is a statement of this library: a bound of a
residual integral, of `ε²`, of the energy, of the rate or of the blowup time. The last three are
bounds for every global rescaled trajectory `g` from every datum `p` within `E_*` of `f₀`
(`LocalInitialization (energyThreshold ^ 2)`); `DeGregorio.blowup` constructs such a pair. Each
link is a theorem with its inputs as real variables. The transfers of the residual integrals
from the binary64 candidate profile to `f₀` keep their Young parameter `η` free, so the
propagation chooses it. The decay `λ` and the cubic coefficient `C` are the definitions
`Certificates.energyDecay` and `Certificates.nonlinearCoefficient` with which the library proves
its estimates; the radius `1/2000` enters the relations as a number, because the trapping
theorems of the library are stated at that radius.

## Main results

The constants, all registered here:

* `dg.IF1` to `dg.IF5`: the five integrals `IF1 = ∫₀⁵ F²/x⁴`, `IF2 = ∫₅¹⁰ F²/(x - 10)²`,
  `IF3 = ∫₀¹⁰ F²`, `IF4 = ∫₀⁵ F_x²/x²` and `IF5 = ∫₀¹⁰ F_x²` of the residual `F` of `f₀`
  (supplementary (9.13)), with the values that the library uses as proved sources (`IF1_le` to
  `IF5_le`); `dg.IF1.candidate`, `dg.IF2.candidate`, `dg.IF4.candidate`, `dg.IF5.candidate`: the
  same integrals for the candidate profile that the certificates evaluate.
* `dg.forcing`: `ε²`, with the library's value `29663 / (12 · 10¹²)` (`forcing_le`).
* `dg.decay`, `dg.cubic`: `λ = 3/10` and `C = 100` (`decay_ge`, `cubic_le`).
* `dg.E`: the energy of the perturbation; `dg.cbar`, `dg.cbarLow`: the rate `c̄` of `f₀`, proved
  within `-0.6991371104683735 ≤ c̄ ≤ -0.6991371104683715` (`cbar_le`, `cbarLow_ge`); `dg.rate`,
  `dg.rateLow`: the common rate of the rescaled solution, with the library's value `-67/100`
  (`LocalInitialization.forwardRate_le`); `dg.T`, `dg.Tlow`: the blowup time; `dg.timeDecay`: the
  exponential rate `1/125` of the time energy (`timeDecay_ge`).
* The condition `dg.trapping`: the energy barrier closes (`trapping`).

The derivations: the transfers `integral_canonicalResidual_leftWeighted_sq_le_of_candidate`,
`integral_canonicalResidual_rightWeighted_sq_le_of_candidate`,
`integral_canonicalResidualDeriv_leftWeighted_sq_le_of_candidate` and
`integral_canonicalResidualDeriv_sq_le_of_candidate` of the library, each with a free `η > 0`;
`forcing_le_of`, the five-integral estimate; `E_le`, the barrier; `rate_le` and `rateLow_ge`, the
rate within `36 E` of `c̄`; `T_le` and `Tlow_ge`, the blowup time from the rate, by the general
bounds `DynamicRescalingData.lifetime_ofRates_le` and `DynamicRescalingData.inv_le_lifetime_ofRates`
of `Dynamics.Physical.Clock` (`t(∞) ≤ C⁻¹` of Section 3.1 of the paper, and its converse).

`propagate_constants` at the end of the module proves, in the namespace
`DeGregorio.Constants.certified`: `IF1 ≤ 7.99956567 · 10⁻¹⁰`, `IF2 ≤ 6.95000065 · 10⁻⁹`,
`IF4 ≤ 2.93010827 · 10⁻⁹` and `IF5 ≤ 1.9502793 · 10⁻⁸` at the best `η`, against the
`8 · 10⁻¹⁰`, `7 · 10⁻⁹`, `3 · 10⁻⁹` and `2 · 10⁻⁸` that the library uses; `ε² ≤ 2.46038338 · 10⁻⁹`
against `29663 / (12 · 10¹²)`; the barrier, with a margin of about `3.96 · 10⁻¹¹` in place of
`2.81 · 10⁻¹¹`; `E ≤ 1/2000`; the rate between `-0.717137111` and `-0.68113711`, where the
library proves `-67/100`; and the blowup time `10⁹/717137111 ≤ T ≤ 10⁸/68113711`, about
`1.394433 ≤ T ≤ 1.468133`, where the bound `-67/100` would give `T ≤ 100/67`, about `1.492537`.
The values are rounded outward to nine digits.

## Relations

The registered theorems of the library are the four transfers above and
`Dynamics.LocalInitialization.forwardRate_le` (`Outline.lean`), with the candidate values
`Certificates.Residual.integral_candidateLeftNormalizedResidual_sq_le` and
`Certificates.Residual.Convolution.integral_candidateResidualDeriv_sq_le`; the derivations
`forcing_le_of`, `E_le`, `rate_le` and `rateLow_ge` apply
`Stability.weightedEnergySquared_canonicalResidual_le_of_integral_bounds`,
`Dynamics.LocalInitialization.exists_global_of_fixed_profile_bounds`,
`Dynamics.LocalInitialization.global_weightedEnergySquared_le_threshold` and
`Stability.EvolvedSpatial.abs_actualRate_sub_normalization_le`. The values that the library uses
are those of `Certificates.ScalarClosure`; the theorems `IF1_le` to `IF5_le` and `forcing_le`
state them with their numbers, because the web reads a value as a numeral. The paper's numbers
for the residual integrals, the rate `c̄` and the decay of the time energy are those of the authors'
profile, which Lean does not compare with `f₀`: they are citations, and no value of the web rests
on them. No module of the library imports this one; the record of the web
(`#constants_json`) does.

## What stays open

* The radius `E_* = 1/2000` is no variable: the trapping theorems, the rate bound, the time decay
  and the amplitude bound of the library are stated at `Certificates.energyThreshold`.
* `IF3` has no derivation: the transfer of its midpoint sum (`Certificates.Residual.Quadrature`)
  fixes its two Young parameters at `1/2` and `1/8`, inside a private theorem. The bound of
  `CAS.Continuum.integral_sq_le_of_uniform_midpoint_deviation` with the same midpoint sum and a
  small second parameter is about `1.878 · 10⁻⁹`; Lean does not prove that value here.
* `dg.timeDecay` has no derivation: its rate `2 (456 - 72 B - M)/2000` is proved in a private
  theorem of `Stability.TimeDerivative.Decay`, for the bound `M` of a moment certificate, and the
  canonical certificate fixes `B = 4` and `M = 160`.
* Not registered: the first-knot margin `Ω(1/800) ≤ -1/1000`, a field of
  `PhysicalStationaryBlowup`, whose proof assumes a weighted derivative error at most `97/100`,
  where the trapped energy `E² ≤ 1/4000000` with `μ = 1/50` would give `1/80000`; the Gram trace
  bound `tr(X⁴) < 16` and the damping reserves, which `cega` checks on interval enclosures with
  no value as a numeral.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3). Section 3.1, Section 4.1,
  (4.46) to (4.48), and the supplementary material, (9.13), (11.1) to (11.3) and (12.1).
-/

noncomputable section

open Filter MeasureTheory Set PDE.Analysis

namespace DeGregorio.Constants

open _root_.DeGregorio _root_.DeGregorio.LinearStability
open Profiles Stability Certificates Certificates.Residual Dynamics

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

/-! ### The five residual integrals -/

register_constant dg.IF1.candidate "the integral of (F_c/x²)² over (0, 5), F_c the residual of \
  the binary64 candidate profile that the certificates evaluate" upper
  := ∫ x in (0 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2
register_constant dg.IF1 "IF1, the integral of F²/x⁴ over (0, 5), F the residual of the profile \
  f₀ in the steady equation" upper
  := ∫ x in (0 : ℝ)..5, canonicalResidual x ^ 2 / x ^ 4
register_constant dg.IF2.candidate "the integral of (F_c/(x - 10))² over (5, 10), F_c the residual \
  of the candidate profile" upper
  := ∫ x in (5 : ℝ)..10, candidateRightNormalizedResidual x ^ 2
register_constant dg.IF2 "IF2, the integral of F²/(x - 10)² over (5, 10)" upper
  := ∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2
register_constant dg.IF3 "IF3, the integral of F² over (0, 10)" upper
  := ∫ x in (0 : ℝ)..10, canonicalResidual x ^ 2
register_constant dg.IF4.candidate "the integral of F_c'²/x² over (0, 5), F_c' the derivative of \
  the residual of the candidate profile" upper
  := ∫ x in (0 : ℝ)..5, candidateResidualDeriv x ^ 2 / x ^ 2
register_constant dg.IF4 "IF4, the integral of F'²/x² over (0, 5), F' the derivative of the \
  residual of f₀" upper
  := ∫ x in (0 : ℝ)..5, canonicalResidualDeriv x ^ 2 / x ^ 2
register_constant dg.IF5.candidate "the integral of F_c'² over (0, 10)" upper
  := ∫ x in (0 : ℝ)..10, candidateResidualDeriv x ^ 2
register_constant dg.IF5 "IF5, the integral of F'² over (0, 10)" upper
  := ∫ x in (0 : ℝ)..10, canonicalResidualDeriv x ^ 2

constant_source dg.IF1 "Chen–Hou–Huang, supplementary material, (9.13): IF1 < 9.443 · 10⁻¹⁰ \
  for their profile, whose residual Lean does not compare with that of f₀"
constant_source dg.IF2 "Chen–Hou–Huang, supplementary material, (9.13): IF2 < 1.568 · 10⁻⁸ \
  for their profile, whose residual Lean does not compare with that of f₀"
constant_source dg.IF3 "Chen–Hou–Huang, supplementary material, (9.13): IF3 < 8.445 · 10⁻¹⁰ \
  for their profile, whose residual Lean does not compare with that of f₀"
constant_source dg.IF4 "Chen–Hou–Huang, supplementary material, (9.13): IF4 < 6.762 · 10⁻⁹ \
  for their profile, whose residual Lean does not compare with that of f₀"
constant_source dg.IF5 "Chen–Hou–Huang, supplementary material, (9.13): IF5 < 5.869 · 10⁻⁸ \
  for their profile, whose residual Lean does not compare with that of f₀"

attribute [bounds dg.IF1.candidate]
  Certificates.Residual.integral_candidateLeftNormalizedResidual_sq_le
attribute [bounds dg.IF5.candidate]
  Certificates.Residual.Convolution.integral_candidateResidualDeriv_sq_le

/-- The candidate's IF2 integral is at most `139 / (2 · 10¹⁰)`: the checked sum of the quadratic
models of the ordinary panels together with the endpoint panel. -/
@[bounds dg.IF2.candidate] theorem IF2_candidate_le :
    (∫ x in (5 : ℝ)..10, candidateRightNormalizedResidual x ^ 2) ≤ 139 / 20000000000 :=
  RightNormalizedIntegral.integral_candidate_sq_le_of_model (by
    simpa only [show (10 : ℝ) ^ 10 = 10000000000 by norm_num] using
      RightNormalizedIntegral.sum_integral_normalizedResidualModel_sq_le)

/-- The candidate's IF4 integral is at most `293 / 10¹¹`: the midpoint estimate summed over the
4000 left panels, with the checked derivative energy. -/
@[bounds dg.IF4.candidate] theorem IF4_candidate_le :
    (∫ x in (0 : ℝ)..5, candidateResidualDeriv x ^ 2 / x ^ 2) ≤ 293 / 10 ^ 11 :=
  Convolution.LeftDerivativeIntegral.integral_candidate_leftWeighted_sq_le_of_derivative_energy
    Convolution.LeftDerivativeIntegral.memLp_deriv_normalized_residual_derivative
    Convolution.LeftDerivativeIntegral.sum_integral_normalized_derivative_sq_le

attribute [derives dg.IF1] integral_canonicalResidual_leftWeighted_sq_le_of_candidate
attribute [derives dg.IF2] integral_canonicalResidual_rightWeighted_sq_le_of_candidate
attribute [derives dg.IF4] integral_canonicalResidualDeriv_leftWeighted_sq_le_of_candidate
attribute [derives dg.IF5] integral_canonicalResidualDeriv_sq_le_of_candidate

/-- The value `IF1 ≤ 8 · 10⁻¹⁰` that the blowup proof uses (`leftResidualIntegralUpper`). -/
@[bounds dg.IF1] theorem IF1_le :
    (∫ x in (0 : ℝ)..5, canonicalResidual x ^ 2 / x ^ 4) ≤ 8 / 10 ^ 10 :=
  integral_canonicalResidual_leftWeighted_sq_le

/-- The value `IF2 ≤ 7 · 10⁻⁹` that the blowup proof uses (`rightResidualIntegralUpper`). -/
@[bounds dg.IF2] theorem IF2_le :
    (∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2) ≤ 7 / 10 ^ 9 :=
  RightNormalizedIntegral.integral_canonical_sq_le

/-- The value `IF3 ≤ 2 · 10⁻⁹` that the blowup proof uses (`residualIntegralUpper`). -/
@[bounds dg.IF3] theorem IF3_le : (∫ x in (0 : ℝ)..10, canonicalResidual x ^ 2) ≤ 2 / 10 ^ 9 :=
  Convolution.integral_canonicalResidual_sq_le

/-- The value `IF4 ≤ 3 · 10⁻⁹` that the blowup proof uses (`leftDerivativeIntegralUpper`). -/
@[bounds dg.IF4] theorem IF4_le :
    (∫ x in (0 : ℝ)..5, canonicalResidualDeriv x ^ 2 / x ^ 2) ≤ 3 / 10 ^ 9 :=
  Convolution.integral_canonicalResidualDeriv_leftWeighted_sq_le

/-- The value `IF5 ≤ 2 · 10⁻⁸` that the blowup proof uses (`derivativeIntegralUpper`). -/
@[bounds dg.IF5] theorem IF5_le :
    (∫ x in (0 : ℝ)..10, canonicalResidualDeriv x ^ 2) ≤ 2 / 10 ^ 8 :=
  Convolution.integral_canonicalResidualDeriv_sq_le

/-! ### The energy of the residual -/

register_constant dg.forcing "ε², the squared paper energy ⟨F², φ⟩ + μ ⟨F'², ψ⟩ of the residual F \
  of f₀ with μ = 1/50, the square of error(ω̄) in (4.47)" upper
  := weightedEnergySquared originCutoff rightCutoff f₀ (stationaryResidual 1 c₀ c₀ f₀ u₀)

constant_source dg.forcing "Chen–Hou–Huang, (4.47); no value printed, and the supplementary \
  material bounds the term F0 of its split (9.15) instead, in (9.16)"

/-- The value `ε² ≤ 29663 / (12 · 10¹²)` that the blowup proof uses (`forcingEnergyUpper`). -/
@[bounds dg.forcing] theorem forcing_le :
    weightedEnergySquared originCutoff rightCutoff f₀ (stationaryResidual 1 c₀ c₀ f₀ u₀) ≤
      29663 / (12 * 10 ^ 12) :=
  canonical_forcing_energy_le.trans_eq (by
    norm_num [forcingEnergyUpper, forcingIntegralBudget, leftResidualIntegralUpper,
      rightResidualIntegralUpper, residualIntegralUpper, leftDerivativeIntegralUpper,
      derivativeIntegralUpper, energyMix])

/-- **`ε²` from the five integrals.** For all upper bounds `B₁, …, B₅` of `IF1, …, IF5`,
`ε² ≤ 7/4 B₁ + 143/1200 B₂ + 1/400 B₃ + (49/16 B₄ + 49/400 B₅)/50`. This is
`weightedEnergySquared_canonicalResidual_le_of_integral_bounds`, whose weights come from the
comparisons of the energy weights with those of the five integrals. -/
@[derives dg.forcing] theorem forcing_le_of (B₁ B₂ B₃ B₄ B₅ : ℝ) (h₁ : dg.IF1.holds B₁)
    (h₂ : dg.IF2.holds B₂) (h₃ : dg.IF3.holds B₃) (h₄ : dg.IF4.holds B₄)
    (h₅ : dg.IF5.holds B₅) :
    dg.forcing.holds (7 / 4 * B₁ + 143 / 1200 * B₂ + 1 / 400 * B₃ +
      1 / 50 * (49 / 16 * B₄ + 49 / 400 * B₅)) := by
  have h := weightedEnergySquared_canonicalResidual_le_of_integral_bounds h₁ h₂ h₃ h₄ h₅
  rw [canonicalResidual_eq_stationaryResidual] at h
  exact h

/-! ### The energy barrier -/

register_constant dg.decay "the decay λ of the energy inequality (E²)' ≤ -λ E² + 2 C E³ + 2 ε E \
  with which the library proves its linear estimate (Certificates.energyDecay)" lower
  := energyDecay
register_constant dg.cubic "the cubic coefficient C of that energy inequality \
  (Certificates.nonlinearCoefficient)" upper
  := nonlinearCoefficient
register_constant dg.E "the paper energy (⟨q², φ⟩ + μ ⟨q'², ψ⟩)^(1/2) of the perturbation \
  q = ω̃(·, τ) - f₀, at every rescaled time τ ≥ 0 of every global trajectory from a datum \
  within E_* = 1/2000 of f₀" upper
  mono (fun _ _ hv hvw p g s hs ↦ (hv p g s hs).trans hvw)
  := fun v ↦ ∀ (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum) (s : ℝ), 0 ≤ s →
      √(weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g.fields.vorticity x s - f₀ x)) ≤ v
/-- The bootstrap closes: every local solution from a datum within `E_*` of `f₀` (a
`LocalInitialization (energyThreshold ^ 2)`) extends to a global rescaled trajectory, and every
global trajectory from such a datum keeps its squared paper energy at most `E_*²` at every
rescaled time `τ ≥ 0`. -/
def BootstrapCloses : Prop :=
  (∀ p : LocalInitialization (energyThreshold ^ 2),
      Nonempty (GlobalNormalizedH2Trajectory p.datum)) ∧
    ∀ (p : LocalInitialization (energyThreshold ^ 2)) (g : GlobalNormalizedH2Trajectory p.datum)
      (s : ℝ), 0 ≤ s → weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g.fields.vorticity x s - f₀ x) ≤ energyThreshold ^ 2

register_condition dg.trapping "the energy barrier closes at the radius E_* = 1/2000: \
  ε² < (E_* (λ/2 - C E_*))²" := BootstrapCloses

constant_source dg.decay "Chen–Hou–Huang, supplementary material, (11.1) with μ = 0.02: \
  ½ (E²)' ≤ -0.15 E² + …, so λ = 0.3" printed := 3 / 10
constant_source dg.cubic "Chen–Hou–Huang, (4.46): the constant C₃(ω̄, μ); the supplementary \
  material, (11.3), keeps the coefficients Z₁ and Z₂ + Z₃ as functions of x"
constant_source dg.E "Chen–Hou–Huang, supplementary material, (11.2) and (11.3): E(t) < E_* = \
  5 · 10⁻⁴, for their profile"

/-- The decay `λ = 3/10` of `Certificates.energyDecay`. -/
@[bounds dg.decay] theorem decay_ge : (3 / 10 : ℝ) ≤ energyDecay := le_rfl

/-- The cubic coefficient `C = 100` of `Certificates.nonlinearCoefficient`. -/
@[bounds dg.cubic] theorem cubic_le : nonlinearCoefficient ≤ 100 := le_rfl

/-- **The energy barrier.** If `e` bounds `ε²`, `l` bounds `λ` from below and `c` bounds `C`, with
`0 < l/2 - c/2000` and `e < (1/2000 (l/2 - c/2000))²`, the bootstrap closes. The last inequality
closes the argument; it implies `ε² < 2.5 · 10⁻⁹ = maxForcingEnergy`, and
`LocalInitialization.exists_global_of_fixed_profile_bounds` and
`LocalInitialization.global_weightedEnergySquared_le_threshold` apply. -/
@[closes dg.trapping] theorem trapping (e l c : ℝ) (he : dg.forcing.holds e)
    (hl : dg.decay.holds l) (hc : dg.cubic.holds c) (hgap : 0 < l / 2 - c / 2000)
    (h : e < (1 / 2000 * (l / 2 - c / 2000)) ^ 2) : BootstrapCloses := by
  have hl' : l ≤ 3 / 10 := hl
  have hc' : 100 ≤ c := hc
  have hmax : maxForcingEnergy = 1 / 400000000 := by
    change (energyThreshold * (energyDecay / 2 - nonlinearCoefficient * energyThreshold)) ^ 2 = _
    norm_num [energyThreshold, energyDecay, nonlinearCoefficient]
  have hsmall : (1 / 2000 * (l / 2 - c / 2000)) ^ 2 ≤ 1 / 400000000 := by
    have h0 : 0 ≤ 1 / 2000 * (l / 2 - c / 2000) := mul_nonneg (by norm_num) hgap.le
    have h1 : 1 / 2000 * (l / 2 - c / 2000) ≤ 1 / 20000 := by linarith
    calc (1 / 2000 * (l / 2 - c / 2000)) ^ 2 ≤ (1 / 20000) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / 400000000 := by norm_num
  have herror : weightedEnergySquared originCutoff rightCutoff f₀
      (stationaryResidual 1 c₀ c₀ f₀ u₀) < maxForcingEnergy := by
    rw [hmax]
    exact he.trans_lt (h.trans_le hsmall)
  refine ⟨fun p ↦ ?_, fun p g s hs ↦ ?_⟩
  · obtain ⟨g, -⟩ := p.exists_global_of_fixed_profile_bounds le_rfl
      Stability.Nonlocal.Canonical.profileCertificate.toNonlocalCertificate
      Stability.Refined.Canonical.refined_certificate herror
    exact ⟨g⟩
  · exact p.global_weightedEnergySquared_le_threshold g le_rfl
      Stability.Nonlocal.Canonical.profileCertificate.toNonlocalCertificate
      Stability.Refined.Canonical.refined_certificate herror hs

/-- **The energy from the barrier.** Under the hypotheses of `trapping`, the energy of the
perturbation is at most `E_* = 1/2000` at every rescaled time of every global trajectory. -/
@[derives dg.E] theorem E_le (e l c : ℝ) (he : dg.forcing.holds e) (hl : dg.decay.holds l)
    (hc : dg.cubic.holds c) (hgap : 0 < l / 2 - c / 2000)
    (h : e < (1 / 2000 * (l / 2 - c / 2000)) ^ 2) : dg.E.holds (1 / 2000) := by
  intro p g s hs
  calc √(weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g.fields.vorticity x s - f₀ x)) ≤ √(energyThreshold ^ 2) :=
      Real.sqrt_le_sqrt ((trapping e l c he hl hc hgap h).2 p g s hs)
    _ = 1 / 2000 := Real.sqrt_sq (by norm_num [energyThreshold])

/-! ### The rate and the blowup time -/

register_constant dg.cbar "the rate c̄ = -u₀(10)/10 of the profile f₀" upper
  := Approximation.normalization exactSlopes
register_constant dg.cbarLow "a lower bound for the rate c̄ of the profile f₀" lower
  := Approximation.normalization exactSlopes
register_constant dg.rate "the common rate c_l = c_ω = -ũ(10)/10 of every global trajectory from \
  a datum within E_* of f₀, at every rescaled time τ ≥ 0" upper
  mono (fun _ _ hv hvw p g τ hτ ↦ (hv p g τ hτ).trans hvw)
  := fun v ↦ ∀ (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum) (τ : ℝ), 0 ≤ τ → g.forwardRate τ ≤ v
register_constant dg.rateLow "a lower bound for the common rate of every global trajectory from \
  a datum within E_* of f₀, at every rescaled time τ ≥ 0" lower
  mono (fun _ _ hv hwv p g τ hτ ↦ hwv.trans (hv p g τ hτ))
  := fun v ↦ ∀ (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum) (τ : ℝ), 0 ≤ τ → v ≤ g.forwardRate τ
register_constant dg.T "the blowup time T, the physical lifetime ∫₀^∞ C_ω(τ) dτ of every global \
  trajectory from a datum within E_* of f₀, at which DeGregorio.blowup shows that the vorticity \
  blows up" upper
  mono (fun _ _ hv hvw p g ↦ (hv p g).trans hvw)
  := fun v ↦ ∀ (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum),
      (DynamicRescalingData.ofRates g.forwardRate g.forwardRate).lifetime ≤ v
register_constant dg.Tlow "a lower bound for the blowup time T of every global trajectory from a \
  datum within E_* of f₀" lower
  mono (fun _ _ hv hwv p g ↦ hwv.trans (hv p g))
  := fun v ↦ ∀ (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum),
      v ≤ (DynamicRescalingData.ofRates g.forwardRate g.forwardRate).lifetime

constant_source dg.cbar "Chen–Hou–Huang, Section 4.1, p. 16: c̄_l = c̄_ω = -0.6991, rounded up to \
  four digits, for their profile"
constant_source dg.rate "Chen–Hou–Huang, Section 4.4.1, p. 30: c_ω(t) + c̄_ω stays close to \
  c̄_ω < -0.69; no bound printed"
constant_source dg.T "Chen–Hou–Huang, Section 3.1, p. 8: t(∞) ≤ C⁻¹ when c_ω ≤ -C < 0"

attribute [bounds dg.rate] LocalInitialization.forwardRate_le

/-- The rate of `f₀` is at most `-699137110468372/10¹⁵ + 15/2⁵⁵`, about `-0.6991371104683716`:
the checked enclosure of the rate of the candidate profile, `candidateNormalization_mem`, and the
slope transfer `|c̄ - c̄_c| ≤ 3 · 5/2⁵⁵` of `Approximation.abs_normalization_error_le`. -/
@[bounds dg.cbar] theorem cbar_le :
    Approximation.normalization exactSlopes ≤ -699137110468372 / 10 ^ 15 + 15 / 2 ^ 55 := by
  have hc : Approximation.normalization GlobalReplay.candidateSlopes ≤
      -699137110468372 / 10 ^ 15 := candidateNormalization_mem.2
  have ht := (abs_le.mp Approximation.abs_normalization_error_le).2
  have hs : 3 * GlobalReplay.slopeError = (15 / 2 ^ 55 : ℝ) := by
    norm_num [GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]
  linarith

/-- The rate of `f₀` is at least `-699137110468373/10¹⁵ - 15/2⁵⁵`, about
`-0.6991371104683735`, by the same enclosure and slope transfer as `cbar_le`. -/
@[bounds dg.cbarLow] theorem cbarLow_ge :
    -699137110468373 / 10 ^ 15 - 15 / 2 ^ 55 ≤ Approximation.normalization exactSlopes := by
  have hc : (-699137110468373 / 10 ^ 15 : ℝ) ≤
      Approximation.normalization GlobalReplay.candidateSlopes := candidateNormalization_mem.1
  have ht := (abs_le.mp Approximation.abs_normalization_error_le).1
  have hs : 3 * GlobalReplay.slopeError = (15 / 2 ^ 55 : ℝ) := by
    norm_num [GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]
  linarith

/-- **The rate from `c̄` and the energy.** If `c̄ ≤ c` and the energy is at most `E`, the common
rate is at most `c + 36 E` at every rescaled time of every global trajectory:
`Stability.EvolvedSpatial.abs_actualRate_sub_normalization_le` bounds the distance of the rate
from `c̄` by `36 E`. `LocalInitialization.forwardRate_le` is the coarser `-67/100`. -/
@[derives dg.rate] theorem rate_le (c E : ℝ) (hc : dg.cbar.holds c) (hE : dg.E.holds E) :
    dg.rate.holds (c + 36 * E) := by
  intro p g τ hτ
  obtain ⟨hE0, hsq⟩ := Real.sqrt_le_iff.mp (hE p g τ hτ)
  let q := p.globalSlab g (show 0 < τ + 1 by linarith)
  have hcc : τ ∈ Icc 0 q.duration := ⟨hτ, (lt_add_one τ).le⟩
  have h : Stability.EvolvedSpatial.actualRate g.fields.vorticity τ -
      Approximation.normalization exactSlopes ≤ 36 * E :=
    (abs_le.mp (Stability.EvolvedSpatial.abs_actualRate_sub_normalization_le
      (q.spatial_vorticity_two τ hcc) (q.trajectory.odd τ hcc).1
      (fun _ hx ↦ q.eq_zero_of_ten_le hcc hx) hE0 (q.weightedEnergyIntegrable hcc) hsq)).2
  have hc' : Approximation.normalization exactSlopes ≤ c := hc
  rw [g.forwardRate_of_nonneg hτ, g.rate_eq_actualRate hτ]
  linarith

/-- **The lower rate from `c̄` and the energy.** If `c ≤ c̄` and the energy is at most `E`, the
common rate is at least `c - 36 E` at every rescaled time of every global trajectory. -/
@[derives dg.rateLow] theorem rateLow_ge (c E : ℝ) (hc : dg.cbarLow.holds c)
    (hE : dg.E.holds E) : dg.rateLow.holds (c - 36 * E) := by
  intro p g τ hτ
  obtain ⟨hE0, hsq⟩ := Real.sqrt_le_iff.mp (hE p g τ hτ)
  let q := p.globalSlab g (show 0 < τ + 1 by linarith)
  have hcc : τ ∈ Icc 0 q.duration := ⟨hτ, (lt_add_one τ).le⟩
  have h : -(36 * E) ≤ Stability.EvolvedSpatial.actualRate g.fields.vorticity τ -
      Approximation.normalization exactSlopes :=
    (abs_le.mp (Stability.EvolvedSpatial.abs_actualRate_sub_normalization_le
      (q.spatial_vorticity_two τ hcc) (q.trajectory.odd τ hcc).1
      (fun _ hx ↦ q.eq_zero_of_ten_le hcc hx) hE0 (q.weightedEnergyIntegrable hcc) hsq)).1
  have hc' : c ≤ Approximation.normalization exactSlopes := hc
  rw [g.forwardRate_of_nonneg hτ, g.rate_eq_actualRate hτ]
  linarith

/-- **The blowup time from the rate.** If the common rate is at most `r < 0` at every rescaled
time, the blowup time of every global trajectory is at most `-1/r`
(`DynamicRescalingData.lifetime_ofRates_le`). -/
@[derives dg.T] theorem T_le (r : ℝ) (hr : dg.rate.holds r) (hneg : r < 0) :
    dg.T.holds (-1 / r) := by
  intro p g
  have h := DynamicRescalingData.lifetime_ofRates_le g.continuous_forwardRate
    g.continuous_forwardRate (neg_pos.mpr hneg)
    fun τ hτ ↦ (hr p g τ hτ).trans_eq (neg_neg r).symm
  rwa [div_neg, ← neg_div] at h

/-- **The blowup time from below.** If the common rate is at least `r` and at most `r' < 0` at
every rescaled time, the blowup time of every global trajectory is at least `-1/r`
(`DynamicRescalingData.inv_le_lifetime_ofRates`). -/
@[derives dg.Tlow] theorem Tlow_ge (r r' : ℝ) (hr : dg.rateLow.holds r) (hr' : dg.rate.holds r')
    (hneg : r' < 0) : dg.Tlow.holds (-1 / r) := by
  intro p g
  have hr0 : r < 0 := ((hr p g 0 le_rfl).trans (hr' p g 0 le_rfl)).trans_lt hneg
  have h := DynamicRescalingData.inv_le_lifetime_ofRates (cl := g.forwardRate)
    g.continuous_forwardRate (neg_pos.mpr hneg)
    (fun τ hτ ↦ (hr' p g τ hτ).trans_eq (neg_neg r').symm) (neg_pos.mpr hr0)
    fun τ hτ ↦ (neg_neg r).trans_le (hr p g τ hτ)
  rwa [div_neg, ← neg_div] at h

/-! ### The decay of the time derivative -/

register_constant dg.timeDecay "the exponential rate of the time energy ⟨ω_t², φ⟩ along every \
  local evolution with spatial slices at the paper threshold" lower
  mono (fun _ _ hv hwv g a b he hs s hsab ↦ (hv g a b he hs s hsab).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hwv) (sub_nonneg.mpr hsab.1)]))
      (TimeDerivative.energy_nonneg g a)))
  := fun δ ↦ ∀ (g : ℝ → ℝ → ℝ) (a b : ℝ), (∀ s ∈ Icc a b, TimeDerivative.LocalEvolution g s) →
    (∀ s ∈ Ico a b, TimeDerivative.SpatialSlice g s) → ∀ s ∈ Icc a b,
      TimeDerivative.energy g s ≤ TimeDerivative.energy g a * Real.exp (-δ * (s - a))

constant_source dg.timeDecay "Chen–Hou–Huang, supplementary material, (12.1): \
  ½ d/dt ⟨ω_t², φ⟩ ≤ -0.15 ⟨ω_t², φ⟩, an energy rate 0.3, for their profile"

/-- The time energy decays at rate `1/125`, for the canonical profile certificate
(`Coercivity.MixedMoment.Canonical.energy_le_exp`). -/
@[bounds dg.timeDecay] theorem timeDecay_ge : dg.timeDecay.holds (1 / 125) :=
  fun _ _ _ he hs ↦ TimeDerivative.Coercivity.MixedMoment.Canonical.energy_le_exp
    Stability.Nonlocal.Canonical.profileCertificate he hs

propagate_constants

end DeGregorio.Constants
