/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EvolvedSpatial.Energy
public import DeGregorio.LinearStability.Estimates.NonlinearDomain
public import DeGregorio.LinearStability.Estimates.PerturbationDamping

/-!
# Nonlinear production at an evolved finite-energy slice

The perturbation is `g - f`, with velocity given by its Hilbert PV primitive.
Finite weighted energy, fixed logarithmic weight bounds and a velocity estimate
give the nonlinear transport coefficients and the derivative transport domain.

The spatial nonlinear estimate supplies the cubic production bound. The final
theorem here combines that bound with linear damping from the two fixed spatial
certificates and forcing from the stationary residual.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, equations (4.46) and (4.47) and the energy inequality before (4.48);
  supplementary material, Section 10.3, equation (10.21).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" =>
  _root_.DeGregorio.LinearStability.energyWeight
    10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- Fixed logarithmic weight bounds used in the nonlinear transport estimate. -/
structure NonlinearWeightCertificate where
  /-- Bound for either logarithmic weight derivative. -/
  logBound : ℝ
  /-- Bound for `x √ψ`. -/
  crossBound : ℝ
  /-- Nonnegativity of the logarithmic bound. -/
  logBound_nonneg : 0 ≤ logBound
  /-- Nonnegativity of the cross multiplier bound. -/
  crossBound_nonneg : 0 ≤ crossBound
  /-- The vorticity weight has at most reciprocal endpoint growth. -/
  vorticity_log : ∀ x ∈ Ioo 0 10,
    min x (10 - x) * |deriv φ x| ≤ logBound * φ x
  /-- The derivative weight has at most reciprocal endpoint growth. -/
  derivative_log : ∀ x ∈ Ioo 0 10,
    min x (10 - x) * |deriv ψ x| ≤ logBound * ψ x
  /-- The multiplier in the nonlinear cross pairing is bounded. -/
  cross_bound : ∀ x ∈ Ioo 0 10, |x| * √(ψ x) ≤ crossBound

variable {g : ℝ → ℝ}

local notation "q" => (fun x : ℝ ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q
local notation "E" => √E²

/-- Absolute nonlinear coefficients follow from the fixed logarithmic bounds and
a pointwise velocity estimate. -/
theorem nonlinear_coefficient_bounds
    {U : ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (cert : NonlinearWeightCertificate) (hU : 0 ≤ U)
    (hvelocity : ∀ x ∈ Icc 0 10, |deriv u x| ≤ U) :
    (∀ x ∈ Ioo 0 10,
      |dampingCoefficient c c u (deriv u) φ (deriv φ) x| ≤
        (3 + cert.logBound) * U) ∧
    (∀ x ∈ Ioo 0 10,
      |derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x| ≤
        (1 + cert.logBound) * U) := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu : ∀ x, HasDerivAt u (deriv u x) x := fun x ↦
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport
      (hgl.sub hf) hqc x).differentiableAt.hasDerivAt
  have hc : |c| ≤ U := abs_rate_le_of_normalized_velocity (by norm_num) hu hvelocity
    (hilbertPVVelocity_zero q) (by cas)
  have hright : transportProfile c u 10 = 0 := by unfold transportProfile; cas
  have hleft : transportProfile c u 0 = 0 := by
    simp [transportProfile, hilbertPVVelocity_zero]
  have ht : ∀ x ∈ Ioo 0 10, |transportProfile c u x| ≤ 2 * min x (10 - x) * U :=
    fun _ hx ↦ transportProfile_abs_le_min ⟨hx.1.le, hx.2.le⟩ hc
      (fun x _ ↦ (hu x).hasDerivWithinAt) hvelocity hleft hright
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  constructor
  · intro x hx
    have hb := abs_transportWeightDerivative_le_of_weight_bound hU (energyWeight_pos hx).le
      hc (hvelocity x ⟨hx.1.le, hx.2.le⟩) (ht x hx) (cert.vorticity_log x hx)
    have hd := abs_dampingCoefficient_le (A := (1 + cert.logBound) * U)
      (energyWeight_pos hx) hc (hvelocity x ⟨hx.1.le, hx.2.le⟩) (by
        convert hb using 1; ring)
    convert hd using 1; ring
  · intro x hx
    have hb := abs_transportWeightDerivative_le_of_weight_bound hU (hψ x hx).le
      hc (hvelocity x ⟨hx.1.le, hx.2.le⟩) (ht x hx) (cert.derivative_log x hx)
    exact abs_derivativeDampingCoefficient_le (hψ x hx) (by
      convert hb using 1; ring)

/-- The derivative-energy transport IBP for the perturbation velocity
requires only finite energy and the fixed weight certificate. -/
theorem nonlinear_derivativeTransportDomain
    {U : ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (cert : NonlinearWeightCertificate) (hU : 0 ≤ U)
    (hvelocity : ∀ x ∈ Icc 0 10, |deriv u x| ≤ U)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    DerivativeTransportDomain 10 c u q ψ := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport (hgl.sub hf) hqc
  apply derivativeTransportDomain_interpolatedProfile_of_energy hg
    (continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt)
    (hu 0) (hilbertPVVelocity_zero q) ?_
    (nonlinear_coefficient_bounds hg hgc cert hU hvelocity).2 henergy.derivative
  cas

/-- Combine linear damping, a cubic nonlinear bound, and the residual norm.
Keeping the nonlinear estimate separate lets spatially sharp coefficients
use the same forcing and linear-energy argument. -/
theorem weightedEnergyProduction_le_of_nonlinear_bound
    {C error : ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (hnonlinear : nonlinearEnergyProduction 10 energyMix c u (deriv u) (deriv (deriv u))
      q (deriv q) φ (deriv φ) ψ (deriv ψ) ≤ C * E ^ 3)
    (hforcing : WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (stationaryResidual 1 c₀ c₀ f₀ u₀))
    (herror : √(weightedEnergySquared originCutoff rightCutoff f₀
      (stationaryResidual 1 c₀ c₀ f₀ u₀)) ≤ error) :
    weightedEnergyProduction originCutoff rightCutoff f₀ q c₀ c u₀ u ≤
      -(energyDecay / 2) * E² + C * E ^ 3 + error * E := by
  have hfm :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  have hqm : Measurable q := hg.continuous.measurable.sub hfm
  have hF : Measurable (stationaryResidual 1 c₀ c₀ f₀ u₀) := by
    have hum := (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
    unfold stationaryResidual
    fun_prop
  have ho := (contDiff_originCutoff (n := 1)).continuous.measurable
  have hr := (contDiff_rightCutoff (n := 1)).continuous.measurable
  apply weightedEnergyProduction_le originCutoff rightCutoff f₀ q c₀ c u₀ u
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx)
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
    (henergy.memLp_vorticity ho hr hfm hqm (fun _ hx ↦ profileCombination_exactSlopes_neg hx))
    (henergy.memLp_derivative hfm (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx))
    (hforcing.memLp_vorticity ho hr hfm hF (fun _ hx ↦ profileCombination_exactSlopes_neg hx))
    (hforcing.memLp_derivative hfm (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx))
    (linearEnergyProduction_le_of_fixed_certificates hg hgodd hgsupport henergy
      nonlocalCert refinedCert)
    hnonlinear herror

end DeGregorio.Stability.EvolvedSpatial
