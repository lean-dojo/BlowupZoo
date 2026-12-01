/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.EndpointQuotient
public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Stability.EvolvedSpatial.NonlinearEnergy
public import DeGregorio.LinearStability.Energy.VorticityTransport
public import DeGregorio.LinearStability.Evolution.NonlinearDerivative
public import DeGregorio.Stability.EvolvedSpatial.LinearPairing
public import DeGregorio.Stability.EvolvedSpatial.ResidualPairing
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Pairing

/-!
# The nonlinear derivative pairing

The evolved perturbation supplies an integrable vorticity transport term.
The differentiated residual then splits into damping and cross terms,
with the endpoint conditions needed by its integration by parts.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, equations (4.38) to (4.41); supplementary material, equations (8.1) to (8.3).
-/

/-!
## Vorticity transport for evolved finite-energy slices

The certified profile slopes give the fixed weight's normalized endpoint traces.
Smooth slice regularity and finite derivative energy give those of the perturbation.
The velocity is any C¹ endpoint-normalized velocity, including the reference
and perturbation Hilbert primitives.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

variable {g u : ℝ → ℝ} {c : ℝ}
local notation "q" => (fun x : ℝ ↦ g x - f₀ x)

/-- A smooth finite-energy slice has an integrable transport pairing and zero
endpoint fluxes. The fixed weight traces follow from the certified spline slopes. -/
private theorem vorticity_transport_data_of_evolved_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgL : g 10 = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (huL : c * 10 + u 10 = 0) :
    IntegrableOn (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x))
      (Ioo 0 10) ∧
    Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[<] 10) (𝓝 0) := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hqc : Continuous q := hg.continuous.sub hf.continuous
  have hq0 : q 0 = 0 := by
    change g 0 - f₀ 0 = 0
    rw [hgodd.map_zero, (odd_interpolatedProfile exactSlopes).map_zero, sub_self]
  have hfL : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
  have hqL : q 10 = 0 := by
    change g 10 - f₀ 10 = 0
    rw [hgL, hfL, sub_self]
  have hq2 := contDiffOn_two_sub_interpolatedProfile hg
  have hi : Ioo (0 : ℝ) 10 ⊆ Ioo (-10) 10 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hqd : ∀ x ∈ Ioo 0 10, HasDerivAt q (deriv q x) x := fun x hx ↦
    ((hq2.contDiffAt (isOpen_Ioo.mem_nhds (hi hx))).differentiableAt two_ne_zero).hasDerivAt
  have hq20 : ContDiffAt ℝ 2 q 0 :=
    hq2.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hq10 := hq20.derivWithin (m := 1) (by norm_num)
  have hqd0 := derivative_zero_of_derivativeEnergy (by norm_num : (0 : ℝ) < 10)
    hf (odd_interpolatedProfile exactSlopes).map_zero hfL
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx) hq10.continuousAt henergy.derivative
  have hqquot0 := Calculus.tendsto_div_sq_of_contDiffAt hq20 hq0 hqd0
  have hqdquot0 : Tendsto (fun x ↦ deriv q x / x) (𝓝[>] 0)
      (𝓝 (deriv (deriv q) 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (hq10.differentiableAt one_ne_zero).hasDerivAt hqd0
  have hevent : ∀ᶠ x in 𝓝[<] (10 : ℝ), x ∈ Ioo 0 10 :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0, by norm_num, subset_rfl⟩
  have hqquotL := Calculus.tendsto_div_endpoint_of_derivative_trace
    (hevent.mono fun x hx ↦ hqd x hx)
    (by simpa only [hqL] using (hqc.tendsto 10).mono_left nhdsWithin_le_nhds)
    (tendsto_deriv_sub_interpolatedProfile_left hg)
  have ht : ContDiff ℝ 1 (transportProfile c u) := by
    unfold transportProfile
    fun_prop
  have ht0 : transportProfile c u 0 = 0 := by simp [transportProfile, hu0]
  have htL : transportProfile c u 10 = 0 := huL
  have htquot0 : Tendsto (fun x ↦ transportProfile c u x / x) (𝓝[>] 0)
      (𝓝 (deriv (transportProfile c u) 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (ht.differentiable one_ne_zero 0).hasDerivAt ht0
  have htquotL := Calculus.tendsto_div_endpoint_of_derivative_trace
    (Eventually.of_forall fun x ↦ (ht.differentiable one_ne_zero x).hasDerivAt)
    (by simpa only [htL] using (ht.continuous.tendsto 10).mono_left nhdsWithin_le_nhds)
    (((ht.continuous_deriv le_rfl).tendsto 10).mono_left nhdsWithin_le_nhds)
  have htlim0 : Tendsto (transportProfile c u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ht0] using (ht.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have htlimL : Tendsto (transportProfile c u) (𝓝[<] 10) (𝓝 0) := by
    simpa only [htL] using (ht.continuous.tendsto 10).mono_left nhdsWithin_le_nhds
  refine ⟨integrable_vorticity_transport_of_normalized_traces
    ht.continuous.continuousOn hqc.continuousOn
    ((hq2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.mono hi)
    (fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt)
    htquot0 htquotL tendsto_pow_four_mul_energyWeight_exactSlopes_origin
    tendsto_sq_mul_energyWeight_exactSlopes_left hqquot0 hqquotL hqdquot0
    (tendsto_deriv_sub_interpolatedProfile_left hg),
    tendsto_vorticity_flux_origin htlim0 tendsto_pow_four_mul_energyWeight_exactSlopes_origin
      hqquot0,
    tendsto_vorticity_flux_right htlimL tendsto_sq_mul_energyWeight_exactSlopes_left hqquotL⟩

/-- Finite energy and a C¹ velocity make the growth pairing integrable. -/
private theorem integrable_vorticity_growth_of_evolved_energy
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (hu : ContDiff ℝ 1 u) :
    IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 10) := by
  have hc : Continuous (fun x ↦ c + deriv u x) :=
    continuous_const.add (hu.continuous_deriv le_rfl)
  obtain ⟨M, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 10) hc.continuousOn
  apply (henergy.vorticity.bdd_mul hc.measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hb x ⟨hx.1.le, hx.2.le⟩)).congr
  filter_upwards with x
  unfold dampingGrowthIntegrand
  ring

/-- A damping membership gives the differentiated transport weight; its
coefficient can come from either fixed or nonlinear coefficient bounds. -/
private theorem integrable_vorticity_transportWeightDerivative
    (hD : IntegrableOn (fun x ↦ dampingCoefficient c c u (deriv u) φ (deriv φ) x *
      q x ^ 2 * φ x) (Ioo 0 10))
    (hgrowth : IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 10)) :
    IntegrableOn (fun x ↦ transportWeightDerivative c u (deriv u) φ (deriv φ) x * q x ^ 2)
      (Ioo 0 10) := by
  apply ((hD.sub hgrowth).const_mul 2).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.sub_apply, dampingGrowthIntegrand]
  have h := dampingCoefficient_mul_weight (cEll := c) (cOmega := c)
    (ubar := u) (ubarX := deriv u) (phiX := deriv φ) (energyWeight_pos hx).ne'
  unfold dampingDensity at h
  nlinarith [congrArg (fun y : ℝ ↦ y * q x ^ 2) h]

end DeGregorio.Stability.EvolvedSpatial
end
end

/-!
## Integrable pairings for the residual assembly

Transport domains, fixed-weight traces, endpoint fluxes and cross-integrability
are derived. Weighted velocity curvature remains an analytic hypothesis.

At equal rates and `a = 1`, differentiating the stationary residual cancels the
two first-derivative stretching terms. The remaining derivative transport term
is integrated by parts using the evolved slice domain. For the Hilbert PV
velocity, its interior second derivative is a regularity hypothesis. No Hilbert
cancellation is needed for this self-interaction.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g v : ℝ → ℝ} {a : ℝ}
local notation "q" => (fun x : ℝ ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10

/-- Homogeneous vorticity transport pairing for any C¹ normalized velocity.
The damping membership can be obtained from a fixed coefficient bound. -/
theorem vorticity_pairing_of_evolved_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgL : g 10 = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hvL : a * 10 + v 10 = 0)
    (hD : IntegrableOn (fun x ↦ dampingCoefficient a a v (deriv v) φ (deriv φ) x *
      q x ^ 2 * φ x) (Ioo 0 10)) :
    IntegrableOn (fun x ↦ q x * stationaryResidual 1 a a q v x * φ x) (Ioo 0 10) ∧
    (∫ x in Ioo (0 : ℝ) 10, q x * stationaryResidual 1 a a q v x * φ x) =
      ∫ x in Ioo (0 : ℝ) 10, dampingCoefficient a a v (deriv v) φ (deriv φ) x *
        q x ^ 2 * φ x := by
  obtain ⟨ht, hl, hr⟩ := vorticity_transport_data_of_evolved_energy
    hg hgodd hgL henergy hv hv0 hvL
  have hgrowth := integrable_vorticity_growth_of_evolved_energy («c» := a) henergy hv
  have hw := integrable_vorticity_transportWeightDerivative hD hgrowth
  refine ⟨?_, integral_stationaryResidual_mul_eq_damping (by norm_num)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    (fun x hx ↦ ((contDiffOn_two_sub_interpolatedProfile hg).contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero |>.hasDerivAt)
    (fun _ hx ↦ hasDerivAt_energyWeight_exactSlopes hx)
    (fun _ hx ↦ (energyWeight_pos hx).ne') hw ht hgrowth hl hr⟩
  apply ((ht.const_mul (-1 / 2 : ℝ)).add hgrowth).congr
  filter_upwards with x
  simp only [Pi.add_apply, stationaryResidual, dampingGrowthIntegrand, transportWeight,
    transportProfile]
  ring

/-- The nonlinear derivative pairing has its domain derived from finite
energy. Compactness gives the unscaled bounds needed for integrability. -/
theorem nonlinear_derivative_pairing_of_evolved_energy
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (cert : NonlinearWeightCertificate)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    (hcurvature : MemLp (fun x ↦ deriv (deriv u) x / x) 2 (volume.restrict (Ioo 0 10))) :
    IntegrableOn (fun x ↦ deriv q x * deriv (stationaryResidual 1 c c q u) x * ψ x)
      (Ioo 0 10) ∧
    (∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv (stationaryResidual 1 c c q u) x * ψ x) =
      (∫ x in Ioo (0 : ℝ) 10,
        derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x * deriv q x ^ 2 * ψ x) +
      ∫ x in Ioo (0 : ℝ) 10, deriv (deriv u) x * q x * deriv q x * ψ x := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hql := hgl.sub hf
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hql hqc
  obtain ⟨M, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 10)
    (hu.continuous_deriv le_rfl).continuousOn
  have hv : ∀ x ∈ Icc 0 10, |deriv u x| ≤ max 0 M :=
    fun x hx ↦ (hb x hx).trans (le_max_right _ _)
  obtain ⟨W, hW⟩ := hqc.exists_bound_of_continuous hql.continuous
  have hvort : ∀ x ∈ Ioo 0 10, |q x| ≤ W := fun x _ ↦ hW x
  have hd := nonlinear_derivativeTransportDomain hg hgc cert (le_max_left 0 M) hv henergy
  have hc := integrable_nonlinear_cross_of_weight_bound cert.crossBound_nonneg
    hql.continuous.measurable (measurable_derivativeEnergyWeight hf.continuous.measurable)
    (fun _ hx ↦ (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le)
    cert.cross_bound hvort hcurvature
    (henergy.memLp_derivative hf.continuous.measurable
      (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx))
  have hq : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ q x := fun x hx ↦
    ((contDiffOn_two_sub_interpolatedProfile hg).contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  exact ⟨integrable_deriv_stationaryResidual_mul hq
      (fun x _ ↦ hu.differentiable one_ne_zero x) huX hd hc,
    integral_deriv_stationaryResidual_eq (by norm_num) hq
      (fun x _ ↦ hu.differentiable one_ne_zero x) huX hψ hd hc⟩

/-- The nonlinear vorticity damping factor is integrable: continuity of the
velocity derivative suffices. -/
theorem integrable_nonlinear_vorticity_damping
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (cert : NonlinearWeightCertificate) :
    IntegrableOn (fun x ↦ dampingCoefficient c c u (deriv u) φ (deriv φ) x *
      q x ^ 2 * φ x) (Ioo 0 10) := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hu := contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport (hgl.sub hf)
    (hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes))
  obtain ⟨M, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 10)
    (hu.continuous_deriv le_rfl).continuousOn
  have hc := (nonlinear_coefficient_bounds hg hgc cert (le_max_left 0 M)
    (fun x hx ↦ (hb x hx).trans (le_max_right _ _))).1
  have hDm : Measurable (dampingCoefficient c c u (deriv u) φ (deriv φ)) := by
    have hum := hu.continuous.measurable
    have hφm := measurable_energyWeight
    unfold dampingCoefficient transportWeightDerivative transportProfile
    fun_prop
  simpa only [IntegrableOn, mul_assoc] using
    henergy.vorticity.bdd_mul hDm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hc x hx)

end DeGregorio.Stability.EvolvedSpatial
end
end
