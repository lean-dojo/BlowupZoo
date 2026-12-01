/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.EndpointQuotient
public import DeGregorio.Dynamics.Initialization.Time.Velocity
public import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import DeGregorio.Stability.EvolvedSpatial.DerivativePairing
public import DeGregorio.LinearStability.Estimates.TransportDomain

/-!
# Singular transport domains of the time vorticity

The differentiated transport equation gives a finite origin trace for
`ωₜₓ / x` using only the propagated spatial C² traces. L'Hôpital then gives
the quadratic trace of `ωₜ`. These traces and the fixed weight asymptotics
justify transport integration by parts for any C¹ endpoint-normalized velocity.
No third spatial derivative or time-energy evolution assumption is used.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The mixed transport equation determines the normalized origin trace of
the time derivative from the existing second spatial traces. -/
private theorem LocalInitialization.exists_time_vorticity_origin_traces
    {ε : ℝ} (p : LocalInitialization ε) {t : ℝ} (ht : t ∈ Ioo 0 p.duration) :
    ∃ d : ℝ,
      Tendsto (fun x ↦ deriv (fun y ↦ deriv (p.fields.vorticity y) t) x / x)
        (𝓝[>] 0) (𝓝 d) ∧
      Tendsto (fun x ↦ deriv (p.fields.vorticity x) t / x ^ 2)
        (𝓝[>] 0) (𝓝 (d / 2)) := by
  let w : ℝ → ℝ := fun x ↦ p.fields.vorticity x t
  let u : ℝ → ℝ := fun x ↦ p.fields.velocity x t
  have hw : ContDiff ℝ 2 w := p.spatial_vorticity_two t (Ioo_subset_Icc_self ht)
  have hu : ContDiff ℝ 2 u := p.spatial_velocity t (Ioo_subset_Icc_self ht)
  have hw0 : w 0 = 0 := (p.trajectory.odd t (Ioo_subset_Icc_self ht)).1.map_zero
  have hu0 : u 0 = 0 := p.trajectory.origin t (Ioo_subset_Icc_self ht)
  have hwq : Tendsto (fun x ↦ w x / x) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (hw.differentiable two_ne_zero 0).hasDerivAt hw0
  have huq : Tendsto (fun x ↦ u x / x) (𝓝[>] 0) (𝓝 (deriv u 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (hu.differentiable two_ne_zero 0).hasDerivAt hu0
  have hww : Tendsto (deriv (deriv w)) (𝓝[>] 0) (𝓝 (deriv (deriv w) 0)) :=
    (hw.deriv'.continuous_deriv le_rfl).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have huu : Tendsto (deriv (deriv u)) (𝓝[>] 0) (𝓝 (deriv (deriv u) 0)) :=
    (hu.deriv'.continuous_deriv le_rfl).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun x ↦ deriv (fun y ↦ deriv (p.fields.vorticity y) t) x / x)
      (𝓝[>] 0) (𝓝 (deriv w 0 * deriv (deriv u) 0 -
        (p.rate t + deriv u 0) * deriv (deriv w) 0)) := by
    apply ((hwq.mul huu).sub ((huq.const_add (p.rate t)).mul hww)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(p.hasDerivAt_spatial_deriv_time x ht).deriv]
    change w x / x * deriv (deriv u) x -
      (p.rate t + u x / x) * deriv (deriv w) x =
      (w x * deriv (deriv u) x - (p.rate t * x + u x) * deriv (deriv w) x) / x
    field_simp [ne_of_gt hx]
  exact ⟨_, hd, PDE.Analysis.Calculus.tendsto_div_sq_of_deriv_div
    (.of_forall fun x ↦ (p.contDiff_one_time_vorticity ht).differentiable one_ne_zero x)
    (p.contDiff_one_time_vorticity ht).continuous.continuousAt
    (p.odd_time_vorticity ht).map_zero hd⟩

/-- The canonical singular weight admits transport integration by parts for
C¹ data with a quadratic origin trace and finite energy. The velocity may be
the reference or perturbation Hilbert primitive. -/
private theorem transportIBPDomain_of_origin_traces {q u : ℝ → ℝ} {c d b : ℝ}
    (hq : ContDiff ℝ 1 q) (hqL : q 10 = 0)
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 10))
    (hd0 : Tendsto (fun x ↦ deriv q x / x) (𝓝[>] 0) (𝓝 d))
    (hq0 : Tendsto (fun x ↦ q x / x ^ 2) (𝓝[>] 0) (𝓝 b))
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (huL : c * 10 + u 10 = 0) :
    TransportIBPDomain 10 c u q φ (deriv φ) := by
  have ht : ContDiff ℝ 1 (transportProfile c u) := by
    unfold transportProfile
    fun_prop
  have ht0 : transportProfile c u 0 = 0 := by simp [transportProfile, hu0]
  have htL : transportProfile c u 10 = 0 := huL
  have htq0 : Tendsto (fun x ↦ transportProfile c u x / x) (𝓝[>] 0)
      (𝓝 (deriv (transportProfile c u) 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (ht.differentiable one_ne_zero 0).hasDerivAt ht0
  have htqL := Calculus.tendsto_div_endpoint_of_derivative_trace
    (Eventually.of_forall fun x ↦ (ht.differentiable one_ne_zero x).hasDerivAt)
    (by simpa only [htL] using (ht.continuous.tendsto 10).mono_left nhdsWithin_le_nhds)
    (((ht.continuous_deriv le_rfl).tendsto 10).mono_left nhdsWithin_le_nhds)
  have hqL' := Calculus.tendsto_div_endpoint_of_derivative_trace
    (Eventually.of_forall fun x ↦ (hq.differentiable one_ne_zero x).hasDerivAt)
    (by simpa only [hqL] using (hq.continuous.tendsto 10).mono_left nhdsWithin_le_nhds)
    (((hq.continuous_deriv le_rfl).tendsto 10).mono_left nhdsWithin_le_nhds)
  have hφc : ContinuousOn φ (Ioo 0 10) := fun _ hx ↦
    (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  have htransport := integrable_vorticity_transport_of_normalized_traces
    ht.continuous.continuousOn hq.continuous.continuousOn
    (hq.continuous_deriv le_rfl).continuousOn hφc htq0 htqL
    tendsto_pow_four_mul_energyWeight_exactSlopes_origin
    tendsto_sq_mul_energyWeight_exactSlopes_left hq0 hqL' hd0
    (((hq.continuous_deriv le_rfl).tendsto 10).mono_left nhdsWithin_le_nhds)
  have hleft := tendsto_vorticity_flux_origin
    (by simpa only [ht0] using (ht.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    tendsto_pow_four_mul_energyWeight_exactSlopes_origin hq0
  have hright := tendsto_vorticity_flux_right
    (by simpa only [htL] using (ht.continuous.tendsto 10).mono_left nhdsWithin_le_nhds)
    tendsto_sq_mul_energyWeight_exactSlopes_left hqL'
  have hφm : Measurable φ := measurable_energyWeight
    (@contDiff_originCutoff 0).continuous.measurable
    (@contDiff_rightCutoff 0).continuous.measurable
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
    (measurable_deriv f₀)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 10) (hu.continuous_deriv le_rfl).continuousOn
  let U := |c| + |C|
  have hU : 0 ≤ U := by positivity
  have hc : |c| ≤ U := le_add_of_nonneg_right (abs_nonneg C)
  have hud (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 10) : |deriv u x| ≤ U :=
    (hC x hx).trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg c)))
  obtain ⟨B, _, hB⟩ := exists_logBound_energyWeight_exactSlopes
  have hbound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 10) :
      |transportWeightDerivative c u (deriv u) φ (deriv φ) x| ≤
        2 * (1 + B) * U * φ x :=
    abs_transportWeightDerivative_le_of_weight_bound hU (energyWeight_pos hx).le
      hc (hud x (Ioo_subset_Icc_self hx))
      (transportProfile_abs_le_min (Ioo_subset_Icc_self hx) hc
        (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
        hud ht0 htL) (hB x hx)
  have hm : Measurable (transportWeightDerivative c u (deriv u) φ (deriv φ)) := by
    unfold transportWeightDerivative transportProfile
    have hum := hu.continuous.measurable
    have hudm := measurable_deriv u
    have hφdm := measurable_deriv φ
    fun_prop
  have hweight : IntegrableOn
      (fun x ↦ transportWeightDerivative c u (deriv u) φ (deriv φ) x * q x ^ 2)
      (Ioo 0 10) := by
    apply (henergy.const_mul (2 * (1 + B) * U)).mono'
      (hm.mul (hq.continuous.measurable.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖transportWeightDerivative c u (deriv u) φ (deriv φ) x * q x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    calc
      _ ≤ (2 * (1 + B) * U * φ x) * q x ^ 2 :=
        mul_le_mul_of_nonneg_right (hbound x hx) (sq_nonneg _)
      _ = _ := by ring
  have hgrowth : IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 10) := by
    have hcoef : AEStronglyMeasurable (fun x ↦ c + deriv u x) (volume.restrict (Ioo 0 10)) :=
      (continuous_const.add (hu.continuous_deriv le_rfl)).aestronglyMeasurable
    have hcoef_bound : ∀ᵐ x ∂volume.restrict (Ioo 0 10), ‖c + deriv u x‖ ≤ U + U :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        (abs_add_le c (deriv u x)).trans (add_le_add hc (hud x (Ioo_subset_Icc_self hx)))
    apply (henergy.bdd_mul hcoef hcoef_bound).congr
    filter_upwards with x
    unfold dampingGrowthIntegrand
    ring
  exact ⟨hweight, htransport, hgrowth, hleft, hright⟩

/-- Every continued initializer slab supplies the singular transport domain of
its time vorticity for any C¹ endpoint-normalized velocity. -/
theorem LocalInitialization.transportIBPDomain_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {t : ℝ} (ht : t ∈ Ioo 0 p.duration)
    {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : u 0 = 0) (huL : c * 10 + u 10 = 0) :
    TransportIBPDomain 10 c u (fun x ↦ deriv (p.fields.vorticity x) t) φ (deriv φ) := by
  obtain ⟨d, hd, hq⟩ := p.exists_time_vorticity_origin_traces ht
  exact transportIBPDomain_of_origin_traces (p.contDiff_one_time_vorticity ht)
    (p.time_vorticity_eq_zero_of_ten_le ht le_rfl)
    (p.weightedEnergyIntegrable_time_vorticity ht).vorticity hd hq hu hu0 huL

end DeGregorio.Dynamics
