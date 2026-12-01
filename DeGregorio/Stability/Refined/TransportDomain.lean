/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.WeightedTraces
public import DeGregorio.Stability.Refined.DerivativeEstimate
public import DeGregorio.LinearStability.Energy.DerivativeDomain

/-!
# Transport IBP from weighted traces and classical spatial regularity

The singular transport weight is handled by `x² ψ` and the normalized quotient
`ωₓ/x`. Interior C² regularity with finite one-sided second derivative traces
suffices for the raw transport pairing. Damping integrability gives the other
IBP integrand by its defining identity. Both endpoint fluxes are derived.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace DeGregorio.LinearStability

/-- The raw transport integrand is integrable when the rescaled weight and second
derivative have finite endpoint traces. These are spatial regularity data. -/
theorem integrable_transport_derivative_of_weighted_traces
    {L c d p0 pL r0 rL : ℝ} {u psi qX qXX : ℝ → ℝ}
    (hL : 0 < L) (hu : Continuous u) (hud : HasDerivAt u d 0) (hu0 : u 0 = 0)
    (hpsim : Measurable psi) (hpsic : ContinuousOn psi (Ioo 0 L))
    (hp0 : Tendsto (fun x ↦ x ^ 2 * psi x) (𝓝[>] 0) (𝓝 p0))
    (hpL : Tendsto psi (𝓝[<] L) (𝓝 pL))
    (hquot : MemLp (fun x ↦ qX x / x) 2 (volume.restrict (Ioo 0 L)))
    (hqXXm : Measurable qXX) (hqXXc : ContinuousOn qXX (Ioo 0 L))
    (hr0 : Tendsto qXX (𝓝[>] 0) (𝓝 r0)) (hrL : Tendsto qXX (𝓝[<] L) (𝓝 rL)) :
    IntegrableOn (fun x ↦ transportWeight c u psi x * (2 * qX x * qXX x))
      (Ioo 0 L) := by
  have hT : Continuous (transportProfile c u) := by unfold transportProfile; fun_prop
  have hTd : HasDerivAt (transportProfile c u) (c + d) 0 :=
    (hasDerivAt_const_mul c).add hud
  have hT0 : transportProfile c u 0 = 0 := by simp [transportProfile, hu0]
  have ht0 : Tendsto (fun x ↦ transportProfile c u x / x) (𝓝[>] 0) (𝓝 (c + d)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hTd hT0
  have hidL : Tendsto (fun x : ℝ ↦ x) (𝓝[<] L) (𝓝 L) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htL := ((hT.tendsto L).mono_left nhdsWithin_le_nhds).div hidL hL.ne'
  have hi := memLp_mul_of_continuousOn_tendsto hquot
    ((measurable_id.pow_const 2).mul hpsim).aestronglyMeasurable
    ((continuousOn_id.pow 2).mul hpsic) hp0 ((hidL.pow 2).mul hpL)
  have hj := memLp_mul_of_continuousOn_tendsto hi
    (hT.measurable.div measurable_id).aestronglyMeasurable
    (hT.continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne') ht0 htL
  obtain ⟨C, _, hb⟩ := exists_norm_bound_of_continuousOn_tendsto hqXXc hr0 hrL
  have hXX : MemLp qXX 2 (volume.restrict (Ioo 0 L)) :=
    MemLp.of_bound hqXXm.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hb x hx)
  apply ((hj.integrable_mul hXX).const_mul 2).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 := hx.1.ne'
  change 2 * ((transportProfile c u x / x) * ((x ^ 2 * psi x) * (qX x / x)) * qXX x) = _
  unfold transportWeight
  field_simp

/-- The transport energy flux at the origin uses only the zero derivative trace
and a finite slope of that derivative, as given by local C² regularity. -/
theorem tendsto_transport_derivative_flux_origin
    {c d p0 : ℝ} {u psi qX : ℝ → ℝ}
    (hu : ContinuousAt u 0) (hu0 : u 0 = 0)
    (hq : HasDerivAt qX d 0) (hq0 : qX 0 = 0)
    (hp0 : Tendsto (fun x ↦ x ^ 2 * psi x) (𝓝[>] 0) (𝓝 p0)) :
    Tendsto (fun x ↦ transportWeight c u psi x * qX x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hT : ContinuousAt (transportProfile c u) 0 := by unfold transportProfile; fun_prop
  have ht : Tendsto (transportProfile c u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [transportProfile, mul_zero, hu0, add_zero] using
      hT.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hqdiv : Tendsto (fun x ↦ qX x / x) (𝓝[>] 0) (𝓝 d) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hq hq0
  have h := (ht.mul hp0).mul (hqdiv.pow 2)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  unfold transportWeight
  field_simp

/-- At the support endpoint the normalized reference velocity vanishes. Finite
one-sided traces of the weight and perturbation derivative therefore kill the flux. -/
theorem tendsto_transport_derivative_flux_right
    {L c pL qL : ℝ} {u psi qX : ℝ → ℝ}
    (hu : ContinuousAt u L) (huL : c * L + u L = 0)
    (hpL : Tendsto psi (𝓝[<] L) (𝓝 pL))
    (hqL : Tendsto qX (𝓝[<] L) (𝓝 qL)) :
    Tendsto (fun x ↦ transportWeight c u psi x * qX x ^ 2) (𝓝[<] L) (𝓝 0) := by
  have hT : ContinuousAt (transportProfile c u) L := by unfold transportProfile; fun_prop
  have ht : Tendsto (transportProfile c u) (𝓝[<] L) (𝓝 0) := by
    simpa only [transportProfile, huL] using
      hT.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L))
  simpa only [transportWeight, zero_mul] using (ht.mul hpL).mul (hqL.pow 2)

end DeGregorio.LinearStability
