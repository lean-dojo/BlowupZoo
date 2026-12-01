/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntervalMultiplier
public import DeGregorio.LinearStability.Weight.Endpoint
public import DeGregorio.Stability.Refined.InteractionDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Weighted endpoint limits for evolved perturbations

The coefficient `x² A` has finite endpoint limits even though `A` can be singular.
Together with the linear velocity bound and `ωₓ/x ∈ L²`, this gives the raw velocity
pairing. Its origin flux uses only a vanishing first jet, without a zero germ.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal ENNReal Topology

namespace DeGregorio.LinearStability.Refined

/-- Finite limits of `x² A` suffice for raw velocity integrability at evolved times. -/
theorem integrable_velocity_raw_of_weighted_traces
    {L a0 aL : ℝ} {A omega omegaX u : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : Measurable A) (hAc : ContinuousOn A (Ioo 0 L))
    (ha0 : Tendsto (fun x ↦ x ^ 2 * A x) (𝓝[>] 0) (𝓝 a0))
    (haL : Tendsto A (𝓝[<] L) (𝓝 aL))
    (hquot : MemLp (fun x ↦ omegaX x / x) 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ transportProfile (-u L / L) u x * A x * omegaX x)
      (Ioo 0 L) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hT : Continuous (transportProfile (-u L / L) u) := by
    unfold transportProfile
    fun_prop
  have hT0 : transportProfile (-u L / L) u 0 = 0 := by simp [transportProfile, hu0]
  have hTd : HasDerivAt (transportProfile (-u L / L) u)
      (-u L / L + hilbertPV omega 0) 0 :=
    (hasDerivAt_const_mul _).add (hu 0)
  have ht0 : Tendsto (fun x ↦ transportProfile (-u L / L) u x / x)
      (𝓝[>] 0) (𝓝 (-u L / L + hilbertPV omega 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hTd hT0
  have hidL : Tendsto (fun x : ℝ ↦ x) (𝓝[<] L) (𝓝 L) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htL := ((hT.tendsto L).mono_left nhdsWithin_le_nhds).div hidL hL.ne'
  have hi := memLp_mul_of_continuousOn_tendsto hquot
    ((measurable_id.pow_const 2).mul hA).aestronglyMeasurable
    (continuousOn_id.pow 2 |>.mul hAc) ha0 ((hidL.pow 2).mul haL)
  have hj := memLp_mul_of_continuousOn_tendsto hi
    (hT.measurable.div measurable_id).aestronglyMeasurable
    (hT.continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne') ht0 htL
  apply (hj.integrable (by norm_num : (1 : ENNReal) ≤ 2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 := hx.1.ne'
  change (transportProfile (-u L / L) u x / x) *
    ((x ^ 2 * A x) * (omegaX x / x)) = _
  field_simp

/-- The origin velocity flux vanishes from a zero first derivative and a finite
weighted coefficient trace, without a neighborhood of zeros. -/
theorem tendsto_velocity_flux_of_weighted_trace
    {c a0 d : ℝ} {u A omega : ℝ → ℝ}
    (hu : HasDerivAt u d 0) (hu0 : u 0 = 0)
    (homega : HasDerivAt omega 0 0) (homega0 : omega 0 = 0)
    (ha0 : Tendsto (fun x ↦ x ^ 2 * A x) (𝓝[>] 0) (𝓝 a0)) :
    Tendsto (fun x ↦ transportProfile c u x * A x * omega x) (𝓝[>] 0) (𝓝 0) := by
  have hT0 : transportProfile c u 0 = 0 := by simp [transportProfile, hu0]
  have ht : Tendsto (fun x ↦ transportProfile c u x / x) (𝓝[>] 0) (𝓝 (c + d)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt ((hasDerivAt_const_mul c).add hu) hT0
  have hq : Tendsto (fun x ↦ omega x / x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt homega homega0
  have h := (ht.mul ha0).mul hq
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp

end DeGregorio.LinearStability.Refined
