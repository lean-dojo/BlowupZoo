/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Continuity
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.JointContinuity
import CAS.Analysis.SpecialFunctions.Log.Bounds

/-!
# The second time derivative of the constructed velocity

The differentiated vorticity has continuous compactly supported time
production. Differentiation under the locally integrable logarithmic kernel
therefore gives the second time derivative of velocity. Parametric convolution
gives joint continuity, requiring no spatial derivative of the production.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open CAS.Analysis
open _root_.DeGregorio
open scoped Topology

namespace DeGregorio.Dynamics

/-- Second-time production retains the fixed spatial support. -/
private theorem LocalInitialization.time_production_eq_zero_of_not_mem_Icc
    {ε : ℝ} (p : LocalInitialization ε) {τ x : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (hx : x ∉ Icc (-10 : ℝ) 10) :
    timeTransportProduction 1 p.fields p.rate p.rate x τ = 0 := by
  have he : (fun s ↦ deriv (p.fields.vorticity x) s) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact p.time_vorticity_eq_zero_of_not_mem_Icc hs hx
  rw [← (p.hasDerivAt_time_vorticity hτ x).deriv, he.deriv_eq, deriv_const]

/-- The time velocity equals the ordinary logarithmic potential of
the time vorticity. -/
private theorem LocalInitialization.time_velocity_eq_logPotential
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    deriv (p.fields.velocity x) τ =
      Real.pi⁻¹ * ∫ y, Real.log (x - y) * deriv (p.fields.vorticity y) τ := by
  rw [(p.hasDerivAt_time_velocity hτ x).deriv]
  exact velocity_eq_log_potential (p.contDiff_one_time_vorticity hτ)
    (p.hasCompactSupport_time_vorticity hτ) (p.odd_time_vorticity hτ)
    (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
      (p.contDiff_one_time_vorticity hτ) (p.hasCompactSupport_time_vorticity hτ))
    (hilbertPVVelocity_zero _) x

/-- Differentiating the logarithmic potential gives the second time
velocity at positive times. The dominating function is constructed locally. -/
theorem LocalInitialization.hasDerivAt_second_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (fun t ↦ deriv (p.fields.velocity x) t)
      (Real.pi⁻¹ * ∫ y, Real.log (x - y) *
        timeTransportProduction 1 p.fields p.rate p.rate y τ) τ := by
  let a := τ / 2
  let b := (τ + p.duration) / 2
  have ha : 0 < a := by dsimp [a]; linarith [hτ.1]
  have hb : b < p.duration := by dsimp [b]; linarith [hτ.2]
  have hτa : a < τ := by dsimp [a]; linarith [hτ.1]
  have hτb : τ < b := by dsimp [b]; linarith [hτ.2]
  have ht (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo 0 p.duration :=
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hc : Continuous (fun z : ℝ × Icc a b ↦
      timeTransportProduction 1 p.fields p.rate p.rate z.1 z.2) :=
    p.continuous_time_production.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk
        fun z ↦ ht z.2 z.2.property))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-10 : ℝ) 10 ×ˢ univ) hc.continuousOn
  have hbound (y t : ℝ) (ht' : t ∈ Icc a b) :
      ‖timeTransportProduction 1 p.fields p.rate p.rate y t‖ ≤ |B| := by
    by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact (hB (y, (⟨t, ht'⟩ : Icc a b)) ⟨hy, mem_univ _⟩).trans (le_abs_self B)
    · rw [p.time_production_eq_zero_of_not_mem_Icc (ht t ht') hy, norm_zero]
      exact abs_nonneg B
  have hprod : Continuous (fun y ↦ timeTransportProduction 1 p.fields p.rate p.rate y τ) :=
    p.continuous_time_production.comp (continuous_id.prodMk
      (continuous_const (y := (⟨τ, hτ⟩ : Ioo (0 : ℝ) p.duration))))
  have hm : Measurable (fun y : ℝ ↦ Real.log (x - y)) :=
    Real.measurable_log.comp (measurable_const.sub measurable_id)
  have htimes : Icc a b ∈ 𝓝 τ := Icc_mem_nhds hτa hτb
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (-10 : ℝ) 10))
    (bound := fun y ↦ ‖Real.log (x - y)‖ * |B|)
    (F := fun t y ↦ Real.log (x - y) * deriv (p.fields.vorticity y) t)
    (F' := fun t y ↦ Real.log (x - y) *
      timeTransportProduction 1 p.fields p.rate p.rate y t)
    htimes (by
      filter_upwards [htimes] with t ht'
      have hmeas := hm.mul (p.contDiff_one_time_vorticity (ht t ht')).continuous.measurable
      exact hmeas.aestronglyMeasurable)
    (integrable_log_sub_mul (p.contDiff_one_time_vorticity hτ).continuous
      (p.hasCompactSupport_time_vorticity hτ) x).integrableOn
    (hm.mul hprod.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y t ht' ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound y t ht') (norm_nonneg _))
    ((integrableOn_log_sub x (-10) 10).norm.mul_const |B|)
    (Eventually.of_forall fun y t ht' ↦
      (p.hasDerivAt_time_vorticity (ht t ht') y).const_mul (Real.log (x - y)))
  have he : (∫ y in Icc (-10 : ℝ) 10, Real.log (x - y) *
      timeTransportProduction 1 p.fields p.rate p.rate y τ) =
      ∫ y, Real.log (x - y) * timeTransportProduction 1 p.fields p.rate p.rate y τ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [p.time_production_eq_zero_of_not_mem_Icc hτ hy, mul_zero]
  rw [← he]
  apply (hd.2.const_mul Real.pi⁻¹).congr_of_eventuallyEq
  filter_upwards [htimes] with t ht'
  rw [p.time_velocity_eq_logPotential (ht t ht') x]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [p.time_vorticity_eq_zero_of_not_mem_Icc (ht t ht') hy, mul_zero]).symm

/-- The second time derivative of velocity is jointly continuous on
the open local slab. -/
theorem LocalInitialization.continuous_second_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      deriv (deriv (p.fields.velocity z.1)) z.2) := by
  have hc := continuous_logPotential_of_uniform_support
    (q := fun t : Ioo (0 : ℝ) p.duration ↦
      fun y ↦ timeTransportProduction 1 p.fields p.rate p.rate y t)
    (fun t _ hy ↦ p.time_production_eq_zero_of_not_mem_Icc t.property hy)
    p.continuous_time_production
  exact hc.congr fun z ↦ (p.hasDerivAt_second_time_velocity z.2.property z.1).deriv.symm

end DeGregorio.Dynamics
