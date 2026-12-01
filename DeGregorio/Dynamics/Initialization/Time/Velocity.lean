/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Domain
public import DeGregorio.Dynamics.Initialization.EnergyEvolution
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.Lipschitz
import CAS.Analysis.SpecialFunctions.Log.Bounds

/-!
# The time derivative of the initialized velocity

The logarithmic potential has an integrable kernel on the fixed compact
support. The continuous transport value bounds the time derivative uniformly,
so differentiation under this integral identifies the time velocity. Its
spatial regularity and Hilbert law then follow from the C¹ compact time
vorticity.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open CAS.Analysis
open _root_.DeGregorio
open scoped Topology

namespace DeGregorio.Dynamics

private theorem vorticity_eq_zero_of_not_mem
    {ε : ℝ} (p : LocalInitialization ε) {τ x : ℝ}
    (hτ : τ ∈ Icc 0 p.duration) (hx : x ∉ Icc (-10 : ℝ) 10) :
    p.fields.vorticity x τ = 0 :=
  Function.notMem_support.mp fun h ↦ hx (p.trajectory.support τ hτ (subset_closure h))

/-- The time derivative has the same fixed compact support. -/
theorem LocalInitialization.time_vorticity_eq_zero_of_not_mem_Icc
    {ε : ℝ} (p : LocalInitialization ε) {τ x : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (hx : x ∉ Icc (-10 : ℝ) 10) :
    deriv (p.fields.vorticity x) τ = 0 := by
  apply p.time_vorticity_eq_zero_of_le_abs hτ
  by_contra hn
  exact hx (abs_le.mp (le_of_lt (lt_of_not_ge hn)))

/-- Compactness of the time vorticity is derived from the fixed support. -/
theorem LocalInitialization.hasCompactSupport_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    HasCompactSupport (fun x ↦ deriv (p.fields.vorticity x) τ) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦
    p.time_vorticity_eq_zero_of_not_mem_Icc hτ hx

/-- The continuous closed transport value bounds all interior time
vorticities uniformly on the real line. -/
theorem LocalInitialization.exists_time_vorticity_bound
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ B ≥ 0, ∀ τ ∈ Ioo 0 p.duration, ∀ x, ‖deriv (p.fields.vorticity x) τ‖ ≤ B := by
  have hc := p.trajectory.continuous_transport_rhs
    p.continuous_spatial_deriv p.continuous_velocity_deriv
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-10 : ℝ) 10 ×ˢ univ) hc.continuousOn
  refine ⟨|B|, abs_nonneg _, fun τ hτ x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-10 : ℝ) 10
  · have hb := hB (x, (⟨τ, Ioo_subset_Icc_self hτ⟩ : Icc (0 : ℝ) p.duration))
      ⟨hx, mem_univ _⟩
    have he : deriv (p.fields.vorticity x) τ =
        (p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x) * p.fields.vorticity x τ -
          (p.rate τ * x + p.fields.velocity x τ) *
            deriv (fun y ↦ p.fields.vorticity y τ) x := by
      simpa only [one_mul] using
        eq_sub_iff_add_eq.mpr (p.trajectory.solution.transport (x := x) hτ)
    rw [he]
    exact hb.trans (le_abs_self B)
  · rw [p.time_vorticity_eq_zero_of_not_mem_Icc hτ hx, norm_zero]
    exact abs_nonneg _

private theorem velocity_eq_setIntegral_log
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    p.fields.velocity x τ =
      Real.pi⁻¹ * ∫ y in Icc (-10 : ℝ) 10,
        Real.log (x - y) * p.fields.vorticity y τ := by
  rw [show p.fields.velocity x τ =
      hilbertPVVelocity (fun y ↦ p.fields.vorticity y τ) x from
    congrFun (p.velocity_eq_hilbertPVVelocity hτ) x]
  have hcc := Ioo_subset_Icc_self hτ
  rw [velocity_eq_log_potential (p.trajectory.spatial_vorticity τ hcc)
    (p.hasCompactSupport_vorticity hcc) (p.trajectory.odd τ hcc).1
    (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
      (p.trajectory.spatial_vorticity τ hcc) (p.hasCompactSupport_vorticity hcc))
    (hilbertPVVelocity_zero _) x]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [vorticity_eq_zero_of_not_mem p hcc hy, mul_zero]).symm

/-- The time velocity is the normalized Hilbert velocity of the
time vorticity. Differentiation is justified by the logarithmic
kernel and a bound derived from the compact space-time slab. -/
theorem LocalInitialization.hasDerivAt_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (p.fields.velocity x)
      (hilbertPVVelocity (fun y ↦ deriv (p.fields.vorticity y) τ) x) τ := by
  obtain ⟨B, _, hB⟩ := p.exists_time_vorticity_bound
  have hm : Measurable (fun y : ℝ ↦ Real.log (x - y)) :=
    Real.measurable_log.comp (measurable_const.sub measurable_id)
  have htimes : Ioo 0 p.duration ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (-10 : ℝ) 10)) (bound := fun y ↦ ‖Real.log (x - y)‖ * B)
    (F := fun t y ↦ Real.log (x - y) * p.fields.vorticity y t)
    (F' := fun t y ↦ Real.log (x - y) * deriv (p.fields.vorticity y) t)
    htimes (by
      filter_upwards [htimes] with t ht
      exact (hm.mul (p.trajectory.spatial_vorticity t
        (Ioo_subset_Icc_self ht)).continuous.measurable).aestronglyMeasurable)
    (integrable_log_sub_mul (p.trajectory.spatial_vorticity τ
      (Ioo_subset_Icc_self hτ)).continuous
      (p.hasCompactSupport_vorticity (Ioo_subset_Icc_self hτ)) x).integrableOn
    (hm.mul (p.contDiff_one_time_vorticity hτ).continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y t ht ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t ht y) (norm_nonneg _))
    ((integrableOn_log_sub x (-10) 10).norm.mul_const B)
    (Eventually.of_forall fun y t ht ↦
      (p.trajectory.solution.regularity.vorticity_time_differentiableAt
        (x := y) ht).hasDerivAt.const_mul (Real.log (x - y)))
  have he : hilbertPVVelocity (fun y ↦ deriv (p.fields.vorticity y) τ) x =
      Real.pi⁻¹ * ∫ y in Icc (-10 : ℝ) 10,
        Real.log (x - y) * deriv (p.fields.vorticity y) τ := by
    rw [velocity_eq_log_potential (p.contDiff_one_time_vorticity hτ)
      (p.hasCompactSupport_time_vorticity hτ) (p.odd_time_vorticity hτ)
      (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
        (p.contDiff_one_time_vorticity hτ) (p.hasCompactSupport_time_vorticity hτ))
      (hilbertPVVelocity_zero _) x]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [p.time_vorticity_eq_zero_of_not_mem_Icc hτ hy, mul_zero]).symm
  rw [he]
  apply (hd.2.const_mul Real.pi⁻¹).congr_of_eventuallyEq
  filter_upwards [htimes] with t ht
  exact velocity_eq_setIntegral_log p ht x

/-- The spatial derivative of the time velocity is the principal
value of the time vorticity at every spatial point. -/
theorem LocalInitialization.deriv_time_velocity_eq_hilbertPV
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    deriv (fun y ↦ deriv (p.fields.velocity y) τ) x =
      hilbertPV (fun y ↦ deriv (p.fields.vorticity y) τ) x := by
  rw [show (fun y ↦ deriv (p.fields.velocity y) τ) =
      hilbertPVVelocity (fun y ↦ deriv (p.fields.vorticity y) τ) from
    funext fun y ↦ (p.hasDerivAt_time_velocity hτ y).deriv]
  exact (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
    (p.contDiff_one_time_vorticity hτ) (p.hasCompactSupport_time_vorticity hτ) x).deriv

/-- The time velocity is spatially C¹, as required by the time-energy
Hilbert and transport estimates. -/
theorem LocalInitialization.contDiff_one_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    ContDiff ℝ 1 (fun x ↦ deriv (p.fields.velocity x) τ) := by
  have he : (fun x ↦ deriv (p.fields.velocity x) τ) =
      hilbertPVVelocity (fun y ↦ deriv (p.fields.vorticity y) τ) :=
    funext fun x ↦ (p.hasDerivAt_time_velocity hτ x).deriv
  rw [he]
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (p.hasCompactSupport_time_vorticity hτ) (p.contDiff_one_time_vorticity hτ) one_ne_zero
  exact contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hK
    (p.hasCompactSupport_time_vorticity hτ)

/-- The temporal derivatives satisfy the spectral Hilbert law.
The velocity derivative is identified before invoking the spatial law. -/
theorem LocalInitialization.isHilbertPair_time_vorticity_velocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    IsHilbertPair (fun x ↦ deriv (p.fields.vorticity x) τ)
      (deriv (fun x ↦ deriv (p.fields.velocity x) τ)) := by
  rw [show (fun x ↦ deriv (p.fields.velocity x) τ) =
      hilbertPVVelocity (fun y ↦ deriv (p.fields.vorticity y) τ) from
    funext fun x ↦ (p.hasDerivAt_time_velocity hτ x).deriv]
  exact isHilbertPair_deriv_hilbertPVVelocity
    (p.contDiff_one_time_vorticity hτ) (p.hasCompactSupport_time_vorticity hτ)

end DeGregorio.Dynamics
