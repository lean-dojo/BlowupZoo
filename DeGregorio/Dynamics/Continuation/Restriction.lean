/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.HalfOpen

/-!
# Restriction and agreement of normalized trajectories

The closed-slab contract is local in time. Agreement on the slab
transfers the PDE by equality on neighborhoods of its interior points.
These operations allow compatible trajectories to be joined along a chain.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.IsNormalizedLocalTrajectory

/-- Restrict a normalized trajectory to a shorter positive closed slab. -/
theorem restrict {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T S : ℝ}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T) (hS : 0 < S) (hST : S ≤ T) :
    IsNormalizedLocalTrajectory w₀ fields ρ S := by
  have hcc : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hoo : Ioo (0 : ℝ) S ⊆ Ioo 0 T := Ioo_subset_Ioo_right hST
  have hc : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
      (p.1, (⟨(p.2 : ℝ), hcc p.2.property⟩ : Icc (0 : ℝ) T))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  refine ⟨hS, ⟨⟨?_, ?_⟩, ?_, ?_⟩, h.initial, h.initial_velocity,
    h.continuous_vorticity.comp hc, h.continuous_velocity.comp hc,
    fun t ht ↦ h.spatial_vorticity t (hcc ht), h.continuous_rate.mono hcc,
    fun t ht ↦ h.origin t (hcc ht), fun t ht ↦ h.endpoint t (hcc ht),
    fun t ht ↦ h.odd t (hcc ht), fun t ht ↦ h.support t (hcc ht)⟩
  · intro x t ht
    exact h.solution.regularity.vorticity_differentiableAt (hoo ht)
  · intro x t ht
    exact h.solution.regularity.velocity_differentiableAt (hoo ht)
  · exact fun _ _ ht ↦ h.solution.transport (hoo ht)
  · exact fun _ ht ↦ h.solution.biotSavart (hoo ht)

/-- A closed normalized trajectory supplies all shorter closed restrictions. -/
theorem half_open {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T : ℝ}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T) :
    IsNormalizedHalfOpenTrajectory w₀ fields ρ T :=
  ⟨h.duration_pos, fun _ hs ↦ h.restrict hs.1 hs.2.le⟩

/-- Equality of the fields and common rate on a closed slab transfers
the entire trajectory contract, including the interior time derivatives. -/
theorem congr {w₀ : ℝ → ℝ} {fields next : Fields} {ρ σ : ℝ → ℝ} {T : ℝ}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T)
    (heq : ∀ t ∈ Icc 0 T,
      (∀ x, next.vorticity x t = fields.vorticity x t) ∧
      (∀ x, next.velocity x t = fields.velocity x t) ∧ σ t = ρ t) :
    IsNormalizedLocalTrajectory w₀ next σ T := by
  have hω (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x ↦ next.vorticity x t) = fun x ↦ fields.vorticity x t :=
    funext (heq t ht).1
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x ↦ next.velocity x t) = fun x ↦ fields.velocity x t :=
    funext (heq t ht).2.1
  have htime (x t : ℝ) (ht : t ∈ Ioo 0 T) :
      next.vorticity x =ᶠ[𝓝 t] fields.vorticity x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (heq s (Ioo_subset_Icc_self hs)).1 x
  have hzero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr h.duration_pos.le
  refine ⟨h.duration_pos, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    fun x ↦ ((heq 0 hzero).1 x).trans (h.initial x),
    fun x ↦ ((heq 0 hzero).2.1 x).trans (h.initial_velocity x),
    h.continuous_vorticity.congr (fun p ↦ ((heq p.2 p.2.property).1 p.1).symm),
    h.continuous_velocity.congr (fun p ↦ ((heq p.2 p.2.property).2.1 p.1).symm),
    ?_, h.continuous_rate.congr (fun t ht ↦ (heq t ht).2.2), ?_, ?_, ?_, ?_⟩
  · intro x t ht
    apply (h.solution.regularity.vorticity_differentiableAt ht).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (x, t)) (isOpen_Ioo.mem_nhds ht)] with p hp
    exact (heq p.2 (Ioo_subset_Icc_self hp)).1 p.1
  · intro x t ht
    rw [hu t (Ioo_subset_Icc_self ht)]
    exact h.solution.regularity.velocity_differentiableAt ht
  · intro x t ht
    have hcc := Ioo_subset_Icc_self ht
    change deriv (next.vorticity x) t + (σ t * x + 1 * next.velocity x t) *
      deriv (fun y ↦ next.vorticity y t) x =
        (σ t + deriv (fun y ↦ next.velocity y t) x) * next.vorticity x t
    rw [(htime x t ht).deriv_eq, hω t hcc, hu t hcc,
      (heq t hcc).1 x, (heq t hcc).2.1 x, (heq t hcc).2.2]
    exact h.solution.transport ht
  · intro t ht
    rw [hω t (Ioo_subset_Icc_self ht), hu t (Ioo_subset_Icc_self ht)]
    exact h.solution.biotSavart ht
  · intro t ht
    rw [hω t ht]
    exact h.spatial_vorticity t ht
  · intro t ht
    exact ((heq t ht).2.1 0).trans (h.origin t ht)
  · intro t ht
    rw [(heq t ht).2.2, (heq t ht).2.1 10]
    exact h.endpoint t ht
  · intro t ht
    rw [hω t ht, hu t ht]
    exact h.odd t ht
  · intro t ht
    rw [hω t ht]
    exact h.support t ht

end DeGregorio.IsNormalizedLocalTrajectory
