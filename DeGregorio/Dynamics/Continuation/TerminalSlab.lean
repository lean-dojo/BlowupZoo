/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.HalfOpen
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.RescaledClosure

/-!
# The closed incoming terminal slab

The constructed compact spatial limits close the incoming trajectory with the
initial slice of its normalized restart. Joint continuity of all four spatial
traces and continuity of the rate follow. The terminal Biot–Savart relation is
the concrete relation of the restart datum.
-/

@[expose] public noncomputable section

open Filter Set PDE.Analysis
open scoped Topology

namespace DeGregorio

/-- Filling the terminal traces of a normalized half-open trajectory gives the
closed incoming slab required by rescaled splicing. Endpoint time derivatives
are still left to the PDE splicing theorem. -/
theorem IsNormalizedHalfOpenTrajectory.close_terminal
    {w₀ v : ℝ → ℝ} {fields next : Fields} {ρ σ : ℝ → ℝ} {T S : ℝ}
    (h : IsNormalizedHalfOpenTrajectory w₀ fields ρ T)
    (hn : IsNormalizedLocalTrajectory v next σ S)
    (hwx : Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦
      deriv (fun x ↦ fields.vorticity x p.2) p.1))
    (hux : Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦
      deriv (fun x ↦ fields.velocity x p.2) p.1))
    (htraces : ∀ A : Set ℝ, IsCompact A →
      TendstoUniformlyOn (fun t x ↦ fields.vorticity x t)
        (fun x ↦ next.vorticity x 0) (𝓝[<] T) A ∧
      TendstoUniformlyOn (fun t ↦ deriv (fun x ↦ fields.vorticity x t))
        (deriv (fun x ↦ next.vorticity x 0)) (𝓝[<] T) A ∧
      TendstoUniformlyOn (fun t ↦ deriv (fun x ↦ fields.velocity x t))
        (deriv (fun x ↦ next.velocity x 0)) (𝓝[<] T) A ∧
      TendstoUniformlyOn (fun t x ↦ fields.velocity x t)
        (fun x ↦ next.velocity x 0) (𝓝[<] T) A) :
    let left := Iteration.closeTimeFields T fields
      (fun x ↦ next.vorticity x 0) (fun x ↦ next.velocity x 0)
    IsNormalizedLocalTrajectory w₀ left (Function.update ρ T (σ 0)) T ∧
    Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.vorticity x p.2) p.1) ∧
    Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.velocity x p.2) p.1) ∧
    (∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ left.velocity x t)) ∧
    IsHilbertPair (fun x ↦ left.vorticity x T) (deriv (fun x ↦ left.velocity x T)) := by
  classical
  let left := Iteration.closeTimeFields T fields
    (fun x ↦ next.vorticity x 0) (fun x ↦ next.velocity x 0)
  have hS : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hn.duration_pos.le
  have hv := hn.spatial_vorticity 0 hS
  have hvs : HasCompactSupport (fun x ↦ next.vorticity x 0) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hn.support 0 hS)
  have hupv : (fun x ↦ next.velocity x 0) =
      hilbertPVVelocity (fun x ↦ next.vorticity x 0) := by
    rw [show (fun x ↦ next.vorticity x 0) = v from funext hn.initial]
    exact funext hn.initial_velocity
  have hnextu (x : ℝ) : HasDerivAt (fun y ↦ next.velocity y 0)
      (hilbertPV (fun y ↦ next.vorticity y 0) x) x := by
    rw [hupv]
    exact hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport hv hvs x
  have hnu : Continuous (fun x ↦ next.velocity x 0) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hnextu x).continuousAt
  have hnux : Continuous (deriv (fun x ↦ next.velocity x 0)) := by
    simp only [funext (fun x ↦ (hnextu x).deriv)]
    exact continuous_hilbertPV_of_contDiff_one_compactSupport hv hvs
  have hω : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦ left.vorticity p.1 p.2) :=
    Iteration.continuous_closeTimeSlice h.duration_pos h.continuous_vorticity hv.continuous
      (fun A hA ↦ (htraces A hA).1)
  have hu : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦ left.velocity p.1 p.2) :=
    Iteration.continuous_closeTimeSlice h.duration_pos h.continuous_velocity hnu
      (fun A hA ↦ (htraces A hA).2.2.2)
  have hωx : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.vorticity x p.2) p.1) := by
    simpa only [left, Iteration.closeTimeFields, Iteration.deriv_closeTimeSlice] using
      Iteration.continuous_closeTimeSlice h.duration_pos hwx (hv.continuous_deriv le_rfl)
        (fun A hA ↦ (htraces A hA).2.1)
  have hux' : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.velocity x p.2) p.1) := by
    simpa only [left, Iteration.closeTimeFields, Iteration.deriv_closeTimeSlice] using
      Iteration.continuous_closeTimeSlice h.duration_pos hux hnux
        (fun A hA ↦ (htraces A hA).2.2.1)
  have hρ : ContinuousOn ρ (Ico 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hv10 : Continuous (fun t : Ico (0 : ℝ) T ↦ fields.velocity 10 t) :=
      h.continuous_velocity.comp (continuous_const.prodMk continuous_id)
    exact (hv10.neg.div_const 10).congr fun t ↦ (h.endpoint t.property).symm
  have hρlim : Tendsto ρ (𝓝[<] T) (𝓝 (σ 0)) := by
    rw [hn.endpoint 0 hS]
    apply (((htraces {10} isCompact_singleton).2.2.2.tendsto_at
      (mem_singleton 10)).neg.div_const 10).congr'
    filter_upwards [Ioo_mem_nhdsLT h.duration_pos] with t ht
    exact (h.endpoint (Ioo_subset_Ico_self ht)).symm
  have hvel : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ left.velocity x t) := by
    intro t ht
    by_cases heq : t = T
    · have hd : Differentiable ℝ (fun x ↦ next.velocity x 0) :=
        fun x ↦ (hnextu x).differentiableAt
      simpa only [heq, left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal] using hd
    · simpa only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_of_ne _ _ _ heq]
        using h.spatial_velocity ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩
  have hpair : IsHilbertPair (fun x ↦ left.vorticity x T)
      (deriv (fun x ↦ left.velocity x T)) := by
    simpa only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal,
      funext (fun x ↦ (hnextu x).deriv)] using
      IsHilbertPair.of_contDiff_one_compactSupport hv hvs
  refine ⟨?_, hωx, hux', hvel, hpair⟩
  obtain ⟨s, _, _, hs⟩ := h.exists_restriction (left_mem_Ico.mpr h.duration_pos)
  refine ⟨h.duration_pos, h.solution.close_terminal _ _ _, ?_, ?_, hω, hu, ?_,
    Iteration.continuousOn_update_terminal h.duration_pos hρ hρlim, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (Iteration.closeTimeSlice_of_ne fields.vorticity (fun x ↦ next.vorticity x 0)
      x h.duration_pos.ne).trans (hs.initial x)
  · intro x
    exact (Iteration.closeTimeSlice_of_ne fields.velocity (fun x ↦ next.velocity x 0)
      x h.duration_pos.ne).trans (hs.initial_velocity x)
  · intro t ht
    by_cases heq : t = T
    · simpa only [heq, left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal] using hv
    · simpa only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_of_ne _ _ _ heq]
        using h.spatial_vorticity ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩
  · intro t ht
    by_cases heq : t = T
    · simpa only [heq, left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal] using
        hn.origin 0 hS
    · exact (Iteration.closeTimeSlice_of_ne _ _ 0 heq).trans
        (h.origin ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩)
  · intro t ht
    by_cases heq : t = T
    · simpa only [heq, Function.update_self, left, Iteration.closeTimeFields,
        Iteration.closeTimeSlice_terminal] using hn.endpoint 0 hS
    · simpa only [Function.update_of_ne heq, left, Iteration.closeTimeFields,
        Iteration.closeTimeSlice_of_ne _ _ _ heq] using
        h.endpoint ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩
  · intro t ht
    by_cases heq : t = T
    · simpa only [heq, left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal] using
        hn.odd 0 hS
    · simpa only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_of_ne _ _ _ heq] using
        h.odd ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩
  · intro t ht
    by_cases heq : t = T
    · simpa only [heq, left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal] using
        hn.support 0 hS
    · simpa only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_of_ne _ _ _ heq] using
        h.support ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩

end DeGregorio
