/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Basic
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.RescaledClosure

/-!
# Joining normalized local trajectories

The generic rescaled splicing theorem preserves the application's initial
datum, equal endpoint rates, oddness and fixed support. The joining time is
an ordinary classical PDE time.
-/

@[expose] public noncomputable section

open Filter Set PDE.Analysis
open scoped Topology

namespace DeGregorio

namespace Iteration

/-- Concatenate both coupled fields with the same time convention. -/
def joinFields {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (left right : Fields) : Fields :=
  ⟨joinTimeSlabs hT hS left.vorticity right.vorticity,
    joinTimeSlabs hT hS left.velocity right.velocity⟩

end Iteration

/-- Matching normalized local trajectories form a longer normalized
trajectory. The spatial traces supply the PDE at the joining time. -/
theorem IsNormalizedLocalTrajectory.join
    {w₀ v : ℝ → ℝ} {left right : Fields} {ρ σ : ℝ → ℝ} {T S : ℝ}
    (hl : IsNormalizedLocalTrajectory w₀ left ρ T)
    (hr : IsNormalizedLocalTrajectory v right σ S)
    (hwl : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.vorticity x p.2) p.1))
    (hwr : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
      deriv (fun x ↦ right.vorticity x p.2) p.1))
    (hul : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (fun x ↦ left.velocity x p.2) p.1))
    (hur : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
      deriv (fun x ↦ right.velocity x p.2) p.1))
    (hvl : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ left.velocity x t))
    (hvr : ∀ t ∈ Icc 0 S, Differentiable ℝ (fun x ↦ right.velocity x t))
    (hpair : IsHilbertPair (fun x ↦ left.vorticity x T)
      (deriv (fun x ↦ left.velocity x T)))
    (hwmatch : (fun x ↦ left.vorticity x T) = fun x ↦ right.vorticity x 0)
    (humatch : (fun x ↦ left.velocity x T) = fun x ↦ right.velocity x 0) :
    IsNormalizedLocalTrajectory w₀
      (Iteration.joinFields hl.duration_pos.le hr.duration_pos.le left right)
      (Iteration.joinTimeRates hl.duration_pos.le hr.duration_pos.le ρ σ) (T + S) := by
  let hT := hl.duration_pos.le
  let hS := hr.duration_pos.le
  have hratematch : ρ T = σ 0 := by
    rw [hl.endpoint T (right_mem_Icc.mpr hT),
      hr.endpoint 0 (left_mem_Icc.mpr hS), congrFun humatch 10]
  have hω := Iteration.continuous_joinTimeSlabs hT hS
    hl.continuous_vorticity hr.continuous_vorticity (fun x ↦ congrFun hwmatch x)
  have hu := Iteration.continuous_joinTimeSlabs hT hS
    hl.continuous_velocity hr.continuous_velocity (fun x ↦ congrFun humatch x)
  have hρ := Iteration.continuous_joinTimeSlabs hT hS
    ((continuousOn_iff_continuous_domRestrict.mp hl.continuous_rate).comp continuous_snd)
    ((continuousOn_iff_continuous_domRestrict.mp hr.continuous_rate).comp continuous_snd)
    (fun _ ↦ hratematch)
  refine ⟨add_pos hl.duration_pos hr.duration_pos,
    Iteration.isClassicalRescaledSolutionOn_join hl.duration_pos hr.duration_pos
      hl.solution hr.solution hl.continuous_vorticity hr.continuous_vorticity
      hl.continuous_velocity hr.continuous_velocity hwl hwr hul hur
      hl.continuous_rate hr.continuous_rate
      (fun t ht ↦ (hl.spatial_vorticity t ht).differentiable one_ne_zero)
      (fun t ht ↦ (hr.spatial_vorticity t ht).differentiable one_ne_zero)
      hvl hvr hpair hwmatch humatch
      (hl.endpoint T (right_mem_Icc.mpr hT)) (hr.endpoint 0 (left_mem_Icc.mpr hS)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (Iteration.joinTimeSlabs_eq_left hT hS _ _ x (left_mem_Icc.mpr hT)).trans
      (hl.initial x)
  · intro x
    exact (Iteration.joinTimeSlabs_eq_left hT hS _ _ x (left_mem_Icc.mpr hT)).trans
      (hl.initial_velocity x)
  · exact hω.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · exact hu.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro t _
    by_cases ht : t ≤ T
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_left ht] using
        hl.spatial_vorticity _ (projIcc 0 T hT t).property
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_right ht] using
        hr.spatial_vorticity _ (projIcc 0 S hS (t - T)).property
  · exact (hρ.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro t _
    by_cases ht : t ≤ T
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_left ht] using
        hl.origin _ (projIcc 0 T hT t).property
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_right ht] using
        hr.origin _ (projIcc 0 S hS (t - T)).property
  · intro t _
    by_cases ht : t ≤ T
    · simpa only [Iteration.joinFields, Iteration.joinTimeRates, Iteration.joinTimeSlabs,
        ite_eq_left ht] using hl.endpoint _ (projIcc 0 T hT t).property
    · simpa only [Iteration.joinFields, Iteration.joinTimeRates, Iteration.joinTimeSlabs,
        ite_eq_right ht] using hr.endpoint _ (projIcc 0 S hS (t - T)).property
  · intro t _
    by_cases ht : t ≤ T
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_left ht] using
        hl.odd _ (projIcc 0 T hT t).property
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_right ht] using
        hr.odd _ (projIcc 0 S hS (t - T)).property
  · intro t _
    by_cases ht : t ≤ T
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_left ht] using
        hl.support _ (projIcc 0 T hT t).property
    · simpa only [Iteration.joinFields, Iteration.joinTimeSlabs, ite_eq_right ht] using
        hr.support _ (projIcc 0 S hS (t - T)).property

end DeGregorio
