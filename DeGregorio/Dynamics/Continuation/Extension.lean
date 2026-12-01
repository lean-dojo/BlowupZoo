/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.TerminalRestart
public import DeGregorio.Dynamics.Continuation.TerminalSlab
public import DeGregorio.Dynamics.Continuation.Join

/-!
# Finite-horizon normalized extension

A locally H²-bounded half-open trajectory with a uniform actual-vorticity H¹
bound extends past its finite horizon. The terminal state, normalized outgoing
Picard trajectory, closed incoming traces and classical PDE at the seam are
all constructed. The extension retains a bounded H² graph.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

/-- Uniform H¹ control extends a finite half-open normalized trajectory beyond
its terminal time. The proof uses only the local supported H² bounds of the
trajectory. -/
theorem IsNormalizedHalfOpenTrajectory.exists_extension
    {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T M : ℝ}
    (h : IsNormalizedHalfOpenTrajectory w₀ fields ρ T)
    {F : ℝ → DerivLp 1 2 univ}
    (hlocal : ∀ s ∈ Ioo 0 T, ∃ B : NNReal, ∀ t ∈ Icc 0 s,
      F t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B)
    (hrep : ∀ t ∈ Ico 0 T,
      (oneDimensionalPushforwardL2 (F t) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ fields.vorticity x t)
    (hH1 : ∀ t ∈ Ioo 0 T,
      lpNorm (fun x ↦ fields.vorticity x t) 2 volume +
        lpNorm (deriv (fun x ↦ fields.vorticity x t)) 2 volume ≤ M) :
    ∃ (extended : Fields) (rate : ℝ → ℝ) (D : ℝ),
      T < D ∧ IsNormalizedLocalTrajectory w₀ extended rate D ∧
      (∀ t ∈ Ico 0 T,
        (∀ x, extended.vorticity x t = fields.vorticity x t) ∧
        (∀ x, extended.velocity x t = fields.velocity x t) ∧ rate t = ρ t) ∧
      Continuous (fun p : ℝ × Icc (0 : ℝ) D ↦
        deriv (fun x ↦ extended.vorticity x p.2) p.1) ∧
      Continuous (fun p : ℝ × Icc (0 : ℝ) D ↦
        deriv (fun x ↦ extended.velocity x p.2) p.1) ∧
      ∃ (B : ℝ) (V : Icc (0 : ℝ) D → W^{2,2}(ℝ^1)),
        0 ≤ B ∧ (∀ t, ‖V t‖ ≤ B) ∧
        ∀ t, (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (V t)) : ℝ → ℝ)
          =ᵐ[volume] fun x ↦ extended.vorticity x t := by
  classical
  obtain ⟨B, hB⟩ := h.exists_uniform_h2 hlocal hrep hH1
  obtain ⟨hwx, hux⟩ := h.continuous_spatial_derivatives hB hrep
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr h.duration_pos
  obtain ⟨v, next, σ, S, hn, hnwx, hnux, hnvel, hgraph, htraces, _⟩ :=
    h.solution.exists_normalized_terminal_restart_of_local_h2_h1 ht₀
      (IsNormalizedHalfOpenTrajectory.local_h2 hlocal)
      (fun t ht ↦ hrep t (Ioo_subset_Ico_self ht))
      (fun _ ht ↦ h.origin (Ioo_subset_Ico_self ht))
      (fun _ ht ↦ h.endpoint (Ioo_subset_Ico_self ht)) hH1
      (fun _ ht ↦ (h.odd (Ioo_subset_Ico_self ht)).1)
  let left := Iteration.closeTimeFields T fields
    (fun x ↦ next.vorticity x 0) (fun x ↦ next.velocity x 0)
  let ρc := Function.update ρ T (σ 0)
  obtain ⟨hl, hlwx, hlux, hlvel, hlpair⟩ := h.close_terminal hn hwx hux htraces
  have hwmatch : (fun x ↦ left.vorticity x T) = fun x ↦ next.vorticity x 0 := by
    simp only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal]
  have humatch : (fun x ↦ left.velocity x T) = fun x ↦ next.velocity x 0 := by
    simp only [left, Iteration.closeTimeFields, Iteration.closeTimeSlice_terminal]
  let extended := Iteration.joinFields h.duration_pos.le hn.duration_pos.le left next
  let rate := Iteration.joinTimeRates h.duration_pos.le hn.duration_pos.le ρc σ
  have hj : IsNormalizedLocalTrajectory w₀ extended rate (T + S) :=
    hl.join hn hlwx hnwx hlux hnux hlvel hnvel hlpair hwmatch humatch
  have hagree (t : ℝ) (ht : t ∈ Ico 0 T) :
      (∀ x, extended.vorticity x t = fields.vorticity x t) ∧
      (∀ x, extended.velocity x t = fields.velocity x t) ∧ rate t = ρ t := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · exact (Iteration.joinTimeSlabs_eq_left h.duration_pos.le hn.duration_pos.le _ _ x
        (Ico_subset_Icc_self ht)).trans (Iteration.closeTimeSlice_of_ne fields.vorticity
          (fun x ↦ next.vorticity x 0) x ht.2.ne)
    · exact (Iteration.joinTimeSlabs_eq_left h.duration_pos.le hn.duration_pos.le _ _ x
        (Ico_subset_Icc_self ht)).trans (Iteration.closeTimeSlice_of_ne fields.velocity
          (fun x ↦ next.velocity x 0) x ht.2.ne)
    · exact (Iteration.joinTimeSlabs_eq_left h.duration_pos.le hn.duration_pos.le _ _ 0
        (Ico_subset_Icc_self ht)).trans (Function.update_of_ne ht.2.ne _ _)
  have hright (t : ℝ) (ht : t ∈ Icc T (T + S)) (x : ℝ) :
      extended.vorticity x t = next.vorticity x (t - T) :=
    Iteration.joinTimeSlabs_eq_right h.duration_pos.le hn.duration_pos.le
      (fun x ↦ congrFun hwmatch x) x ht
  refine ⟨extended, rate, T + S, lt_add_of_pos_right T hn.duration_pos, hj, hagree, ?_, ?_, ?_⟩
  · exact (Iteration.continuous_deriv_joinTimeSlabs h.duration_pos.le hn.duration_pos.le
      hlwx hnwx hwmatch).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · exact (Iteration.continuous_deriv_joinTimeSlabs h.duration_pos.le hn.duration_pos.le
      hlux hnux humatch).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · obtain ⟨K, V, hK, hV, hVrep⟩ := hgraph
    choose W hW hWbase using fun t : Ico (0 : ℝ) T ↦ (hB t t.property).1
    let Q : Icc (0 : ℝ) (T + S) → W^{2,2}(ℝ^1) := fun t ↦
      if ht : (t : ℝ) < T then W ⟨t, t.property.1, ht⟩
      else V ⟨(t : ℝ) - T, sub_nonneg.mpr (not_lt.mp ht),
        sub_le_iff_le_add.mpr (by simpa only [add_comm S T] using t.property.2)⟩
    refine ⟨(B : ℝ) + K, Q, add_nonneg B.coe_nonneg hK, ?_, ?_⟩
    · intro t
      by_cases ht : (t : ℝ) < T
      · simpa only [Q, dite_eq_left ht] using
          (hW ⟨t, t.property.1, ht⟩).trans (le_add_of_nonneg_right hK)
      · simpa only [Q, dite_eq_right ht] using
          (hV ⟨(t : ℝ) - T, sub_nonneg.mpr (not_lt.mp ht),
            sub_le_iff_le_add.mpr (by simpa only [add_comm S T] using t.property.2)⟩).trans
              (le_add_of_nonneg_left B.coe_nonneg)
    · intro t
      by_cases ht : (t : ℝ) < T
      · have hi : (t : ℝ) ∈ Ico 0 T := ⟨t.property.1, ht⟩
        simp only [Q, dite_eq_left ht, hWbase]
        exact (hrep t hi).trans (.of_forall fun x ↦ ((hagree t hi).1 x).symm)
      · simpa only [Q, dite_eq_right ht] using
          (hVrep ⟨(t : ℝ) - T, sub_nonneg.mpr (not_lt.mp ht),
            sub_le_iff_le_add.mpr (by simpa only [add_comm S T] using t.property.2)⟩).trans
              (.of_forall fun x ↦ (hright t ⟨not_lt.mp ht, t.property.2⟩ x).symm)

end DeGregorio
