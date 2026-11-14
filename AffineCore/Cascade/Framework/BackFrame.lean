/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.ODE.ExistUnique

public import AffineCore.Cascade.Framework.PropagatorExists

/-!
# The flow map rebuilt from the strain

Rebuilds the flow map of a layer from its strain `D_m(t)` with the glued propagator:
`Mhat = R(t, t_in) M0` and `MhatInv = M0⁻¹ R(t_in, t)`. They solve `M' = D_m M` and
`(M⁻¹)' = -M⁻¹ D_m`, are smooth and mutually inverse, and by uniqueness (`frame_unique`) any
solution of `M' = D_m M` on the stage interval is `Mhat` of its value at `t_in`
(`Mhat_eq_on_lifetime`), so a flow map known on `[t_in, T_*)` is the restriction of a map smooth
on the whole time domain.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology NNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace BackFrame

/-- The glued propagator of the strain. -/
@[expose] def prop (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) : ℝ → ℝ → Mat2 :=
  PrePropagator.glue (fun k ↦ PrePropagator.contA hD k)

/-- The glued propagator is a pre-propagator. -/
private theorem prop_pre (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) :
    PrePropagator D Dm (prop D hD) := PrePropagator.glue_pre hD

/-- The rebuilt flow map `R(t, t_in) M0`. -/
def Mhat (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) (M0 : Mat2) : ℝ → Mat2 :=
  fun t ↦ (prop D hD t D.tin).comp M0

/-- The rebuilt inverse `M0⁻¹ R(t_in, t)`. -/
@[expose]
def MhatInv (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) (Minv0 : Mat2) : ℝ → Mat2 :=
  fun t ↦ Minv0.comp (prop D hD D.tin t)

/-- The rebuilt flow map starts at `M0`. -/
private theorem Mhat_tin (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) (M0 : Mat2) :
    Mhat D hD M0 D.tin = M0 := by
  simp [Mhat, (prop_pre D hD).init D.tin (tin_mem_cdom D)]

/-- The rebuilt flow map is smooth on the time domain. -/
theorem contDiffOn_Mhat (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) (M0 : Mat2) :
    ContDiffOn ℝ ∞ (Mhat D hD M0) D.cdom := by
  have h1 : ContDiffOn ℝ ∞ (fun t ↦ prop D hD t D.tin) D.cdom :=
    (prop_pre D hD).smoothR.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun t ht ↦ ⟨ht, tin_mem_cdom D⟩)
  exact h1.clm_comp contDiffOn_const

/-- The rebuilt inverse is smooth on the time domain. -/
theorem contDiffOn_MhatInv (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom)
    (Minv0 : Mat2) :
    ContDiffOn ℝ ∞ (MhatInv D hD Minv0) D.cdom := by
  have h1 : ContDiffOn ℝ ∞ (fun t ↦ prop D hD D.tin t) D.cdom :=
    (prop_pre D hD).smoothR.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun t ht ↦ ⟨tin_mem_cdom D, ht⟩)
  exact contDiffOn_const.clm_comp h1

/-- The rebuilt flow map solves `M' = D_m M`. -/
theorem hasDerivAt_Mhat (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) (M0 : Mat2)
    {t : ℝ} (ht : t ∈ D.cdom) : HasDerivAt (Mhat D hD M0) ((Dm t).comp (Mhat D hD M0 t)) t := by
  have h := (prop_pre D hD).eqn D.tin (tin_mem_cdom D) t ht
  have h2 : HasDerivAt (fun t' ↦ (prop D hD t' D.tin).comp M0)
      (((Dm t).comp (prop D hD t D.tin)).comp M0) t :=
    h.clm_comp (hasDerivAt_const t M0) |>.congr_deriv (by simp)
  rw [show (Dm t).comp (Mhat D hD M0 t) = ((Dm t).comp (prop D hD t D.tin)).comp M0 by
    simp [Mhat, ContinuousLinearMap.comp_assoc]]
  exact h2

/-- Outside the time domain no window contains `t`, so the glued propagator from or to `t` is the
identity. -/
private theorem prop_eq_id_of_not_mem (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom)
    {t : ℝ} (ht : t ∉ D.cdom) (τ : ℝ) :
    prop D hD t τ = ContinuousLinearMap.id ℝ R2 ∧ prop D hD τ t = ContinuousLinearMap.id ℝ R2 := by
  unfold prop PrePropagator.glue
  refine ⟨dite_eq_right ?_, dite_eq_right ?_⟩
  · rintro ⟨k, hk, -⟩; exact ht (PrePropagator.win_subset_cdom D k hk)
  · rintro ⟨k, -, hk⟩; exact ht (PrePropagator.win_subset_cdom D k hk)

/-- `Mhat MhatInv = 1` when `M0 M0⁻¹ = 1`. -/
theorem Mhat_comp_MhatInv (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom)
    {M0 Minv0 : Mat2}
    (h0 : M0.comp Minv0 = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    (Mhat D hD M0 t).comp (MhatInv D hD Minv0 t) = ContinuousLinearMap.id ℝ R2 := by
  unfold Mhat MhatInv
  by_cases ht : t ∉ D.cdom
  · rw [(prop_eq_id_of_not_mem D hD ht D.tin).1, (prop_eq_id_of_not_mem D hD ht D.tin).2,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, h0]
  push Not at ht
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc M0, h0,
    ContinuousLinearMap.id_comp, (prop_pre D hD).cocycle t ht D.tin (tin_mem_cdom D) t ht,
    (prop_pre D hD).init t ht]

/-- `MhatInv Mhat = 1` when `M0⁻¹ M0 = 1`. -/
theorem MhatInv_comp_Mhat (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom)
    {M0 Minv0 : Mat2}
    (h0 : Minv0.comp M0 = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    (MhatInv D hD Minv0 t).comp (Mhat D hD M0 t) = ContinuousLinearMap.id ℝ R2 := by
  unfold Mhat MhatInv
  by_cases ht : t ∉ D.cdom
  · rw [(prop_eq_id_of_not_mem D hD ht D.tin).1, (prop_eq_id_of_not_mem D hD ht D.tin).2,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, h0]
  push Not at ht
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (prop D hD D.tin t),
    (prop_pre D hD).cocycle D.tin (tin_mem_cdom D) t ht D.tin (tin_mem_cdom D),
    (prop_pre D hD).init D.tin (tin_mem_cdom D), ContinuousLinearMap.id_comp, h0]

/-- The rebuilt inverse solves `(M⁻¹)' = -M⁻¹ D_m`. -/
theorem hasDerivAt_MhatInv (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom)
    {M0 Minv0 : Mat2}
    (h0 : M0.comp Minv0 = ContinuousLinearMap.id ℝ R2)
    (h0' : Minv0.comp M0 = ContinuousLinearMap.id ℝ R2)
    {t : ℝ} (ht : t ∈ D.cdom) :
    HasDerivAt (MhatInv D hD Minv0) (-((MhatInv D hD Minv0 t).comp (Dm t))) t := by
  have hdiff : DifferentiableAt ℝ (MhatInv D hD Minv0) t :=
    ((contDiffOn_MhatInv D hD Minv0).contDiffAt (D.isOpen_cdom.mem_nhds ht)).differentiableAt
      (by simp)
  have hF := hdiff.hasDerivAt
  set F' := deriv (MhatInv D hD Minv0) t
  have hG := hasDerivAt_Mhat D hD M0 ht
  have hprod : HasDerivAt (fun s ↦ (MhatInv D hD Minv0 s).comp (Mhat D hD M0 s))
      (F'.comp (Mhat D hD M0 t) + (MhatInv D hD Minv0 t).comp ((Dm t).comp (Mhat D hD M0 t))) t :=
    hF.clm_comp hG
  have hconst : (fun s ↦ (MhatInv D hD Minv0 s).comp (Mhat D hD M0 s)) =ᶠ[𝓝 t]
      fun _ ↦ ContinuousLinearMap.id ℝ R2 :=
    Filter.eventuallyEq_of_mem (D.isOpen_cdom.mem_nhds ht) (fun s hs ↦
      MhatInv_comp_Mhat D hD h0' s)
  have hzero : F'.comp (Mhat D hD M0 t) +
      (MhatInv D hD Minv0 t).comp ((Dm t).comp (Mhat D hD M0 t)) = 0 := by
    exact (hprod.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const t _)
  have hinv := Mhat_comp_MhatInv D hD h0 t
  have key : F' = -((MhatInv D hD Minv0 t).comp (Dm t)) := by
    have h2 :
        (F'.comp (Mhat D hD M0 t) + (MhatInv D hD Minv0 t).comp ((Dm t).comp (Mhat D hD M0 t))).comp
        (MhatInv D hD Minv0 t) = 0 := by rw [hzero, ContinuousLinearMap.zero_comp]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc, hinv,
        ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hinv,
        ContinuousLinearMap.comp_id] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [← key]
  exact hF

/-- Uniqueness: two continuous solutions of `M' = D_m M` on `[t_in, b]` with right derivatives and
the same value at `t_in` agree. -/
private theorem frame_unique (D : Frame) {Dm : ℝ → Mat2} (hD : ContDiffOn ℝ ∞ Dm D.cdom) {b : ℝ}
    (hb : b < D.Tstar) {M M' : ℝ → Mat2} (hM : ContinuousOn M (Icc D.tin b))
    (hM' : ContinuousOn M' (Icc D.tin b))
    (hdM : ∀ t ∈ Ico D.tin b, HasDerivWithinAt M ((Dm t).comp (M t)) (Ici t) t)
    (hdM' : ∀ t ∈ Ico D.tin b, HasDerivWithinAt M' ((Dm t).comp (M' t)) (Ici t) t)
    (h0 : M D.tin = M' D.tin) : EqOn M M' (Icc D.tin b) := by
  have hsub : Icc D.tin b ⊆ D.cdom := fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨Cst, hC⟩ := (isCompact_Icc (a := D.tin) (b := b)).exists_bound_of_continuousOn
    (hD.continuousOn.mono hsub)
  set K : ℝ≥0 := ⟨max Cst 0, le_max_right _ _⟩
  have hlip : ∀ t ∈ Ico D.tin b, LipschitzOnWith K (fun X : Mat2 ↦ (Dm t).comp X) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun X Y ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change ‖Dm t‖ ≤ max Cst 0
    exact (hC t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t X ↦ (Dm t).comp X) (s := fun _ ↦ univ)
    hlip hM hdM (fun _ _ ↦ mem_univ _) hM' hdM' (fun _ _ ↦ mem_univ _) h0

/-- A solution of `M' = D_m M` on `[t_in, T_*)` equals the rebuilt flow map of its value at
`t_in`. -/
theorem Mhat_eq_on_lifetime (D : Frame) {Dm : ℝ → Mat2}
    (hD : ContDiffOn ℝ ∞ Dm D.cdom) {M : ℝ → Mat2}
    (hMc : ContinuousOn M D.I)
    (hMd : ∀ t ∈ D.I, HasDerivWithinAt M ((Dm t).comp (M t)) D.I t) :
    EqOn (Mhat D hD (M D.tin)) M D.I := by
  intro t ht
  set b : ℝ := (t + D.Tstar) / 2 with hb
  have htb : t < b := by rw [hb]; linarith [ht.2]
  have hbT : b < D.Tstar := by rw [hb]; linarith [ht.2]
  have hsubI : Icc D.tin b ⊆ D.I := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbT⟩
  have hsub : Icc D.tin b ⊆ D.cdom := fun s hs ↦ D.I_subset_cdom (hsubI hs)
  have h1 : ContinuousOn (Mhat D hD (M D.tin)) (Icc D.tin b) :=
    (contDiffOn_Mhat D hD _).continuousOn.mono hsub
  have h2 : ∀ s ∈ Ico D.tin b,
      HasDerivWithinAt (Mhat D hD (M D.tin)) ((Dm s).comp (Mhat D hD (M D.tin) s)) (Ici s) s :=
    fun s hs ↦ (hasDerivAt_Mhat D hD _ (hsub ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt
  have h3 : ∀ s ∈ Ico D.tin b, HasDerivWithinAt M ((Dm s).comp (M s)) (Ici s) s := by
    intro s hs
    have hsI : s ∈ D.I := hsubI ⟨hs.1, hs.2.le⟩
    exact (hMd s hsI).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hsI.2) (Ico_subset_Ico_left hs.1))
  exact frame_unique D hD hbT h1 (hMc.mono hsubI) h2 h3 (Mhat_tin D hD _) ⟨ht.1, htb.le⟩

end BackFrame

end AffineCore.Framework.Cascade
