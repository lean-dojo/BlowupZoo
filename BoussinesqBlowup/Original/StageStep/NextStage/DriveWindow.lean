/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.StageStep.WindowKit
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.StageStep.NextStage.DriveWindow.Jets

/-!
# The window of the drive

The drive stays in its window during the stage (`chain_drive_window`): on the free window the child
sweeps, and at the manoeuvre start the stage sits at a box point of the reduced system, with
positive growth and `|whatD / growth - sqrt 2| ≤ 1/50` (`chain_drive_window_aux_exit`). The stretch
and sweep forms `chain_drive_window_stretch` and `chain_drive_window_sweep` bound the length of the
parent's wave vector and the integrated vorticity of layer `k - 1` on the free window. The jets of
a run and its crossing are in `BoussinesqBlowup.StageStep.NextStage.DriveWindow.Jets`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- On the free window the stretching rate of the parent's wave vector is small, and the trace and
the parent's own gradient at most `1.006e-5 sigmaFlat (k - 1)`. -/
private theorem chain_drive_window_aux_rate {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (min ts (T'.manStart (k + 1)))) (ζt : ℝ)
    (hζ : 0.99 * T'.Omega (k - 1) t ≤ ζt) :
    (-(1.46e-5 * T'.sigmaFlat (k - 1)) ≤ -((T'.Dlt k t) (e 1)) 1 ∧
      -((T'.Dlt k t) (e 1)) 1 ≤ 0.00316 * ζt + 1.46e-5 * T'.sigmaFlat (k - 1)) ∧
    |((T'.Dlt k t) (e 0)) 0 + ((T'.Dlt k t) (e 1)) 1| + ‖fderiv ℝ (T'.uL k t) 0‖ ≤
        1.006e-5 * T'.sigmaFlat (k - 1) := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, hsumσ, hεk, -, _, hσpos, hεold, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have htI : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))) := Ioo_subset_Icc_self ht
  obtain ⟨-, _, _, _, _, hEk', hErr, ⟨_, hΩlo⟩, hΩold, hτ, ⟨hv1, hv0⟩, -, -, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  obtain ⟨-, hΩk0, -⟩ := chain_drive_window_aux_shear NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec t htI
  exact dlt_entries_of_sweep Cε T' k hk t ζt hζ hσpos hsumσ hεk hεold (hEk' hΩk0) hErr hΩlo
      hΩold hτ hv1 hv0

/-- At `t k` the child's wave vector has first coordinate `1`. -/
private theorem chain_drive_window_aux_entry {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed) : T'.xiN (k + 1) (T.t k) 0 = 1 := by
  obtain ⟨_, hk, _, ht0D, htks, htst, htInk1, _, _, -, -, -, -, _, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  obtain ⟨-, hξin⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts R hR hwf
  rw [htInk1] at hξin
  rw [hξin]
  obtain ⟨-, hvert0, hy0, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
        (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩
  have hframe : T'.frameAt (k + 1) = 0 := by
    unfold TowerData.frameAt
    rw [ite_eq_right (by omega), show k + 1 - 1 = k from rfl, htInk1]
    have hx : T'.xiN k (T.t k) = (pd 0 (T'.X k (T.t k)) 0) • e 0 +
        (pd 1 (T'.X k (T.t k)) 0) • e 1 := by
      unfold TowerData.xiN; rw [ite_eq_right (by omega)]
    have h0 : pd 0 (T'.X k (T.t k)) 0 = 0 := by
      have := congrArg (fun v : R2 ↦ v 0) hx; simp [e] at this
      have h2 := congrArg (fun v : R2 ↦ v 0) hvert0; simp [e] at h2
      linarith
    have h1 : pd 1 (T'.X k (T.t k)) 0 = T'.xiN k (T.t k) 1 := by
      have := congrArg (fun v : R2 ↦ v 1) hx; simp [e] at this; linarith
    rw [h0, h1]
    have : (⟨0, T'.xiN k (T.t k) 1⟩ : ℂ) = ((T'.xiN k (T.t k) 1 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_real_mul _ hy0, Complex.arg_I]; ring
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  change (Background.seedDir (T'.bg (k + 1) ts)) 0 = 1
  unfold Background.seedDir Background.e1' Background.e2'
  change (frameE1 (T'.frameAt (k + 1)) - TowerData.entryXOf (k + 1) •
      frameE2 (T'.frameAt (k + 1))) 0 = 1
  rw [hframe, hX]; simp [frameE1, frameE2, e]

set_option maxHeartbeats 400000 in
-- 256392 heartbeats: 22 `linarith`, 5 `nlinarith`, 10 `norm_num`; 243-line proof, 20-line statement
/-- On the free window `childZ` is continuous and rises at a rate in
`[2.0987, 2.6664] sigmaFlat (k - 1)`. -/
theorem chain_drive_window_aux_interval {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (τ : ℝ) (hτ : τ ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))))
    (hpos : ∀ t ∈ Icc (T.t k) τ, 0 < T'.xiN (k + 1) t 0) :
    (∀ t ∈ Icc (T.t k) τ, -1 ≤ T'.childZ k t ∧ T'.childZ k t ≤ 1 ∧
      2.0987 * T'.sigmaFlat (k - 1) * (t - T.t k) ≤ T'.childZ k t + 1 ∧
      T'.childZ k t + 1 ≤ 2.6664 * T'.sigmaFlat (k - 1) * (t - T.t k)) ∧
    |Real.log ((T'.xiN (k + 1) τ 0 * T'.xiN k τ 1) /
        (T'.xiN (k + 1) (T.t k) 0 * T'.xiN k (T.t k) 1))| ≤ 1.4e-5 ∧
    T'.xiN (k + 1) (T.t k) 0 = 1 ∧
    (-(1.4e-5 : ℝ) ≤ Real.log (T'.xiN k τ 1 / T'.xiN k (T.t k) 1) ∧
        Real.log (T'.xiN k τ 1 / T'.xiN k (T.t k) 1) ≤ 0.00634) ∧
    (∀ t ∈ Ioo (T.t k) τ, ∃ ζt : ℝ, HasDerivAt (T'.childZ k) ζt t ∧
      2.0987 * T'.sigmaFlat (k - 1) ≤ ζt ∧ ζt ≤ 2.6664 * T'.sigmaFlat (k - 1)) ∧
    ContinuousOn (T'.childZ k) (Icc (T.t k) τ) := by
  obtain ⟨_, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, _, hsumσ, hεk, hψk, hψ0, hσpos, _, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  set S := min ts (T'.manStart (k + 1))
  set σ := T'.sigmaFlat (k - 1)
  have hτS : τ ≤ S := hτ.2
  have hτts : τ ≤ ts := hτS.trans (min_le_left _ _)
  have hfacts := fun t (ht : t ∈ Icc (T.t k) τ) ↦
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t
      ⟨ht.1, ht.2.trans hτS⟩
  have hz : ∀ t ∈ Icc (T.t k) τ, T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0 :=
    fun t ht ↦ (hfacts t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 (hpos t ht)
  have hz0 : T'.childZ k (T.t k) = -1 := (hfacts (T.t k) ⟨le_rfl, hτ.1⟩).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  obtain ⟨hξd, hξin⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts R hR hwf
  rw [htInk1] at hξd hξin
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) τ) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hτts⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hτts)
  have hξ00 : T'.xiN (k + 1) (T.t k) 0 = 1 := by
    rw [hξin]
    obtain ⟨-, hvert0, hy0, -⟩ := hfacts (T.t k) ⟨le_rfl, hτ.1⟩
    have hframe : T'.frameAt (k + 1) = 0 := by
      unfold TowerData.frameAt
      rw [ite_eq_right (by omega), show k + 1 - 1 = k from rfl, htInk1]
      have hx : T'.xiN k (T.t k) = (pd 0 (T'.X k (T.t k)) 0) • e 0 +
          (pd 1 (T'.X k (T.t k)) 0) • e 1 := by
        unfold TowerData.xiN; rw [ite_eq_right (by omega)]
      have h0 : pd 0 (T'.X k (T.t k)) 0 = 0 := by
        have := congrArg (fun v : R2 ↦ v 0) hx; simp [e] at this
        have h2 := congrArg (fun v : R2 ↦ v 0) hvert0; simp [e] at h2
        linarith
      have h1 : pd 1 (T'.X k (T.t k)) 0 = T'.xiN k (T.t k) 1 := by
        have := congrArg (fun v : R2 ↦ v 1) hx; simp [e] at this; linarith
      rw [h0, h1]
      have : (⟨0, T'.xiN k (T.t k) 1⟩ : ℂ) = ((T'.xiN k (T.t k) 1 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, Complex.arg_real_mul _ hy0, Complex.arg_I]; ring
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    change (Background.seedDir (T'.bg (k + 1) ts)) 0 = 1
    unfold Background.seedDir Background.e1' Background.e2'
    change (frameE1 (T'.frameAt (k + 1)) - TowerData.entryXOf (k + 1) •
        frameE2 (T'.frameAt (k + 1))) 0 = 1
    rw [hframe, hX]; simp [frameE1, frameE2, e]
  have hzc : ContinuousOn (T'.childZ k) (Icc (T.t k) τ) := by
    refine ContinuousOn.congr (f := fun t ↦ T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0) ?_
        (fun t ht ↦ hz t ht)
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (hpos t ht).ne')
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn hξc
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξc
  set Dc : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.bg (k + 1) ts).D t
  set ξ : ℝ → R2 := T'.xiN (k + 1)
  set ζ : ℝ → ℝ := fun t ↦
    ((-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 1 * ξ t 0 -
      ξ t 1 * (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 0) /
      (ξ t 0) ^ 2
  have hξat : ∀ t ∈ Ioo (T.t k) τ,
      HasDerivAt ξ (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) t := by
    intro t ht
    have htlt : t < ts := lt_of_lt_of_le ht.2 hτts
    exact (hξd t ⟨ht.1.le, htlt.le⟩).hasDerivAt (Icc_mem_nhds ht.1 htlt)
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun τ ↦ u τ i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hζd : ∀ t ∈ Ioo (T.t k) τ, HasDerivAt (T'.childZ k) (ζ t) t := by
    intro t ht
    have h1 := hcoord (hξat t ht) 1
    have h0 := hcoord (hξat t ht) 0
    have hq := h1.div h0 (hpos t (Ioo_subset_Icc_self ht)).ne'
    have hev : T'.childZ k =ᶠ[nhds t] ((fun τ ↦ ξ τ 1) / fun τ ↦ ξ τ 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change _ = ξ s 1 / ξ s 0
      exact hz s hs
    exact hq.congr_of_eventuallyEq hev
  have hcore := fun t (ht : t ∈ Ioo (T.t k) τ) Z hZ1 hzZ ↦
    chain_drive_window_aux_core NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ⟨ht.1,
      lt_of_lt_of_le ht.2 hτS⟩
      (hpos t (Ioo_subset_Icc_self ht)) Z hZ1 hzZ
  have hzm1 : ∀ t ∈ Icc (T.t k) τ, -1 - T'.childZ k t ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux (P := fun s ↦ -1 - T'.childZ k s)
      (P' := fun s ↦ -ζ s) (ε := 1) one_pos (continuousOn_const.sub hzc)
      (by show -1 - T'.childZ k (T.t k) ≤ 0; rw [hz0]; norm_num) ?_
    intro t ht hlo hhi
    refine ⟨(hζd t ht).const_sub (-1), ?_⟩
    have habs : |T'.childZ k t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    obtain ⟨br, Rr, hζeq, hbr1, -, hR, hΩlo, hσ0⟩ := hcore t ht 2 (by norm_num) habs
    have hζt : ζ t = T'.Omega (k - 1) t * br + Rr := hζeq
    change -ζ t ≤ 0
    rw [hζt, neg_nonpos]
    refine WindowKit.child_sweep_band_aux_final2 _ _ br Rr hσ0 hΩlo
        (by norm_num at hbr1 ⊢; linarith) (hR.trans ?_)
    nlinarith [hσ0]
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hzle1 : ∀ t ∈ Icc (T.t k) τ, T'.childZ k t ≤ 1 := by
    intro t ht
    rcases lt_or_ge t (T'.manStart (k + 1)) with hlt | hge
    · exact ((hfacts t ht).2.2.2.2.2.2.2.2.2.2.2.1 hlt).le
    · have hteq : t = T'.manStart (k + 1) :=
        le_antisymm ((ht.2.trans hτS).trans (min_le_right _ _)) hge
      have hms : T'.manStart (k + 1) ≤ t₁ := by rw [← hteq]; exact (ht.2.trans hτts).trans htst
      have h := hrun.2.2.2.2.2.2.2.1 hms
      rw [hX, one_mul] at h
      rw [hteq]; unfold TowerData.childZ; rw [h, div_self hψ0.ne']
  have hband : ∀ t ∈ Ioo (T.t k) τ, 2.0987 * σ ≤ ζ t ∧ ζ t ≤ 2.6664 * σ := by
    intro t ht
    have habs : |T'.childZ k t| ≤ 1 := by
      have h1 := hzle1 t (Ioo_subset_Icc_self ht)
      have h2 := hzm1 t (Ioo_subset_Icc_self ht)
      rw [abs_le]; constructor <;> linarith
    obtain ⟨br, Rr, hζeq, hbr1, hbr2, hR, hΩlo, hσ0⟩ := hcore t ht 1 le_rfl habs
    have hζt : ζ t = T'.Omega (k - 1) t * br + Rr := hζeq
    obtain ⟨hΩup, -⟩ := (hfacts t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2.2.1
    have hΩabs : T'.Omega (k - 1) t ≤ 2.64 * σ := le_trans (le_abs_self _) hΩup
    obtain ⟨c1, c2⟩ := WindowKit.child_sweep_band_aux_final1 _ _ br Rr hσ0 hΩlo
        (by norm_num at hbr1 ⊢; linarith)
      (by norm_num at hbr2 ⊢; linarith) (hR.trans (by nlinarith [hσ0]))
    rw [hζt]
    constructor <;> nlinarith [hσpos]
  have hlin : ∀ c s : ℝ, HasDerivAt (fun x : ℝ ↦ c * x) c s := fun c s ↦ by cas
  have hlow := fun t ht ↦ WindowKit.window_transport_estimates_aux_mono
    (fun s ↦ T'.childZ k s - 2.0987 * σ * s) (fun s ↦ ζ s - 2.0987 * σ) (T.t k) τ
    (hzc.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hζd s hs).sub (hlin (2.0987 * σ) s))
    (fun s hs ↦ by linarith [(hband s hs).1]) t ht
  have hupp := fun t ht ↦ WindowKit.window_transport_estimates_aux_mono
    (fun s ↦ 2.6664 * σ * s - T'.childZ k s) (fun s ↦ 2.6664 * σ - ζ s) (T.t k) τ
    ((continuousOn_const.mul continuousOn_id).sub hzc)
    (fun s hs ↦ (hlin (2.6664 * σ) s).sub (hζd s hs))
    (fun s hs ↦ by linarith [(hband s hs).2]) t ht
  have hclocks : ∀ t ∈ Icc (T.t k) τ, 2.0987 * σ * (t - T.t k) ≤ T'.childZ k t + 1 ∧
      T'.childZ k t + 1 ≤ 2.6664 * σ * (t - T.t k) := by
    intro t ht
    have h1 := hlow t ht
    have h2 := hupp t ht
    simp only [hz0] at h1 h2
    constructor <;> linarith
  have hzfacts : ∀ t ∈ Icc (T.t k) τ, -1 ≤ T'.childZ k t ∧ T'.childZ k t ≤ 1 ∧
      2.0987 * σ * (t - T.t k) ≤ T'.childZ k t + 1 ∧ T'.childZ k t + 1 ≤ 2.6664 * σ * (t - T.t k) :=
    fun t ht ↦ ⟨by linarith [hzm1 t ht], hzle1 t ht, (hclocks t ht).1, (hclocks t ht).2⟩
  suffices hboth : |Real.log
      ((T'.xiN (k + 1) τ 0 * T'.xiN k τ 1) / (T'.xiN (k + 1) (T.t k) 0 * T'.xiN k (T.t k) 1))| ≤
      1.4e-5 ∧
      (-(1.4e-5 : ℝ) ≤ Real.log (T'.xiN k τ 1 / T'.xiN k (T.t k) 1) ∧
        Real.log (T'.xiN k τ 1 / T'.xiN k (T.t k) 1) ≤ 0.00634) by
    exact ⟨hzfacts, hboth.1, hξ00, hboth.2, fun t ht ↦
        ⟨ζ t, hζd t ht, (hband t ht).1, (hband t ht).2⟩, hzc⟩
  rcases eq_or_lt_of_le hτ.1 with hτeq | hτlt
  · rw [← hτeq, div_self (mul_pos (hpos _ ⟨le_rfl, hτ.1⟩) (hfacts _ ⟨le_rfl, hτ.1⟩).2.2.1).ne',
        Real.log_one,
      abs_zero, div_self (hfacts _ ⟨le_rfl, hτ.1⟩).2.2.1.ne', Real.log_one]; norm_num
  obtain ⟨-, hPDE, -⟩ := hrec S ⟨le_min htks ht0D.le, min_le_left _ _⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  obtain ⟨hηd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' k hk S Rk hRk hHk.wf
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.xiN k s 1) (Icc (T.t k) τ) := by
    have h : ContinuousOn (T'.xiN k) (Icc (T.t k) τ) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2.trans hτS⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le hτS)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  have hDhyp : ∀ t ∈ Ioo (T.t k) τ,
      HasDerivAt (T'.xiN (k + 1))
        (-(ContinuousLinearMap.adjoint (T'.Dlt k t + fderiv ℝ (T'.uL k t) 0))
        (T'.xiN (k + 1) t)) t ∧
      HasDerivAt (fun s ↦ T'.xiN k s 1) (-((T'.Dlt k t) (e 1)) 1 * T'.xiN k t 1) t ∧
      ((T'.Dlt k t) (e 0)) 1 = 0 := by
    intro t ht
    have htI : t ∈ Icc (T.t k) τ := Ioo_subset_Icc_self ht
    obtain ⟨-, hvert, hy, hsplit, hDk, -⟩ := hfacts t htI
    have hlaw := hrun.2.2.2.2.2.2.2.2.1 t ⟨ht.1.le, le_min ((ht.2.le.trans hτts).trans htst)
      ((ht.2.le.trans hτS).trans (min_le_right _ _))⟩
    have htint : t ∈ Ioo (T.t k) (min t₁ (T'.manStart (k + 1))) :=
      ⟨ht.1, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hτS) (min_le_min htst le_rfl)⟩
    have hhold :=
      (WindowKit.child_sweep_band_aux_hold T' k (T.t k) (min t₁ (T'.manStart (k + 1))) t hlaw
          htint _ hy.ne' hvert).1
    refine ⟨(hξat t ht).congr_deriv (by
      change -(ContinuousLinearMap.adjoint ((T'.bg (k + 1) ts).D t) (T'.xiN (k + 1) t)) = _
      rw [hsplit]), ?_, hhold⟩
    have hS' : t < S := lt_of_lt_of_le ht.2 hτS
    have h := (hηd t ⟨htkm1.le.trans ht.1.le, hS'.le⟩).hasDerivAt
        (Icc_mem_nhds (htkm1.trans ht.1) hS')
    rw [hDk] at h
    have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).comp_hasDerivAt t h
    refine h1.congr_deriv ?_
    change (-(ContinuousLinearMap.adjoint (T'.Dlt k t) (T'.xiN k t))) 1 = _
    rw [PiLp.neg_apply, WindowKit.child_sweep_band_aux_adj, inner_coord]
    have h0 : T'.xiN k t 0 = 0 := by
      have := congrArg (fun v : R2 ↦ v 0) hvert; simp only [Fin.isValue, e, PiLp.smul_apply, ne_eq,
          zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
          smul_eq_mul, mul_zero] at this; exact this
    rw [h0]; ring
  have hK : ∀ t ∈ Icc (T.t k) τ, ‖T'.xiN (k + 1) t‖ ≤ 1.4143 * |T'.xiN (k + 1) t 0| := by
    intro t ht
    have hξ0 := hpos t ht
    have hz1 := hzm1 t ht
    have hz2 := hzle1 t ht
    rw [hz t ht] at hz1 hz2
    have hξ1 : |T'.xiN (k + 1) t 1| ≤ T'.xiN (k + 1) t 0 := by
      rw [abs_le]; constructor
      · have :=
          (le_div_iff₀ hξ0).1 (by linarith : -1 ≤ T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0); linarith
      · have := (div_le_iff₀ hξ0).1 hz2; linarith
    have hn := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).2.2.2.2
    rw [abs_of_pos hξ0]
    have h1 : T'.xiN (k + 1) t 1 ^ 2 ≤ T'.xiN (k + 1) t 0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hξ1 2; rwa [sq_abs] at this
    have hsq : ‖T'.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.xiN (k + 1) t 0) ^ 2 := by
      rw [hn, show (1.4143 * T'.xiN (k + 1) t 0) ^ 2 = 2.00024449 * T'.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  obtain ⟨-, -, hy0', -⟩ := hfacts (T.t k) ⟨le_rfl, hτ.1⟩
  have hξ0' : 0 < T'.xiN (k + 1) (T.t k) 0 := hpos _ ⟨le_rfl, hτ.1⟩
  have hrate := fun s (hs : s ∈ Ioo (T.t k) τ) ↦
    chain_drive_window_aux_rate NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec s ⟨hs.1,
      lt_of_lt_of_le hs.2 hτS⟩ (ζ s)
      (by
        have habs : |T'.childZ k s| ≤ 1 := by
          have h1 := hzle1 s (Ioo_subset_Icc_self hs)
          have h2 := hzm1 s (Ioo_subset_Icc_self hs)
          rw [abs_le]; constructor <;> linarith
        obtain ⟨br, Rr, hζeq, hbr1, hbr2, hR, hΩlo, hσ0⟩ := hcore s hs 1 le_rfl habs
        have hζt : ζ s = T'.Omega (k - 1) s * br + Rr := hζeq
        rw [hζt]
        exact (WindowKit.child_sweep_band_aux_final1 _ _ br Rr hσ0 hΩlo
            (by norm_num at hbr1 ⊢; linarith)
          (by norm_num at hbr2 ⊢; linarith) (hR.trans (by nlinarith [hσ0]))).1)
  have hI5 := WindowKit.window_transport_estimates (fun s ↦ T'.Dlt k s) (fun s ↦
      fderiv ℝ (T'.uL k s) 0) (T'.xiN (k + 1))
    (fun s ↦ T'.xiN k s 1) (T'.childZ k) ζ (T.t k) τ 0.00316 (1.46e-5 * σ) (1.006e-5 * σ)
    1.4143 hξc hyc hzc (fun s hs ↦ (hDhyp s hs).1) (fun s hs ↦ (hDhyp s hs).2.1) hζd
    (fun s hs ↦ (hDhyp s hs).2.2) (fun s hs ↦ (hrate s hs).1) (fun s hs ↦ (hrate s hs).2) hK
    (by positivity) (by positivity) (by norm_num) hy0' hξ0'
  obtain ⟨-, -, hylo, hyhi, hprod⟩ := hI5 τ ⟨hτ.1, le_rfl⟩
  obtain ⟨-, hz2, hdur, -⟩ := hzfacts τ ⟨hτ.1, le_rfl⟩
  have hdur' : σ * (τ - T.t k) ≤ 0.953 := by linarith
  have hσdt := mul_nonneg hσpos.le (by linarith : (0 : ℝ) ≤ τ - T.t k)
  rw [hz0] at hyhi
  refine ⟨hprod.trans (by linarith), by linarith, by linarith⟩

/-- On the free window the parent's amplitude is constant and negative, and its gradient size is
`-Theta N ξ_1`. -/
private theorem chain_drive_window_aux_Theta {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (ht : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1)))) :
    T'.Theta k t = T'.Theta k (T.t k) ∧ T'.Theta k (T.t k) < 0 ∧ 0 < T'.N k ∧
    T'.Agrad k t = -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k t 1 := by
  obtain ⟨_, hk, _, _, _, _, _, htInk, htkm1, hlay, -, -, -, -, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  obtain ⟨-, -, hgrowth⟩ :=
    chain_drive_window_aux_shear NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  obtain ⟨-, hvert, hy, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hN : 0 < T'.N k := by unfold TowerData.N; rw [ite_eq_right hk0]; exact Real.exp_pos _
  have hNm : 0 < T'.N (k - 1) := by
    unfold TowerData.N; split_ifs
    · rw [hrun.1.base]; exact T.base.N0_pos
    · exact Real.exp_pos _
  have hNmeq : T'.N (k - 1) = T.N (k - 1) := by
    unfold TowerData.N
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0]; simp [hrun.1.base]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), (hrun.1.params (k - 1) (by omega)).1]
  have hramp : ∀ u, T.t k ≤ u → T'.ramp k u = 1 := by
    intro u hu
    unfold TowerData.ramp; apply Pr.hw.one
    have hre := hSR.ramp_end k hk le_rfl
    rw [htInk, hNmeq]
    have h1 : (T.N (k - 1))⁻¹ ≤ u - T.t (k - 1) := by
      have : T.tIn k = T.t (k - 1) := rfl
      rw [this] at hre; linarith
    rw [← hNmeq] at h1 ⊢
    calc (1 : ℝ) = T'.N (k - 1) * (T'.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNm.ne']
      _ ≤ T'.N (k - 1) * (u - T.t (k - 1)) := mul_le_mul_of_nonneg_left h1 hNm.le
  have hTeq : T'.Theta k t = T'.Theta k (T.t k) := by
    unfold TowerData.Theta
    rw [ite_eq_right hk0, ite_eq_right hk0, hramp t ht.1, hramp (T.t k) le_rfl, hgrowth]
  obtain ⟨hSC, hPDE, -⟩ := hrec t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hA1 := (hSC.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).1
  rw [le_div_iff₀ (hlay k le_rfl).1] at hA1
  have hApos : 0 < T'.Agrad k t := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay k le_rfl).1) hA1
  obtain ⟨⟨Rk, hRk, hAmp, -, -, -⟩, -⟩ := hPDE k hk le_rfl
  have hg : 0 ≤ T'.growth k t := by
    have hJ : t ∈ Icc (T'.bg k t).tIn (T'.bg k t).τ := by
      change t ∈ Icc (T'.tIn k) t; rw [htInk]; exact ⟨htkm1.le.trans ht.1, le_rfl⟩
    have h := (hAmp t hJ).1
    have heq : Rk.growth t = T'.growth k t := by
      change Rk.Rhat t (T'.bg k t).tIn (e 0) 0 = T'.Rhat k t (T'.tIn k) (e 0) 0
      have h0 : (T'.bg k t).tIn = T'.tIn k := rfl
      rw [h0, hRk.Rhat_eq (T'.tIn k) (by rw [htInk]; exact ⟨le_rfl, htkm1.le.trans ht.1⟩) t hJ]
    rw [← heq]; exact h
  have hseed : 0 < (T'.P k).thetaSeed := by
    unfold LayerParams.thetaSeed LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hΘle : T'.Theta k t ≤ 0 := by
    unfold TowerData.Theta; rw [ite_eq_right hk0, hramp t ht.1]; unfold TowerData.sgnAmp
    have : 0 ≤ 1 * (T'.P k).thetaSeed * T'.growth k t := by positivity
    linarith
  have hΘne : T'.Theta k t ≠ 0 := by
    intro h0
    unfold TowerData.Agrad at hApos
    rw [h0, abs_zero, zero_mul] at hApos
    exact lt_irrefl _ hApos
  have hΘneg : T'.Theta k t < 0 := lt_of_le_of_ne hΘle hΘne
  refine ⟨hTeq, by rw [← hTeq]; exact hΘneg, hN, ?_⟩
  have hn1 : ‖T'.xiN k t‖ = T'.xiN k t 1 := by
    conv_lhs => rw [hvert]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one]
  unfold TowerData.Agrad TowerData.xi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN, hn1, abs_of_neg hΘneg, hTeq]; ring

/-- The older flat values sum to at most `1.1e-10 Aflat k`, and the parent's jet error is at most
`2.7e-10`. -/
private theorem chain_drive_window_aux_psi {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    (∑ i ∈ Finset.range k, T'.Aflat i) ≤ 1.1e-10 * T'.Aflat k ∧ T'.epsJ Cε k ≤ 2.7e-10 := by
  obtain ⟨hκ, hk, _, _, _, _, _, _, _, hlay, -, hεk, -, -, hσpos, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hladder := WindowKit.geometric_ladder_sums (fun i ↦ T'.Aflat i) k hk
      (fun i hi ↦ (hlay i hi).1)
    (fun i h1 h2 ↦ by
      have hρ := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.Aflat (i - 1) ≤ T'.Aflat i
      rw [(hlay i h2).2.1, (hlay (i - 1) (by omega)).2.1]
      unfold TowerData.rho at hρ
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ
      exact hρ)
  refine ⟨hladder.1, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hρbig, -⟩ :=
    TowerEstimates.TowerData.schedule_sizes T k Cg hD.state
  have hρ := hρbig k hk le_rfl
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have hsqσ : ∀ i, T'.sigmaFlat i = Real.sqrt κ * Real.sqrt (T'.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hσk_eq : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
    rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hlay (k - 1) (by omega)).1.le]
    congr 2
    rw [(hlay k le_rfl).2.1, (hlay (k - 1) (by omega)).2.1]
    unfold TowerData.rho
    field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
  have hs : (5e11 : ℝ) ≤ Real.sqrt (T.rho k) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  rw [hσk_eq] at hεk
  have hε0 : 0 ≤ T'.epsJ Cε k := by
    have h := (hD.abs10.1 k le_rfl).1
    unfold TowerData.epsJ TowerData.gaugeJ at h ⊢
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · have hN : T'.N k = T.N k := by
        unfold TowerData.N
        rw [ite_eq_right (by omega), ite_eq_right (by omega), (hrun.1.params k le_rfl).1]
      rw [ite_eq_right (by omega), hN, (hrun.1.params k le_rfl).1]
      rw [ite_eq_right (by omega)] at h
      exact h
  by_contra hcon
  push Not at hcon
  have : 2.7e-10 * (T'.sigmaFlat (k - 1) * 5e11) <
      T'.epsJ Cε k * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) := by
    nlinarith
  nlinarith [hσpos]

/-- On the free window the child's background gradient is close to the parent's, `Aflat4 (k + 1)` is
within `3.8e-9 Aflat k` of `Aflat k`, and the parent's gradient size stays in its window. -/
theorem chain_drive_window_aux_G {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (ht : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1)))) :
    |(-(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t))) -
        T'.Agrad k t * T'.xiN (k + 1) t 0| ≤
      ‖T'.xiN (k + 1) t‖ * (3.8e-9 * T'.Aflat k) ∧
    |T'.Aflat4 (k + 1) - T'.Aflat k| ≤ 3.8e-9 * T'.Aflat k ∧
    Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k t ∧
        T'.Agrad k t ≤ Real.exp 0.123 * T'.Aflat k ∧ 0 < T'.Aflat k := by
  obtain ⟨_, hk, htk, ht0D, htks, _, htInk1, _, _, hlay, -, -, -, -, -, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hladder1, hεk⟩ :=
    chain_drive_window_aux_psi NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hApos : 0 < T'.Aflat k := (hlay k le_rfl).1
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  have hcore : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))),
      |(-(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u))) -
          inner ℝ (perp (T'.xiN (k + 1) u)) (-(T'.Theta k u • T'.xi k u))| ≤
            ‖T'.xiN (k + 1) u‖ * (3.8e-9 * T'.Aflat k) ∧
      ‖T'.Glt (k + 1) u - T'.Theta k u • T'.xi k u‖ ≤ 3.8e-9 * T'.Aflat k ∧
      Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k u ∧
          T'.Agrad k u ≤ Real.exp 0.123 * T'.Aflat k := by
    intro u hu
    have huts : u ≤ ts := hu.2.trans (min_le_left _ _)
    obtain ⟨hSCu, -, hSJu⟩ := hrec u ⟨hu.1, huts⟩
    obtain ⟨hA1, hA2⟩ := hSCu.2.2.2.2.1 u ⟨hu.1, le_rfl⟩
    rw [le_div_iff₀ hApos] at hA1
    rw [div_le_iff₀ hApos] at hA2
    have hGerr :=
      (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) (k + 1) u
          (fun i' hi' ↦ hSJu i' (by omega))).2
    have hGM : TowerEstimates.TowerData.GM T' (k + 1) u =
        (∑ i' ∈ Finset.range k, T'.Theta i' u • T'.xi i' u) +
        T'.Theta k u • T'.xi k u := by
      unfold TowerEstimates.TowerData.GM TowerEstimates.TowerData.ThetaS; rw [Finset.sum_range_succ]
    have htku : T'.t k ≤ u := by rw [htk]; exact hu.1
    have hAold : ∀ i' < k, T'.Agrad i' u ≤ 8 * T'.Aflat i' := by
      intro i' hi'
      rcases Nat.eq_zero_or_pos i' with h0 | hpos
      · subst h0
        have hf : ∀ s, ‖frameE2 (T'.ψ s)‖ = 1 := fun s ↦ by
          have h5 := (WindowKit.child_sweep_band_aux_frame (frameE2 (T'.ψ s))).2.2.2.2
          have h2 : ‖frameE2 (T'.ψ s)‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
          nlinarith [norm_nonneg (frameE2 (T'.ψ s))]
        have : T'.Agrad 0 u = T'.Aflat 0 := by
          change T'.Agrad 0 u = T'.Agrad 0 (T'.t 0)
          unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
          simp [norm_smul, hf]
        rw [this]; linarith [(hlay 0 (by omega)).1]
      · have hIL := (hSCu.2.2.1 i' hpos (by omega)).1
        have hti : T'.t i' ≤ u := (hmono _ _ (by omega) le_rfl).trans htku
        have htIn : T'.tIn i' ≤ u := by
          change T'.t (i' - 1) ≤ u; exact (hmono _ _ (by omega) le_rfl).trans htku
        exact (hIL.A_window u ⟨htIn, le_rfl⟩ hti).2
    have hGold : ‖∑ i' ∈ Finset.range k, T'.Theta i' u • T'.xi i' u‖ ≤
        8 * (1.1e-10 * T'.Aflat k) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i' ∈ Finset.range k, ‖T'.Theta i' u • T'.xi i' u‖ = ∑ i' ∈ Finset.range k,
            T'.Agrad i' u :=
            Finset.sum_congr rfl fun i' _ ↦ by rw [norm_smul, Real.norm_eq_abs]; rfl
        _ ≤ ∑ i' ∈ Finset.range k, 8 * T'.Aflat i' := Finset.sum_le_sum fun i' hi' ↦
            hAold i' (Finset.mem_range.1 hi')
        _ = 8 * ∑ i' ∈ Finset.range k, T'.Aflat i' := by rw [Finset.mul_sum]
        _ ≤ 8 * (1.1e-10 * T'.Aflat k) := mul_le_mul_of_nonneg_left hladder1 (by norm_num)
    have hexp : Real.exp 0.123 ≤ 1.141 := by cega
    have hGerr' : ‖T'.Glt (k + 1) u - TowerEstimates.TowerData.GM T' (k + 1) u‖ ≤
        3.2e-10 * T'.Aflat k +
        2.7e-10 * (1.141 * T'.Aflat k) := by
      refine hGerr.trans ?_
      rw [Finset.sum_range_succ]
      have h1 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.Agrad i' u ≤
          2.7e-8 * (8 * (1.1e-10 * T'.Aflat k)) := by
        calc ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.Agrad i' u
            ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * (8 * T'.Aflat i') :=
              Finset.sum_le_sum fun i' hi' ↦ by
                have hi := Finset.mem_range.1 hi'
                exact mul_le_mul (hεold i' hi).2 (hAold i' hi)
                    (by unfold TowerData.Agrad; positivity) (by norm_num)
          _ = 2.7e-8 * (8 * ∑ i' ∈ Finset.range k, T'.Aflat i') := by
            rw [Finset.mul_sum, Finset.mul_sum]
          _ ≤ 2.7e-8 * (8 * (1.1e-10 * T'.Aflat k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hladder1 (by norm_num)) (by norm_num)
      have h2 : T'.epsJ Cε k * T'.Agrad k u ≤ 2.7e-10 * (Real.exp 0.123 * T'.Aflat k) :=
        mul_le_mul hεk hA2 (by unfold TowerData.Agrad; positivity) (by norm_num)
      have h3 : Real.exp 0.123 * T'.Aflat k ≤ 1.141 * T'.Aflat k :=
        mul_le_mul_of_nonneg_right hexp hApos.le
      nlinarith [hApos]
    have hdiff : T'.Glt (k + 1) u - T'.Theta k u • T'.xi k u =
        (T'.Glt (k + 1) u - TowerEstimates.TowerData.GM T' (k + 1) u) + ∑ i' ∈ Finset.range k,
          T'.Theta i' u • T'.xi i' u := by
      rw [hGM]; abel
    have hn2 : ‖T'.Glt (k + 1) u - T'.Theta k u • T'.xi k u‖ ≤ 3.8e-9 * T'.Aflat k := by
      rw [hdiff]
      refine (norm_add_le _ _).trans ?_
      nlinarith [hGerr', hGold, hApos]
    refine ⟨?_, hn2, hA1, hA2⟩
    rw [show (-(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u))) -
        inner ℝ (perp (T'.xiN (k + 1) u)) (-(T'.Theta k u • T'.xi k u)) =
        -(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u - T'.Theta k u • T'.xi k u)) by
      rw [inner_sub_right, inner_neg_right]; ring]
    rw [abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hpn : ‖perp (T'.xiN (k + 1) u)‖ = ‖T'.xiN (k + 1) u‖ := by
      have a := (WindowKit.child_sweep_band_aux_frame (perp (T'.xiN (k + 1) u))).2.2.2.2
      have b := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) u)).2.2.2.2
      have hp0 : (perp (T'.xiN (k + 1) u)) 0 = -(T'.xiN (k + 1) u 1) := by simp [perp, e]
      have hp1 : (perp (T'.xiN (k + 1) u)) 1 = T'.xiN (k + 1) u 0 := by simp [perp, e]
      rw [hp0, hp1] at a
      have : ‖perp (T'.xiN (k + 1) u)‖ ^ 2 = ‖T'.xiN (k + 1) u‖ ^ 2 := by rw [a, b]; ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    rw [hpn]
    exact mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)
  obtain ⟨hTeq, _, _, hA⟩ :=
    chain_drive_window_aux_Theta NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  obtain ⟨-, hvert, _, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  obtain ⟨h1, -, hA1, hA2⟩ := hcore t ht
  have hlever : inner ℝ (perp (T'.xiN (k + 1) t)) (-(T'.Theta k t • T'.xi k t)) =
      T'.Agrad k t * T'.xiN (k + 1) t 0 := by
    have hxi : T'.xi k t = (T'.N k * T'.xiN k t 1) • (e 1 : R2) := by
      unfold TowerData.xi; conv_lhs => rw [hvert]; rw [smul_smul]
    rw [hxi, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).1, hA, hTeq]
    ring
  rw [hlever] at h1
  refine ⟨h1, ?_, hA1, hA2, hApos⟩
  obtain ⟨-, hn0, -, -⟩ := hcore (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩
  have hAflat4 : T'.Aflat4 (k + 1) = ‖T'.Glt (k + 1) (T.t k)‖ := by
    unfold TowerData.Aflat4; rw [htInk1]
  have hAflatk : T'.Aflat k = ‖T'.Theta k (T.t k) • T'.xi k (T.t k)‖ := by
    rw [← htk]; unfold TowerData.Aflat TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  calc |T'.Aflat4 (k + 1) - T'.Aflat k|
      = |‖T'.Glt (k + 1) (T.t k)‖ - ‖T'.Theta k (T.t k) • T'.xi k (T.t k)‖| := by
        rw [hAflat4, hAflatk]
    _ ≤ ‖T'.Glt (k + 1) (T.t k) - T'.Theta k (T.t k) • T'.xi k (T.t k)‖ := abs_norm_sub_norm_le _ _
    _ ≤ 3.8e-9 * T'.Aflat k := hn0

/-- On the free window the child's feed coefficient lies in `[0.999, 1.015] sigmaFlat k` and its
torque coefficient in `[0.992, 1.001] sigmaFlat k`. -/
theorem chain_drive_window_aux_bands {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts)) (hR : T'.IsKinOn (k + 1) ts R)
    (hpos : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), 0 < T'.xiN (k + 1) u 0)
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (min ts (T'.manStart (k + 1)))) :
    0.999 * T'.sigmaFlat k ≤ (T'.bg (k + 1) ts).sigma κ * R.a t * (1 + T'.childZ k t ^ 2) ∧
    (T'.bg (k + 1) ts).sigma κ * R.a t * (1 + T'.childZ k t ^ 2) ≤ 1.015 * T'.sigmaFlat k ∧
    0.992 * T'.sigmaFlat k ≤ (T'.bg (k + 1) ts).sigma κ * R.b t ∧
    (T'.bg (k + 1) ts).sigma κ * R.b t ≤ 1.001 * T'.sigmaFlat k := by
  obtain ⟨hκ, hk, htk, ht0D, htks, _, htInk1, _, _, hlay, -, -, -, _, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have htI : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))) := Ioo_subset_Icc_self ht
  have htts : t ≤ ts := ht.2.le.trans (min_le_left _ _)
  obtain ⟨-, _, hy, -, -, -, -, -, -, -, -, -, -, hz'⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  have hξ0 := hpos t htI
  have hz := hz' hξ0
  obtain ⟨hG1, hG2, hA1, hA2, hA0pos⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  obtain ⟨hzI, hprod, hξ00, ⟨hlo, hhi⟩, -, -⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hwf t htI
    (fun u hu ↦ hpos u ⟨hu.1, hu.2.trans htI.2⟩)
  obtain ⟨hTeq, hTneg, hN, hA⟩ :=
    chain_drive_window_aux_Theta NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  obtain ⟨-, -, -, hAt0⟩ :=
    chain_drive_window_aux_Theta NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec (T.t k)
        ⟨le_rfl, le_min htks ht0D.le⟩
  obtain ⟨hz1, hz2, -, -⟩ := hzI t ⟨htI.1, le_rfl⟩
  obtain ⟨-, -, hy0, -⟩ := chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩
  obtain ⟨-, hb, ha⟩ := WindowKit.child_coeff_band_aux_coef T' (k + 1) (by omega) ts t R hR
    ⟨by rw [htInk1]; exact ht.1.le, htts⟩
  obtain ⟨-, -, hσ, -⟩ := WindowKit.child_coeff_band_aux_bg T' (k + 1) ts t htts
      (by rw [htInk1]; exact htks)
  have hAflat0 : T'.Aflat k = -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T.t k) 1 := by
    unfold TowerData.Aflat; rw [htk]; exact hAt0
  have hΘN : 0 < -(T'.Theta k (T.t k)) * T'.N k := mul_pos (neg_pos.2 hTneg) hN
  have hn := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).2.2.2.2
  have hξ1le : |T'.xiN (k + 1) t 1| ≤ T'.xiN (k + 1) t 0 := by
    rw [hz] at hz1 hz2
    rw [abs_le]; constructor
    · have := (le_div_iff₀ hξ0).1 hz1; linarith
    · have := (div_le_iff₀ hξ0).1 hz2; linarith
  have hnorm : ‖T'.xiN (k + 1) t‖ ≤ 1.4143 * T'.xiN (k + 1) t 0 := by
    have h1 : T'.xiN (k + 1) t 1 ^ 2 ≤ T'.xiN (k + 1) t 0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hξ1le 2; rwa [sq_abs] at this
    have hsq : ‖T'.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.xiN (k + 1) t 0) ^ 2 := by
      rw [hn, show (1.4143 * T'.xiN (k + 1) t 0) ^ 2 = 2.00024449 * T'.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  have hPpos : 0 < T'.xiN k t 1 / T'.xiN k (T.t k) 1 := div_pos hy hy0
  have hQpos : 0 < T'.xiN (k + 1) t 0 * T'.xiN k t 1 / T'.xiN k (T.t k) 1 :=
    div_pos (mul_pos hξ0 hy) hy0
  rw [hξ00, one_mul] at hprod
  rw [hA] at hA1 hG1
  obtain ⟨hP1, hP2, hQ1, hQ2, hρ1, hs1, hs2, hAf4pos⟩ :=
    WindowKit.child_coeff_band_aux_sizes _ _ _ _ _ _ _ _ hA0pos hξ0
    hPpos hQpos hA1 hG1 hnorm hG2 hlo hhi hprod
  obtain ⟨hid1, hid2⟩ := WindowKit.child_coeff_band_aux_ident κ (T'.Aflat k)
      (-(T'.Theta k (T.t k)) * T'.N k)
    (T'.xiN k t 1) (T'.xiN k (T.t k) 1) (T'.xiN (k + 1) t 0) (T'.xiN (k + 1) t 1)
    (-(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t))) (T'.Aflat4 (k + 1)) hκ
      hΘN hy hy0 hξ0
    hAf4pos hAflat0
  rw [hσ, ha, hb, hn, hz, hid1, hid2]
  exact WindowKit.child_coeff_band_aux_arith (T'.sigmaFlat k) _ _ _ _ hσk hP1 hP2 hQ1
      hQ2 hρ1 hs1 hs2

/-- An abstract exit bound: along a sweep from `-1` to `1` with the given bands, the amplitude pair
ends with positive `G` and `|W / G - sqrt 2| ≤ 1/50`. -/
theorem chain_drive_window_aux_exit_abstract (G W Z P Q ζ : ℝ → ℝ)
    (t0 tD σk ρ ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD) (hρ : (1e10 : ℝ) ≤ ρ)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm) (hωp : ωp * Real.sqrt ρ ≤ 2.68)
    (hμm : 0 ≤ μm ∧ μm ≤ 1 / 1000) (hμp : 0 ≤ μp ∧ μp ≤ 3 / 200)
    (hνm : 0 ≤ νm ∧ νm ≤ 1 / 125) (hνp : 0 ≤ νp ∧ νp ≤ 1 / 1000)
    (hZ0 : Z t0 = -1) (hZ1 : Z tD = 1) (hG0 : G t0 = 1) (hW0 : W t0 = 0) :
    0 < G tD ∧ 0 ≤ W tD ∧ |W tD / G tD - Real.sqrt 2| ≤ 1 / 50 := by
  have hw := window_gain_lower_of_bands_aux1 G W Z P Q ζ t0 tD σk ωm ωp μm μp νm νp hσ ht
      hcG hcW hcZ hdZ
    hdG hdW hband hfeed htorque hωm ⟨hμm.1, by linarith [hμm.2]⟩ hμp.1 hνm.1 hνp.1 hZ0 hZ1
  set Tw := σk * (tD - t0) with hTw
  have hs : (1e5 : ℝ) ≤ Real.sqrt ρ := by
    rw [show (1e5 : ℝ) = Real.sqrt
        1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ
  have hs0 : 0 < Real.sqrt ρ := lt_of_lt_of_le (by norm_num) hs
  have hmid : Tw / 2 ∈ Ioo 0 Tw := ⟨by linarith [hw.T_pos], by linarith [hw.T_pos]⟩
  have hωmp : ωm ≤ ωp := le_trans (hw.band _ hmid).1 (hw.band _ hmid).2
  have hωp0 : 0 < ωp := lt_of_lt_of_le hωm hωmp
  have hωp1 : ωp ≤ 2.68 / Real.sqrt ρ := by rw [le_div_iff₀ hs0]; exact hωp
  have hωp2 : ωp ≤ 1 / 1000 := hωp1.trans (by rw [div_le_iff₀ hs0]; linarith)
  obtain ⟨htrap, hclimb⟩ := Fan.pert_constants ωp μm μp νm νp hωp2 hμm.1 hμm.2 hμp.2
    hνm.2 hνp.2
  have hclimb0 : 0 < Fan.pertClimb 1 μp νm (1 / 50) := lt_of_lt_of_le (by norm_num) hclimb
  have hρ1 : Fan.eigenSlope 1 = Real.sqrt 2 := by unfold Fan.eigenSlope; norm_num
  have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have htstar : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := by
    rw [div_le_iff₀ hclimb0, hρ1]; nlinarith
  obtain ⟨-, -, -, -, hT1, -⟩ := Fan.pert_sweep _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
  have hTlong : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) < Tw := by
    have h1 : 2 * 1 / (2.68 / Real.sqrt ρ) ≤ 2 * 1 / ωp :=
      div_le_div_of_nonneg_left (by norm_num) hωp0 hωp1
    have h2 : 2 * 1 / (2.68 / Real.sqrt ρ) = 2 * Real.sqrt ρ / 2.68 := by field_simp
    have h3 : (354 : ℝ) < 2 * Real.sqrt ρ / 2.68 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.68)]
      linarith only [hs]
    calc Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := htstar
      _ < 2 * Real.sqrt ρ / 2.68 := h3
      _ = 2 * 1 / (2.68 / Real.sqrt ρ) := h2.symm
      _ ≤ 2 * 1 / ωp := h1
      _ ≤ Tw := hT1
  have hΘ0 : 0 < G (t0 + 0 / σk) := by rw [zero_div, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ W (t0 + 0 / σk) := by rw [zero_div, add_zero, hW0]
  have hbelow : W (t0 + 0 / σk) / G (t0 + 0 / σk) ≤ Fan.eigenSlope (Z (t0 + 0 / σk)) + 1 / 50 := by
    rw [zero_div, add_zero, hW0, zero_div]; unfold Fan.eigenSlope; positivity
  obtain ⟨hpos, -, -, hexit, -, -, -, -, -⟩ :=
    Fan.gapWindowPert_capture_growth _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
    (1 / 50) (by norm_num) (by norm_num) htrap hclimb0 hTlong hΘ0 hW0' hbelow
  have hTD : t0 + Tw / σk = tD := by rw [hTw, mul_div_cancel_left₀ _ hσ.ne']; ring
  simp only [hTD] at hpos hexit
  have hTmem : Tw ∈ Icc 0 Tw := right_mem_Icc.2 hw.T_pos.le
  obtain ⟨hGpos, hWnn⟩ := hpos Tw hTmem
  rw [hTD] at hGpos hWnn
  rw [hρ1] at hexit
  exact ⟨hGpos, hWnn, hexit⟩

/-- At the manoeuvre start the child's growth is positive and `|whatD / growth - sqrt 2| ≤ 1/50`. -/
private theorem chain_drive_window_aux_exit {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hms : T'.manStart (k + 1) ≤ ts)
    (hpos : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), 0 < T'.xiN (k + 1) u 0) :
    0 < T'.growth (k + 1) (T'.manStart (k + 1)) ∧ 0 ≤ T'.whatD (k + 1) (T'.manStart (k + 1)) ∧
    |T'.whatD (k + 1) (T'.manStart (k + 1)) / T'.growth (k + 1) (T'.manStart (k + 1)) -
        Real.sqrt 2| ≤ 1 / 50 := by
  obtain ⟨hκ, hk, _, ht0D, htks, htst, htInk1, _, _, hlay, -, -, -, hψ0, hσpos, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  set ms := T'.manStart (k + 1)
  have hmin : min ts ms = ms := min_eq_right hms
  have hmst1 : ms ≤ t₁ := hms.trans htst
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  have hode := WindowKit.lever_shear_zero_on_window_aux_ode T' (k + 1) ts R hR
      (by rw [htInk1]; exact htks)
  rw [htInk1] at hode
  set σ := (T'.bg (k + 1) ts).sigma κ
  have hcG : ContinuousOn (T'.growth (k + 1)) (Icc (T.t k) ms) :=
    fun t ht ↦ ((hode t ⟨ht.1, ht.2.trans hms⟩).1.continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hms)
  have hcW : ContinuousOn (T'.whatD (k + 1)) (Icc (T.t k) ms) :=
    fun t ht ↦ ((hode t ⟨ht.1, ht.2.trans hms⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hms)
  have hint : ∀ t ∈ Ioo (T.t k) ms, Icc (T.t k) ts ∈ nhds t := fun t ht ↦
    Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hms)
  have hdG : ∀ t ∈ Ioo (T.t k) ms,
      HasDerivAt (T'.growth (k + 1)) ((σ * R.a t) * T'.whatD (k + 1) t) t :=
    fun t ht ↦ (hode t ⟨ht.1.le, ht.2.le.trans hms⟩).1.hasDerivAt (hint t ht)
  have hdW : ∀ t ∈ Ioo (T.t k) ms,
      HasDerivAt (T'.whatD (k + 1)) ((σ * R.b t) * T'.growth (k + 1) t) t :=
    fun t ht ↦ (hode t ⟨ht.1.le, ht.2.le.trans hms⟩).2.hasDerivAt (hint t ht)
  obtain ⟨_, -, -, -, hζ, hzc⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hwf ms
    (by rw [hmin]; exact ⟨ht0D.le, le_rfl⟩) (fun u hu ↦ hpos u (by rw [hmin]; exact hu))
  have hdZ : ∀ t ∈ Ioo (T.t k) ms, HasDerivAt (T'.childZ k) (deriv (T'.childZ k) t) t :=
    fun t ht ↦ by obtain ⟨ζt, hd, -, -⟩ := hζ t ht; exact hd.differentiableAt.hasDerivAt
  have hband : ∀ t ∈ Ioo (T.t k) ms, 2.0987 / Real.sqrt (T.rho k) * T'.sigmaFlat k ≤
      deriv (T'.childZ k) t ∧
      deriv (T'.childZ k) t ≤ 2.6664 / Real.sqrt (T.rho k) * T'.sigmaFlat k := by
    intro t ht
    obtain ⟨ζt, hd, h1, h2⟩ := hζ t ht
    rw [hd.deriv]
    have hρpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
    have hsqσ : ∀ i, T'.sigmaFlat i = Real.sqrt κ * Real.sqrt (T'.Aflat i) :=
      fun i ↦ Real.sqrt_mul hκ.le _
    have hσk_eq : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
      rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hlay (k - 1) (by omega)).1.le]
      congr 2
      rw [(hlay k le_rfl).2.1, (hlay (k - 1) (by omega)).2.1]
      unfold TowerData.rho
      field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
    have hsρ : 0 < Real.sqrt (T.rho k) := Real.sqrt_pos.2 hρpos
    rw [hσk_eq]
    constructor
    · rw [show 2.0987 / Real.sqrt (T.rho k) * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) =
        2.0987 * T'.sigmaFlat (k - 1) by field_simp]
      exact h1
    · rw [show 2.6664 / Real.sqrt (T.rho k) * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) =
        2.6664 * T'.sigmaFlat (k - 1) by field_simp]
      exact h2
  have hbands := fun t (ht : t ∈ Ioo (T.t k) ms) ↦
    chain_drive_window_aux_bands NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hwf R
      hR hpos t (by rw [hmin]; exact ht)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hz0, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
      (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hz1 : T'.childZ k ms = 1 := by
    have h := hrun.2.2.2.2.2.2.2.1 hmst1
    rw [hX, one_mul] at h
    unfold TowerData.childZ; rw [h, div_self hψ0.ne']
  have hJ : T.t k ∈ Icc (T'.bg (k + 1) ts).tIn (T'.bg (k + 1) ts).τ := by
    change T.t k ∈ Icc (T'.tIn (k + 1)) ts; rw [htInk1]; exact ⟨le_rfl, htks⟩
  have hinit : T'.Rhat (k + 1) (T.t k) (T'.tIn (k + 1)) = ContinuousLinearMap.id ℝ R2 := by
    have h := R.prop.init (T.t k) hJ
    have h2 := hR.Rhat_eq (T'.tIn (k + 1)) (by rw [htInk1]; exact ⟨le_rfl, htks⟩) (T.t k)
        (by rw [htInk1]; exact ⟨le_rfl, htks⟩)
    rw [← h2, htInk1]; exact h
  have hG0 : T'.growth (k + 1) (T.t k) = 1 := by
    unfold TowerData.growth; rw [hinit]; simp [e]
  have hW0 : T'.whatD (k + 1) (T.t k) = 0 := by
    unfold TowerData.whatD; rw [hinit]; simp [e]
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have hρ10 : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
  have hsρ : 0 < Real.sqrt (T.rho k) := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) hρ10)
  exact chain_drive_window_aux_exit_abstract (T'.growth (k + 1)) (T'.whatD (k + 1)) (T'.childZ k)
    (fun t ↦ σ * R.a t) (fun t ↦ σ * R.b t) (deriv (T'.childZ k)) (T.t k) ms
      (T'.sigmaFlat k) (T.rho k)
    (2.0987 / Real.sqrt (T.rho k)) (2.6664 / Real.sqrt (T.rho k)) (1 / 1000) (3 / 200)
      (1 / 125) (1 / 1000)
    hσk ht0D hρ10 hcG hcW hzc hdZ hdG hdW hband
    (fun t ht ↦ by obtain ⟨h1, h2, -, -⟩ := hbands t ht; exact ⟨by linarith, by linarith⟩)
    (fun t ht ↦ by obtain ⟨-, -, h3, h4⟩ := hbands t ht; exact ⟨by linarith, by linarith⟩)
    (div_pos (by norm_num) hsρ) (by rw [div_mul_cancel₀ _ hsρ.ne']; norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
    hz0 hz1 hG0 hW0

set_option maxHeartbeats 400000 in
-- 229091 heartbeats: 13 `norm_num`, 12 `linarith`, 4 `nlinarith`; 150-line proof, 17-line statement
/-- The free window delivers a box point: the child's tilt at most `1/100`, the parent's gradient at
most `e^0.0064 Aflat k`, and the scaled landing ratio in `[0, 3/2]` at the manoeuvre start. -/
private theorem chain_drive_window_aux_box {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hms : T'.manStart (k + 1) ≤ ts)
    (hposAll : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), 0 < T'.xiN (k + 1) u 0) :
    0 < T'.growth (k + 1) (T'.manStart (k + 1)) ∧ 0 ≤ T'.whatD (k + 1) (T'.manStart (k + 1)) ∧
      |T'.whatD (k + 1) (T'.manStart (k + 1)) / T'.growth (k + 1) (T'.manStart (k + 1)) -
          Real.sqrt 2| ≤ 1 / 50 ∧
      T'.psi0 (k + 1) ≤ 1 / 100 ∧ T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k ∧
      T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
          T'.growth (k + 1) (T'.manStart (k + 1)) ∈
        Icc (0 : ℝ) (3 / 2) := by
  obtain ⟨hκ, _, htk, ht0D, htks, htst, _, _, _, hlay, -, -, -, hψ0, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨-, -, hy0, -⟩ := chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩
  have hSR := hD.state.1
  obtain ⟨hG, hW, hrat⟩ := chain_drive_window_aux_exit NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hwf hms hposAll
  have hminms : min ts (T'.manStart (k + 1)) = T'.manStart (k + 1) := min_eq_right hms
  have hmsI : T'.manStart (k + 1) ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))) := by
    rw [hminms]; exact ⟨ht0D.le, le_rfl⟩
  have hψsmall : T'.psi0 (k + 1) ≤ 1 / 100 := by
    obtain ⟨fA, ρ, hGL, hfA, _, hθ⟩ :=
      TowerEstimates.TowerData.schedule_prefix T k hSR.toStateCore
    obtain ⟨hA5, -, -, -, hsmall, hnn⟩ := Schedule.steer_small_facts_aux fA ρ hGL
    have hθb : 0 ≤ T.steerSched (k + 1) ∧ T.steerSched (k + 1) ≤ 0.3182 := by
      rw [← hθ (k + 1) le_rfl]
      refine ⟨hnn _, ?_⟩
      by_cases h2 : k + 1 ≤ 2
      · unfold Schedule.steerR; rw [ite_eq_left h2]
        have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
        rw [div_le_iff₀ (by positivity)]; nlinarith
      · have := hsmall k (by omega); linarith
    obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
    have hA1 := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    rw [le_div_iff₀ (hlay k le_rfl).1] at hA1
    have hpin := (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 (hms.trans htst)).1
    have hfr : (1e5 : ℝ) ≤ κ * T'.Aflat k := by
      rw [(hlay k le_rfl).2.1]; change (1e5 : ℝ) ≤ T.frakA k; rw [← hfA k le_rfl]; exact hA5 k
    have he : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
    have ham : (99900 : ℝ) ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
      have h2 := mul_le_mul_of_nonneg_left hA1 hκ.le
      have h3 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ κ * T'.Aflat k)
      nlinarith
    have hψeq : T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ)) := by
      change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
      rw [hrun.2.2.1, hpin]; rfl
    have hr : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
        (99900 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) ham (by norm_num)
    have hnum : (99900 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.0216 := by cega
    rw [hψeq]
    calc T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
          0.3182 * 0.0216 :=
          mul_le_mul hθb.2 (hr.trans hnum) (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  obtain ⟨-, hAf4, -, -, hA0pos⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
        (T'.manStart (k + 1)) hmsI
  obtain ⟨-, hTneg, hN, hAms⟩ :=
    chain_drive_window_aux_Theta NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
        (T'.manStart (k + 1)) hmsI
  obtain ⟨-, -, -, hAt0⟩ :=
    chain_drive_window_aux_Theta NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec (T.t k)
        ⟨le_rfl, le_min htks ht0D.le⟩
  obtain ⟨-, hprod_ms, hξ00', ⟨hylo_ms, hyhi_ms⟩, -, -⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hwf
      (T'.manStart (k + 1)) hmsI (fun u hu ↦ hposAll u ⟨hu.1, hu.2.trans hmsI.2⟩)
  obtain ⟨-, hvert_ms, hy_ms, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
        (T'.manStart (k + 1)) hmsI
  have hξ0ms := hposAll (T'.manStart (k + 1)) hmsI
  have hkhat_ms : T'.khat k (T'.manStart (k + 1)) = T'.xiN (k + 1) (T'.manStart (k + 1)) 0 := by
    unfold TowerData.khat
    rw [hvert_ms, norm_smul, Real.norm_eq_abs, abs_of_pos hy_ms]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one, smul_smul, inv_mul_cancel₀ hy_ms.ne', one_smul,
      (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) (T'.manStart (k + 1)))).1]
  have hξ0lo : 0.993 ≤ T'.xiN (k + 1) (T'.manStart (k + 1)) 0 := by
    rw [hξ00', one_mul] at hprod_ms
    have hypos : 0 < T'.xiN k (T'.manStart (k + 1)) 1 / T'.xiN k (T.t k) 1 := div_pos hy_ms hy0
    have hw : T'.xiN (k + 1) (T'.manStart (k + 1)) 0 =
        (T'.xiN (k + 1) (T'.manStart (k + 1)) 0 * T'.xiN k (T'.manStart (k + 1))
          1 / T'.xiN k (T.t k) 1) /
        (T'.xiN k (T'.manStart (k + 1)) 1 / T'.xiN k (T.t k) 1) := by field_simp
    have hlogξ : Real.log (T'.xiN (k + 1) (T'.manStart (k + 1)) 0) =
        Real.log (T'.xiN (k + 1) (T'.manStart (k + 1)) 0 * T'.xiN k (T'.manStart (k + 1))
          1 / T'.xiN k (T.t k) 1) -
        Real.log (T'.xiN k (T'.manStart (k + 1)) 1 / T'.xiN k (T.t k) 1) := by cas
    obtain ⟨p1, p2⟩ := abs_le.1 hprod_ms
    have hl1 : -(0.00636 : ℝ) ≤ Real.log (T'.xiN (k + 1) (T'.manStart (k + 1)) 0) := by
      rw [hlogξ]; linarith
    have hl2 : Real.log (T'.xiN (k + 1) (T'.manStart (k + 1)) 0) ≤ 2.9e-5 := by rw [hlogξ]; linarith
    obtain ⟨q1, -⟩ := WindowKit.child_coeff_band_aux_expb _ 0.00636 2.9e-5 hξ0ms hl1
        hl2 (by norm_num)
    linarith
  have hc : 0 < -(T'.Theta k (T.t k)) * T'.N k := mul_pos (neg_pos.2 hTneg) hN
  have hyr : T'.xiN k (T'.manStart (k + 1)) 1 ≤ 1.00639 * T'.xiN k (T.t k) 1 := by
    have hP : 0 < T'.xiN k (T'.manStart (k + 1)) 1 / T'.xiN k (T.t k) 1 := div_pos hy_ms hy0
    obtain ⟨-, h2⟩ := WindowKit.child_coeff_band_aux_expb _ 1.4e-5 0.00634 hP hylo_ms
        hyhi_ms (by norm_num)
    have h3 : T'.xiN k (T'.manStart (k + 1)) 1 / T'.xiN k (T.t k) 1 ≤ 1.00639 := by linarith
    rwa [div_le_iff₀ hy0] at h3
  have hAflat_eq : T'.Aflat k = -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T.t k) 1 := by
    unfold TowerData.Aflat; rw [htk]; exact hAt0
  have hAms_le : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ 1.0064 * (κ * T'.Aflat4 (k + 1)) := by
    rw [hAms]
    have h1 : -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T'.manStart (k + 1)) 1 ≤
        1.00639 * T'.Aflat k := by
      rw [hAflat_eq]; have := mul_le_mul_of_nonneg_left hyr hc.le; linarith
    have h2 := (abs_le.1 hAf4).1
    have h3 : 1.00639 * T'.Aflat k ≤ 1.0064 * T'.Aflat4 (k + 1) := by linarith
    calc κ * (-(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T'.manStart (k + 1)) 1) ≤
          κ * (1.00639 * T'.Aflat k) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
      _ ≤ κ * (1.0064 * T'.Aflat4 (k + 1)) := mul_le_mul_of_nonneg_left h3 hκ.le
      _ = 1.0064 * (κ * T'.Aflat4 (k + 1)) := by ring
  have hAf4pos : 0 < T'.Aflat4 (k + 1) := by
    have hlo := (abs_le.mp hAf4).1
    linarith only [hlo, hA0pos]
  have hsq : Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤
      1.0032 * Real.sqrt (κ * T'.Aflat4 (k + 1)) := by
    have h1 := Real.sqrt_le_sqrt hAms_le
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 1.0064 by norm_num)] at h1
    have h2 : Real.sqrt 1.0064 ≤ 1.0032 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hden : 0 < Real.sqrt (κ * T'.Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hAf4pos)
  have hLS : 0 ≤ T'.levelScale k ∧ T'.levelScale k ≤ 1.011 := by
    have hls : T'.levelScale k = Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) /
        (Real.sqrt (κ * T'.Aflat4 (k + 1)) * T'.khat k (T'.manStart (k + 1))) := by rfl
    rw [hls, hkhat_ms]
    constructor
    · positivity
    · rw [div_le_iff₀ (mul_pos hden hξ0ms)]
      calc Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤
            1.0032 * Real.sqrt (κ * T'.Aflat4 (k + 1)) := hsq
        _ ≤ 1.011 * (Real.sqrt (κ * T'.Aflat4 (k + 1)) *
            T'.xiN (k + 1) (T'.manStart (k + 1)) 0) := by
            nlinarith [hden.le, mul_le_mul_of_nonneg_left hξ0lo hden.le]
  have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨_, r2⟩ := abs_le.1 hrat
  have hratio_nn : 0 ≤ T'.whatD (k + 1) (T'.manStart (k + 1)) /
      T'.growth (k + 1) (T'.manStart (k + 1)) :=
    div_nonneg hW hG.le
  have hAexp : T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k := by
    rw [← (hlay k le_rfl).2.1, hAms, hAflat_eq]
    have he : (1.00639 : ℝ) ≤ Real.exp 0.0064 := by
      have := Real.add_one_le_exp (0.0064 : ℝ); linarith
    have h1 := mul_le_mul_of_nonneg_left hyr hc.le
    have h2 :=
      mul_le_mul_of_nonneg_right he
          (by positivity : (0 : ℝ) ≤ -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T.t k) 1)
    nlinarith
  refine ⟨hG, hW, hrat, hψsmall, hAexp, ?_, ?_⟩
  · rw [mul_div_assoc]; exact mul_nonneg hLS.1 hratio_nn
  · rw [mul_div_assoc]
    calc T'.levelScale k * (T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)))
        ≤ 1.011 * 1.4343 := mul_le_mul hLS.2 (by linarith) hratio_nn (by norm_num)
      _ ≤ 3 / 2 := by norm_num

/-- The window of the drive: on the free window the child sweeps, and at the manoeuvre start the
stage sits at a box point of the reduced equation. -/
theorem chain_drive_window {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed) :
    (∀ s ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))),
      T'.tauTilt k s = 0 ∧ T'.Omega k s = 0 ∧ T'.xiN k s = (T'.xiN k s 1) • e 1 ∧ 0 < T'.xiN k s 1 ∧
      0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) ∧ -1 ≤ T'.childZ k s ∧ T'.childZ k s ≤ 1 ∧
      0.993 ≤ T'.khat k s ∧ T'.khat k s ≤ 1.0001) ∧
    min ts (T'.manStart (k + 1)) - T.t k ≤ 0.96 / T.sigmaFlat (k - 1) ∧
    (T'.manStart (k + 1) ≤ ts → T.t k + 0.7 / T.sigmaFlat (k - 1) ≤ T'.manStart (k + 1)) ∧
    (T'.manStart (k + 1) ≤ ts →
      0 < T'.growth (k + 1) (T'.manStart (k + 1)) ∧ 0 ≤ T'.whatD (k + 1) (T'.manStart (k + 1)) ∧
      |T'.whatD (k + 1) (T'.manStart (k + 1)) / T'.growth (k + 1) (T'.manStart (k + 1)) -
          Real.sqrt 2| ≤ 1 / 50 ∧
      T'.psi0 (k + 1) ≤ 1 / 100 ∧ T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k ∧
      T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
          T'.growth (k + 1) (T'.manStart (k + 1)) ∈
        Icc (0 : ℝ) (3 / 2)) := by
  obtain ⟨_, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, hlay, -, -, -, hψ0, hσpos, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  set S := min ts (T'.manStart (k + 1))
  have hSge : T.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hfacts := fun t (ht : t ∈ Icc (T.t k) S) ↦
      chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hshear := fun t (ht : t ∈ Icc (T.t k) S) ↦
      chain_drive_window_aux_shear NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hint := fun τ hτ hpos ↦
      chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
      hrec hwf τ hτ hpos
  have hξ00 := chain_drive_window_aux_entry NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hwf
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  obtain ⟨hξd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts R hR hwf
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) S) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hSts⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hSts)
  have hξc0 : ContinuousOn (fun t ↦ T'.xiN (k + 1) t 0) (Icc (T.t k) S) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξc
  obtain ⟨-, hPDE, -⟩ := hrec S ⟨hSge, hSts⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  obtain ⟨hηd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' k hk S Rk hRk hHk.wf
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.xiN k s 1) (Icc (T.t k) S) := by
    have h : ContinuousOn (T'.xiN k) (Icc (T.t k) S) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le le_rfl)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  have hy0 : 0 < T'.xiN k (T.t k) 1 := (hfacts (T.t k) ⟨le_rfl, hSge⟩).2.2.1
  have hposAll : ∀ t ∈ Icc (T.t k) S, 0 < T'.xiN (k + 1) t 0 :=
    Kit.pos_on_Icc_of_abs_log_le hξc0 hyc (by rw [hξ00]; exact one_pos)
      (fun t ht ↦ (hfacts t ht).2.2.1) (fun τ hτ hpos ↦ (hint τ hτ hpos).2.1)
  obtain ⟨hzS, -, -, -, -, -⟩ := hint S ⟨hSge, le_rfl⟩ hposAll
  have hσeq : T'.sigmaFlat (k - 1) = T.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hσT : 0 < T.sigmaFlat (k - 1) := by rw [← hσeq]; exact hσpos
  refine ⟨fun s hs ↦ ?_, ?_, fun hms ↦ ?_, fun hms ↦ ?_⟩
  · obtain ⟨hτ0, hvert, hy, -⟩ := hfacts s hs
    obtain ⟨-, hΩ0, -⟩ := hshear s hs
    obtain ⟨hz1, hz2, -, -⟩ := hzS s hs
    obtain ⟨-, hprod, -, ⟨hylo, hyhi⟩, -, -⟩ :=
      hint s ⟨hs.1, hs.2⟩ (fun u hu ↦ hposAll u ⟨hu.1, hu.2.trans hs.2⟩)
    have hξ0s := hposAll s hs
    have hkhat : T'.khat k s = T'.xiN (k + 1) s 0 := by
      unfold TowerData.khat
      rw [hvert, norm_smul, Real.norm_eq_abs, abs_of_pos hy]
      have : ‖(e 1 : R2)‖ = 1 := by simp [e]
      rw [this, mul_one, smul_smul, inv_mul_cancel₀ hy.ne', one_smul,
          (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) s)).1]
    have hξ0_bounds : 0.993 ≤ T'.xiN (k + 1) s 0 ∧ T'.xiN (k + 1) s 0 ≤ 1.0001 := by
      rw [hξ00, one_mul] at hprod
      have hypos : 0 < T'.xiN k s 1 / T'.xiN k (T.t k) 1 := div_pos hy hy0
      have hw : T'.xiN (k + 1) s 0 = (T'.xiN (k + 1) s 0 * T'.xiN k s 1 / T'.xiN k (T.t k) 1) /
          (T'.xiN k s 1 / T'.xiN k (T.t k) 1) := by field_simp
      have hlogξ : Real.log (T'.xiN (k + 1) s 0) =
          Real.log (T'.xiN (k + 1) s 0 * T'.xiN k s 1 / T'.xiN k (T.t k) 1) -
          Real.log (T'.xiN k s 1 / T'.xiN k (T.t k) 1) := by
        conv_lhs => rw [hw]
        exact Real.log_div (div_pos (mul_pos hξ0s hy) hy0).ne' hypos.ne'
      obtain ⟨p1, p2⟩ := abs_le.1 hprod
      have hl1 : -(0.00636 : ℝ) ≤ Real.log (T'.xiN (k + 1) s 0) := by rw [hlogξ]; linarith
      have hl2 : Real.log (T'.xiN (k + 1) s 0) ≤ 2.9e-5 := by rw [hlogξ]; linarith
      obtain ⟨q1, q2⟩ := WindowKit.child_coeff_band_aux_expb (T'.xiN (k + 1) s 0) 0.00636 2.9e-5
          hξ0s hl1 hl2 (by norm_num)
      constructor <;> nlinarith
    refine ⟨hτ0, hΩ0, hvert, hy, ?_, hz1, hz2, by rw [hkhat]; exact hξ0_bounds.1,
        by rw [hkhat]; exact hξ0_bounds.2⟩
    rw [hvert, inner_smul_right, (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) s)).1]
    exact mul_pos hy hξ0s
  · obtain ⟨-, hz2, hdur, -⟩ := hzS S ⟨hSge, le_rfl⟩
    have h1 : T'.sigmaFlat (k - 1) * (S - T.t k) ≤ 0.953 := by linarith
    rw [hσeq] at h1
    change S - T.t k ≤ 0.96 / T.sigmaFlat (k - 1)
    rw [le_div_iff₀ hσT]; linarith
  · have hSeq : S = T'.manStart (k + 1) := min_eq_right hms
    have hzout : T'.childZ k (T'.manStart (k + 1)) = 1 := by
      have h := hrun.2.2.2.2.2.2.2.1 (hms.trans htst)
      have hX : TowerData.entryXOf (k + 1) = 1 := by
        unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
      rw [hX, one_mul] at h
      unfold TowerData.childZ; rw [h, div_self hψ0.ne']
    obtain ⟨-, -, -, hupp⟩ := hzS S ⟨hSge, le_rfl⟩
    rw [hSeq, hzout] at hupp
    rw [hσeq] at hupp
    have h2 : 0.7 / T.sigmaFlat (k - 1) ≤ T'.manStart (k + 1) - T.t k := by
      rw [div_le_iff₀ hσT]; linarith
    linarith
  · exact chain_drive_window_aux_box NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
        hwf hms hposAll

/-- On the free window the parent's wave vector keeps its length within `e^(-1.4e-5)` and
`e^0.00634` of its parked value. -/
theorem chain_drive_window_stretch {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed) :
    ∀ s ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))),
      Real.exp (-1.4e-5) * ‖T'.xiN k (T.t k)‖ ≤ ‖T'.xiN k s‖ ∧
      ‖T'.xiN k s‖ ≤ Real.exp 0.00634 * ‖T'.xiN k (T.t k)‖ := by
  intro s hs
  obtain ⟨hwin, -, -, -⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hwf
  have hpos : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), 0 < T'.xiN (k + 1) u 0 := by
    intro u hu
    obtain ⟨-, -, hvert, hy, hinner, -⟩ := hwin u hu
    rw [hvert, inner_smul_right,
        (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) u)).1] at hinner
    exact pos_of_mul_pos_right hinner hy.le
  have hnorm : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), ‖T'.xiN k u‖ = T'.xiN k u 1 ∧
      0 < T'.xiN k u 1 := by
    intro u hu
    obtain ⟨-, -, hvert, hy, -⟩ := hwin u hu
    refine ⟨?_, hy⟩
    have h1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    calc ‖T'.xiN k u‖ = ‖T'.xiN k u 1 • (e 1 : R2)‖ := congrArg _ hvert
      _ = T'.xiN k u 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy, h1, mul_one]
  obtain ⟨hns, hys⟩ := hnorm s hs
  obtain ⟨hn0, hy0⟩ := hnorm (T.t k) ⟨le_rfl, hs.1.trans hs.2⟩
  obtain ⟨-, -, -, ⟨hlo, hhi⟩, -, -⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts hrec hwf s hs
      (fun u hu ↦ hpos u ⟨hu.1, hu.2.trans hs.2⟩)
  have hq : 0 < T'.xiN k s 1 / T'.xiN k (T.t k) 1 := div_pos hys hy0
  have h1 : Real.exp (-1.4e-5) ≤ T'.xiN k s 1 / T'.xiN k (T.t k) 1 := by
    have := Real.exp_le_exp.2 hlo; rwa [Real.exp_log hq] at this
  have h2 : T'.xiN k s 1 / T'.xiN k (T.t k) 1 ≤ Real.exp 0.00634 := by
    have := Real.exp_le_exp.2 hhi; rwa [Real.exp_log hq] at this
  rw [hns, hn0]
  rw [le_div_iff₀ hy0] at h1
  rw [div_le_iff₀ hy0] at h2
  exact ⟨h1, h2⟩

/-- On the free window the vorticity of layer `k - 1` integrates to at most `2.03`. -/
theorem chain_drive_window_sweep {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed) :
    ∫ t' in (T.t k)..(min ts (T'.manStart (k + 1))), |T'.Omega (k - 1) t'| ≤ 2.03 := by
  set S := min ts (T'.manStart (k + 1))
  by_cases hI : IntervalIntegrable (fun t' ↦ |T'.Omega (k - 1) t'|) MeasureTheory.volume (T.t k) S
  swap
  · rw [intervalIntegral.integral_undef hI]; norm_num
  obtain ⟨_, hk, -, ht0D, htks, htst, htInk1, -, -, -, -, -, -, -, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSge : T.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  obtain ⟨hwin, -, -, -⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hwf
  have hpos : ∀ u ∈ Icc (T.t k) S, 0 < T'.xiN (k + 1) u 0 := by
    intro u hu
    obtain ⟨-, -, hvert, hy, hinner, -⟩ := hwin u hu
    rw [hvert, inner_smul_right,
        (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) u)).1] at hinner
    exact pos_of_mul_pos_right hinner hy.le
  have hfacts := fun t (ht : t ∈ Icc (T.t k) S) ↦
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hz : ∀ t ∈ Icc (T.t k) S, T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0 :=
    fun t ht ↦ (hfacts t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 (hpos t ht)
  obtain ⟨hzS, -, -, -, -, hzc⟩ :=
    chain_drive_window_aux_interval NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
    ts hts hrec hwf S ⟨hSge, le_rfl⟩ hpos
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨R, hR, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  obtain ⟨hξd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts R hR hwf
  rw [htInk1] at hξd
  set Dc : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.bg (k + 1) ts).D t
  set ξ : ℝ → R2 := T'.xiN (k + 1)
  set ζ : ℝ → ℝ := fun t ↦
    ((-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 1 * ξ t 0 -
      ξ t 1 * (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 0) /
      (ξ t 0) ^ 2
  have hξat : ∀ t ∈ Ioo (T.t k) S,
      HasDerivAt ξ (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) t := by
    intro t ht
    have htlt : t < ts := lt_of_lt_of_le ht.2 hSts
    exact (hξd t ⟨ht.1.le, htlt.le⟩).hasDerivAt (Icc_mem_nhds ht.1 htlt)
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun τ ↦ u τ i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hζd : ∀ t ∈ Ioo (T.t k) S, HasDerivAt (T'.childZ k) (ζ t) t := by
    intro t ht
    have h1 := hcoord (hξat t ht) 1
    have h0 := hcoord (hξat t ht) 0
    have hq := h1.div h0 (hpos t (Ioo_subset_Icc_self ht)).ne'
    have hev : T'.childZ k =ᶠ[nhds t] ((fun τ ↦ ξ τ 1) / fun τ ↦ ξ τ 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change _ = ξ s 1 / ξ s 0
      exact hz s hs
    exact hq.congr_of_eventuallyEq hev
  have hpt : ∀ t ∈ Ioo (T.t k) S, 0.99 * |T'.Omega (k - 1) t| ≤ ζ t := by
    intro t ht
    obtain ⟨hz1, hz2, -, -⟩ := hzS t (Ioo_subset_Icc_self ht)
    have habs : |T'.childZ k t| ≤ 1 := abs_le.2 ⟨hz1, hz2⟩
    obtain ⟨br, Rr, hζeq, hbr1, -, hR, hΩlo, hσ0⟩ :=
      chain_drive_window_aux_core NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
        (hpos t (Ioo_subset_Icc_self ht)) 1 le_rfl habs
    have hζt : ζ t = T'.Omega (k - 1) t * br + Rr := hζeq
    have hΩ0 : 0 ≤ T'.Omega (k - 1) t := le_trans (by positivity) hΩlo
    have hbr : 0.9937 ≤ br := by norm_num at hbr1 ⊢; linarith
    have hRlo : -(((1 + 1) * 2.904e-5 + (2 + 2 * 1) * 2.71e-8 + (1 + 1) ^ 2 * 1e-5) *
        T'.sigmaFlat (k - 1)) ≤ Rr :=
      (abs_le.1 hR).1
    have h1 : 0.9937 * T'.Omega (k - 1) t ≤ T'.Omega (k - 1) t * br := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbr hΩ0
    rw [abs_of_nonneg hΩ0, hζt]
    norm_num at hRlo ⊢
    nlinarith [hΩlo, hσ0]
  have hIon : MeasureTheory.IntegrableOn (fun t' ↦ |T'.Omega (k - 1) t'|) (Icc (T.t k) S)
      MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hSge).1 hI
  have hφ : MeasureTheory.IntegrableOn (fun t' ↦ 0.99 * |T'.Omega (k - 1) t'|) (Icc (T.t k) S)
      MeasureTheory.volume :=
    hIon.const_mul _
  have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hSge hzc
    (fun x hx ↦ (hζd x hx).hasDerivWithinAt) hφ hpt
  obtain ⟨-, hzS1, -, -⟩ := hzS S ⟨hSge, le_rfl⟩
  obtain ⟨hz0, -, -, -⟩ := hzS (T.t k) ⟨le_rfl, hSge⟩
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

end Tower
end BoussinesqBlowup
