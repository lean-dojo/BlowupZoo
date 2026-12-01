/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.StageStep.NextStage.StageFamily.Uniqueness
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.Evolution.MemberRuns.PostCrossing
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.StageStep.NextStage.StandingFacts
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.StageFamily.AmplitudeReset
import CAS.CEGA
public import EulerBlowup.Evolution.MemberRuns.PostCrossing.StageEquations

/-!
# Uniqueness of stage runs and Hessians along node segments

Stage runs of the same member with the stage records agree (`stageRunR_unique`). We bound the
Hessians of the background velocities and of the flat swirl along the segments from the centre to
the nodes (`hCH_of_chain_at_aux_hessV`, `hCH_of_chain_at_aux_hessGam`, `hCH_of_chain_at_aux_hessU`),
the flat swirl through a site Hessian bound (`gamFlat_hessian_on_segment_of_site`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Two runs of the same stage with the same member and the core step facts and post-conditions of
the local step agree up to the earlier of their end times. -/
private theorem stageRunR_unique_of_core {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : TowerData g κc Pr) (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ) (hSR : T.StateRed Cg k)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    (Γ : Evolution.StepConsts k)
    (h₁ : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k c
      pn.β pn.Λ pn.aPrev t₁) (hB₁ : T₁.BaseOKRing Cg b)
    (hΓ₁ : Evolution.StepFactsCore Kop χ₀ hχ T T₁ b k pn c t₁ Γ)
    (post₁ : Evolution.SolvesStagePost Kop χ₀ hχ T T₁ b k pn c t₁ Γ)
    (h₂ : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k c
      pn.β pn.Λ pn.aPrev t₂) (hB₂ : T₂.BaseOKRing Cg b)
    (hΓ₂ : Evolution.StepFactsCore Kop χ₀ hχ T T₂ b k pn c t₂ Γ)
    (post₂ : Evolution.SolvesStagePost Kop χ₀ hχ T T₂ b k pn c t₂ Γ) :
    Evolution.RunsAgreeUpTo T₁ T₂ k (min t₁ t₂) := by
  classical
  set F := Evolution.frameOf T b k pn Γ.box.Tera
  set Z₁ := Evolution.historyOf T T₁ b k pn Γ.box.Tera
  set Z₂ := Evolution.historyOf T T₂ b k pn Γ.box.Tera
  have hFOK := hΓ₁.frameOK
  have hBOK := hΓ₁.boxOK
  have htk₁ : T.pl.t k ≤ t₁ := h₁.2.2.2.1
  have htk₂ : T.pl.t k ≤ t₂ := h₂.2.2.2.1
  have htm₁ : T.pl.t k < T₁.pl.manStart (k + 1) := h₁.2.2.2.2.1
  have h0k : 0 ≤ T.pl.t k := hΓ₁.tk_nonneg
  have hcwt : ∀ m, m ≤ k → ∀ t ∈ Icc 0 (min t₁ t₂), Tower.TowerData.cwt T₁ m t =
      Tower.TowerData.cwt T₂ m t := by
    intro m hm t _
    refine TowerData.cwt_congr_of_slow T₁ T₂ m t fun h0 ↦ ?_
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 h0
    have hA₁ := h₁.1.pl
    have hA₂ := h₂.1.pl
    have hmk : m - 1 + 1 = m := by omega
    have hψ : T₁.pl.psi0 (m - 1 + 1) = T₂.pl.psi0 (m - 1 + 1) := by
      unfold Tower.TowerData.psi0; rw [hmk, (hA₁.params m hm).1, (hA₂.params m hm).1]
    have hms : T₁.pl.manStart (m - 1 + 1) = T₂.pl.manStart (m - 1 + 1) := by
      rw [hmk, (hA₁.times m hm).2, (hA₂.times m hm).2]
    have hmsle : T.pl.manStart m ≤ T.pl.t k := by
      have h := (hSR.man_mem m hm1 hm).2
      exact h.le.trans (hSR.t_mono.monotoneOn (show m ≤ k from hm) (show k ≤ k from le_rfl) hm)
    have hag₁ := Tower.WindowKit.child_sweep_band_aux_agree T.pl T₁.pl k hA₁ hSR.t_mono
    have hag₂ := Tower.WindowKit.child_sweep_band_aux_agree T.pl T₂.pl k hA₂ hSR.t_mono
    have hAg : T₁.pl.Agrad (m - 1) (T₁.pl.manStart (m - 1 + 1)) =
        T₂.pl.Agrad (m - 1) (T₂.pl.manStart (m - 1 + 1)) := by
      rw [hmk, (hA₁.times m hm).2, (hA₂.times m hm).2,
          ((hag₁ (m - 1) (by omega)).1 _ hmsle).2.2.2.2,
        ((hag₂ (m - 1) (by omega)).1 _ hmsle).2.2.2.2]
    unfold Tower.TowerData.slow; rw [hψ, hAg, hms]
  obtain ⟨XMU1, XMU2⟩ := Evolution.members_agree_preCrossing Cg Kop hK χ₀ hχ ηc T T₁ T₂ b
      hηb k pn c c t₁
      t₂ Γ h₁ hB₁ hΓ₁ h₂ hB₂ hΓ₂ hcwt
  by_cases hcase : ∀ sv : ℝ, Evolution.Crossed T₁ k sv → min t₁ t₂ ≤ T₁.pl.ofSlow k sv
  · exact XMU1 (min t₁ t₂) le_rfl hcase
  push Not at hcase
  obtain ⟨sv, hX, hsvτ⟩ := hcase
  have hψ₁ : 0 < T₁.pl.psi0 (k + 1) := hBOK.psi.trans_le hΓ₁.psi_box.1
  have hϖ₁0 : 0 ≤ T₁.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψ₁.le (Real.sqrt_nonneg _)
  have hm₁ : T₁.pl.manStart (k + 1) ≤ T₁.pl.ofSlow k sv := by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hX.1.le hϖ₁0)
  have hms₁ : T₁.pl.manStart (k + 1) ≤ min t₁ t₂ := hm₁.trans hsvτ.le
  have hm₁t₁ : T₁.pl.manStart (k + 1) ≤ t₁ := hms₁.trans (min_le_left _ _)
  have hϖ₁ : 0 < T₁.pl.varpiS k := hBOK.varpi.trans_le (hΓ₁.varpi hm₁t₁).1
  have hsvle₁ : T₁.pl.ofSlow k sv ≤ t₁ := hsvτ.le.trans (min_le_left _ _)
  have h₁' := h₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψs₁, -, -, hman₁, -⟩ := h₁'
  have h₂' := h₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψs₂, -, -, -, -⟩ := h₂'
  obtain ⟨ψr, pe, C₁, SD, -, -, hexc, hCψ⟩ := hman₁ hm₁t₁
  obtain ⟨sv', σv, hpos', hlt', heq', hslope', -, -⟩ := hexc
  obtain ⟨rfl, hS⟩ := Tower.stageRun_unique_aux_slope T₁.pl k t₁ hϖ₁ C₁ sv' σv sv hpos'
      hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hsvle₁
  obtain ⟨hX₂, hS₂, hofsv, hϖeq, hψeq, hmseq⟩ := XMU2 sv' σv hms₁ hX hS hsvτ.le
  have hm₂t₂ : T₂.pl.manStart (k + 1) ≤ t₂ := by rw [hmseq]; exact hms₁.trans (min_le_right _ _)
  have hofs : ∀ s, T₂.pl.ofSlow k s = T₁.pl.ofSlow k s := fun s ↦ by
    unfold Tower.TowerData.ofSlow; rw [hmseq, hϖeq]
  have hcwAll : ∀ t ∈ Icc 0 (min t₁ t₂), ∀ m, m ≤ F.k + 1 → Tower.TowerData.cwt T₂ m t =
      Tower.TowerData.cwt T₁ m t := by
    intro t ht m hm
    have hFk : F.k = k := rfl
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact (hcwt m (by omega) t ht).symm
    · have hm' : m = k + 1 := by omega
      subst hm'
      refine TowerData.cwt_congr_of_slow T₂ T₁ (k + 1) t fun _ ↦ ?_
      rw [Nat.add_sub_cancel, TowerData.slow_congr_of_varpiS T₂ T₁ k hmseq hϖeq]
  have hofmono : Monotone (T₁.pl.ofSlow k) := fun a' b' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ₁.le]
  set tx : ℝ := T₁.pl.ofSlow k sv' with htxdef
  have hagA : Evolution.RunsAgreeUpTo T₁ T₂ k tx :=
    XMU1 _ hsvτ.le (fun sv'' h'' ↦ by rw [htxdef, Evolution.crossed_unique T₁ k hX h''])
  have hbase : T₁.pl.base = T₂.pl.base := h₁.1.pl.base.trans h₂.1.pl.base.symm
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have hka : T.pl.t k ≤ tx := htm₁.le.trans hm₁
  have htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m ∧ T.pl.tIn m ≤ tx :=
    fun m hm1 hm ↦ by
    refine ⟨?_, (htInk m hm).trans hka⟩
    change T₁.pl.t (m - 1) = T.pl.t (m - 1)
    exact (h₁.1.pl.times (m - 1) (by omega)).1
  have hZa : ∀ s ∈ Icc 0 tx, Z₁ s = Z₂ s :=
    Evolution.historyOf_congr_of_agree T T₁ T₂ b k pn Γ.box.Tera tx hagA hbase htin
  have h0tx : 0 < tx := (h0k.trans_lt htm₁).trans_le hm₁
  have htx₁ : tx < t₁ := hsvτ.trans_le (min_le_left _ _)
  have htx₂ : tx < t₂ := hsvτ.trans_le (min_le_right _ _)
  have hψagree : ∀ s ≤ tx, T₁.pl.ψ s = T₂.pl.ψ s := hagA.1.1
  have hdψ₁ : ∀ s ∈ Ioo 0 t₁, DifferentiableAt ℝ T₁.pl.ψ s := fun s hs ↦
    (hψs₁.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hdψ₂ : ∀ s ∈ Ioo 0 t₂, DifferentiableAt ℝ T₂.pl.ψ s := fun s hs ↦
    (hψs₂.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hυa : ∀ s ∈ Icc 0 tx, Evolution.rateHist T₁ s = Evolution.rateHist T₂ s := by
    intro s hs
    change deriv T₁.pl.ψ s = deriv T₂.pl.ψ s
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Iio_mem_nhds hlt) fun r hr ↦
          hψagree r (le_of_lt hr))
    · rw [heq]
      have hd₁ := (hdψ₁ tx ⟨h0tx, htx₁⟩).hasDerivAt
      have hd₂ := (hdψ₂ tx ⟨h0tx, htx₂⟩).hasDerivAt
      have h1 : HasDerivWithinAt T₂.pl.ψ (deriv T₁.pl.ψ tx) (Iic tx) tx :=
        hd₁.hasDerivWithinAt.congr (fun r hr ↦ (hψagree r hr).symm) (hψagree tx le_rfl).symm
      rw [← hd₂.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic tx),
          h1.derivWithin (uniqueDiffWithinAt_Iic tx)]
  set pd : Evolution.Tower.PhaseData :=
    Evolution.phaseDataOf T₁ k sv' σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor with hpd
  have hpd₂ : Evolution.phaseDataOf T₂ k sv' σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor = pd := by
    rw [hpd]; unfold Evolution.phaseDataOf; rw [hψeq, hϖeq, hmseq, hofsv]
  have hT₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
  have hIn : pd.InBox Γ.box :=
    ⟨hΓ₁.psi_box, hΓ₁.varpi hm₁t₁, ⟨hΓ₁.manStart hm₁t₁, hm₁t₁.trans hT₁⟩,
      ⟨(hΓ₁.manStart hm₁t₁).trans hm₁, (hsvle₁.trans hT₁).trans hTx⟩,
      hΓ₁.slope sv' σv hX hsvle₁ hS, hΓ₁.D, rfl, rfl, rfl⟩
  have hRJ0 : 0 ≤ Γ.RJ := by
    have h := (hΓ₁.gradJ (T.pl.t k) ⟨le_rfl, htk₁⟩ ⟨0, by omega⟩).1
    linarith [(norm_nonneg _).trans h, hΓ₁.ρ_pos]
  obtain ⟨Lv, Mv, -, -, hregV⟩ :=
    Evolution.lawV_reg F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg hFOK.c_pos hRJ0
  obtain ⟨Lh, Mh, -, -, hregH⟩ :=
    Evolution.lawH_reg F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg hFOK.c_pos hRJ0
  set tb : ℝ := min (min t₁ t₂) (T₁.pl.ofSlow k (sv' + c.D))
  have hab : tx ≤ tb := le_min hsvτ.le (hofmono (by linarith [c.lo, Tower.flatScheme.u0_eq]))
  have hb₁ : tb ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hb₂ : tb ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hZb : (∀ s ∈ Icc 0 tb, Z₁ s = Z₂ s) ∧
      (∀ s ∈ Icc 0 tb, Evolution.rateHist T₁ s = Evolution.rateHist T₂ s) :=
    Evolution.members_agree_aux_phase Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c c t₁ t₂ Γ h₁ h₂ hΓ₁.toFrame
      hΓ₂.toFrame (Evolution.lawV F pd Γ.RJ) (hregV pd hIn)
      (Tower.TowerData.cwt T₁) (Evolution.cwt_centreWeightOK T₁) tx tb hka hab hb₁ hb₂ hZa hυa
      (fun t ht ↦ post₁.overTilt sv' σv hm₁t₁ hX hS t
        ⟨ht.1, lt_min (ht.2.trans_le hb₁) (ht.2.trans_le (min_le_right _ _))⟩)
      (fun t ht ↦ by
        have := post₂.overTilt sv' σv hm₂t₂ hX₂ hS₂ t
          ⟨by rw [hofs]; exact ht.1,
            lt_min (ht.2.trans_le hb₂) (by rw [hofs]; exact ht.2.trans_le (min_le_right _ _))⟩
        rw [hpd₂] at this
        exact this.congr_deriv (Evolution.members_agree_aux_G0_cw F Kop Pr κc
            (Evolution.recipeOps g Pr κc χ₀ hχ) _ _ _ t _ _
          (hcwAll t ⟨(h0k.trans hka).trans ht.1.le,
            le_min (ht.2.le.trans hb₁) (ht.2.le.trans hb₂)⟩)))
  have hZτ : (∀ s ∈ Icc 0 (min t₁ t₂), Z₁ s = Z₂ s) ∧
      (∀ s ∈ Icc 0 (min t₁ t₂), Evolution.rateHist T₁ s = Evolution.rateHist T₂ s) := by
    rcases le_or_gt (min t₁ t₂) (T₁.pl.ofSlow k (sv' + c.D)) with hτl | hτl
    · rw [show tb = min t₁ t₂ from min_eq_left hτl] at hZb; exact hZb
    · have hbeq : tb = T₁.pl.ofSlow k (sv' + c.D) := min_eq_right hτl.le
      exact Evolution.members_agree_aux_phase Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c c t₁ t₂ Γ
          h₁ h₂ hΓ₁.toFrame
          hΓ₂.toFrame (Evolution.lawH F pd Γ.RJ) (hregH pd hIn)
        (Tower.TowerData.cwt T₁) (Evolution.cwt_centreWeightOK T₁) tb (min t₁ t₂) (hka.trans hab)
          (min_le_left _ _) (min_le_left _ _) (min_le_right _ _) hZb.1 hZb.2
        (fun t ht ↦ post₁.hold sv' σv hm₁t₁ hX hS t ⟨hbeq ▸ ht.1, ht.2.trans_le (min_le_left _ _)⟩)
        (fun t ht ↦ by
          have := post₂.hold sv' σv hm₂t₂ hX₂ hS₂ t ⟨by rw [hofs, ← hbeq]; exact ht.1,
              ht.2.trans_le (min_le_right _ _)⟩
          rw [hpd₂] at this
          exact this.congr_deriv (Evolution.members_agree_aux_G0_cw F Kop Pr κc
              (Evolution.recipeOps g Pr κc χ₀ hχ) _ _ _ t _ _
            (hcwAll t ⟨(h0k.trans (hka.trans hab)).trans ht.1.le, ht.2.le⟩)))
  obtain ⟨hb₁, hs₁, hl₁⟩ :=
    Evolution.run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T₁ b hηb k pn c t₁ Γ h₁ hB₁ hΓ₁ htk₁
  obtain ⟨hb₂, hs₂, hl₂⟩ :=
    Evolution.run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T₂ b hηb k pn c t₂ Γ h₂ hB₂ hΓ₂ htk₂
  exact Evolution.members_agree_aux_agree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c c t₁ t₂ Γ h₁
      hΓ₁.toFrame h₂ hΓ₂.toFrame
    ⟨hb₁, hs₁, fun n hn ↦ (hl₁ n (by omega)).2⟩ ⟨hb₂, hs₂, fun n hn ↦
      (hl₂ n (by omega)).2⟩ (min t₁ t₂)
    (min_le_left _ _) (min_le_right _ _) (le_min htk₁ htk₂) hZτ.1 hZτ.2 (fun _ ↦ hmseq.symm)

/-- Uniqueness of stage runs: two partial runs of stage `k + 1` with the same control member, both
carrying the stage records, carried bounds and buoyancy bound, agree up to the earlier end time. -/
theorem stageRunR_unique {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn Cr Cε En : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : TowerData g κc Pr) (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ) (hSR : T.StateRed Cn k)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Dlo Dhi : ℝ) (hDlo : Dlo ≤ c.D)
    (hDhi : c.D ≤ Dhi) (t₁ t₂ : ℝ)
    (ΓOf : ℝ → Evolution.StepConsts k) (hr1 : ∀ Te : ℝ, (ΓOf Te).r ≤ 1)
    (hA : ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te : ℝ),
      Dlo ≤ c.D →
      c.D ≤ Dhi → T.pl.t k < t₁ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T
        T' k s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₁ → t₁ + (ΓOf Te).r ≤ Te →
      Evolution.StepFacts Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
      Evolution.SolvesStagePre Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
      Evolution.SolvesStagePost Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te))
    (hBf : ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (Te : ℝ), Dlo ≤
      c.D → c.D ≤ Dhi →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c pn.β pn.Λ pn.aPrev
        (T.pl.t k) → T'.BaseOKRing Cn b →
      T'.RunRegular k (T.pl.t k) →
      (∀ v ∈ Icc 0 (T.pl.t k), |deriv T'.pl.ψ v| ≤ 1) →
      (StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T T' k (T.pl.t k) ∧
        StageCarried Cn T T' k (T.pl.t k)) →
      T.pl.t k + (ΓOf Te).r ≤ Te →
      Evolution.StepFacts Kop χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
      Evolution.SolvesStagePre Kop χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
      Evolution.SolvesStagePost Kop χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te))
    (h₁ : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k c
      pn.β pn.Λ pn.aPrev t₁) (hB₁ : T₁.BaseOKRing Cn b)
    (hreg₁ : T₁.RunRegular k t₁) (hψ₁ : ∀ v ∈ Icc 0 t₁, |deriv T₁.pl.ψ v| ≤ 1)
    (hc₁ : ∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En
      T T₁ k s ∧ StageCarried Cn T T₁ k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T₁.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (hnl₁ : Evolution.NotLandedBefore T₁ k c t₁)
    (h₂ : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k c
      pn.β pn.Λ pn.aPrev t₂) (hB₂ : T₂.BaseOKRing Cn b)
    (hreg₂ : T₂.RunRegular k t₂) (hψ₂ : ∀ v ∈ Icc 0 t₂, |deriv T₂.pl.ψ v| ≤ 1)
    (hc₂ : ∀ s ∈ Icc (T.pl.t k) t₂, StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En
      T T₂ k s ∧ StageCarried Cn T T₂ k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T₂.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (hnl₂ : Evolution.NotLandedBefore T₂ k c t₂) :
    Evolution.RunsAgreeUpTo T₁ T₂ k (min t₁ t₂) := by
  have htk₁ : T.pl.t k ≤ t₁ := h₁.2.2.2.1
  have htk₂ : T.pl.t k ≤ t₂ := h₂.2.2.2.1
  set Te : ℝ := max t₁ t₂ + 1 with hTe
  have hroom₁ : t₁ + (ΓOf Te).r ≤ Te := by rw [hTe]; linarith [le_max_left t₁ t₂, hr1 Te]
  have hroom₂ : t₂ + (ΓOf Te).r ≤ Te := by rw [hTe]; linarith [le_max_right t₁ t₂, hr1 Te]
  have hF₁ : Evolution.StepFactsCore Kop χ₀ hχ T T₁ b k pn c t₁ (ΓOf Te) ∧
      Evolution.SolvesStagePost Kop χ₀ hχ T T₁ b k pn c t₁ (ΓOf Te) := by
    rcases eq_or_lt_of_le htk₁ with h | h
    · obtain ⟨hSF, -, hpost⟩ := hBf c T₁ Te hDlo hDhi (h ▸ h₁) hB₁ (h ▸ hreg₁) (h ▸ hψ₁)
        ⟨(hc₁ (T.pl.t k) ⟨le_rfl, htk₁⟩).1, (hc₁ (T.pl.t k) ⟨le_rfl, htk₁⟩).2.1⟩
          (by rw [h]; exact hroom₁)
      rw [h] at hSF hpost; exact ⟨hSF.toStepFactsCore, hpost⟩
    · obtain ⟨hSF, -, hpost⟩ := hA c T₁ t₁ Te hDlo hDhi h h₁ hB₁ hreg₁ hψ₁ (fun s hs ↦
          ⟨(hc₁ s hs).1, (hc₁ s hs).2.1⟩)
        (hc₁ t₁ ⟨htk₁, le_rfl⟩).2.2 hnl₁ hroom₁
      exact ⟨hSF.toStepFactsCore, hpost⟩
  have hF₂ : Evolution.StepFactsCore Kop χ₀ hχ T T₂ b k pn c t₂ (ΓOf Te) ∧
      Evolution.SolvesStagePost Kop χ₀ hχ T T₂ b k pn c t₂ (ΓOf Te) := by
    rcases eq_or_lt_of_le htk₂ with h | h
    · obtain ⟨hSF, -, hpost⟩ := hBf c T₂ Te hDlo hDhi (h ▸ h₂) hB₂ (h ▸ hreg₂) (h ▸ hψ₂)
        ⟨(hc₂ (T.pl.t k) ⟨le_rfl, htk₂⟩).1, (hc₂ (T.pl.t k) ⟨le_rfl, htk₂⟩).2.1⟩
          (by rw [h]; exact hroom₂)
      rw [h] at hSF hpost; exact ⟨hSF.toStepFactsCore, hpost⟩
    · obtain ⟨hSF, -, hpost⟩ := hA c T₂ t₂ Te hDlo hDhi h h₂ hB₂ hreg₂ hψ₂ (fun s hs ↦
          ⟨(hc₂ s hs).1, (hc₂ s hs).2.1⟩)
        (hc₂ t₂ ⟨htk₂, le_rfl⟩).2.2 hnl₂ hroom₂
      exact ⟨hSF.toStepFactsCore, hpost⟩
  exact stageRunR_unique_of_core Cn Kop hK χ₀ hχ ηc T T₁ T₂ b hηb k hSR pn c t₁ t₂ (ΓOf Te) h₁ hB₁
      hF₁.1 hF₁.2 h₂ hB₂ hF₂.1 hF₂.2

/-- The node offset scales of the first and the new layer are small against the core:
`N^(-2+2β) P ≤ R₀/20` for layers 1 and `k + 1`. -/
theorem hCH_of_chain_at_aux_scales {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlam1 : NStar βnext ≤ (T'.pl.P (k + 1)).N) (hlame : Real.exp 1 ≤ (T'.pl.P (k + 1)).N) :
    T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20 ∧
      T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤ g.R₀ / 20 := by
  have hk := hD.hk
  have hSR := hD.state.1
  have hag := hrun.1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hk).1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    have : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [this]; exact Real.exp_pos _
  obtain ⟨-, hAbs1, -⟩ := hD.absRing 1 le_rfl hk
  have hkg := hD.kgeom
  have hsmall : ∀ (β C N : ℝ), 1 ≤ N → 0 < β → β ≤ 1 / 2 → AbsExplicitRing β C N Kc →
      N ^ (-2 + 2 * β) * Real.log N ^ C ≤ g.R₀ / 20 := by
    intro β C N hN hβ hβ2 hA
    have h0 := hA.abs0R
    unfold Tower.gammaStarGauge Tower.gaugeP ell0Ring at h0
    rw [hkg.2] at h0
    have h1 : 10 * Real.log N ^ C * N ^ (-(2 * β)) ≤ g.R₀ / 2 := h0.trans (min_le_left _ _)
    have hlog : 0 ≤ Real.log N ^ C := Real.rpow_nonneg (Real.log_nonneg hN) _
    have h2 : N ^ (-2 + 2 * β) ≤ N ^ (-(2 * β)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 hlog,
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (-(2 * β))]
  have hG : ∀ m, m ≠ 0 → T'.gaugeL Cn m = Real.log (T'.pl.N m) ^ Cn (T'.pl.P m).β := fun m hm ↦ by
    have : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, hm]
    rw [this]; rfl
  obtain ⟨hβ10, hβ180, -⟩ := hSR.beta_dyadic 1 k le_rfl hk le_rfl
  have he1 : 1 ≤ T.pl.N 1 := by
    have := hD.basesmall.2.2.1
    have h316 : (0 : ℝ) ≤ Real.log (T.pl.N 1) := le_trans (Real.sqrt_nonneg _) this
    rwa [Real.log_nonneg_iff hN1pos] at h316
  refine ⟨?_, ?_⟩
  · have hβL1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
    rw [hG 1 one_ne_zero, hN1, hP1, hβL1]
    exact hsmall _ _ _ he1 hβ10 (by linarith) hAbs1
  · have hβ' : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
    have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
    have hβn80 : βnext ≤ 1 / 80 := by
      obtain ⟨_, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
      rcases hD.beta with hb | hb <;> rw [hb] <;> linarith
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    have hCr0 : 0 < Cr βnext := by
      have h1 := hD.cg βnext hβn0 hβn80
      have : 0 < 8 / βnext := by positivity
      linarith
    have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hD.cn βnext)
    have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
      ((hD.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlam1)
    obtain ⟨-, hAbsk⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
    have hek1 : 1 ≤ T'.pl.N (k + 1) := by
      rw [hNk1]; have := Real.add_one_le_exp (1 : ℝ); linarith
    have hβL : T'.betaL (k + 1) = βnext := by unfold TowerData.betaL; rw [hβ']
    rw [hG (k + 1) (by omega), hβ', hβL]
    exact hsmall _ _ _ hek1 hβn0 (by linarith) hAbsk

/-- Arithmetic for the conjugation factor: a radial offset `|n| ≤ 3D` with `D` small against `r`
gives `1 + n/r ∈ [e^(-10⁻⁷), e^(10⁻⁷)]`. -/
theorem hCH_of_chain_at_aux_conjArith (r n D X : ℝ) (hr : 0 < r)
    (hn : |n| ≤ 3 * D) (hX : 0 ≤ X)
    (h : 8 * (X + D) * r⁻¹ ≤ 1e-11) :
    Real.exp (-1e-7) ≤ 1 + n / r ∧ 1 + n / r ≤ Real.exp 1e-7 := by
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hDr : D * r⁻¹ ≤ 1e-11 / 8 := by nlinarith
  have hy : |n / r| ≤ 3.75e-12 := by
    rw [abs_div, abs_of_pos hr, div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_right hn hri.le
    linarith
  obtain ⟨hyl, hyu⟩ := abs_le.1 hy
  have ha := Real.add_one_le_exp (1e-7 : ℝ)
  constructor
  · have hexppos := Real.exp_pos (1e-7 : ℝ)
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexppos]
    have h0 : (0 : ℝ) ≤ 1 + n / r := by linarith
    have h1 := mul_le_mul_of_nonneg_left ha h0
    nlinarith
  · linarith

/-- Hessian bounds for the background velocities along node segments: `D² Vlt m` is at most `P_m` on
the segment from the centre to node `m`, and `D² Vlt (m - 1)` at most `P_{m-1}` on the segment
between nodes `m - 1` and `m`, from bounds on a ball of radius `2 N_m^(-2+9β/4)`. -/
theorem hCH_of_chain_at_aux_hessV {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr Cn : ℝ → ℝ)
    (T' : TowerData g κc Pr) (k : ℕ) (w : ℝ)
    (hOB : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
        8 * T'.gaugeL Cr m ^ 3)
    (hdist : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)
    (hslack : ∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hCn3 : ∀ β : ℝ, 3 * Cr β + 4 ≤ Cn β) (hlogN4 : ∀ m, 1 ≤ m → m ≤ k → 4 ≤ Real.log (T'.pl.N m))
    (hNsq : ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m)
    (hβ : ∀ m, 2 ≤ m → m ≤ k → (T'.pl.P m).β ≤ (T'.pl.P (m - 1)).β)
    (htInmono : ∀ m, 2 ≤ m → m ≤ k → T'.pl.tIn (m - 1) ≤ T'.pl.tIn m) :
    (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m) ∧
    (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      ∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) := by
  have hNpos : ∀ m, 0 < T'.pl.N m := fun m ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
  have hrad : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro m hm1 hmk u hu
    refine (hdist m hm1 hmk u hu).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hslack m hm1 hmk)
        (Real.rpow_nonneg (hNpos m).le (-2 + 2 * T'.betaL m))
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_add (hNpos m)]
    change T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β + (T'.pl.P m).β / 4) = _
    congr 1; ring
  have hgap : ∀ m, 1 ≤ m → m ≤ k → 8 * T'.gaugeL Cr m ^ 3 ≤ T'.gaugeL Cn m := by
    intro m hm1 hmk
    have hk0 : m ≠ 0 := by omega
    have hNm : T'.pl.N m = (T'.pl.P m).N := by
      change (if m = 0 then T'.pl.base.N0 else (T'.pl.P m).N) = _; rw [ite_eq_right hk0]
    have hG : ∀ C : ℝ → ℝ, T'.gaugeL C m = Real.log (T'.pl.N m) ^ C (T'.pl.P m).β := fun C ↦ by
      change Real.log (T'.pl.P m).N ^ C (T'.pl.P m).β = _; rw [hNm]
    have hlogN : 2 ≤ Real.log (T'.pl.N m) := by linarith [hlogN4 m hm1 hmk]
    have hL1 : 1 ≤ Real.log (T'.pl.N m) := by linarith
    rw [hG, hG, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have h8 : (8 : ℝ) ≤ Real.log (T'.pl.N m) ^ (4 : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℝ) ≤ Real.log (T'.pl.N m) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hlogN (by norm_num)
      linarith
    calc 8 * Real.log (T'.pl.N m) ^ (Cr (T'.pl.P m).β * (3 : ℕ))
        ≤ Real.log (T'.pl.N m) ^ (4 : ℝ) * Real.log (T'.pl.N m) ^ (Cr (T'.pl.P m).β * (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (by linarith) _)
      _ = Real.log (T'.pl.N m) ^ (4 + Cr (T'.pl.P m).β * 3) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ Real.log (T'.pl.N m) ^ Cn (T'.pl.P m).β :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hCn3 (T'.pl.P m).β])
  refine ⟨fun m hm1 hmk u hu x hx ↦ ?_, fun m hm2 hmk u hu x hx ↦ ?_⟩
  · obtain ⟨hd1, hd2, hH⟩ := chainAt_binders_of_hyps_aux_segmentC2 Cr T' m (T'.pl.tIn m) w
        (hOB m hm1 hmk)
      (fun u hu ↦ (hrad m hm1 hmk u hu).trans
        (by linarith [Real.rpow_nonneg (hNpos m).le (-2 + 9 / 4 * (T'.pl.P m).β)])) u hu x hx
    exact ⟨hd1, hd2, hH.trans (hgap m hm1 hmk)⟩
  · have hu' : u ∈ Icc (T'.pl.tIn (m - 1)) w := ⟨(htInmono m hm2 hmk).trans hu.1, hu.2⟩
    have hr0 : 0 ≤ T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
      Real.rpow_nonneg (hNpos (m - 1)).le _
    have ha : T'.nodeRel (m - 1) u ∈
        Metric.closedBall (0 : R2) (2 * T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β)) := by
      rw [Metric.mem_closedBall, dist_zero_right];
          linarith [hrad (m - 1) (by omega) (by omega) u hu']
    have hb : T'.nodeRel m u ∈
        Metric.closedBall (0 : R2) (2 * T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (hrad m (by omega) hmk u hu).trans ?_
      have hN1' : 1 ≤ T'.pl.N (m - 1) := by
        have h4 := hlogN4 (m - 1) (by omega) (by omega)
        by_contra h
        rw [not_le] at h
        have := Real.log_nonpos (hNpos (m - 1)).le h.le
        linarith
      have hNle : T'.pl.N (m - 1) ≤ T'.pl.N m := by nlinarith [hNsq m hm2 hmk, hN1']
      have hN1 : 1 ≤ T'.pl.N m := hN1'.trans hNle
      have he : -2 + 9 / 4 * (T'.pl.P m).β ≤ -2 + 9 / 4 * (T'.pl.P (m - 1)).β := by
        linarith [hβ m hm2 hmk]
      have hneg : -2 + 9 / 4 * (T'.pl.P (m - 1)).β ≤ 0 := by linarith [(T'.pl.P (m - 1)).β_le]
      calc T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤
            T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
            Real.rpow_le_rpow_of_exponent_le hN1 he
        _ ≤ T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
            Real.rpow_le_rpow_of_nonpos (hNpos (m - 1)) hNle hneg
        _ ≤ 2 * T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) := by linarith
    have hxball :=
      (convex_closedBall (0 : R2)
          (2 * T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β))).segment_subset ha hb hx
    obtain ⟨hd1, hd2, -, hH⟩ := hOB (m - 1) (by omega) (by omega) u hu' x hxball
    exact ⟨hd1, hd2, hH.trans (hgap (m - 1) (by omega) (by omega))⟩

/-- The flat Hessian along the node segment is bounded by the gauge `Cn`, given a site Hessian bound
`En` at most half of `Cn` that holds once the node lies in the ring half-plane. -/
private theorem gamFlat_hessian_on_segment_of_site {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Cr Cn En : ℝ → ℝ)
    (T' : TowerData g κc Pr) (m : ℕ) (w : ℝ) (hm : 1 ≤ m) (hpde : T'.StagePDEAtRing Cr m w)
    (hdist : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)
    (hsite : (∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ < 2 ∧
      -T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) →
      ∀ u ∈ Icc (T'.pl.tIn m) w, ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) 0‖ ≤ T'.gaugeL En m)
    (hhalf : T'.gaugeL En m ≤ T'.gaugeL Cn m / 2)
    (hslack : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hslackCr : T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hlogN4 : 4 ≤ Real.log (T'.pl.N m)) :
    ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m := by
  rcases lt_or_ge w (T'.pl.tIn m) with hw | hw
  · intro u hu; exact absurd (hu.1.trans hu.2) (not_le.2 hw)
  obtain ⟨R, -, -, Kc, hRH, -, -⟩ := hpde
  have hβL : T'.betaL m = (T'.pl.P m).β := rfl
  rw [hβL] at hdist
  have hNpos : 0 < T'.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
  have hβ := (T'.pl.P m).β_pos
  have hβ' := (T'.pl.P m).β_le
  have hN1 : 1 ≤ T'.pl.N m := by
    by_contra h
    rw [not_le] at h
    have := Real.log_nonpos hNpos.le h.le
    linarith
  have hN50 : (50 : ℝ) ≤ T'.pl.N m := by
    have h := Real.exp_le_exp.2 hlogN4
    rw [Real.exp_log hNpos] at h
    have he : (2.7 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [Real.exp_one_pow 4]; norm_num
    have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    nlinarith
  have hNm : T'.pl.N m = (T'.pl.P m).N := by
    change (if m = 0 then T'.pl.base.N0 else (T'.pl.P m).N) = _; rw [ite_eq_right (by omega)]
  have hG : ∀ C : ℝ → ℝ, T'.gaugeL C m = Real.log (T'.pl.N m) ^ C (T'.pl.P m).β := fun C ↦ by
    change Real.log (T'.pl.P m).N ^ C (T'.pl.P m).β = _; rw [hNm]
  have hGpos : 0 < T'.gaugeL Cn m := by rw [hG]; exact Real.rpow_pos_of_pos (by linarith) _
  have hGrpos : 0 < T'.gaugeL Cr m := by rw [hG]; exact Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) := Real.rpow_nonneg hNpos.le _
  have hqG : T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    refine (mul_le_mul_of_nonneg_left hslack hq0).trans (le_of_eq ?_)
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNinv : T'.pl.N m ^ (-1 : ℝ) ≤ 1 / 50 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hN50
  have hA : T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤ 1 / 50 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hNinv
  have hKP : Kc.P ≤ T'.gaugeL Cr m := hRH.gauge.P
  have hP1 : 1 ≤ Kc.P := Kc.P_one
  have hr0G : g.r₀⁻¹ ≤ T'.gaugeL Cr m := hRH.r0_gauge.2
  have hr0 := g.r₀_pos
  have hAr : 4 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) < g.r₀ := by
    have h1 : T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) * T'.gaugeL Cr m ≤ 1 / 50 := by
      refine (mul_le_mul_of_nonneg_left hslackCr (Real.rpow_nonneg hNpos.le _)).trans ?_
      rw [← Real.rpow_add hNpos]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hNinv
    have h2 : 1 ≤ g.r₀ * T'.gaugeL Cr m := by
      have := mul_le_mul_of_nonneg_left hr0G hr0.le
      rwa [mul_inv_cancel₀ hr0.ne'] at this
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_le_mul_of_nonneg_right h hGrpos.le]
  have hr : ∀ u ∈ Icc (T'.pl.tIn m) w,
      ∀ x ∈ Metric.ball (0 : R2) (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m)),
      ‖x - T'.nodeRel m u‖ < 2 ∧ x - T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hd : ‖x - T'.nodeRel m u‖ < 3 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
      have := norm_sub_le x (T'.nodeRel m u)
      linarith [hdist u hu]
    refine ⟨by linarith, ?_⟩
    change -(3 * g.r₀ / 4) < (x - T'.nodeRel m u) 1
    have := abs_apply_le_norm (x - T'.nodeRel m u) 1
    have := neg_abs_le ((x - T'.nodeRel m u) 1)
    linarith
  have hΓ := gamFlat_lipschitz_of_taylorTh T' m w (T'.pl.tIn m)
      (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))
    hRH le_rfl hr
  have hr0 : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ < 2 ∧
      -T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu
    have hρ : (0 : R2) ∈ Metric.ball (0 : R2)
        (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m)) :=
      Metric.mem_ball_self (mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos hNpos _) hGpos))
    have h := hr u hu 0 hρ
    rw [zero_sub, norm_neg] at h
    exact h
  have hoff : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ <
      2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m) := by
    intro u hu
    have hpos : 0 < T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m :=
      mul_pos (Real.rpow_pos_of_pos hNpos _) hGpos
    linarith [hdist u hu]
  have hbudget : ∀ u ∈ Icc (T'.pl.tIn m) w, T'.gaugeL En m + 8 * Kc.P ^ 4 * ‖T'.nodeRel m u‖ ≤
      T'.gaugeL Cn m := by
    intro u hu
    have hP4 : Kc.P ^ 4 ≤ T'.pl.N m ^ (T'.pl.P m).β := by
      have h1 : Kc.P ^ 4 ≤ (T'.pl.N m ^ ((T'.pl.P m).β / 4)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (hKP.trans hslackCr) 4
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h2 : T'.pl.N m ^ (T'.pl.P m).β * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) ≤ 1 / 50 := by
      rw [← Real.rpow_add hNpos]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hNinv
    have h3 : Kc.P ^ 4 * ‖T'.nodeRel m u‖ ≤ (1 / 50) * T'.gaugeL Cn m := by
      calc Kc.P ^ 4 * ‖T'.nodeRel m u‖ ≤
            T'.pl.N m ^ (T'.pl.P m).β * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m) :=
            mul_le_mul hP4 (hdist u hu) (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
        _ = (T'.pl.N m ^ (T'.pl.P m).β * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) *
            T'.gaugeL Cn m := by ring
        _ ≤ (1 / 50) * T'.gaugeL Cn m := mul_le_mul_of_nonneg_right h2 hGpos.le
    linarith
  exact gamFlat_hessian_at_growing_node T' Cn En m (T'.pl.tIn m) w _ (8 * Kc.P ^ 4) (hsite hr0)
      hΓ hoff hbudget

/-- Hessian bound `‖D² GamFlat m‖ ≤ P_m` for the swirl beneath layer `m` on the segment from the
centre to node `m`, from the stage PDE and the jet bounds. -/
theorem hCH_of_chain_at_aux_hessGam {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr Cn En : ℝ → ℝ)
    (T' : TowerData g κc Pr)
    (m : ℕ) (w : ℝ) (hm : 1 ≤ m) (hpde : T'.StagePDEAtRing Cr m w)
    (hLj : T'.Ljets En m (T'.pl.tIn m) w)
    (hdist : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)
    (hhalf : T'.gaugeL En m ≤ T'.gaugeL Cn m / 2)
    (hslack : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hslackCr : T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hlogN4 : 4 ≤ Real.log (T'.pl.N m)) :
    ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m := by
  refine gamFlat_hessian_on_segment_of_site Cr Cn En T' m w hm hpde hdist (fun _ u hu ↦ ?_)
    hhalf hslack hslackCr hlogN4
  have hβ := (T'.pl.P m).β_pos
  have hβ' := (T'.pl.P m).β_le
  have hM2 : 2 ≤ (T'.pl.P m).M := by
    have h1 : (2 : ℝ) ≤ 1 / (T'.pl.P m).β ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : (1 / (T'.pl.P m).β ^ 2 : ℝ) ≤ ((T'.pl.P m).M : ℝ) := by
      unfold Layer.LayerParams.M; exact Nat.le_ceil _
    exact_mod_cast h1.trans h2
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ (T'.GamFlat m u)), norm_iteratedFDeriv_fderiv]
  exact hLj.swirl u hu 2 hM2

/-- At the centre the Hessian of the swirl beneath layer `m` is at most `4 P³` along the build
window, from the recipe constants. -/
private theorem hCH_of_chain_at_aux_hessGamSite {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (m : ℕ) (s a : ℝ)
    {R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s)} {Kc : Layer.S4Const} {Nprev Cg : ℝ}
    (hRH : Layer.RecipeHyp (T'.pl.P m) R Kc Nprev Cg) (ha : T'.pl.tIn m ≤ a)
    (hr0 : ∀ u ∈ Icc a s, ‖T'.nodeRel m u‖ < 2 ∧
      -T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∀ u ∈ Icc a s, ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) 0‖ ≤ 4 * Kc.P ^ 3 := by
  intro u hu
  have huE : u ∈ Icc (T'.pl.tIn m) s := ⟨ha.trans hu.1, hu.2⟩
  set B := T'.nbg m s
  set nR := T'.nodeRel m u
  set gT : R2 → ℝ := B.Th u
  set Uo : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hUopen : IsOpen Uo := Ring3D.s_cyl_4_aux_ce_open _
  have hmin : min u s = u := min_eq_left huE.2
  have hmax : max (min u s) (T'.pl.tIn m) = u := by rw [hmin]; exact max_eq_left huE.1
  have hTz : ∀ z, gT z = T'.GamFlat m u (nR + z) := by
    intro z
    change T'.GamFlat m (min u s) (T'.nodeRel m (max (min u s) (T'.pl.tIn m)) + z) = _
    rw [hmax, hmin]
  have hG : T'.GamFlat m u = fun z ↦ gT (z - nR) := by cas
  have hsm := hRH.wf.smoothTh_slab
  have hgs : ContDiffOn ℝ 4 gT Uo := by
    have h1 : ContDiffOn ℝ 4 (fun z : R2 ↦ ((u, z) : ℝ × R2)) Uo :=
      contDiffOn_const.prodMk contDiffOn_id
    exact (hsm.of_le (by norm_cast)).comp h1 (fun z hz ↦ ⟨huE, hz⟩)
  set S : Set R2 := Uo ∩ Metric.ball (0 : R2) 2
  have hSopen : IsOpen S := hUopen.inter Metric.isOpen_ball
  have hgsS : ContDiffOn ℝ 4 gT S := hgs.mono Set.inter_subset_left
  have h0S : (0 : R2) - nR ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [zero_sub]; exact (hr0 u hu).2
    · rw [Metric.mem_ball, dist_zero_right, zero_sub, norm_neg]; exact (hr0 u hu).1
  set V : R2 → R2 := fun z ↦ (fderiv ℝ gT z (e 0)) • e 0 + (fderiv ℝ gT z (e 1)) • e 1 with hV
  have hVi : ∀ i : Fin 2, (fun z ↦ V z i) = fun z ↦ fderiv ℝ gT z (e i) := by
    intro i; funext z; fin_cases i <;> simp [hV, e]
  have hpdC : ∀ i : Fin 2, ContDiffOn ℝ 3 (fun z ↦ fderiv ℝ gT z (e i)) S := fun i ↦
    (hgsS.fderiv_of_isOpen (m := 3) hSopen (by norm_num)).clm_apply contDiffOn_const
  have hVC : ContDiffOn ℝ 3 V S :=
    ((hpdC 0).smul contDiffOn_const).add ((hpdC 1).smul contDiffOn_const)
  have hk2 : 2 ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2) := by nlinarith
  have hP0 : 0 ≤ Kc.P := le_trans zero_le_one Kc.P_one
  have hVd : ∀ z ∈ S, DifferentiableAt ℝ V z := fun z hz ↦
    (hVC.differentiableOn (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hb1 : ‖fderiv ℝ V ((0 : R2) - nR)‖ ≤ 4 * Kc.P ^ 3 := by
    refine olderBackground_C2_near_site_aux_opnorm1 (hVd _ h0S) (by positivity) fun i j ↦ ?_
    rw [hVi i]
    have h1 := hRH.taylorTh u huE 2 hk2
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [j, i]
        (by simp) _ h0S.2
  have hgd : ∀ z ∈ S, DifferentiableAt ℝ gT z := fun z hz ↦
    (hgsS.differentiableOn (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hfeq : ∀ z ∈ S, fderiv ℝ gT z = (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (V z) := fun z _ ↦ by
    rw [gamFlat_lipschitz_of_taylorTh_aux_repr (fderiv ℝ gT z)]
  have hH : ∀ z ∈ S, fderiv ℝ (fderiv ℝ gT) z =
      (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).comp (fderiv ℝ V z) := by
    intro z hz
    have hev : fderiv ℝ gT =ᶠ[nhds z] fun z' ↦ (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (V z') := by
      filter_upwards [hSopen.mem_nhds hz] with z' hz'
      exact hfeq z' hz'
    rw [hev.fderiv_eq]
    exact ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).hasFDerivAt.comp z (hVd z hz).hasFDerivAt).fderiv
  have hgd2 : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ gT) z := fun z hz ↦
    ((hgsS.fderiv_of_isOpen (m := 3) hSopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hpre : IsOpen {z : R2 | z - nR ∈ S} := hSopen.preimage (continuous_id.sub continuous_const)
  have hfd : ∀ z, z - nR ∈ S → HasFDerivAt (T'.GamFlat m u) (fderiv ℝ gT (z - nR)) z := by
    intro z hz
    rw [hG]
    have h1 := (hgd (z - nR) hz).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const nR)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hD2 : fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) 0 = fderiv ℝ (fderiv ℝ gT) ((0 : R2) - nR) := by
    have hfdeq : fderiv ℝ (T'.GamFlat m u) =ᶠ[nhds (0 : R2)] fun z ↦ fderiv ℝ gT (z - nR) := by
      filter_upwards [hpre.mem_nhds (show (0 : R2) ∈ {z : R2 | z - nR ∈ S} from h0S)] with z hz
      exact (hfd z hz).fderiv
    have hfd2 : HasFDerivAt (fderiv ℝ (T'.GamFlat m u))
        (fderiv ℝ (fderiv ℝ gT) ((0 : R2) - nR)) 0 := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hfdeq
      have h1 := (hgd2 ((0 : R2) - nR) h0S).hasFDerivAt.comp (0 : R2)
          ((hasFDerivAt_id (0 : R2)).sub_const nR)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    exact hfd2.fderiv
  rw [hD2, hH _ h0S]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ * ‖fderiv ℝ V ((0 : R2) - nR)‖ ≤ 1 * (4 * Kc.P ^ 3) :=
        mul_le_mul gamFlat_lipschitz_of_taylorTh_aux_innerSL_norm hb1 (norm_nonneg _) zero_le_one
    _ = 4 * Kc.P ^ 3 := one_mul _

/-- Hessian bound `‖D² GamFlat m‖ ≤ P_m` on the segment from the centre to node `m`, from the stage
PDE alone. -/
theorem hCH_of_chain_at_aux_hessGam2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Cr Cn : ℝ → ℝ)
    (T' : TowerData g κc Pr)
    (m : ℕ) (w : ℝ) (hm : 1 ≤ m) (hpde : T'.StagePDEAtRing Cr m w)
    (hdist : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)
    (hCn3 : 3 * Cr (T'.pl.P m).β + 4 ≤ Cn (T'.pl.P m).β)
    (hslack : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hslackCr : T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hlogN4 : 4 ≤ Real.log (T'.pl.N m)) :
    ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m := by
  have hNm : T'.pl.N m = (T'.pl.P m).N := by
    change (if m = 0 then T'.pl.base.N0 else (T'.pl.P m).N) = _; rw [ite_eq_right (by omega)]
  have hG : ∀ C : ℝ → ℝ, T'.gaugeL C m = Real.log (T'.pl.N m) ^ C (T'.pl.P m).β := fun C ↦ by
    change Real.log (T'.pl.P m).N ^ C (T'.pl.P m).β = _; rw [hNm]
  set L := Real.log (T'.pl.N m)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  refine gamFlat_hessian_on_segment_of_site Cr Cn (fun β ↦ 3 * Cr β + 1) T' m w hm hpde hdist
      (fun hr0 u hu ↦ ?_) ?_
    hslack hslackCr hlogN4
  · obtain ⟨R, -, -, Kc, hRH, -, -⟩ := hpde
    have h := hCH_of_chain_at_aux_hessGamSite T' m w (T'.pl.tIn m) hRH le_rfl hr0 u hu
    have hP3 : Kc.P ^ 3 ≤ L ^ (3 * Cr (T'.pl.P m).β) := by
      have h1 : Kc.P ^ 3 ≤ T'.gaugeL Cr m ^ 3 :=
        pow_le_pow_left₀ (by linarith [Kc.P_one]) hRH.gauge.P 3
      refine h1.trans (le_of_eq ?_)
      rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    rw [hG, Real.rpow_add hL0, Real.rpow_one]
    have hpos : 0 ≤ L ^ (3 * Cr (T'.pl.P m).β) := Real.rpow_nonneg hL0.le _
    nlinarith
  · rw [hG, hG]
    have hL3 : (64 : ℝ) ≤ L ^ (3 : ℝ) := by
      have : (4 : ℝ) ^ (3 : ℝ) ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogN4 (by norm_num)
      linarith
    have hsplit : L ^ (3 * Cr (T'.pl.P m).β + 1) * L ^ (3 : ℝ) =
        L ^ (3 * Cr (T'.pl.P m).β + 4) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hmono : L ^ (3 * Cr (T'.pl.P m).β + 4) ≤ L ^ Cn (T'.pl.P m).β :=
      Real.rpow_le_rpow_of_exponent_le hL1 hCn3
    have hpos : 0 ≤ L ^ (3 * Cr (T'.pl.P m).β + 1) := Real.rpow_nonneg hL0.le _
    nlinarith

/-- Exponent arithmetic for the velocity Hessian: if `P ≤ L^c` and `P' ≤ L/(2β)` with `L ≥ 4`,
`c ≥ 8/β + 4` and `n ≥ 3c + 4`, then `8 P³ + 8 P'³ ≤ L^n`. -/
private theorem hCH_of_chain_at_aux_hessU_bound (L β c n P P' : ℝ) (hL : 4 ≤ L) (hβ : 0 < β)
    (hc : 8 / β + 4 ≤ c) (hn : 3 * c + 4 ≤ n)
    (hP0 : 0 ≤ P) (hP : P ≤ L ^ c) (hP'0 : 0 ≤ P') (hP' : P' ≤ L / (2 * β)) :
      8 * P ^ 3 + 8 * P' ^ 3 ≤ L ^ n := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have h1 : 8 * P ^ 3 ≤ L ^ n / 2 := by
    have hP3 : P ^ 3 ≤ (L ^ c) ^ 3 := pow_le_pow_left₀ hP0 hP 3
    have hLc3 : (L ^ c) ^ 3 = L ^ (3 * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
    have h16 : (16 : ℝ) ≤ L ^ (4 : ℝ) := by
      have : (4 : ℝ) ^ (4 : ℝ) ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
      linarith
    have hmul : L ^ (4 : ℝ) * L ^ (3 * c) = L ^ (3 * c + 4) := by rw [← Real.rpow_add hL0]; ring_nf
    have hle : L ^ (3 * c + 4) ≤ L ^ n := Real.rpow_le_rpow_of_exponent_le hL1 hn
    have h0 : 0 ≤ L ^ (3 * c) := Real.rpow_nonneg hL0.le _
    nlinarith [mul_le_mul_of_nonneg_right h16 h0]
  have h2 : 8 * P' ^ 3 ≤ L ^ n / 2 := by
    have hP3 : P' ^ 3 ≤ (L / (2 * β)) ^ 3 := pow_le_pow_left₀ hP'0 hP' 3
    have hcube : 8 * (L / (2 * β)) ^ 3 = L ^ 3 / β ^ 3 := by field_simp; ring
    have hβ3 : 0 < β ^ 3 := pow_pos hβ 3
    have hlog1 : 1 ≤ Real.log L := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
          (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hL)
    have hexp : Real.exp (24 / β) ≤ L ^ (24 / β) := by
      rw [Real.rpow_def_of_pos hL0]
      exact Real.exp_le_exp.2 (by nlinarith [div_pos (by norm_num : (0 : ℝ) < 24) hβ])
    have h8 : 8 / β ≤ Real.exp (8 / β) := by linarith [Real.add_one_le_exp (8 / β)]
    have h512 : (8 / β) ^ 3 ≤ Real.exp (24 / β) := by
      rw [show (24 / β) = ((3 : ℕ) : ℝ) * (8 / β) by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h8 3
    have hA : (8 / β) ^ 3 ≤ L ^ (24 / β) := h512.trans hexp
    have hB : L ^ (3 : ℝ) ≤ L ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hsplit : L ^ (24 / β) * L ^ (16 : ℝ) = L ^ (24 / β + 16) := by rw [← Real.rpow_add hL0]
    have hle : L ^ (24 / β + 16) ≤ L ^ n := Real.rpow_le_rpow_of_exponent_le hL1 (by grind)
    have hL3 : L ^ (3 : ℝ) = L ^ 3 := by rw [← Real.rpow_natCast]; norm_num
    have hprod : (8 / β) ^ 3 * L ^ 3 ≤ L ^ n := by
      calc (8 / β) ^ 3 * L ^ 3 ≤ L ^ (24 / β) * L ^ (16 : ℝ) := by
            rw [← hL3]; exact mul_le_mul hA hB (Real.rpow_nonneg hL0.le _)
                (Real.rpow_nonneg hL0.le _)
        _ ≤ L ^ n := by rw [hsplit]; exact hle
    have h83 : (8 / β) ^ 3 = 512 / β ^ 3 := by field_simp; ring
    rw [h83] at hprod
    have hL3pos : 0 ≤ L ^ 3 := pow_nonneg hL0.le 3
    have hkey : L ^ 3 / β ^ 3 ≤ L ^ n / 2 := by
      rw [div_le_div_iff₀ hβ3 (by norm_num : (0 : ℝ) < 2)]
      have : 512 / β ^ 3 * L ^ 3 = 512 * L ^ 3 / β ^ 3 := by ring
      rw [this, div_le_iff₀ hβ3] at hprod
      nlinarith [hL3pos]
    linarith [hP3, hcube]
  linarith

/-- For `log N ≥ 4` and `β ≤ 1/80`: `N ≥ 50`, `N^(-2+9β/4) ≤ 1/50` and `4 N^(-2+9β/4) < r₀`. -/
private theorem hCH_of_chain_at_aux_hessU_small (N β Gr r₀ : ℝ) (hN : 0 < N) (hlog : 4 ≤ Real.log N)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 80)
    (hGr : Gr ≤ N ^ (β / 4)) (hr0 : 0 < r₀) (hrG : r₀⁻¹ ≤ Gr) :
    1 ≤ N ∧ 50 ≤ N ∧ N ^ (-2 + 9 / 4 * β) ≤ 1 / 50 ∧ 4 * N ^ (-2 + 9 / 4 * β) < r₀ := by
  have hN1 : 1 ≤ N := by
    by_contra h
    rw [not_le] at h
    have := Real.log_nonpos hN.le h.le
    linarith
  have hN50 : (50 : ℝ) ≤ N := by
    have h := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hN] at h
    have he : (2.7 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [Real.exp_one_pow 4]; norm_num
    have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    nlinarith
  have hNinv : N ^ (-1 : ℝ) ≤ 1 / 50 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hN50
  have hA : N ^ (-2 + 9 / 4 * β) ≤ 1 / 50 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hNinv
  have hGrpos : 0 < Gr := lt_of_lt_of_le (inv_pos.2 hr0) hrG
  refine ⟨hN1, hN50, hA, ?_⟩
  have h1 : N ^ (-2 + 9 / 4 * β) * Gr ≤ 1 / 50 := by
    refine (mul_le_mul_of_nonneg_left hGr (Real.rpow_nonneg hN.le _)).trans ?_
    rw [← Real.rpow_add hN]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hNinv
  have h2 : 1 ≤ r₀ * Gr := by
    have := mul_le_mul_of_nonneg_left hrG hr0.le
    rwa [mul_inv_cancel₀ hr0.ne'] at this
  by_contra h
  rw [not_lt] at h
  nlinarith [mul_le_mul_of_nonneg_right h hGrpos.le]

/-- Hessian bound for the velocity of layer `m - 1` on the segment from the centre to node `m`: it
is at most `P_m`. -/
theorem hCH_of_chain_at_aux_hessU {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr Cn : ℝ → ℝ)
    (T' : TowerData g κc Pr)
    (m : ℕ) (w : ℝ) (hm : 2 ≤ m) (hpde : T'.StagePDEAtRing Cr m w)
    (hpde' : T'.StagePDEAtRing Cr (m - 1) w)
    (hdist : ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)
    (hdist' : ∀ u ∈ Icc (T'.pl.tIn (m - 1)) w,
      ‖T'.nodeRel (m - 1) u‖ ≤ T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1))
    (htInmono : T'.pl.tIn (m - 1) ≤ T'.pl.tIn m)
    (hslack : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hslack' : T'.gaugeL Cn (m - 1) ≤ T'.pl.N (m - 1) ^ ((T'.pl.P (m - 1)).β / 4))
    (hslackCr : T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hslackCr' : T'.gaugeL Cr (m - 1) ≤ T'.pl.N (m - 1) ^ ((T'.pl.P (m - 1)).β / 4))
    (hNsq : T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m) (hβ : (T'.pl.P m).β ≤ (T'.pl.P (m - 1)).β)
    (hlogN4 : 4 ≤ Real.log (T'.pl.N m)) (hlogN4' : 4 ≤ Real.log (T'.pl.N (m - 1)))
    (hcg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) (hCn3 : ∀ β : ℝ, 3 * Cr β + 4 ≤ Cn β)
    (hS7b : T'.pl.N (m - 1) ≤ (Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β)) ^
      (4 / (T'.pl.P (m - 1)).β)) :
    ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m := by
  rcases lt_or_ge w (T'.pl.tIn m) with hw | hw
  · intro u hu; exact absurd (hu.1.trans hu.2) (not_le.2 hw)
  obtain ⟨R, -, -, Kc, hRH, -, -⟩ := hpde
  obtain ⟨R', -, -, Kc', hRH', -, -⟩ := hpde'
  have hβL : T'.betaL m = (T'.pl.P m).β := rfl
  have hβL' : T'.betaL (m - 1) = (T'.pl.P (m - 1)).β := rfl
  rw [hβL] at hdist
  rw [hβL'] at hdist'
  have hNpos : 0 < T'.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
  have hNpos' : 0 < T'.pl.N (m - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (m - 1)
  have hb := (T'.pl.P m).β_pos
  have hb1 := (T'.pl.P m).β_le
  have hb' := (T'.pl.P (m - 1)).β_pos
  have hb1' := (T'.pl.P (m - 1)).β_le
  have hr0 := g.r₀_pos
  obtain ⟨hN1, _, hA, hAr⟩ :=
    hCH_of_chain_at_aux_hessU_small _ _ _ _ hNpos hlogN4 hb hb1 hslackCr hr0 hRH.r0_gauge.2
  obtain ⟨hN1', _, hA', hAr'⟩ :=
    hCH_of_chain_at_aux_hessU_small _ _ _ _ hNpos' hlogN4' hb' hb1' hslackCr' hr0 hRH'.r0_gauge.2
  have hNm : T'.pl.N m = (T'.pl.P m).N := by
    change (if m = 0 then T'.pl.base.N0 else (T'.pl.P m).N) = _; rw [ite_eq_right (by omega)]
  have hG : ∀ C : ℝ → ℝ, T'.gaugeL C m = Real.log (T'.pl.N m) ^ C (T'.pl.P m).β := fun C ↦ by
    change Real.log (T'.pl.P m).N ^ C (T'.pl.P m).β = _; rw [hNm]
  have hGpos : 0 < T'.gaugeL Cn m := by rw [hG]; exact Real.rpow_pos_of_pos (by linarith) _
  have hqG : T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    refine (mul_le_mul_of_nonneg_left hslack (Real.rpow_nonneg hNpos.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hqG' : T'.pl.N (m - 1) ^ (-2 + 2 * (T'.pl.P (m - 1)).β) * T'.gaugeL Cn (m - 1) ≤
      T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) := by
    refine (mul_le_mul_of_nonneg_left hslack' (Real.rpow_nonneg hNpos'.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hNpos']; congr 1; ring
  have hNle : T'.pl.N (m - 1) ≤ T'.pl.N m := by nlinarith [hNsq, hN1']
  have hAA : T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤
      T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
    calc T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤
          T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) :=
          Real.rpow_le_rpow_of_nonpos hNpos' hNle (by linarith)
  have hr : ∀ u ∈ Icc (T'.pl.tIn m) w,
      ∀ x ∈ Metric.ball (0 : R2) (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m)),
      (‖x - T'.nodeRel m u‖ < 2 ∧ x - T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
      (‖x - T'.nodeRel (m - 1) u‖ < 2 ∧ x - T'.nodeRel (m - 1) u ∈
        Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro u hu x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hu' : u ∈ Icc (T'.pl.tIn (m - 1)) w := ⟨htInmono.trans hu.1, hu.2⟩
    have hd : ‖x - T'.nodeRel m u‖ < 3 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
      have := norm_sub_le x (T'.nodeRel m u); linarith [hdist u hu]
    have hd' : ‖x - T'.nodeRel (m - 1) u‖ <
        3 * T'.pl.N (m - 1) ^ (-2 + 9 / 4 * (T'.pl.P (m - 1)).β) := by
      have := norm_sub_le x (T'.nodeRel (m - 1) u); linarith [hdist' u hu']
    refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
    · change -(3 * g.r₀ / 4) < (x - T'.nodeRel m u) 1
      have := abs_apply_le_norm (x - T'.nodeRel m u) 1
      have := neg_abs_le ((x - T'.nodeRel m u) 1)
      linarith
    · change -(3 * g.r₀ / 4) < (x - T'.nodeRel (m - 1) u) 1
      have := abs_apply_le_norm (x - T'.nodeRel (m - 1) u) 1
      have := neg_abs_le ((x - T'.nodeRel (m - 1) u) 1)
      linarith
  have hU := uL_hessian_near_node T' m hm w (T'.pl.tIn m)
      (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))
    hRH hRH' le_rfl htInmono hr
  have hKP : Kc.P ≤ T'.gaugeL Cr m := hRH.gauge.P
  have hKP' : Kc'.P ≤ T'.gaugeL Cr (m - 1) := hRH'.gauge.P
  have hP0 : 0 ≤ Kc.P := zero_le_one.trans Kc.P_one
  have hP0' : 0 ≤ Kc'.P := zero_le_one.trans Kc'.P_one
  have hL0 : 0 ≤ Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β) :=
    div_nonneg (by linarith) (by linarith)
  have hP'L : Kc'.P ≤ Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β) := by
    refine (hKP'.trans hslackCr').trans ?_
    have h1 : T'.pl.N (m - 1) ^ ((T'.pl.P (m - 1)).β / 4) ≤
        ((Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β)) ^ (4 / (T'.pl.P (m - 1)).β)) ^
          ((T'.pl.P (m - 1)).β / 4) :=
      Real.rpow_le_rpow hNpos'.le hS7b (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_mul hL0, show 4 / (T'.pl.P (m - 1)).β * ((T'.pl.P (m - 1)).β / 4) =
        1 by field_simp, Real.rpow_one]
  have hbound : 8 * Kc.P ^ 3 + 8 * Kc'.P ^ 3 ≤ T'.gaugeL Cn m := by
    rw [hG]
    exact hCH_of_chain_at_aux_hessU_bound _ _ _ _ _ _ hlogN4 hb (hcg _ hb hb1) (hCn3 _) hP0
        (by rw [← hG]; exact hKP) hP0' hP'L
  intro u hu x hx
  have hxr : x ∈ Metric.ball (0 : R2)
      (2 * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m)) := by
    have hseg : segment ℝ (0 : R2) (T'.nodeRel m u) ⊆ Metric.closedBall (0 : R2) ‖T'.nodeRel m u‖ :=
      (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall, dist_zero_right])
    have h1 : ‖x‖ ≤ ‖T'.nodeRel m u‖ := by
      have := hseg hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_ball, dist_zero_right]
    have hpos : 0 < T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m :=
      mul_pos (Real.rpow_pos_of_pos hNpos _) hGpos
    linarith [hdist u hu]
  obtain ⟨hd1, hd2, hH⟩ := hU u hu x hxr
  exact ⟨hd1, hd2, hH.trans hbound⟩

end Tower
end EulerBlowup.Ring
