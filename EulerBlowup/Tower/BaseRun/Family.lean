/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.StageFamily
import EulerBlowup.Evolution.MemberRuns.OverTilt
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.Tower.BaseRun.ChildRecords.Excursion
import EulerBlowup.Tower.BaseRun.Drive.BaseDrive
import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
import EulerBlowup.Tower.BaseRun.Selection.Crossing

public import EulerBlowup.Tower.BaseRun.Family.LocalStep

/-!
# The family of base runs

`base_extend_ring` extends a partial run by local steps to a stage run that continues past its
landing under the hold law (`base_extend_ring_s_root_1_aux_overrun`), and the landing function is
continuous in the control (`base_landing_continuous_ring`). Together they give `base_family_ring`,
the family of base stage runs indexed by the control. The local step of a base run and the step
facts along it are in `EulerBlowup.Tower.BaseRun.Family.LocalStep`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Along a run that has not overshot its landing, the base drive holds, the wave vector of layer 1
is at most `8/ψ₀` with level within `10⁻⁴` of 1, and the slow clock stays below `3.75`. -/
private theorem base_extend_ring_s_bx_1_aux_drive (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2)
    (T' : TowerData g b.kapC Pr) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular 0 t₁) (hms : T₀.pl.manStart 1 ≤ t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hle : t₁ ≤ T'.pl.t 1) (hguard : T'.pl.slow 0 t₁ ≤ 4)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (hpin : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) :
    Tower.BaseDrive T₀.pl T'.pl t₁ ∧
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
        |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      T'.pl.slow 0 t₁ ≤ 3.75 := by
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0 := fun t' ht' ↦ (hT₀.psi_zero t' ht').1
  have hL : 2 ≤ T₀.pl.base.firstFreeLength := by rw [hT₀.base]; exact hT₀.two_le
  have hA0 : 1 ≤ T₀.pl.base.A0 := T₀.pl.base.A0_ge
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩
  have hxc0 : T₀.xc 0 = 0 := hT₀.xc_zero
  obtain ⟨-, -, -, -, hϖ', hψ'⟩ := base_extend_ring_s_bx_1_aux_scalars T' hB'
  have hslow_eq : ∀ u : ℝ, T'.pl.slow 0 u = T'.pl.varpiS 0 * (u - T'.pl.manStart 1) :=
    fun u ↦ Tower.base_extend_aux_g_slow_eq T'.pl u
  have hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 := by
    have h1 : t₁ = T'.pl.manStart 1 + T'.pl.slow 0 t₁ / T'.pl.varpiS 0 := by grind
    have h2 := div_le_div_of_nonneg_right hguard hϖ'.le
    rw [h1]; linarith
  have hal := hAR.along T' c t₁ hrun hB' hcD hhor hreg (by rw [min_eq_right hms]; exact hag)
      hle hms hov hpin
  obtain ⟨-, -, hpt, -, -, hκC1, -, μbar, κbar, εD, hμ, hκ, hE, hμ0, hκ0, hε0, hκδ0, hκδ1, h4,
      hLev, hcomb, hεD4, hεD5⟩ := hal
  have hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧
      (T'.nbg 1 t₁).G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s := by
    intro s hs
    obtain ⟨cG, hcG, hG⟩ := base_extend_ring_s_root_1_aux_node1G Cg b T' hB' ρ κδ t₁
        (hAR.core.trans (min_le_left _ _))
      (hAR.core.trans (min_le_right _ _)) s hs (hpt s hs).2.2.2.1 (hpt s hs).2.2.2.2.2.2.2.2.1
    exact ⟨cG, hcG.trans (by nlinarith), hG⟩
  have hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 :=
    ⟨hμ0, hκ0, hε0, hκδ0, hκδ1, h4, hLev, hcomb, hεD4, hεD5⟩
  obtain ⟨hdr, h375, -⟩ := base_drive_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hψ₀ hrun hB' hreg
    hms hag hfw₀ hov μbar κbar εD hμ hκ hκC1 hE κδ hκδ0 hGnode hsmall
  have hlv := base_level_along_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hrun hB' hreg
    hms hag hfw₀ hov μbar κbar εD hμ hκ hκC1 hE κδ hκδ0 hGnode hsmall
  have hms' : 0 ≤ T₀.pl.manStart 1 := hT₀.manStart_pos.le
  refine ⟨hdr, fun s hs ↦ ⟨(hlv s hs).1, (hlv s hs).2.trans ?_⟩, ?_⟩
  · have h8 : 0 ≤ εD * (8 / T'.pl.psi0 1) := mul_nonneg hε0 (by positivity)
    nlinarith [hs.2, hLev]
  · have h1 : T'.pl.slow 0 t₁ ≤ T'.pl.varpiS 0 * (3.75 / T'.pl.varpiS 0) := by cas
    rwa [mul_div_cancel₀ _ hϖ'.ne'] at h1

/-- The base drive and the wave vectors pass to a tower with the same phases and start time. -/
private theorem base_extend_ring_s_bx_2_aux_driveTransport {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₀ Tf T₁ : TowerData g κc Pr)
    (hbase : Tf.pl.base = T₁.pl.base) (hP : Tf.pl.P = T₁.pl.P)
    (hms : Tf.pl.manStart = T₁.pl.manStart) (hψ : Tf.pl.ψ = T₁.pl.ψ)
    (hX : Tf.pl.X = T₁.pl.X) (ht0 : Tf.pl.t 0 = T₁.pl.t 0) (s : ℝ) :
    (Tower.BaseDrive T₀.pl T₁.pl s → Tower.BaseDrive T₀.pl Tf.pl s) ∧
    (∀ m u, Tf.pl.xiN m u = T₁.pl.xiN m u) := by
  have hpsi0 : ∀ m, Tf.pl.psi0 m = T₁.pl.psi0 m := by intro m; unfold Tower.TowerData.psi0; rw [hP]
  have hxiN : ∀ m u, Tf.pl.xiN m u = T₁.pl.xiN m u := by
    intro m u; unfold Tower.TowerData.xiN; rw [hψ, hX]
  have hAgrad0 : ∀ u, Tf.pl.Agrad 0 u = T₁.pl.Agrad 0 u := by
    intro u; rw [chain_drive_man_budget_aux_Agrad0, chain_drive_man_budget_aux_Agrad0, hbase]
  have hms1 : ∀ m, Tf.pl.manStart m = T₁.pl.manStart m := fun m ↦ by rw [hms]
  have hvarpi : Tf.pl.varpiS 0 = T₁.pl.varpiS 0 := by
    unfold Tower.TowerData.varpiS; rw [hpsi0, hAgrad0, hms1]
  have hslow : ∀ u, Tf.pl.slow 0 u = T₁.pl.slow 0 u := by
    intro u; unfold Tower.TowerData.slow; rw [hpsi0, hAgrad0, hms1]
  have hofSlow : ∀ v, Tf.pl.ofSlow 0 v = T₁.pl.ofSlow 0 v := by
    intro v; unfold Tower.TowerData.ofSlow; rw [hms1, hvarpi]
  have hchildC : ∀ u, Tf.pl.childC 0 u = T₁.pl.childC 0 u := by
    intro u; unfold Tower.TowerData.childC; rw [hpsi0, hxiN, hxiN]
  have hOm0 : ∀ u, Tf.pl.Om0 u = T₁.pl.Om0 u := by
    intro u; unfold Tower.TowerData.Om0; rw [hbase, hψ]
  have hAflat0 : Tf.pl.Aflat 0 = T₁.pl.Aflat 0 := by unfold Tower.TowerData.Aflat; rw [ht0, hAgrad0]
  have hss : ∀ T : BoussinesqBlowup.Tower.TowerData κc Pr, T.steerSched 1 = 0.45 / Real.sqrt 2 := by
    intro T; unfold Tower.TowerData.steerSched Tower.Schedule.steerR; simp
  have hpsi0Sched : Tf.pl.psi0Sched 1 = T₁.pl.psi0Sched 1 := by
    unfold Tower.TowerData.psi0Sched Tower.TowerData.frakA; rw [hss, hss,
        show (1 : ℕ) - 1 = 0 from rfl, hAflat0]
  refine ⟨fun h ↦ ?_, hxiN⟩
  unfold Tower.BaseDrive Tower.StageDrive at h ⊢
  simp only [hms1, hslow, hofSlow, hchildC, hpsi0, hxiN, hψ, hOm0, hbase, hpsi0Sched, hvarpi]
  exact h

/-- A landed base run extends a little past its landing under the hold law: smooth steering angle
with `ψ' = -StrueR 1`, base drive and level within `10⁻⁴` of 1 up to `t₁ + ε`. -/
private theorem base_extend_ring_s_root_1_aux_overrun (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2)
    (hHOLD : ∀ (T' : TowerData g b.kapC Pr) (s : ℝ),
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s → T'.BaseOKRing Cg b → T'.RunRegular 0 s →
      T'.pl.t 1 < s → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      Tower.BaseDrive T₀.pl T'.pl s →
      ∀ t' ∈ Icc (T'.pl.t 1) s, HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) s) t')
    (T' : TowerData g b.kapC Pr) (t₁ : ℝ)
    (hsr : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular 0 t₁) (hms : T₀.pl.manStart 1 ≤ T'.pl.t 1) (ht1pos : 0 < T'.pl.t 1)
    (hlt : T'.pl.t 1 < t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1)) (hg : T'.pl.slow 0 t₁ ≤ 4)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (hpin : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 (T'.pl.t 1) ≤ sv + c.D) :
    ∃ ε > 0, T'.RunRegular 0 (T'.pl.t 1 + ε) ∧
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ
    (T₀.pl.P 1).aPrev (T'.pl.t 1 + ε) ∧
      ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 (T'.pl.t 1 + ε)) ∧
      (∀ t' ∈ Icc (T'.pl.t 1) (T'.pl.t 1 + ε),
        HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) (T'.pl.t 1 + ε)) t') ∧
      Tower.BaseDrive T₀.pl T'.pl (T'.pl.t 1 + ε) ∧
      (∀ s ∈ Icc 0 (T'.pl.t 1 + ε),
        |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) := by
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := by norm_num
  have h01 : 0 ≤ T₀.pl.tIn 1 := by change 0 ≤ T₀.pl.t 0; rw [ht00]
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0 := fun t' ht' ↦ (hT₀.psi_zero t' ht').1
  have hL : 2 ≤ T₀.pl.base.firstFreeLength := by rw [hT₀.base]; exact hT₀.two_le
  have hA0 : 1 ≤ T₀.pl.base.A0 := T₀.pl.base.A0_ge
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩
  have hxc0 : T₀.xc 0 = 0 := hT₀.xc_zero
  obtain ⟨-, -, -, -, hϖ', hψf⟩ := base_extend_ring_s_bx_1_aux_scalars T' hB'
  have hslow_eq : ∀ u : ℝ, T'.pl.slow 0 u = T'.pl.varpiS 0 * (u - T'.pl.manStart 1) :=
    fun u ↦ Tower.base_extend_aux_g_slow_eq T'.pl u
  have hms₁ : T₀.pl.manStart 1 ≤ t₁ := hms.trans hlt.le
  have hovf : ∀ s, s ≤ t₁ → ∀ sv' : ℝ, Evolution.Crossed T' 0 sv' →
      T'.pl.slow 0 s ≤ sv' + c.D + 1 / 20 :=
    fun s hs sv' hcr' ↦ by
    have : T'.pl.slow 0 s ≤ T'.pl.slow 0 t₁ := by cas
    linarith [hov sv' hcr']
  have hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 := by
    have h1 : t₁ = T'.pl.manStart 1 + T'.pl.slow 0 t₁ / T'.pl.varpiS 0 := by grind
    have h2 := div_le_div_of_nonneg_right hg hϖ'.le
    rw [h1]; linarith
  have hag' : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) := by
    rw [min_eq_right hms₁]; exact hag
  obtain ⟨ε₀, hε₀, -, hpost⟩ := hAR.along_post T' c t₁ hrun hB' hcD hhor hreg hag' hlt hms hov hpin
  set t' := min ((T'.pl.t 1 + t₁) / 2) (T'.pl.t 1 + ε₀ / 2) with ht'def
  have htD_lt : T'.pl.t 1 < t' := lt_min (by linarith) (by linarith)
  have ht'_lt₁ : t' < t₁ := (min_le_left _ _).trans_lt (by linarith)
  have ht'_ε : t' < T'.pl.t 1 + ε₀ := (min_le_right _ _).trans_lt (by linarith)
  have ht'I : t' ∈ Icc (T'.pl.t 1) t₁ := ⟨htD_lt.le, ht'_lt₁.le⟩
  have hms' : T₀.pl.manStart 1 ≤ t' := hms.trans htD_lt.le
  have ht'0 : 0 < t' := ht1pos.trans htD_lt
  obtain ⟨-, hpt, -, -, hκC1, μbar, κbar, εD, hμ, hκ, hE, hμ0, hκ0, hε0, hκδ0, hκδ1, h4,
      hLev, hcomb, hεD4, hεD5⟩ :=
    hpost t' ht'I ht'_ε
  have hsmooth : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := base_extend_ring_s_unq_2_aux_pr_smooth hrun
  have hdifft' : DifferentiableAt ℝ T'.pl.ψ t' :=
    ((hsmooth.differentiableOn (by simp)) t' ⟨ht'0.le, ht'_lt₁.le⟩).differentiableAt
      (Icc_mem_nhds ht'0 ht'_lt₁)
  have hrun' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t' := by
    exact Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ t' hrun
      hmono h01 ⟨by rw [ht00]; exact ht'0.le, ht'_lt₁.le⟩ hdifft'
  have hreg' : T'.RunRegular 0 t' := hreg.mono ht'_lt₁.le
  have hρℓ : ρ ≤ b.ell0 / 4 := hAR.core.trans (min_le_left _ _)
  have hρR2 : ρ ≤ g.R₀ / 2 := hAR.core.trans (min_le_right _ _)
  have hκsq : κδ ^ 2 / 2 ≤ κδ := by nlinarith [hκδ0, hκδ1]
  have hGnode : ∀ s ∈ Icc 0 t', ∃ cG : ℝ, |cG - 1| ≤ κδ ∧
      (T'.nbg 1 t').G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s := by
    intro s hs
    obtain ⟨cG, hcG, hG⟩ := base_extend_ring_s_root_1_aux_node1G Cg b T' hB' ρ κδ t' hρℓ hρR2 s hs
      (hpt s hs).2.2.2.1 (hpt s hs).2.2.2.2.2.2.2.2.1
    exact ⟨cG, hcG.trans hκsq, hG⟩
  have hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t' + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t') + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t' ≤ 1e-4 ∧
      24 * μbar * t' + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t' * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t' * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t') ≤ T'.pl.psi0 1 ^ 2 * 1e-6 :=
    ⟨hμ0, hκ0, hε0, hκδ0, hκδ1, h4, hLev, hcomb, hεD4, hεD5⟩
  obtain ⟨hdrive', -, -⟩ :=
    base_drive_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t' hB₀ hψ₀ hrun' hB' hreg'
    hms' hag hfw₀ (hovf t' ht'_lt₁.le) μbar κbar εD hμ hκ hκC1 hE κδ hκδ0 hGnode hsmall
  have hlv := base_level_along_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t' hB₀ hrun' hB' hreg'
    hms' hag hfw₀ (hovf t' ht'_lt₁.le) μbar κbar εD hμ hκ hκC1 hE κδ hκδ0 hGnode hsmall
  have hlev' : ∀ s ∈ Icc 0 t', |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4 := by
    intro s hs
    refine (hlv s hs).2.trans ?_
    have h8 : 0 ≤ εD * (8 / T'.pl.psi0 1) := mul_nonneg hε0 (div_nonneg (by norm_num) hψf.le)
    exact (mul_le_mul_of_nonneg_left hs.2 h8).trans hLev
  have hhold := hHOLD T' t' hsr hrun' hB' hreg' htD_lt hag hdrive'
  have hε : T'.pl.t 1 + (t' - T'.pl.t 1) = t' := by ring
  refine ⟨t' - T'.pl.t 1, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hε]; exact hreg'
  · rw [hε]; exact hrun'
  · rw [hε]; exact base_extend_ring_s_unq_2_aux_pr_smooth hrun'
  · rw [hε]; exact hhold
  · rw [hε]; exact hdrive'
  · rw [hε]; exact hlev'

/-- Assembly of the extension: a base run that lands becomes a full stage run with the extension
facts past its landing. -/
private theorem base_extend_ring_s_bx_2_aux_assemble (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2)
    (hDRV : ∀ (T' : TowerData g b.kapC Pr) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      T₀.pl.manStart 1 ≤ t₁ → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) → t₁ ≤ T'.pl.t 1 →
      T'.pl.slow 0 t₁ ≤ 4 →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
      Tower.BaseDrive T₀.pl T'.pl t₁ ∧
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
        |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      T'.pl.slow 0 t₁ ≤ 3.75)
    (hHOLD : ∀ (T' : TowerData g b.kapC Pr) (s : ℝ),
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s → T'.BaseOKRing Cg b → T'.RunRegular 0 s →
      T'.pl.t 1 < s → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
            Tower.BaseDrive T₀.pl T'.pl s →
      ∀ t' ∈ Icc (T'.pl.t 1) s, HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) s) t')
    (T₁ : TowerData g b.kapC Pr) (t₁ : ℝ)
    (hrun₁ : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB₁ : T₁.BaseOKRing Cg b) (hreg₁ : T₁.RunRegular 0 t₁)
    (hfree₁ : ∀ j, 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ t₁ → T₁.node j t = T₁.xc t)
    (hag₁ : Evolution.RunsAgreeUpTo T₀ T₁ 0 (T₀.pl.manStart 1)) (hP₁ : T₁.pl.P = T₀.pl.P)
    (hguard₁ : T₁.pl.slow 0 t₁ ≤ 4)
    (hle₁ : t₁ ≤ T₁.pl.t 1)
    (hclk₁ : ∃ t₀ ∈ Icc (T₀.pl.manStart 1) t₁, t₁ - t₀ ≤ (1 / 20) / T₀.pl.varpiS 0 ∧
      ∀ sv, Evolution.Tower.Crossed T₁.pl 0 sv → T₁.pl.slow 0 t₀ ≤ sv + c.D)
    (sv : ℝ) (hsv : Evolution.Tower.Crossed T₁.pl 0 sv) (hland : T₁.pl.ofSlow 0 (sv + c.D) < t₁) :
    ∃ T' : TowerData g b.kapC Pr, T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T'
      0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ∧ T'.BaseOKRing Cg b ∧
      T'.pl.base = T₀.pl.base ∧ Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) ∧
      T'.node 2 (T'.pl.t 1) = T'.xc (T'.pl.t 1) ∧
      T'.RunRegular 0 (T'.pl.t 1) ∧ Tower.BaseDrive T₀.pl T'.pl (T'.pl.t 1) ∧
      (∀ s ∈ Icc 0 (T'.pl.t 1), |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      (Tower.TowerData.landingFn Tower.flatScheme 0 (fun _ ↦ T'.pl) c.D = 0 →
        ∃ ε > 0, T'.RunRegular 0 (T'.pl.t 1 + ε) ∧
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T'.pl.t 1 + ε) ∧
          ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 (T'.pl.t 1 + ε)) ∧
          (∀ t' ∈ Icc (T'.pl.t 1) (T'.pl.t 1 + ε),
            HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) (T'.pl.t 1 + ε)) t') ∧
          Tower.BaseDrive T₀.pl T'.pl (T'.pl.t 1 + ε) ∧
          (∀ s ∈ Icc 0 (T'.pl.t 1 + ε),
            |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4)) ∧ T'.pl.P = T₀.pl.P := by
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have hms0 : 0 < T₀.pl.manStart 1 := hT₀.manStart_pos
  have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := by norm_num
  have h01 : 0 ≤ T₀.pl.tIn 1 := by change 0 ≤ T₀.pl.t 0; rw [ht00]
  obtain ⟨hagpl, hst₁, -, -, haP₁⟩ := stageSystemR_window_aux_pr hrun₁
  have hbase₁ : T₁.pl.base = T₀.pl.base := hagpl.base
  have hmsEq : T₁.pl.manStart 1 = T₀.pl.manStart 1 := ((hag₁.1).2.2.2 (Or.inl le_rfl)).symm
  have hslow_eq : ∀ (T : TowerData g b.kapC Pr) (u : ℝ), T.pl.slow 0 u =
      T.pl.varpiS 0 * (u - T.pl.manStart 1) := fun T u ↦
    Tower.base_extend_aux_g_slow_eq T.pl u
  have hϖform : ∀ (T : TowerData g b.kapC Pr), T.BaseOKRing Cg b →
      T.pl.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 := by
    intro T hB
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    rw [chain_drive_man_budget_aux_Agrad0, hB.steer1, hB.units1, hB.normalisation]
  have hϖpos : 0 < 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 := by positivity
  have hϖ₀ : 0 < T₀.pl.varpiS 0 := by rw [hϖform T₀ hT₀.baseOK]; exact hϖpos
  have Eϖ : T₁.pl.varpiS 0 = T₀.pl.varpiS 0 := by rw [hϖform T₁ hB₁, hϖform T₀ hT₀.baseOK]
  have hϖ₁ : 0 < T₁.pl.varpiS 0 := by rw [Eϖ]; exact hϖ₀
  set tD := T₁.pl.ofSlow 0 (sv + c.D) with htD_def
  have hDpos : 0 < c.D := c.pos
  have hms_lt_tD : T₁.pl.manStart 1 < tD := by
    rw [htD_def]; unfold Tower.TowerData.ofSlow
    have := div_pos (show 0 < sv + c.D by linarith [hsv.1]) hϖ₁
    linarith
  have htD0 : 0 < tD := by rw [hmsEq] at hms_lt_tD; linarith
  have restrict : ∀ s, s ∈ Icc (T₀.pl.t 0) t₁ → DifferentiableAt ℝ T₁.pl.ψ s →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s := by
    intro s hs hd
    exact Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T₁ b 0 c t₁ s hrun₁
      hmono h01 hs hd
  have hsmooth₁ : ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 t₁) := base_extend_ring_s_unq_2_aux_pr_smooth hrun₁
  have hdiffD : DifferentiableAt ℝ T₁.pl.ψ tD :=
    ((hsmooth₁.differentiableOn (by simp)) tD ⟨htD0.le, hland.le⟩).differentiableAt
      (Icc_mem_nhds htD0 hland)
  have hrunD : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev tD :=
    restrict tD ⟨by rw [ht00]; exact htD0.le, hland.le⟩ hdiffD
  have hregD : T₁.RunRegular 0 tD := hreg₁.mono hland.le
  have hrest : derivWithin T₁.pl.ψ (Icc 0 tD) 0 = 0 := by
    have hψ0 : ∀ u, 0 ≤ u → u ≤ T₀.pl.manStart 1 → T₁.pl.ψ u = 0 := fun u hu0 hu ↦
      ((hag₁.1).1 u hu).symm.trans (hT₀.psi_zero u ⟨hu0, hu⟩).1
    have hev : T₁.pl.ψ =ᶠ[𝓝[Icc 0 tD] 0] fun _ ↦ (0 : ℝ) := by
      have hIio : Iio (T₀.pl.manStart 1) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hms0
      filter_upwards [mem_nhdsWithin_of_mem_nhds hIio, self_mem_nhdsWithin] with u hu hu'
      exact hψ0 u hu'.1 hu.le
    have hd : HasDerivWithinAt T₁.pl.ψ 0 (Icc 0 tD) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 tD) (0 : ℝ)).congr_of_eventuallyEq hev
        (hψ0 0 le_rfl hms0.le)
    exact hd.derivWithin (uniqueDiffOn_Icc htD0 0 (left_mem_Icc.2 htD0.le))
  obtain ⟨Tf, hrunf, hregf, hguard, hBf, htk1, hdsel, htm, hbase, hP, hms, hψ, hθL, homL, huL, hX,
      hPhi, hRhat, hGam, hvSt, homSt,
      hxc, hnode⟩ :=
    relabelR_run Cg Kop hK χ₀ hχ η T₀ T₁ b 0 (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      c tD t₁ hland.le
      (by rw [ht00]; exact htD0) hrunD hregD hrun₁ hreg₁ hB₁ (fun _ ↦ hrest)
  obtain ⟨htIn, hpsi, hAgrad, hfrak, hvarpi, hslow, hofSlow, hchildC, hcross⟩ :=
    stageSystemR_extend_aux_scalars Tf T₁ 0 hbase hP hms hψ hX hRhat htm
  have htk1' : Tf.pl.t 1 = tD := htk1
  have hms1 : Tf.pl.manStart 1 = T₁.pl.manStart 1 := by rw [hms]
  have htDf : Tf.pl.t (0 + 1) = Tf.pl.ofSlow 0 (sv + c.D) := by rw [htk1, hofSlow]
  have hsvf : Evolution.Tower.Crossed Tf.pl 0 sv := (hcross sv).mpr hsv
  have hϖf : 0 < Tf.pl.varpiS 0 := by rw [hvarpi]; exact hϖ₁
  have haPf : (T₀.pl.P 1).aPrev = Tf.pl.frakAman 0 := by
    have e : Tf.pl.frakAman 0 = b.kapC * Tf.pl.base.A0 := by
      unfold Tower.TowerData.frakAman; rw [chain_drive_man_budget_aux_Agrad0]
    rw [e, hbase, ← hB₁.units1]; exact haP₁.symm
  have hrunf' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Tf 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (Tf.pl.t (0 + 1)) := by
    grind
  have hsr : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Tf 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev :=
    stageSystemR_extend_aux_stageRun T₀ Tf 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev sv hrunf'
      hϖf hsvf htDf hdsel haPf
  have hagf : Evolution.RunsAgreeUpTo T₀ Tf 0 (T₀.pl.manStart 1) := by
    unfold Evolution.RunsAgreeUpTo Tower.RunsAgreeUpTo at hag₁ ⊢
    rw [hψ, hθL, homL, huL, hX, hPhi, hRhat, hms, hGam, hvSt, homSt, hxc, hnode]
    exact hag₁
  obtain ⟨t₀, ht₀, hcap, hnl0⟩ := hclk₁
  have hov₁ : ∀ s, s ≤ t₁ → ∀ sv' : ℝ, Evolution.Tower.Crossed T₁.pl 0 sv' →
      T₁.pl.slow 0 s ≤ sv' + c.D + 1 / 20 := by
    intro s hs sv' hcr'
    have h1 := hnl0 sv' hcr'
    have h2 : T₁.pl.slow 0 s ≤ T₁.pl.slow 0 t₁ := by
      rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ₁.le
    have h3 : T₁.pl.slow 0 t₁ = T₁.pl.slow 0 t₀ + T₁.pl.varpiS 0 * (t₁ - t₀) := by
      rw [hslow_eq, hslow_eq]; ring
    have h4 : T₁.pl.varpiS 0 * (t₁ - t₀) ≤ 1 / 20 := by
      rw [Eϖ]
      calc T₀.pl.varpiS 0 * (t₁ - t₀) ≤
            T₀.pl.varpiS 0 * ((1 / 20) / T₀.pl.varpiS 0) := mul_le_mul_of_nonneg_left hcap hϖ₀.le
        _ = 1 / 20 := mul_div_cancel₀ _ hϖ₀.ne'
    linarith
  have hovf : ∀ s, s ≤ t₁ → ∀ sv' : ℝ, Evolution.Crossed Tf 0 sv' →
      Tf.pl.slow 0 s ≤ sv' + c.D + 1 / 20 :=
    fun s hs sv' hcr' ↦ by
    rw [hslow]; exact hov₁ s hs sv' ((hcross sv').mp hcr')
  have hslow_mono : ∀ s, s ≤ t₁ → Tf.pl.slow 0 s ≤ 4 := fun s hs ↦ by
    rw [hslow]
    have : T₁.pl.slow 0 s ≤ T₁.pl.slow 0 t₁ := by
      rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ₁.le
    linarith
  have hmsf_tD : T₀.pl.manStart 1 ≤ tD := by rw [← hmsEq]; exact hms_lt_tD.le
  have hslow₁le : ∀ s, s ≤ t₁ → T₁.pl.slow 0 s ≤ 4 := fun s hs ↦ by grind
  have htr := fun s ↦ base_extend_ring_s_bx_2_aux_driveTransport T₀ Tf T₁ hbase hP hms hψ hX
      (htm 0 (by omega)) s
  have hxiNf : ∀ m u, Tf.pl.xiN m u = T₁.pl.xiN m u := (htr 0).2
  have hslowD : T₁.pl.slow 0 tD = sv + c.D := by
    rw [htD_def, hslow_eq]; unfold Tower.TowerData.ofSlow; field_simp; ring
  have hpinD : ∀ sv' : ℝ, Evolution.Crossed T₁ 0 sv' → T₁.pl.slow 0 tD ≤ sv' + c.D := fun sv' h ↦ by
    rw [hslowD, Evolution.crossed_unique T₁ 0 hsv h]
  obtain ⟨hdriveD₁, hlevD₁, -⟩ :=
    hDRV T₁ tD hrunD hB₁ hregD hmsf_tD hag₁ (hland.le.trans hle₁) (hslow₁le tD hland.le)
    (fun sv' h ↦ hov₁ tD hland.le sv' h) hpinD
  have hdriveD : Tower.BaseDrive T₀.pl Tf.pl tD := (htr tD).1 hdriveD₁
  have hlevD : ∀ s ∈ Icc 0 tD, |inner ℝ (perp (Tf.pl.xiN 1 s)) (Tf.pl.xiN 0 s) - 1| ≤
      1e-4 := fun s hs ↦ by
    grind
  have hnode2 : Tf.node 2 (Tf.pl.t 1) = Tf.xc (Tf.pl.t 1) := by
    rw [htk1', hnode, hxc]; exact hfree₁ 2 le_rfl tD (by rw [ht00]; exact htD0) hland.le
  refine ⟨Tf, hsr, hBf, hbase.trans hbase₁, hagf, hnode2, by rw [htk1']; exact hregf,
      by rw [htk1']; exact hdriveD,
    fun s hs ↦ hlevD s (by rw [htk1'] at hs; exact hs), fun hD ↦ ?_, hP.trans hP₁⟩
  obtain ⟨hrunf₁, hregf₁⟩ := hguard hD
  have hlt₁ : Tf.pl.t 1 < t₁ := by rw [htk1']; exact hland
  have hmsf : T₀.pl.manStart 1 ≤ Tf.pl.t 1 := by rw [htk1']; exact hmsf_tD
  have htf0 : 0 < Tf.pl.t 1 := by rw [htk1']; exact htD0
  exact base_extend_ring_s_root_1_aux_overrun g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ hW μδ ρ κδ hAR c
      hcD hHOLD Tf t₁ hsr hrunf₁ hBf
    hregf₁ hmsf htf0 hlt₁ hagf (hslow_mono t₁ le_rfl) (hovf t₁ le_rfl) (fun sv' h ↦ by
      rw [htk1', hslow]; exact hpinD sv' ((hcross sv').mp h))

/-- Extension of base runs: every control in the range gives a full regular stage run that agrees
with the prefix, carries the run facts, and continues past its landing under the hold law with the
base drive and the level bound. -/
private theorem base_extend_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (Kφ : ℝ) (hKφ : 0 ≤ Kφ) (hμδ : 0 ≤ μδ) (hρR : 4 * ρ ≤ g.R₀)
    (hκφ : κδ ≤ Kφ)
    (hreg₀ : T₀.RunRegular 0 (T₀.pl.manStart 1))
    (hnodes₀ : ∀ j, 2 ≤ j → ∀ t ∈ Ioc (T₀.pl.t 0) (T₀.pl.manStart 1), T₀.node j t = T₀.xc t)
    (hHOLD : ∀ (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev t₁ →
      T.BaseOKRing Cg b → T.RunRegular 0 t₁ → T.pl.t 1 < t₁ → Tower.BaseDrive T₀.pl T.pl t₁ →
      (∀ t' ∈ Icc (T.pl.t 1) t₁,
        HasDerivWithinAt T.pl.ψ (-(T.StrueR 1 t')) (Icc (T.pl.t 1) t₁) t') ∧
      (∀ t' ∈ Icc (T.pl.t 1) t₁, T.pl.xiN 1 t' 0 = 0 ∧ T.pl.xiN 1 t' 1 ≠ 0))
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (hℓ : (T₀.pl.P 1).ell ≤ baseStepEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hμδ1 : μδ ≤ 1) (hKφ1 : Kφ ≤ 1)
    (hρden : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd μδ hμδ hμδ1
      Kφ hKφ hKφ1 p rfl rfl)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2) :
    ∃ T' : TowerData g b.kapC Pr, T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T'
      0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ∧ T'.BaseOKRing Cg b ∧
      T'.pl.base = T₀.pl.base ∧ Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) ∧
      T'.node 2 (T'.pl.t 1) = T'.xc (T'.pl.t 1) ∧
      T'.RunRegular 0 (T'.pl.t 1) ∧ Tower.BaseDrive T₀.pl T'.pl (T'.pl.t 1) ∧
      (∀ s ∈ Icc 0 (T'.pl.t 1), |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      (Tower.TowerData.landingFn Tower.flatScheme 0 (fun _ ↦ T'.pl) c.D = 0 →
        ∃ ε > 0, T'.RunRegular 0 (T'.pl.t 1 + ε) ∧
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T'.pl.t 1 + ε) ∧
          ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 (T'.pl.t 1 + ε)) ∧
          (∀ t' ∈ Icc (T'.pl.t 1) (T'.pl.t 1 + ε),
            HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) (T'.pl.t 1 + ε)) t') ∧
          Tower.BaseDrive T₀.pl T'.pl (T'.pl.t 1 + ε) ∧
          (∀ s ∈ Icc 0 (T'.pl.t 1 + ε),
            |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4)) ∧
      T'.pl.P = T₀.pl.P := by
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hpr₀ : ∀ c : Tower.ControlMember Tower.flatScheme,
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1) := fun c ↦ by
    rw [hT₀.lam1]; exact hT₀.prefixRun c
  have hrun₀ : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1) := by
    grind
  obtain ⟨-, -, -, -, hϖ₀, -⟩ := base_extend_ring_s_bx_1_aux_scalars T₀ hB₀
  have hmono : T₀.pl.t (0 - 1) ≤ T₀.pl.t 0 := le_rfl
  have hslow_eq : ∀ (T' : TowerData g b.kapC Pr) (u : ℝ), T'.pl.slow 0 u =
      T'.pl.varpiS 0 * (u - T'.pl.manStart 1) :=
    fun T' u ↦ Tower.base_extend_aux_g_slow_eq T'.pl u
  obtain ⟨ΓOf, huni, hbox, hr1, hΓ⟩ :=
    base_extend_ring_s_bx_1_aux_SF g Pr Kop hK χ₀ hχ η hη Cg b hηb p T₀ Λ₁ hT₀ μδ ρ κδ hAR Kφ hKφ
        hμδ hρR hκφ Bd hBd hℓ hμδ1 hKφ1 hρden
  set Tmax := T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 with hTmax
  set Te := Tmax + 1 with hTe
  set Γ := ΓOf Te with hΓdef
  obtain ⟨δ₁, hδ₁, hstep⟩ :=
    base_local_step_ring_aux_main g Pr Kop hK χ₀ hχ η Cg b hηb p T₀ Λ₁ hT₀ c Γ
  set ηs := min δ₁ ((1 / 20) / T₀.pl.varpiS 0) with hηs
  have hcap0 : 0 < (1 / 20) / T₀.pl.varpiS 0 := div_pos (by norm_num) hϖ₀
  have hηpos : 0 < ηs := lt_min hδ₁ hcap0
  have hηδ : ηs ≤ δ₁ := min_le_left _ _
  have hηcap : ηs ≤ (1 / 20) / T₀.pl.varpiS 0 := min_le_right _ _
  have hDRV : ∀ (T' : TowerData g b.kapC Pr) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      T₀.pl.manStart 1 ≤ t₁ → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) → t₁ ≤ T'.pl.t 1 →
      T'.pl.slow 0 t₁ ≤ 4 →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
      Tower.BaseDrive T₀.pl T'.pl t₁ ∧
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
        |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      T'.pl.slow 0 t₁ ≤ 3.75 :=
    fun T' t₁ ↦ base_extend_ring_s_bx_1_aux_drive g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ hW μδ ρ κδ
      hAR c hcD T' t₁
  have hdrive : ∀ (T' : TowerData g b.kapC Pr) (t t₀ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t → T'.BaseOKRing Cg b → T'.RunRegular 0 t → t ≤ T'.pl.t 1 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) → T₀.pl.manStart 1 ≤ t →
      T'.pl.slow 0 t ≤ 4 → t₀ ≤ t →
      t - t₀ ≤ (1 / 20) / T₀.pl.varpiS 0 →
      (∀ sv, Evolution.Tower.Crossed T'.pl 0 sv → T'.pl.slow 0 t₀ ≤ sv + c.D) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t ≤ sv + c.D) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t ≤ sv + c.D + 1 / 20) ∧
      Tower.BaseDrive T₀.pl T'.pl t ∧
      (∀ s ∈ Icc 0 t, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
        |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      T'.pl.slow 0 t ≤ 3.75 := by
    intro T' t t₀ hrun hB hreg hle hag hms hg ht₀ hcap hnl0 hpin
    obtain ⟨hmsEq, Eϖ, -, -, -⟩ := base_extend_ring_s_bx_1_aux_clock T₀ T' hB₀ hrun hB
    have hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t ≤ sv + c.D + 1 / 20 := by grind
    exact ⟨hov, hDRV T' t hrun hB hreg hms hag hle hg hov hpin⟩
  let good : TowerData g b.kapC Pr × ℝ → Prop := fun q ↦
    T₀.pl.manStart 1 ≤ q.2 ∧ T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop q.1 0
      c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev q.2 ∧ q.1.BaseOKRing Cg b ∧
    q.1.RunRegular 0 q.2 ∧ q.2 ≤ q.1.pl.t 1 ∧
      (∀ j, 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ q.2 → q.1.node j t = q.1.xc t) ∧
    Evolution.RunsAgreeUpTo T₀ q.1 0 (T₀.pl.manStart 1) ∧ q.1.pl.P = T₀.pl.P ∧
      q.1.pl.slow 0 q.2 ≤ 4 ∧
    ∃ t₀ ∈ Icc (T₀.pl.manStart 1) q.2, q.2 - t₀ ≤ (1 / 20) / T₀.pl.varpiS 0 ∧
      (∀ sv, Evolution.Tower.Crossed q.1.pl 0 sv → q.1.pl.slow 0 t₀ ≤ sv + c.D)
  let landed : TowerData g b.kapC Pr × ℝ → Prop := fun q ↦
    ∃ sv, Evolution.Tower.Crossed q.1.pl 0 sv ∧ q.1.pl.ofSlow 0 (sv + c.D) < q.2
  have hfree₀ : ∀ j, 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ T₀.pl.manStart 1 → T₀.node j t = T₀.xc t :=
    fun j hj t h1 h2 ↦ hnodes₀ j hj t ⟨h1, h2⟩
  obtain ⟨⟨T₁, t₁⟩, ⟨hms₁, hrun₁, hB₁, hreg₁, hle₁, hfree₁, hag₁, hP₁, hg₁, hclk₁⟩,
      ⟨sv, hsv, hl⟩⟩ :=
    stageSystem_extend_aux_iterate good landed (fun q ↦ q.2)
      (fun q ↦ ((@ite ℕ (q.1.pl.manStart (0 + 1) ≤ q.2) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed q.1.pl 0 sv ∧ q.1.pl.ofSlow 0 sv ≤ q.2)
          (Classical.dec _) 1 0) + (@ite ℕ (∃ sv, Evolution.Tower.Crossed q.1.pl 0 sv ∧
            q.1.pl.ofSlow 0 (sv + c.D) ≤ q.2) (Classical.dec _) 1 0)))
      ηs (4 / T₀.pl.varpiS 0) (T₀.pl.manStart 1) hηpos
      (fun q _ ↦ stageSystem_extend_aux_evCount_le q.1.pl 0 c q.2)
      (fun q hq _ ↦ by
        obtain ⟨hms, hrun, hB, hreg, hle, hfree, hag, hP, hg, t₀, ht₀, hcapq, hnl0⟩ := hq
        obtain ⟨hmsEq, Eϖ, -, -, -⟩ := base_extend_ring_s_bx_1_aux_clock T₀ q.1 hB₀ hrun hB
        have h1 : q.2 = T₀.pl.manStart 1 + q.1.pl.slow 0 q.2 / T₀.pl.varpiS 0 := by cas
        have h2 := div_le_div_of_nonneg_right hg hϖ₀.le
        change q.2 ≤ T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0
        rw [h1]; linarith)
      (fun q hq hnl ↦ by
        obtain ⟨hms, hrun, hB, hreg, hle, hfree, hag, hP, hg, t₀, ht₀, hcapq, hnl0⟩ := hq
        obtain ⟨hmsEq, Eϖ, -, -, -⟩ := base_extend_ring_s_bx_1_aux_clock T₀ q.1 hB₀ hrun hB
        have hnl' : Evolution.NotLandedBefore q.1 0 c q.2 := fun sv hsv ↦ not_lt.mp fun h ↦
            hnl ⟨sv, hsv, h⟩
        have hpinq : ∀ sv, Evolution.Crossed q.1 0 sv → q.1.pl.slow 0 q.2 ≤ sv + c.D :=
          stageSystemR_landed_aux_nl_transfer T₀ q.1 q.1 0 c (1 / 80) _ _ q.2 q.2 q.2
            hmono hrun hrun
            (base_stepFacts_frame_ring_s_for_2_aux_runsAgree_refl q.1 0 q.2).1
              (by rw [Eϖ]; exact hϖ₀.le) hnl'
        obtain ⟨hov, hdr, hlev, h375⟩ :=
          hdrive q.1 q.2 t₀ hrun hB hreg hle hag hms hg ht₀.2 hcapq hnl0 hpinq
        have hTm : q.2 + (ΓOf Te).r ≤ Te := by
          have h := hdr.2; rw [hmsEq, Eϖ] at h
          have h' := hr1 Te
          change q.2 + (ΓOf Te).r ≤ T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 + 1
          linarith
        have hF := hΓ c q.1 q.2 Te hms hrun hB hcD hreg hle hag hdr hov hpinq (fun s hs ↦
              (hlev s hs).2.trans (by norm_num)) hTm
        obtain ⟨T'', δ', hδ'0, hδ'η, hrun'', hB'', hreg'', hfree'', hag', hsw, hle'', hP''⟩ :=
          hstep q.1 q.2 ηs hηpos hηδ hms hrun hB hreg hfree hF hag
        have hag'' : Evolution.RunsAgreeUpTo T₀ T'' 0 (T₀.pl.manStart 1) :=
          base_extend_ring_s_bx_1_aux_agree_trans T₀ q.1 T'' hrun'' hms hag hag'
        obtain ⟨hmsEq'', Eϖ'', -, -, -⟩ := base_extend_ring_s_bx_1_aux_clock T₀ T'' hB₀ hrun'' hB''
        have hϖq : 0 ≤ q.1.pl.varpiS 0 := by rw [Eϖ]; exact hϖ₀.le
        have hϖ'' : 0 ≤ T''.pl.varpiS 0 := by rw [Eϖ'']; exact hϖ₀.le
        have hnl0'' : ∀ sv, Evolution.Tower.Crossed T''.pl 0 sv → T''.pl.slow 0 q.2 ≤ sv + c.D :=
          stageSystemR_landed_aux_nl_transfer T₀ q.1 T'' 0 c (1 / 80) _ _ q.2 (q.2 + δ') q.2
              hmono hrun hrun''
            hag'.1 hϖ'' hnl'
        have E := stageSystemR_landed_aux_evCount_step T₀ q.1 T'' 0 c (1 / 80) _ _ q.2 (q.2 + δ')
              q.2 (q.2 + δ') hmono
          hrun hrun'' hag'.1 hϖq (by linarith)
        have hg'' : T''.pl.slow 0 (q.2 + δ') ≤ 4 := by
          have e1 : T''.pl.slow 0 (q.2 + δ') = T₀.pl.varpiS 0 * (q.2 - T₀.pl.manStart 1) +
              T₀.pl.varpiS 0 * δ' := by
            cas
          have e2 : q.1.pl.slow 0 q.2 = T₀.pl.varpiS 0 * (q.2 - T₀.pl.manStart 1) := by
            rw [hslow_eq, Eϖ, hmsEq]
          have e3 : T₀.pl.varpiS 0 * δ' ≤ 1 / 20 := by
            calc T₀.pl.varpiS 0 * δ' ≤ T₀.pl.varpiS 0 * ((1 / 20) / T₀.pl.varpiS 0) :=
                mul_le_mul_of_nonneg_left (hδ'η.trans hηcap) hϖ₀.le
              _ = 1 / 20 := mul_div_cancel₀ _ hϖ₀.ne'
          rw [e1, ← e2]; linarith
        refine ⟨⟨T'', q.2 + δ'⟩, ⟨by change T₀.pl.manStart 1 ≤ q.2 + δ'; linarith, hrun'', hB'',
              hreg'', hle'', hfree'', hag'', hP''.trans hP, hg'', q.2,
          ⟨hms, by change q.2 ≤ q.2 + δ'; linarith⟩,
              by change q.2 + δ' - q.2 ≤ (1 / 20) / T₀.pl.varpiS 0; linarith, hnl0''⟩, E.1, ?_⟩
        rcases hsw with h | h
        · left; change q.2 + δ' = q.2 + ηs; rw [h]
        · right; exact ⟨show q.2 < q.2 + δ' by linarith, E.2 (by linarith) h⟩)
      ⟨T₀, T₀.pl.manStart 1⟩
      ⟨le_rfl, hrun₀, hB₀, hreg₀, hT₀.manStart_le_t1, hfree₀,
              base_stepFacts_frame_ring_s_for_2_aux_runsAgree_refl T₀ 0 _, rfl, by
          cas, T₀.pl.manStart 1, ⟨le_rfl, le_rfl⟩,
        by change T₀.pl.manStart 1 - T₀.pl.manStart 1 ≤
              (1 / 20) / T₀.pl.varpiS 0; linarith [hcap0.le], fun sv hsv ↦ by
          have : T₀.pl.slow 0 (T₀.pl.manStart 1) = 0 := by rw [hslow_eq]; simp
          change T₀.pl.slow 0 (T₀.pl.manStart 1) ≤ sv + c.D
          rw [this]; linarith [hsv.1, c.pos]⟩
      le_rfl
  have hHOLD' : ∀ (T' : TowerData g b.kapC Pr) (s : ℝ),
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s → T'.BaseOKRing Cg b → T'.RunRegular 0 s →
      T'.pl.t 1 < s → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      Tower.BaseDrive T₀.pl T'.pl s →
      ∀ t' ∈ Icc (T'.pl.t 1) s,
        HasDerivWithinAt T'.pl.ψ (-(T'.StrueR 1 t')) (Icc (T'.pl.t 1) s) t' :=
    fun T' s hsr hpr hB hreg hlt _ hdrv ↦ (hHOLD T' c s hsr hpr hB hreg hlt hdrv).1
  exact base_extend_ring_s_bx_2_aux_assemble g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ hW μδ ρ κδ hAR c
      hcD hDRV hHOLD' T₁ t₁ hrun₁ hB₁ hreg₁ hfree₁ hag₁ hP₁ hg₁ hle₁ hclk₁ sv hsv hl

/-- A full base stage run has a crossing `sv` with slope `σ_v` and lands at slow time `sv + D`. -/
private theorem base_landing_continuous_ring_s_pot_6_aux_cross {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    {Kop : KOp} (pde : PDEIface g κc Pr)
    (T T' : TowerData g κc Pr) (c : ControlMember flatScheme) (βnext Λn aPn : ℝ)
    (hrun : T.IsStageRun pde Kop T' 0 c βnext Λn aPn) :
    ∃ sv σv : ℝ, Evolution.Crossed T' 0 sv ∧ Evolution.CrossSlope T' 0 sv σv ∧
    T'.pl.slow 0 (T'.pl.t 1) = sv + c.D := by
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hlt, heq, hder, -, hSD⟩ := hexc
  exact ⟨sv, σv, ⟨hsv, hlt, heq⟩, hder, hSD⟩

/-- The landing function of the base family is continuous in the excursion length on `[u₀,
rbD2]`. -/
private theorem base_landing_continuous_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (run : ControlMember flatScheme → TowerData g b.kapC Pr)
    (hrun : ∀ c, c.D ≤ rbD2 →
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : ∀ c, c.D ≤ rbD2 → (run c).BaseOKRing Cg b)
    (hag : ∀ c, c.D ≤ rbD2 → Evolution.RunsAgreeUpTo T₀ (run c) 0 (T₀.pl.manStart 1))
    (hdrive : ∀ c, c.D ≤ rbD2 → Tower.BaseDrive T₀.pl (run c).pl ((run c).pl.t 1))
    (hlev : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1),
      |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-3)
    (hregs : ∀ c, c.D ≤ rbD2 → (run c).RunRegular 0 ((run c).pl.t 1))
    (ρ Kμ Kφ : ℝ) (hρR : 4 * ρ ≤ g.R₀) (hKμ : 0 ≤ Kμ) (hKφ : 0 ≤ Kφ)
    (hnode1 : ∀ c, c.D ≤ rbD2 → ∀ t' ∈ Icc 0 ((run c).pl.t 1), ‖(run c).node 1 t'‖ ≤ ρ ∧
      ‖(run c).nodeRel 1 t'‖ ≤ ρ)
    (hμ1 : ∀ c, c.D ≤ rbD2 → ∀ t' ∈ Icc 0 ((run c).pl.t 1),
      |((run c).nbg 1 ((run c).pl.t 1)).mu t'| ≤ Kμ ∧ |((run c).nbg 1 ((run c).pl.t 1)).imu t'| ≤
          Kμ * (run c).pl.t 1)
    (hμ1c : ∀ c, c.D ≤ rbD2 →
          ContinuousOn ((run c).nbg 1 ((run c).pl.t 1)).mu (Icc 0 ((run c).pl.t 1)))
    (hsite : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), ‖(run c).xc s‖ ≤ ρ ∧
          ‖(run c).node 0 s‖ ≤ ρ ∧ |(run c).basePhaseOff s| ≤ Kφ)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
          ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (hℓ : (T₀.pl.P 1).ell ≤ baseStepEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hKμ1 : Kμ ≤ 1) (hKφ1 : Kφ ≤ 1)
    (hρden : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd Kμ hKμ hKμ1
          Kφ hKφ hKφ1 p rfl rfl) :
    ContinuousOn (Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl))
          (Icc flatScheme.u0 rbD2) := by
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hbase₀ : T₀.pl.base = p := hT₀.base
  have hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0 := fun t' ht' ↦ (hT₀.psi_zero t' ht').1
  have hL : 2 ≤ T₀.pl.base.firstFreeLength := by rw [hT₀.base]; exact hT₀.two_le
  have hA0 : 1 ≤ T₀.pl.base.A0 := T₀.pl.base.A0_ge
  have hβ₀ : (T₀.pl.P 1).β = 1 / 80 := hT₀.beta1
  have hpr₀ : ∀ c : Tower.ControlMember Tower.flatScheme,
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1) := fun c ↦ by
    rw [hT₀.lam1]; exact hT₀.prefixRun c
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧
      T₀.pl.childC 0 t' = 0 ∧ inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩
  have hxc0 : T₀.xc 0 = 0 := hT₀.xc_zero
  have ht00 : T₀.pl.t 0 = 0 := hB₀.t_zero
  have ht0 : 0 ≤ T₀.pl.t 0 := le_of_eq ht00.symm
  obtain ⟨ΓOf, huni, hbox, hrle, hΓ⟩ :=
    (Classical.choose_spec ((Classical.choose_spec ((Classical.choose_spec
    (base_stepFacts_ring Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)).2 Bd hBd)).2 Kμ hKμ hKμ1 Kφ hKφ
      hKφ1 p rfl rfl)).2
    T₀ hB₀ hbase₀ hψ₀ hL hA0 hβ₀ hpr₀ hfw₀ hxc0 hT₀.manStart (fun t' ht' s hs ↦
      (hT₀.frozen t' ht').2.2.2.2 s hs) hT₀.rhat_free hℓ
  have hρle : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd Kμ hKμ hKμ1 Kφ hKφ
      hKφ1 p rfl rfl := hρden
  set r : ℝ := 1 with hrdef
  have hrpos : (0 : ℝ) < r := by rw [hrdef]; exact one_pos
  have hmsEq : ∀ c, c.D ≤ rbD2 → T₀.pl.manStart 1 = (run c).pl.manStart 1 :=
    fun c hc ↦ (hag c hc).1.2.2.2 (Or.inl le_rfl)
  have ht1 : ∀ c, c.D ≤ rbD2 → T₀.pl.t 0 < (run c).pl.t 1 :=
    fun c hc ↦ (hrun c hc).tD_gt.1.trans (hrun c hc).tD_gt.2
  have hmono0 : MonotoneOn T₀.pl.t {i | i ≤ 0} := fun i hi j hj _ ↦ by
    simp only [Set.mem_ofPred_eq, Nat.le_zero] at hi hj; subst hi; subst hj; exact le_rfl
  have hpr : ∀ c, c.D ≤ rbD2 →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      ((run c).pl.t 1) := fun c hc ↦
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ (run c) 0 c _ _ _ (hrun c hc) ht0 ht0 hmono0
      _ ⟨(ht1 c hc).le, le_rfl⟩
  have hβ1 : (T₀.pl.P 1).β = 1 / 80 := hβ₀
  have hpr' : ∀ c, c.D ≤ rbD2 →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
      (T₀.pl.P 1).β (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev ((run c).pl.t 1) := fun c hc ↦ by rw [hβ1]; exact hpr c hc
  have hman : ∀ c, c.D ≤ rbD2 → T₀.pl.manStart 1 ≤ (run c).pl.t 1 := fun c hc ↦ by
    rw [hmsEq c hc]; exact (hrun c hc).tD_gt.2.le
  have hman' : ∀ c, c.D ≤ rbD2 → (run c).pl.manStart (0 + 1) ≤ (run c).pl.t (0 + 1) :=
    fun c hc ↦ (hrun c hc).tD_gt.2.le
  have hnl : ∀ c, c.D ≤ rbD2 → ∀ sv : ℝ, Evolution.Crossed (run c) 0 sv →
      (run c).pl.slow 0 ((run c).pl.t 1) ≤ sv + c.D + 1 / 20 := by
    intro c hc sv hsv
    obtain ⟨sv', σv', hx', -, hSD⟩ :=
      base_landing_continuous_ring_s_pot_6_aux_cross _ T₀ (run c) c _ _ _ (hrun c hc)
    rw [hSD, Evolution.crossed_unique (run c) 0 hx' hsv]; norm_num
  have hsl : ∀ c, c.D ≤ rbD2 → ∀ sv : ℝ, Evolution.Crossed (run c) 0 sv →
      (run c).pl.slow 0 ((run c).pl.t 1) ≤ sv + c.D := by
    intro c hc sv hsv
    obtain ⟨sv', σv', hx', -, hSD⟩ :=
      base_landing_continuous_ring_s_pot_6_aux_cross _ T₀ (run c) c _ _ _ (hrun c hc)
    have h1 : (run c).pl.slow 0 ((run c).pl.t 1) ≤ sv + c.D + 1 / 20 - 1 / 20 := by
      rw [hSD, Evolution.crossed_unique (run c) 0 hx' hsv]; norm_num
    linarith
  have hSF : ∀ c, c.D ≤ rbD2 → ∀ Te, (run c).pl.t 1 + r ≤ Te →
      BaseStepFactsRing Kop χ₀ hχ T₀ (run c) b (T₀.pl.P 1) c ((run c).pl.t 1) (ΓOf Te) :=
    fun c hc Te hTe ↦ hΓ c (run c) _ Te ρ hρle hρR (hman c hc) (hpr c hc) (hB c hc) (hregs c hc)
      (hag c hc) (hdrive c hc) (hnl c hc) (hsl c hc) (hlev c hc) (hnode1 c hc) (hμ1 c hc)
      (hμ1c c hc) (hsite c hc) (by have := hrle Te; rw [hrdef] at hTe; linarith)
  have hTera : ∀ Te, 0 ≤ Te → (ΓOf Te).box.Tera = Te := fun Te hTe ↦ ((hbox Te).2 hTe).1
  have ht1pos : ∀ c, c.D ≤ rbD2 → 0 ≤ (run c).pl.t 1 := fun c hc ↦ by
    have := ht1 c hc; rw [ht00] at this; exact this.le
  have hwf : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Ioo (T₀.pl.t 0) ((run c).pl.t 1),
      ((run c).nbg (0 + 1) s).WellFormed ∧
      (1 ≤ 0 → ((run c).nbg 0 s).WellFormed) := fun c hc ↦
    base_runs_compare_ring_s_pot_6_aux_nbgWF g Pr Kop hK χ₀ hχ η b T₀ (run c) c _ (hpr' c hc)
      (hregs c hc) ht0
  have hgrad :
      ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
      (Γ : Evolution.StepConsts 0),
      BaseStepFactsRing Kop χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₁ Γ →
      ∀ t ∈ Icc (T₀.pl.t 0) t₁, ∀ i : Fin (0 + 1),
        ‖Evolution.nodeGrads (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) Kop Pr b.kapC
          (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
          (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera) (Evolution.rateHist T') t i‖ <
            Γ.RJ := by
    intro T' c t₁ Γ hΓ' t ht i
    have h := (hΓ'.gradJ t ht i).2
    linarith [hΓ'.ρ_pos]
  have hclamp :
      ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
      (Γ : Evolution.StepConsts 0),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      BaseStepFactsRing Kop χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₁ Γ →
      ∀ sv' σv' : ℝ, Evolution.Crossed T' 0 sv' → Evolution.CrossSlope T' 0 sv' σv' →
      T'.pl.ofSlow 0 sv' ≤ t₁ →
        Evolution.ClampsInactive (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) Kop Pr b.kapC
          (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
          (Evolution.phaseDataOf T' 0 sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
          (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera) (Evolution.rateHist T')
            (T'.pl.ofSlow 0 sv') t₁ := by
    intro T' c t₁ Γ hrun' hΓ' sv' σv' hcr hsl hle
    have hOK := hΓ'.boxOK
    have hmanlt : T₀.pl.t 0 < T'.pl.manStart 1 := hrun'.2.2.2.2.1
    have hψrun : 0 < T'.pl.psi0 1 := by
      unfold Tower.TowerData.psi0 LayerParams.psi0
      exact mul_pos hΓ'.steer_pos (Real.rpow_pos_of_pos (T'.pl.P 1).aPrev_pos _)
    have hϖnn : 0 ≤ T'.pl.varpiS 0 := by
      unfold Tower.TowerData.varpiS; exact mul_nonneg hψrun.le (Real.sqrt_nonneg _)
    have hofs : T'.pl.manStart 1 ≤ T'.pl.ofSlow 0 sv' := by
      unfold Tower.TowerData.ofSlow; have := div_nonneg hcr.1.le hϖnn; linarith
    have hWm : T'.pl.manStart 1 ≤ t₁ := hofs.trans hle
    obtain ⟨hψb1, hψb2⟩ := hΓ'.psi0 hWm
    obtain ⟨hϖb1, hϖb2⟩ := hΓ'.varpi hWm
    have hms0 : 0 ≤ T'.pl.manStart 1 := hΓ'.manStart hWm
    obtain ⟨hσ1, hσ2⟩ := hΓ'.slope sv' σv' hcr hle hsl
    have hroom := hΓ'.room
    have hr' := hΓ'.r_pos
    have hIn :
        (Evolution.phaseDataOf T' 0 sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor).InBox
          Γ.box := by
      refine ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, ?_⟩, ⟨hms0.trans hofs, ?_⟩, ⟨hσ1, hσ2⟩,
          hΓ'.D, rfl, rfl, rfl⟩
      · change T'.pl.manStart 1 ≤ _; linarith [hOK.T]
      · change T'.pl.ofSlow 0 sv' ≤ _
        have hivlo : 0 < 1 / Γ.box.varpiLo := one_div_pos.mpr hOK.varpi
        linarith [hOK.Tx]
    intro t ht
    have ht' : t ∈ Icc (T₀.pl.t 0) t₁ := ⟨by linarith [ht.1], ht.2⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hΓ'.gradJ t ht' i
      exact ⟨by linarith [hΓ'.ρ_pos], by linarith [hΓ'.ρ_pos]⟩
    · have hd := hΓ'.den t ht' _ (Metric.mem_closedBall_self hr'.le) _ hIn
        (Evolution.Tower.slowOf (Evolution.phaseDataOf T' 0 sv' σv' c.D Γ.box.Cfloor
          Γ.box.Chi Γ.box.levFloor) t)
      have := (abs_le.mp hd).2
      have hsw := hΓ'.sigW_ok t ht' _ (Metric.mem_closedBall_self hr'.le)
      linarith
  have hϖ : ∀ c, c.D ≤ rbD2 → 0 < (run c).pl.varpiS 0 := fun c hc ↦ by
    have hΓc := hSF c hc _ le_rfl
    exact hΓc.boxOK.varpi.trans_le (hΓc.varpi (hman' c hc)).1
  have hland : ∀ c, c.D ≤ rbD2 → ∃ sv σv : ℝ, Evolution.Crossed (run c) 0 sv ∧
      Evolution.CrossSlope (run c) 0 sv σv ∧
      (run c).pl.t 1 = (run c).pl.ofSlow 0 (sv + c.D) ∧ (run c).pl.manStart 1 ≤
        (run c).pl.ofSlow 0 sv ∧
      (run c).pl.ofSlow 0 sv ≤ (run c).pl.t 1 := by
    intro c hc
    obtain ⟨sv, σv, hx, hsl, hSD⟩ :=
      base_landing_continuous_ring_s_pot_6_aux_cross _ T₀ (run c) c _ _ _ (hrun c hc)
    have ht : (run c).pl.t 1 = (run c).pl.ofSlow 0 (sv + c.D) := by
      rw [← hSD, landing_continuous_aux_clock _ _ (hϖ c hc).ne']
    refine ⟨sv, σv, hx, hsl, ht, ?_, ?_⟩
    · unfold Tower.TowerData.ofSlow; have := div_nonneg hx.1.le (hϖ c hc).le; linarith
    · rw [ht]; unfold Tower.TowerData.ofSlow
      have := div_le_div_of_nonneg_right (show sv ≤ sv + c.D by linarith [c.pos])
          (hϖ c hc).le; linarith
  rw [Metric.continuousOn_iff]
  intro D₀ hD₀ ε hε
  have hrb : rbD2 ≤ flatScheme.Dhi := by rw [flatScheme.Dhi_eq]; unfold rbD2; norm_num
  set c₀ : ControlMember flatScheme := ⟨D₀, hD₀.1, hD₀.2.trans hrb⟩ with hc₀def
  have hc₀ : c₀.D ≤ rbD2 := hD₀.2
  obtain ⟨sv, σv, hx₀, hsl₀, ht₀, hms₀, hsvt₀⟩ := hland c₀ hc₀
  have stepA : ∀ c : ControlMember flatScheme, c.D ≤ rbD2 → ∃ σ : ℝ,
      Evolution.Crossed (run c) 0 sv ∧ Evolution.CrossSlope (run c) 0 sv σ ∧
      Evolution.CrossSlope (run c₀) 0 sv σ ∧
      (run c).pl.varpiS 0 = (run c₀).pl.varpiS 0 ∧ (run c).pl.psi0 (0 + 1) =
        (run c₀).pl.psi0 (0 + 1) ∧
      (run c).pl.manStart (0 + 1) = (run c₀).pl.manStart (0 + 1) ∧
      Evolution.RunsAgreeUpTo (run c₀) (run c) 0 ((run c₀).pl.ofSlow 0 sv) ∧
      (run c).pl.t 1 = (run c₀).pl.ofSlow 0 (sv + c.D) := by
    intro c hc
    obtain ⟨sv', σv', hx', hsl', ht', hms', hsvt'⟩ := hland c hc
    set Te := max ((run c₀).pl.t 1) ((run c).pl.t 1) + r with hTe
    have hΓ₀ :=
      hSF c₀ hc₀ Te (by rw [hTe]; linarith [le_max_left ((run c₀).pl.t 1) ((run c).pl.t 1)])
    have hΓ' :=
      hSF c hc Te (by rw [hTe]; linarith [le_max_right ((run c₀).pl.t 1) ((run c).pl.t 1)])
    obtain ⟨X1, X2⟩ := Evolution.members_agree_preCrossing Cg Kop hK χ₀ hχ η T₀ (run c₀)
        (run c) b hηb 0
        (T₀.pl.P 1) c₀ c _ _ (ΓOf Te)
      (hpr' c₀ hc₀) (hB c₀ hc₀) hΓ₀ (hpr' c hc) (hB c hc) hΓ' (fun m hm t _ ↦ by
        rw [Nat.le_zero.1 hm]; simp [TowerData.cwt])
    obtain ⟨Y1, Y2⟩ := Evolution.members_agree_preCrossing Cg Kop hK χ₀ hχ η T₀ (run c)
        (run c₀) b hηb 0
        (T₀.pl.P 1) c c₀ _ _ (ΓOf Te)
      (hpr' c hc) (hB c hc) hΓ' (hpr' c₀ hc₀) (hB c₀ hc₀) hΓ₀ (fun m hm t _ ↦ by
        rw [Nat.le_zero.1 hm]; simp [TowerData.cwt])
    have key : Evolution.Crossed (run c) 0 sv ∧ ∃ σ, Evolution.CrossSlope (run c) 0 sv σ ∧
        Evolution.CrossSlope (run c₀) 0 sv σ ∧
        (run c).pl.varpiS 0 = (run c₀).pl.varpiS 0 ∧ (run c).pl.psi0 (0 + 1) =
          (run c₀).pl.psi0 (0 + 1) ∧
        (run c).pl.manStart (0 + 1) = (run c₀).pl.manStart (0 + 1) := by
      rcases le_total ((run c₀).pl.ofSlow 0 sv) ((run c).pl.ofSlow 0 sv') with hle | hle
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := X2 sv σv
            (le_min (hms₀.trans hsvt₀) (hms₀.trans (hle.trans hsvt')))
          hx₀ hsl₀ (le_min hsvt₀ (hle.trans hsvt'))
        exact ⟨hxc, σv, hslc, hsl₀, hϖe, hψe, hme⟩
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := Y2 sv' σv'
            (le_min (hms'.trans hsvt') (hms'.trans (hle.trans hsvt₀)))
          hx' hsl' (le_min hsvt' (hle.trans hsvt₀))
        have hss : sv' = sv := Evolution.crossed_unique (run c₀) 0 hxc hx₀
        subst hss
        exact ⟨hx', σv', hsl', hslc, hϖe.symm, hψe.symm, hme.symm⟩
    obtain ⟨hxc, σ, hslc, hsl0, hϖe, hψe, hme⟩ := key
    have hag' : Evolution.RunsAgreeUpTo (run c₀) (run c) 0 ((run c₀).pl.ofSlow 0 sv) :=
      X1 _ (le_min hsvt₀ (by
          have hss : sv' = sv := Evolution.crossed_unique (run c) 0 hx' hxc
          have hofs : (run c).pl.ofSlow 0 sv = (run c₀).pl.ofSlow 0 sv := by
            unfold Tower.TowerData.ofSlow; rw [hϖe, hme]
          rw [← hofs, ← hss]; exact hsvt'))
        (fun sv'' hx'' ↦ by rw [Evolution.crossed_unique (run c₀) 0 hx'' hx₀])
    refine ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag', ?_⟩
    have hss : sv' = sv := Evolution.crossed_unique (run c) 0 hx' hxc
    rw [ht', hss]
    unfold Tower.TowerData.ofSlow; rw [hϖe, hme]
  set ϖ₀ := (run c₀).pl.varpiS 0 with hϖ₀
  have hϖ₀pos : 0 < ϖ₀ := hϖ c₀ hc₀
  set TeS := (run c₀).pl.t 1 + (flatScheme.Dhi - flatScheme.u0) / ϖ₀ + r with hTeS
  have hTeS : ∀ c : ControlMember flatScheme, c.D ≤ rbD2 → (run c).pl.t 1 + r ≤ TeS := by
    intro c hc
    obtain ⟨-, -, -, -, -, -, -, -, htc⟩ := stepA c hc
    have h1 : (run c).pl.t 1 - (run c₀).pl.t 1 = (c.D - c₀.D) / ϖ₀ := by
      rw [htc, ht₀]; exact Evolution.ofSlow_sub (run c₀) 0 sv c.D c₀.D
    have h2 : (c.D - c₀.D) / ϖ₀ ≤ (flatScheme.Dhi - flatScheme.u0) / ϖ₀ :=
      div_le_div_of_nonneg_right (by linarith [c.le, c₀.lo]) hϖ₀pos.le
    rw [hTeS]; linarith
  set Γ := ΓOf TeS with hΓdef
  obtain ⟨K, M, hK', hM, hTMC⟩ :=
    Evolution.members_close_overTilt Kop hK χ₀ hχ η Cg (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) T₀ b hηb
        0 (T₀.pl.P 1) Γ
  have hden : 0 < K + 2 * M / ϖ₀ + 1 := by positivity
  refine ⟨ε / (K + 2 * M / ϖ₀ + 1), div_pos hε hden, fun D' hD' hdist ↦ ?_⟩
  set c' : ControlMember flatScheme := ⟨D', hD'.1, hD'.2.trans hrb⟩ with hc'def
  have hc' : c'.D ≤ rbD2 := hD'.2
  obtain ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag', htc⟩ := stepA c' hc'
  have hΓ₀ := hSF c₀ hc₀ TeS (hTeS c₀ hc₀)
  have hΓ' := hSF c' hc' TeS (hTeS c' hc')
  have hofs : ∀ s, (run c').pl.ofSlow 0 s = (run c₀).pl.ofSlow 0 s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hϖe, hme]
  have hmono : ∀ a b, a ≤ b → (run c₀).pl.ofSlow 0 a ≤ (run c₀).pl.ofSlow 0 b := by
    intro a b hab; unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖ₀pos.le; linarith
  have hag'' : Evolution.RunsAgreeUpTo (run c') (run c₀) 0 ((run c').pl.ofSlow 0 sv) := by
    set Te := max ((run c').pl.t 1) ((run c₀).pl.t 1) + r with hTe
    have hΓa :=
      hSF c' hc' Te (by rw [hTe]; linarith [le_max_left ((run c').pl.t 1) ((run c₀).pl.t 1)])
    have hΓb :=
      hSF c₀ hc₀ Te (by rw [hTe]; linarith [le_max_right ((run c').pl.t 1) ((run c₀).pl.t 1)])
    refine (Evolution.members_agree_preCrossing Cg Kop hK χ₀ hχ η T₀ (run c') (run c₀) b
        hηb 0 (T₀.pl.P 1)
        c' c₀ _ _ (ΓOf Te)
      (hpr' c' hc') (hB c' hc') hΓa (hpr' c₀ hc₀) (hB c₀ hc₀) hΓb (fun m hm t _ ↦ by
        rw [Nat.le_zero.1 hm]; simp [TowerData.cwt])).1 _ (le_min ?_ ?_)
      (fun sv'' hx'' ↦ by rw [Evolution.crossed_unique (run c') 0 hx'' hxc])
    · rw [hofs, htc]; exact hmono _ _ (by linarith [c'.pos])
    · rw [hofs, ht₀]; exact hmono _ _ (by linarith [c₀.pos])
  have hl₀ : (run c₀).pl.ofSlow 0 (sv + c₀.D) ≤ (run c₀).pl.t 1 := le_of_eq ht₀.symm
  have hl' : (run c').pl.ofSlow 0 (sv + c'.D) ≤ (run c').pl.t 1 := by
    rw [hofs]; exact le_of_eq htc.symm
  obtain ⟨C1, L1⟩ := hTMC (run c₀) (run c') c₀ c' _ _ sv σ (fun m hm t _ ↦ by
    rw [Nat.le_zero.1 hm]; simp [TowerData.cwt]) (hpr' c₀ hc₀) (hB c₀ hc₀) hΓ₀
        (fun h ↦ absurd h (by omega)) (hwf c₀ hc₀)
    (hgrad _ c₀ _ Γ hΓ₀) (hclamp _ c₀ _ Γ (hpr c₀ hc₀) hΓ₀) (hpr' c' hc') (hB c' hc') hΓ'
      (fun h ↦ absurd h (by omega)) (hwf c' hc')
    (hgrad _ c' _ Γ hΓ') (hclamp _ c' _ Γ (hpr c' hc') hΓ') hx₀ hsl0 hxc hslc hl₀ hl' hag'
      hϖe hψe hme hϖ₀pos
  obtain ⟨-, L2⟩ := hTMC (run c') (run c₀) c' c₀ _ _ sv σ (fun m hm t _ ↦ by
    rw [Nat.le_zero.1 hm]; simp [TowerData.cwt]) (hpr' c' hc') (hB c' hc') hΓ'
        (fun h ↦ absurd h (by omega)) (hwf c' hc')
    (hgrad _ c' _ Γ hΓ') (hclamp _ c' _ Γ (hpr c' hc') hΓ') (hpr' c₀ hc₀) (hB c₀ hc₀) hΓ₀
      (fun h ↦ absurd h (by omega)) (hwf c₀ hc₀)
    (hgrad _ c₀ _ Γ hΓ₀) (hclamp _ c₀ _ Γ (hpr c₀ hc₀) hΓ₀) hxc hslc hx₀ hsl0 hl' hl₀ hag'' hϖe.symm
      hψe.symm hme.symm (hϖ c' hc')
  set F := Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera with hFdef
  set Z₀ := Evolution.historyOf T₀ (run c₀) b 0 (T₀.pl.P 1) Γ.box.Tera with hZ₀
  set Z' := Evolution.historyOf T₀ (run c') b 0 (T₀.pl.P 1) Γ.box.Tera with hZ'
  have htin : ∀ c, c.D ≤ rbD2 → (run c).pl.tIn (0 + 1) = T₀.pl.tIn (0 + 1) := fun c hc ↦ by
    change (run c).pl.t (0 + 1 - 1) = T₀.pl.t (0 + 1 - 1)
    rw [Nat.add_sub_cancel]; exact ((hrun c hc).agrees.pl.times 0 le_rfl).1
  have htk : ∀ c, c.D ≤ rbD2 → T₀.pl.tIn (0 + 1) ≤ (run c).pl.t 1 := fun c hc ↦ by
    change T₀.pl.t (0 + 1 - 1) ≤ _; rw [Nat.add_sub_cancel]; exact (ht1 c hc).le
  have hW₀ := Evolution.whatD_eq_coord T₀ (run c₀) b 0 (T₀.pl.P 1) Γ.box.Tera ((run c₀).pl.t 1)
      (htk c₀ hc₀) (htin c₀ hc₀)
  have hW' := Evolution.whatD_eq_coord T₀ (run c') b 0 (T₀.pl.P 1) Γ.box.Tera ((run c').pl.t 1)
      (htk c' hc') (htin c' hc')
  obtain ⟨t1, ht1'⟩ : ∃ t1, t1 = (run c₀).pl.t 1 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (run c').pl.t 1 := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (run c₀).pl.ofSlow 0 (sv + min c₀.D c'.D) := ⟨_, rfl⟩
  have hΔ1 : |tm - t1| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht1', ht₀, Evolution.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).1 hϖ₀pos.le
  have hΔ2 : |t2 - tm| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht2, htc, Evolution.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).2 hϖ₀pos.le
  have hmin0 : 0 ≤ min c₀.D c'.D := (lt_min c₀.pos c'.pos).le
  have htm_mem : tm ∈ Icc ((run c₀).pl.ofSlow 0 sv)
      ((run c₀).pl.ofSlow 0 (sv + min c₀.D c'.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), le_rfl⟩
  have htm1 : tm ∈ Icc ((run c₀).pl.ofSlow 0 sv) ((run c₀).pl.ofSlow 0 (sv + c₀.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), hmono _ _ (by linarith [min_le_left c₀.D c'.D])⟩
  have ht1mem : t1 ∈ Icc ((run c₀).pl.ofSlow 0 sv) ((run c₀).pl.ofSlow 0 (sv + c₀.D)) := by
    rw [ht1', ht₀]; exact ⟨hmono _ _ (by linarith [c₀.pos]), le_rfl⟩
  have htm2 : tm ∈ Icc ((run c').pl.ofSlow 0 sv) ((run c').pl.ofSlow 0 (sv + c'.D)) := by
    rw [hofs, hofs, htm]; exact ⟨hmono _ _ (by linarith),
        hmono _ _ (by linarith [min_le_right c₀.D c'.D])⟩
  have ht2mem : t2 ∈ Icc ((run c').pl.ofSlow 0 sv) ((run c').pl.ofSlow 0 (sv + c'.D)) := by
    rw [hofs, hofs, ht2, htc]; exact ⟨hmono _ _ (by linarith [c'.pos]), le_rfl⟩
  have e1 : ‖Z' t2 - Z' tm‖ ≤ M * |t2 - tm| := L2 t2 ht2mem tm htm2
  have e2 : ‖Z₀ tm - Z' tm‖ ≤ K * |c₀.D - c'.D| := C1 tm htm_mem
  have e3 : ‖Z₀ tm - Z₀ t1‖ ≤ M * |tm - t1| := L1 tm htm1 t1 ht1mem
  have hcd : |c₀.D - c'.D| = |D' - D₀| := abs_sub_comm D₀ D'
  rw [Real.dist_eq] at hdist ⊢
  rw [Tower.base_landing_continuous_aux_fn (fun c ↦ (run c).pl) c',
      Tower.base_landing_continuous_aux_fn (fun c ↦ (run c).pl) c₀, hW', hW₀, ← ht1', ← ht2]
  calc |(Evolution.YROf F Z' (Fin.last 0) t2) (e 0) 1 -
        (Evolution.YROf F Z₀ (Fin.last 0) t1) (e 0) 1|
      ≤ ‖Z' t2 - Z₀ t1‖ := Evolution.coord_sub_le F (Z' t2) (Z₀ t1) (Fin.last 0)
    _ = ‖(Z' t2 - Z' tm) - (Z₀ tm - Z' tm) + (Z₀ tm - Z₀ t1)‖ := by congr 1; abel
    _ ≤ ‖Z' t2 - Z' tm‖ + ‖Z₀ tm - Z' tm‖ + ‖Z₀ tm - Z₀ t1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M * (|D' - D₀| / ϖ₀) + K * |D' - D₀| + M * (|D' - D₀| / ϖ₀) := by
        rw [← hcd] at hΔ1 hΔ2 ⊢
        exact add_le_add (add_le_add (e1.trans (mul_le_mul_of_nonneg_left hΔ2 hM)) e2)
          (e3.trans (mul_le_mul_of_nonneg_left hΔ1 hM))
    _ = (K + 2 * M / ϖ₀) * |D' - D₀| := by ring
    _ < ε := by
        have h1 : (K + 2 * M / ϖ₀) * |D' - D₀| ≤ (K + 2 * M / ϖ₀ + 1) * |D' - D₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        refine h1.trans_lt ?_
        rwa [lt_div_iff₀ hden, mul_comm] at hdist

/-- The family of base stage runs indexed by the control: each run is a regular stage run that
agrees with the prefix, has the run facts and the base drive, keeps `0 ≤ ψ ≤ 1.35 ψ₀` after the
manoeuvre and the prefix parameters, and the landing function is continuous. -/
theorem base_family_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (Kφ : ℝ) (hKφ : 0 ≤ Kφ) (hμδ : 0 ≤ μδ) (hρR : 4 * ρ ≤ g.R₀)
    (hκφ : κδ ≤ Kφ)
    (hreg₀ : T₀.RunRegular 0 (T₀.pl.manStart 1))
    (hnodes₀ : ∀ j, 2 ≤ j → ∀ t ∈ Ioc (T₀.pl.t 0) (T₀.pl.manStart 1), T₀.node j t = T₀.xc t)
    (hHOLD : ∀ (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev t₁ →
      T.BaseOKRing Cg b → T.RunRegular 0 t₁ → T.pl.t 1 < t₁ → Tower.BaseDrive T₀.pl T.pl t₁ →
      (∀ t' ∈ Icc (T.pl.t 1) t₁,
        HasDerivWithinAt T.pl.ψ (-(T.StrueR 1 t')) (Icc (T.pl.t 1) t₁) t') ∧
      (∀ t' ∈ Icc (T.pl.t 1) t₁, T.pl.xiN 1 t' 0 = 0 ∧ T.pl.xiN 1 t' 1 ≠ 0))
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (hℓ : (T₀.pl.P 1).ell ≤ baseStepEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hμδ1 : μδ ≤ 1) (hKφ1 : Kφ ≤ 1)
    (hρden : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd μδ hμδ hμδ1
      Kφ hKφ hKφ1 p rfl rfl) :
    ∃ (run : ControlMember flatScheme → TowerData g b.kapC Pr) (εR ηR : ℝ), 0 ≤ εR ∧ εR ≤ 0.0008 ∧
    0 ≤ ηR ∧ ηR ≤ 0.0002 ∧
      (∀ c, c.D ≤ rbD2 → (run c).pl.base = p ∧ (run c).BaseOKRing Cg b ∧
        ((run c).pl.P 1).β = 1 / 80 ∧
        (run c).IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
          ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev) ∧
      (∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), Tower.BaseDrive (run c).pl (run c).pl s ∧
        |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      (∀ c, c.D ≤ rbD2 → Tower.TowerData.landingFn flatScheme 0 (fun _ ↦ (run c).pl) c.D = 0 →
        ∃ ε > 0, (run c).IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
            (1 / 80) ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev ((run c).pl.t 1 + ε) ∧
        (run c).RunRegular 0 ((run c).pl.t 1 + ε) ∧
        ContDiffOn ℝ ∞ (run c).pl.ψ (Icc 0 ((run c).pl.t 1 + ε)) ∧
        ∀ t' ∈ Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε),
          HasDerivWithinAt (run c).pl.ψ (-((run c).StrueR 1 t'))
            (Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε)) t') ∧
      (∀ c, c.D ≤ rbD2 → ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
        ReducedSystem.SolvesDressedRs ((run c).pl.psi0 1) dR (fun s ↦
            (run c).pl.ψ ((run c).pl.ofSlow 0 s) / (run c).pl.psi0 1)
          ((run c).pl.zOf 0) 0 ((run c).pl.slow 0 ((run c).pl.t 1)) ∧
        (run c).pl.zOf 0 0 = rsInit ((run c).pl.psi0 1) 0
            ((run c).pl.growth 1 ((run c).pl.manStart 1))
          (Real.tanh (Real.sqrt (b.kapC * p.A0) * (run c).pl.manStart 1) * (run c).pl.growth 1
            ((run c).pl.manStart 1))) ∧
      ContinuousOn (Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl))
            (Icc flatScheme.u0 rbD2) ∧
      (∀ c, c.D ≤ rbD2 → T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
            (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ∧
        Evolution.RunsAgreeUpTo T₀ (run c) 0 (T₀.pl.manStart 1) ∧
        (run c).node 2 ((run c).pl.t 1) = (run c).xc ((run c).pl.t 1) ∧
            (run c).RunRegular 0 ((run c).pl.t 1) ∧
        Tower.BaseDrive T₀.pl (run c).pl ((run c).pl.t 1) ∧
        (∀ u ∈ Icc ((run c).pl.manStart 1) ((run c).pl.t 1), 0 ≤ (run c).pl.ψ u ∧
            (run c).pl.ψ u ≤ 1.35 * (run c).pl.psi0 1) ∧
        (run c).pl.P = T₀.pl.P) := by
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hbase₀ : T₀.pl.base = p := hT₀.base
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧
      T₀.pl.childC 0 t' = 0 ∧ inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩
  have hext := fun c (hc : c.D ≤ rbD2) ↦
      base_extend_ring g Pr Kop hK χ₀ hχ η hη Cg b hηb p T₀ Λ₁ hT₀ hW μδ ρ κδ hAR Kφ hKφ hμδ hρR
    hκφ hreg₀ hnodes₀ hHOLD Bd hBd hℓ hμδ1 hKφ1 hρden c hc
  let run : ControlMember flatScheme → TowerData g b.kapC Pr := fun c ↦
    if h : c.D ≤ rbD2 then Classical.choose (hext c h) else T₀
  have hspec := fun (c : ControlMember flatScheme) (hc : c.D ≤ rbD2) ↦
      Classical.choose_spec (hext c hc)
  have hrunEq : ∀ (c : ControlMember flatScheme) (hc : c.D ≤ rbD2), run c =
      Classical.choose (hext c hc) := fun c hc ↦ dite_eq_left hc
  have hrun : ∀ c (hc : c.D ≤ rbD2), T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop
      (run c) 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev :=
    fun c hc ↦ by rw [hrunEq c hc]; exact (hspec c hc).1
  have hB : ∀ c (hc : c.D ≤ rbD2), (run c).BaseOKRing Cg b := fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.1
  have hbase : ∀ c (hc : c.D ≤ rbD2), (run c).pl.base = T₀.pl.base := fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.2.1
  have hag : ∀ c (hc : c.D ≤ rbD2), Evolution.RunsAgreeUpTo T₀ (run c) 0 (T₀.pl.manStart 1) :=
    fun c hc ↦ by rw [hrunEq c hc]; exact (hspec c hc).2.2.2.1
  have hnode : ∀ c (hc : c.D ≤ rbD2), (run c).node 2 ((run c).pl.t 1) =
      (run c).xc ((run c).pl.t 1) := fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.1
  have hregS : ∀ c (hc : c.D ≤ rbD2), (run c).RunRegular 0 ((run c).pl.t 1) := fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.2.1
  have hdrive : ∀ c (hc : c.D ≤ rbD2), Tower.BaseDrive T₀.pl (run c).pl ((run c).pl.t 1) :=
    fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.2.2.1
  have hlev : ∀ c (hc : c.D ≤ rbD2), ∀ s ∈ Icc 0 ((run c).pl.t 1),
      |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4 :=
    fun c hc ↦ by rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.2.2.2.1
  have hover : ∀ (c : ControlMember flatScheme) (hc : c.D ≤ rbD2),
      Tower.TowerData.landingFn Tower.flatScheme 0 (fun _ ↦ (run c).pl) c.D = 0 →
        ∃ ε > 0, (run c).RunRegular 0 ((run c).pl.t 1 + ε) ∧
          T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ((run c).pl.t 1 + ε) ∧
          ContDiffOn ℝ ∞ (run c).pl.ψ (Icc 0 ((run c).pl.t 1 + ε)) ∧
          (∀ t' ∈ Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε),
            HasDerivWithinAt (run c).pl.ψ (-((run c).StrueR 1 t'))
              (Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε)) t') ∧
          Tower.BaseDrive T₀.pl (run c).pl ((run c).pl.t 1 + ε) ∧
          (∀ s ∈ Icc 0 ((run c).pl.t 1 + ε),
            |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4) :=
    fun c hc ↦ by rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.2.2.2.2.1
  have hPc : ∀ c (hc : c.D ≤ rbD2), (run c).pl.P = T₀.pl.P := fun c hc ↦ by
    rw [hrunEq c hc]; exact (hspec c hc).2.2.2.2.2.2.2.2.2
  set pde := PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b with hpde
  have hreflpl : ∀ T' : TowerData g b.kapC Pr, T'.pl.AgreesUpTo T'.pl 0 := fun T' ↦
    ⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
      fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have hrefl : ∀ T' : TowerData g b.kapC Pr, T'.AgreesUpTo T' 0 := fun T' ↦
    ⟨hreflpl T', rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦
      rfl, fun _ _ _ ↦ rfl, rfl⟩
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have htk : ∀ c, c.D ≤ rbD2 → T₀.pl.t 0 = (run c).pl.t 0 :=
    fun c hc ↦ ((hrun c hc).agrees.pl.times 0 le_rfl).1.symm
  have hbase' : ∀ c, c.D ≤ rbD2 → (run c).pl.base = p := fun c hc ↦ by rw [hbase c hc, hbase₀]
  have hmsEq : ∀ c, c.D ≤ rbD2 → (run c).pl.manStart 1 = T₀.pl.manStart 1 := fun c hc ↦ by
    rw [(hB c hc).manStart1, hT₀.manStart, hbase' c hc]
  -- Both sides unfold to the same constant: closing this by `rfl` makes the kernel compare the two
  -- towers, which does not end when the bodies of Mathlib's definitions are visible.
  have hss : ∀ c, c.D ≤ rbD2 → T₀.pl.steerSched 1 = (run c).pl.steerSched 1 := fun c _ ↦ by
    unfold BoussinesqBlowup.Tower.TowerData.steerSched BoussinesqBlowup.Tower.Schedule.steerR
    simp
  have hms : ∀ c, c.D ≤ rbD2 → T₀.pl.manStart 1 ≤ (run c).pl.t 1 := fun c hc ↦ by
    rw [← hmsEq c hc]; exact (hrun c hc).tD_gt.2.le
  have hms0 : ∀ c, c.D ≤ rbD2 → 0 ≤ (run c).pl.manStart 1 := fun c hc ↦ by
    rw [hmsEq c hc]; exact hT₀.manStart_pos.le
  have hstage : ∀ c, c.D ≤ rbD2 →
      (run c).IsStageRun pde Kop (run c) 0 c (1 / 80) ((run c).pl.P 1).Λ
      ((run c).pl.P 1).aPrev := by
    intro c hc
    have h := hrun c hc
    have a2 := h.tD_gt; have a7 := h.window_law; have a9 := h.slope_in
    have a10 := h.slope_first; have a14 := h.smooth_ends; have a5 := h.sched; have a6 := h.aman
    rw [htk c hc] at a2 a7 a9 a10 a14
    rw [hss c hc] at a5
    exact { agrees := hrefl (run c), tD_gt := a2, beta := h.beta, dsel := h.dsel,
             sched := ⟨a5.1, rfl⟩,
            aman := by rw [a5.2]; exact a6, lam := rfl, window_law := a7, slope_in :=
              a9, slope_first := a10,
            slope_out := h.slope_out, manoeuvre := h.manoeuvre, smooth :=
              h.smooth, smooth_ends := a14,
            kin_cont := h.kin_cont, steering := h.steering, kin_realised :=
              h.kin_realised, nodeKin := h.nodeKin,
            usesK := h.usesK }
  have hpartial : ∀ c, c.D ≤ rbD2 →
      ∀ (t₁ : ℝ), T₀.IsPartialRun pde Kop (run c) 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      (run c).IsPartialRun pde Kop (run c) 0 c (1 / 80) ((run c).pl.P 1).Λ
        ((run c).pl.P 1).aPrev t₁ := by
    intro c hc t₁ h
    have h' := h
    unfold TowerData.IsPartialRun at h' ⊢
    rw [htk c hc, hss c hc] at h'
    obtain ⟨-, h2, h3, h4, h5, h6, -, -, rest⟩ := h'
    exact ⟨hrefl (run c), h2, h3, h4, h5, h6, rfl, rfl, rest⟩
  have hdrive' : ∀ c, c.D ≤ rbD2 → ∀ (s : ℝ), s ≤ (run c).pl.t 1 →
      Tower.BaseDrive T₀.pl (run c).pl s := by
    intro c hc s hs
    obtain ⟨h1, h2⟩ := hdrive c hc
    exact ⟨fun u hu ↦ h1 u ⟨hu.1, hu.2.trans hs⟩, hs.trans h2⟩
  have hSD : ∀ c, c.D ≤ rbD2 → ∀ (u : ℝ), Tower.StageDrive T₀.pl (run c).pl 0 u →
      Tower.StageDrive (run c).pl (run c).pl 0 u := by
    intro c hc u h
    obtain ⟨-, d2, d3, d4, d5, -, d7, d8, d9⟩ := h
    refine ⟨fun h ↦ absurd h (by omega), d2, d3, d4, d5, fun h ↦ absurd h (by omega), ?_, ?_, ?_⟩
    · rw [← htk c hc]; exact d7
    · rw [← htk c hc]; exact d8
    · rw [← htk c hc]; exact d9
  have hdriveSelf : ∀ c, c.D ≤ rbD2 → ∀ (s : ℝ), s ≤ (run c).pl.t 1 →
      Tower.BaseDrive (run c).pl (run c).pl s := by
    intro c hc s hs
    obtain ⟨h1, h2⟩ := hdrive' c hc s hs
    exact ⟨fun u hu ↦ ⟨hSD c hc u (h1 u hu).1, (h1 u hu).2⟩, h2⟩
  have hξ : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), ‖(run c).pl.xiN 1 s‖ ≤
      8 / (run c).pl.psi0 1 := fun c hc s hs ↦
    (((hdrive c hc).1 s hs).2.2.2.2).2
  have hlev' : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1),
      |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4 :=
    fun c hc s hs ↦ hlev c hc s hs
  have hprS : ∀ c, c.D ≤ rbD2 →
      T₀.IsPartialRun pde Kop (run c) 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      ((run c).pl.t 1) :=
    fun c hc ↦ isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ (run c) 0 c (1 / 80)
      _ _ (hrun c hc)
      (le_of_eq ht00.symm) (le_of_eq (show (0 : ℝ) =
        T₀.pl.tIn 1 from by change (0 : ℝ) = T₀.pl.t (1 - 1); rw [show 1 - 1 = 0 from rfl, ht00]))
      (fun a ha b' hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Nat.le_zero] at ha hb; subst ha; subst hb; exact le_rfl) _
      ⟨((hrun c hc).tD_gt.1.trans (hrun c hc).tD_gt.2).le, le_rfl⟩
  have hov : ∀ c, c.D ≤ rbD2 → ∀ sv : ℝ, Evolution.Crossed (run c) 0 sv →
      (run c).pl.slow 0 ((run c).pl.t 1) ≤ sv + c.D + 1 / 20 := by
    intro c hc sv hsv
    obtain ⟨ψref, -, -, hexcur⟩ := (hrun c hc).manoeuvre
    obtain ⟨sv', σv', hsv', hlt', heq', -, -, hSD⟩ := hexcur
    rw [hSD, Evolution.crossed_unique (run c) 0 ⟨hsv', hlt', heq'⟩ hsv]; linarith
  have hpin : ∀ c, c.D ≤ rbD2 → ∀ sv : ℝ, Evolution.Crossed (run c) 0 sv →
      (run c).pl.slow 0 ((run c).pl.t 1) ≤ sv + c.D := by
    intro c hc sv hsv
    obtain ⟨ψref, -, -, hexcur⟩ := (hrun c hc).manoeuvre
    obtain ⟨sv', σv', hsv', hlt', heq', -, -, hSD⟩ := hexcur
    rw [hSD, Evolution.crossed_unique (run c) 0 ⟨hsv', hlt', heq'⟩ hsv]
  have hal := fun c (hc : c.D ≤ rbD2) ↦
      hAR.along (run c) c ((run c).pl.t 1) (hprS c hc) (hB c hc) hc (hdrive c hc).2 (hregS c hc)
    (by rw [min_eq_right (hms c hc)]; exact hag c hc) le_rfl (hms c hc) (hov c hc) (hpin c hc)
  have hψ0 : ∀ c, c.D ≤ rbD2 → 0 < (run c).pl.psi0 1 ∧ (run c).pl.psi0 1 ≤ 1 := by
    intro c hc
    have ha : ((run c).pl.P 1).aPrev = 1e5 := by rw [(hB c hc).units1, (hB c hc).normalisation]
    have hs : ((run c).pl.P 1).steer = 0.45 / Real.sqrt 2 := (hB c hc).steer1
    change 0 < ((run c).pl.P 1).psi0 ∧ ((run c).pl.P 1).psi0 ≤ 1
    unfold LayerParams.psi0
    rw [ha, hs]
    have h2 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    have hpow : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hpow0 : 0 < (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hst : 0.45 / Real.sqrt 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by positivity, by nlinarith⟩
  have hBξ : ∀ c, c.D ≤ rbD2 → 1 ≤ 8 / (run c).pl.psi0 1 := fun c hc ↦ by
    rw [le_div_iff₀ (hψ0 c hc).1]; linarith [(hψ0 c hc).2]
  have hκpos : 0 < b.kapC := by
    have h1 := hB₀.normalisation
    have hA : 0 < T₀.pl.base.A0 := lt_of_lt_of_le one_pos T₀.pl.base.A0_ge
    nlinarith
  have hlev0 : ∀ c, c.D ≤ rbD2 →
      inner ℝ (perp ((run c).pl.xiN 1 (T₀.pl.t 0))) ((run c).pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    intro c hc
    have hms0 : (0 : ℝ) ∈ Icc 0 (T₀.pl.manStart 1) := ⟨le_rfl, hT₀.manStart_pos.le⟩
    obtain ⟨hψag, -, hXag, -⟩ := (hag c hc).1
    have hX : ∀ x, T₀.pl.X 1 0 x = (run c).pl.X 1 0 x :=
      (hXag 1 le_rfl le_rfl 0
        (by change (0 : ℝ) ∈ Icc (T₀.pl.t (1 - 1)) (T₀.pl.manStart 1);
             rw [show 1 - 1 = 0 from rfl, ht00]; exact hms0)).1
    have e1 : (run c).pl.xiN 1 0 = T₀.pl.xiN 1 0 := by
      unfold Tower.TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero,
          show (run c).pl.X 1 0 = T₀.pl.X 1 0 from funext fun x ↦ (hX x).symm]
    have e0 : (run c).pl.xiN 0 0 = T₀.pl.xiN 0 0 := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl,
          ← hψag 0 hT₀.manStart_pos.le]
    rw [ht00, e1, e0]; exact (hfw₀ 0 hms0).2.2
  have hlevD : ∀ c, c.D ≤ rbD2 → ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 ((run c).pl.t 1), ‖((run c).nbg 1 ((run c).pl.t 1)).D s -
        ((deriv (run c).pl.ψ s) • Evolution.Jop +
        ((run c).pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 ((run c).pl.ψ s)))
          (perp (frameE2 ((run c).pl.ψ s))))‖ ≤ εD) →
      ∀ s ∈ Icc 0 ((run c).pl.t 1), |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤
        εD * (8 / (run c).pl.psi0 1) * (run c).pl.t 1 := by
    intro c hc εD hεD hE s hs
    have h := base_drive_level_ring Cg b Kop hK χ₀ hχ η T₀ (run c) c (1 / 80) ((run c).pl.t 1)
        (hprS c hc) (hB c hc)
      (hregS c hc) (hlev0 c hc) εD (8 / (run c).pl.psi0 1) (le_trans zero_le_one (hBξ c hc))
        (by rw [ht00]; exact hE)
      (by rw [ht00]; exact hξ c hc) s (by rw [ht00]; exact hs)
    rw [ht00, sub_zero] at h
    exact h.trans (by
      have h8 : 0 ≤ εD * (8 / (run c).pl.psi0 1) := mul_nonneg hεD (le_trans zero_le_one (hBξ c hc))
      nlinarith [hs.2])
  have hGnode : ∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), ∃ cG : ℝ, |cG - 1| ≤ κδ ∧
      ((run c).nbg 1 ((run c).pl.t 1)).G s = (cG * ((run c).pl.base.Theta0 * (run c).pl.base.N0)) •
        (run c).pl.xiN 0 s := by
    intro c hc s hs
    obtain ⟨-, -, hpt, -, -, -, -, μbar, κbar, εD, -, -, -, -, -, -, hκδ0, hκδ1, -⟩ := hal c hc
    obtain ⟨cG, hcG, hG⟩ := base_extend_ring_s_root_1_aux_node1G Cg b (run c) (hB c hc) ρ κδ
        ((run c).pl.t 1)
      (hAR.core.trans (min_le_left _ _)) (hAR.core.trans (min_le_right _ _)) s hs (hpt s hs).2.2.2.1
      (hpt s hs).2.2.2.2.2.2.2.2.1
    exact ⟨cG, hcG.trans (by nlinarith), hG⟩
  have hred : ∀ c, c.D ≤ rbD2 → ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧
      dR.InAdditiveBox 0.0008 0.0002 ∧
      ReducedSystem.SolvesDressedRs ((run c).pl.psi0 1) dR (fun s ↦
        (run c).pl.ψ ((run c).pl.ofSlow 0 s) / (run c).pl.psi0 1)
        ((run c).pl.zOf 0) 0 ((run c).pl.slow 0 ((run c).pl.t 1)) ∧
      (run c).pl.zOf 0 0 = rsInit ((run c).pl.psi0 1) 0
        ((run c).pl.growth 1 ((run c).pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * p.A0) * (run c).pl.manStart 1) * (run c).pl.growth 1
          ((run c).pl.manStart 1)) := by
    intro c hc
    obtain ⟨-, -, -, -, -, hκC1, -, μbar, κbar, εD, hμ, hκ, hE, hμ0, hκ0, hε0, hκδ0, hκδ1,
        h4, hLev, hcomb, -, -⟩ := hal c hc
    have h := base_reduced_ring Cg b Kop hK χ₀ hχ η T₀ (run c) c ((run c).pl.t 1)
        (hprS c hc) (hB c hc)
      (hms c hc) (hag c hc) (hregS c hc) εD (8 / (run c).pl.psi0 1)
        (εD * (8 / (run c).pl.psi0 1) * (run c).pl.t 1) hε0 (hBξ c hc)
      (by have h1 := (hψ0 c hc).1; have h2 : 0 ≤
           (run c).pl.t 1 := (hms0 c hc).trans (hrun c hc).tD_gt.2.le; exact mul_nonneg
           (mul_nonneg hε0 (by positivity)) h2) (by linarith) hE (hξ c hc) (hlevD c hc εD hε0 hE) κδ
           hκδ0 (hGnode c hc)
      μbar κbar 0.0008 0.0002 hμ hκ hκC1 h4 (by norm_num)
      (by
        have e : (8 : ℝ) * (8 / (run c).pl.psi0 1) * (1 + 2 * (8 / (run c).pl.psi0 1)) * εD /
            Real.sqrt (b.kapC * (run c).pl.base.A0) =
            8 * (8 / (run c).pl.psi0 1) * (1 + 16 / (run c).pl.psi0 1) * εD /
              Real.sqrt (b.kapC * (run c).pl.base.A0) := by ring
        have e2 : (4 : ℝ) * μbar * (run c).pl.t 1 * 6 = 24 * μbar * (run c).pl.t 1 := by ring
        rw [e, e2]; exact hcomb)
    rw [hbase' c hc] at h
    exact h
  have hexc : ∀ c, c.D ≤ rbD2 → ∀ u ∈ Icc ((run c).pl.manStart 1) ((run c).pl.t 1),
      0 ≤ (run c).pl.ψ u ∧ (run c).pl.ψ u ≤ 1.35 * (run c).pl.psi0 1 := by
    intro c hc u hu
    obtain ⟨-, -, -, -, -, hκC1, -, μbar, κbar, εD, hμ, hκ, hE, hμ0, hκ0, hε0, hκδ0, hκδ1, h4,
        hLev, hcomb, hεD4, -⟩ := hal c hc
    have hεD' : εD * (run c).pl.t 1 * 8 ≤ (run c).pl.psi0 1 * 1e-3 :=
      hεD4.trans (by nlinarith [(hψ0 c hc).1])
    exact base_excursion_ring Cg b Kop hK χ₀ hχ η T₀ (run c) c hW ((run c).pl.t 1)
        (hprS c hc) (hB c hc)
      (hregS c hc) (hms c hc) (hag c hc) μbar κbar εD hμ hκ hκC1 hE (8 / (run c).pl.psi0 1)
      (εD * (8 / (run c).pl.psi0 1) * (run c).pl.t 1) (hBξ c hc)
        (by have h1 := (hψ0 c hc).1; have h2 : 0 ≤
             (run c).pl.t 1 := (hms0 c hc).trans (hrun c hc).tD_gt.2.le; exact mul_nonneg
             (mul_nonneg hε0 (by positivity)) h2) (by linarith)
      (hξ c hc) (hlevD c hc εD hε0 hE) κδ hκδ0 (hGnode c hc) ⟨hμ0, hκ0, hε0, h4, by
        have e : (8 : ℝ) * (8 / (run c).pl.psi0 1) * (1 + 2 * (8 / (run c).pl.psi0 1)) * εD /
            Real.sqrt (b.kapC * (run c).pl.base.A0) =
            8 * (8 / (run c).pl.psi0 1) * (1 + 16 / (run c).pl.psi0 1) * εD /
              Real.sqrt (b.kapC * (run c).pl.base.A0) := by ring
        rw [e]; exact hcomb, hεD'⟩ u
      ⟨(hms0 c hc).trans hu.1, hu.2⟩ hu.1
  refine ⟨run, 0.0008, 0.0002, by norm_num, le_rfl, by norm_num, le_rfl,
    fun c hc ↦ ⟨hbase' c hc, hB c hc, (hrun c hc).beta, hstage c hc⟩, fun c hc s hs ↦ ?_, fun c hc ↦
      ?_, hred, ?_, fun c hc ↦ ?_⟩
  · exact ⟨hdriveSelf c hc s hs.2, hlev' c hc s hs⟩
  · intro hD
    obtain ⟨ε, hε, hregE, hprE, hsmE, hderE, -, -⟩ := hover c hc hD
    exact ⟨ε, hε, hpartial c hc _ hprE, hregE, hsmE, hderE⟩
  · refine base_landing_continuous_ring g Pr Kop hK χ₀ hχ η hη Cg b hηb p T₀ Λ₁ hT₀ run hrun hB hag
      (fun c hc ↦ hdrive' c hc _ le_rfl) (fun c hc s hs ↦ (hlev' c hc s hs).trans (by norm_num))
      hregS
      ρ μδ Kφ hρR hμδ hKφ (fun c hc t' ht' ↦ ?_) (fun c hc t' ht' ↦ ?_) (fun c hc ↦ ?_)
        (fun c hc s hs ↦ ?_)
      Bd hBd hℓ hμδ1 hKφ1 hρden
    · obtain ⟨-, -, hpt, -⟩ := hal c hc
      exact ⟨(hpt t' ht').2.2.2.1, (hpt t' ht').2.2.2.2.1⟩
    · obtain ⟨-, -, hpt, -⟩ := hal c hc
      exact ⟨(hpt t' ht').2.2.2.2.2.1, (hpt t' ht').2.2.2.2.2.2.1⟩
    · obtain ⟨-, -, -, -, hμc, -⟩ := hal c hc
      exact hμc
    · obtain ⟨-, -, hpt, -⟩ := hal c hc
      exact ⟨(hpt s hs).2.1, (hpt s hs).2.2.2.2.2.2.2.2.2.2.1,
          ((hpt s hs).2.2.2.2.2.2.2.2.2.2.2).trans hκφ⟩
  · exact ⟨hrun c hc, hag c hc, hnode c hc, hregS c hc, hdrive' c hc _ le_rfl, hexc c hc, hPc c hc⟩

end EulerBlowup.Ring.Tower
