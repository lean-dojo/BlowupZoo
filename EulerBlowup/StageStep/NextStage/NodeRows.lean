/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

public import EulerBlowup.StageStep.NextStage.NodeRows.NodeBounds

/-!
# The older background near a node

`olderBackground_C2_along_run`: near its node the background velocity of each layer is `C^2` along
the run, with bounds in terms of the layer gauge. `olderBackground_C2_along_run_of_rows` derives
these bounds from the background rows of each layer. Rows 2 and 11 are in
`EulerBlowup.StageStep.NextStage.NodeRows.NodeBounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The explicit absorption condition with `0 < β ≤ 1/80` gives `log N ≥ 80`. -/
private theorem olderBackground_C2_along_run_aux_log {β C N : ℝ} {Kc : ThrConsts}
    (hA : AbsExplicitRing β C N Kc)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 80) : 80 ≤ Real.log N := by
  have h14 := hA.abs14
  have hl : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  by_contra hc
  push Not at hc
  have h1 : β * Real.log N < β * 80 := mul_lt_mul_of_pos_left hc hβ
  linarith

/-- The background near each node is `C²` along the run. For every layer `1 ≤ m ≤ k + 1` and time of
its life, on the ball of radius `2 N m ^ (-2 + 9β/4)` around the node, `Vlt m u` is twice
differentiable with gradient at most `4 gaugeL Cr m ²` and Hessian at most `8 gaugeL Cr m ³`. -/
theorem olderBackground_C2_along_run
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre : ∀ s ∈ Icc (T.pl.t k) t₁,
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s)
    (hLnEn : T.pl.t k < t₁ → ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) t₁)
    (hgrow : T.pl.t k < t₁ → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k t₁)
    (hψdot : ∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1)
    (hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → (m = k + 1 → T.pl.t k < t₁) → ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
        DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
          8 * T'.gaugeL Cr m ^ 3 := by
  obtain ⟨hη', ρ', hρ', hf1', hrows', hκ', hCr', hEnF, hNEn, -, -⟩ := hNR
  have hOB := Classical.choose_spec (olderBackground_C2_near_site g κc Pr K hK χ₀ hχ η b Cr)
  set N₃ : ℝ → ℝ := Classical.choose (olderBackground_C2_near_site g κc Pr K hK χ₀ hχ η b Cr)
  intro m hm hmk hguard u hu x hx
  have htIn : T'.pl.tIn m ≤ t₁ := hu.1.trans hu.2
  have hβ := (T'.pl.P m).β_pos
  have hβ' := (T'.pl.P m).β_le
  have hrun' := hrun
  obtain ⟨hag, hβpin, hst, hkt₁, hlt, hland, hΛ, haP, h6, h7, h8, h9, _, h11, h12, h13,
      hsteer, hreal, hnode, hK'⟩ := hrun'
  have hNSt : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j (by omega)).1
      have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, show j ≠ 0 by omega, hPj]
      rw [hPj, hNj]; exact hD.thr j hj (by omega)
    · have hj' : j = k + 1 := by omega
      subst hj'
      have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      rw [hN', hβpin]; exact hlam.1
  have hN3 : N₃ (T'.pl.P m).β ≤ T'.pl.N m := by
    have hNE := hthrEn T' m hm hmk (hNSt m hm hmk)
    have hfloor : ∀ β', 0 < β' → β' ≤ 1 / 80 →
        nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows' β' ≤ En β' :=
          fun β' h1 h2 ↦ by
      rw [← hEnF]; exact henf β' h1 h2
    have hle : N₃ (T'.pl.P m).β ≤ NEn (T'.pl.P m).β := by
      rw [hNEn]; unfold nodeRowsThr; rw [dite_eq_left hfloor]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hle.trans hNE
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    obtain ⟨_, hβk80, -⟩ := hD.state.1.beta_dyadic k k hD.hk le_rfl le_rfl
    rcases hD.beta with hb | hb <;> rw [hb] <;> linarith
  have hAbsCn : ∀ j, 1 ≤ j → j ≤ k + 1 →
      AbsExplicitRing (T'.pl.P j).β (Cn (T'.pl.P j).β) (T'.pl.N j) Kc := by
    intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j (by omega)).1
      have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, show j ≠ 0 by omega, hPj]
      rw [hPj, hNj]; exact (hD.absRing j hj (by omega)).2.1
    · have hj' : j = k + 1 := by omega
      subst hj'
      have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      have h8 : (0 : ℝ) < 8 / βnext := by positivity
      have hCr0 : 0 < Cr βnext := by have h1 := hD.cg βnext hβn0 hβn80; linarith
      have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hD.cn βnext)
      have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
        ((hD.ndom βnext hβn0 hβn80).2).trans (by rw [hN']; exact hlam.1)
      rw [hβpin]; exact (nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS).2
  have hNpos : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j hj ↦ by
    have : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
    rw [this]; exact Real.exp_pos _
  have hGsmall : ∀ j, 1 ≤ j → j ≤ k + 1 →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j ≤
        T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ≤ 1 ∧ 1 ≤ T'.pl.N j := by
    intro j hj hjk
    have hA := hAbsCn j hj hjk
    have h1 := hA.abs5R_drift.1
    have hP : T'.gaugeL Cn j = Tower.gaugeP (Cn (T'.pl.P j).β) (T'.pl.N j) := by
      have hNj' : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
      unfold TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hNj']
    have hN1 : 1 ≤ T'.pl.N j := by
      have h80 := olderBackground_C2_along_run_aux_log hA (T'.pl.P j).β_pos (T'.pl.P j).β_le
      have hlogpos : 0 ≤ Real.log (T'.pl.N j) := by linarith
      rwa [Real.log_nonneg_iff (hNpos j hj)] at hlogpos
    refine ⟨by rw [hP]; exact h1,
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [(T'.pl.P j).β_le]), hN1⟩
  have hR20 : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j ≤
      g.R₀ / 20 := by
    intro j hj hjk
    have hA := hAbsCn j hj hjk
    obtain ⟨-, -, hN1⟩ := hGsmall j hj hjk
    have h0 := hA.abs0R
    unfold Tower.gammaStarGauge Tower.gaugeP ell0Ring at h0
    rw [hD.kgeom.2] at h0
    have h1 : 10 * Real.log (T'.pl.N j) ^ (Cn (T'.pl.P j).β) * T'.pl.N j ^ (-(2 * (T'.pl.P j).β)) ≤
        g.R₀ / 2 := h0.trans (min_le_left _ _)
    have hlog : 0 ≤ Real.log (T'.pl.N j) ^ (Cn (T'.pl.P j).β) :=
      Real.rpow_nonneg (Real.log_nonneg hN1) _
    have h2 : T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) ≤ T'.pl.N j ^ (-(2 * (T'.pl.P j).β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T'.pl.P j).β_le])
    have hG : T'.gaugeL Cn j = Real.log (T'.pl.N j) ^ (Cn (T'.pl.P j).β) := by
      have hNj' : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
      unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hNj']
    have hβL : T'.betaL j = (T'.pl.P j).β := rfl
    rw [hG, hβL]
    nlinarith [mul_le_mul_of_nonneg_right h2 hlog,
        Real.rpow_nonneg (hNpos j hj).le (-(2 * (T'.pl.P j).β))]
  have h0 : 0 ≤ T'.pl.tIn m := by
    have hSR := hD.state.1
    change 0 ≤ T'.pl.t (m - 1)
    rw [(hag.pl.times (m - 1) (by omega)).1, ← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le _)
  have hA2 : 2 ≤ Real.log (T'.pl.N m) ∧ T'.pl.base.N0 ≤ Real.log (T'.pl.N m) ∧
      T'.pl.base.A0 ≤ Real.log (T'.pl.N m) ∧
      Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N m) ∧ b.Gbar0 ≤ Real.log (T'.pl.N m) ∧
      g.r₀ ≤ Real.log (T'.pl.N m) ∧ g.r₀⁻¹ ≤ Real.log (T'.pl.N m) ∧
      ∀ u ∈ Icc (T'.pl.tIn m) t₁, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) := by
    have hSR := hD.state.1
    obtain ⟨hsc, -, -, hbase', hψOm, -⟩ :=
      Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hD.hk hSR.t_zero hSR.t_mono
    have hbase : T'.pl.base = T.pl.base := hbase'
    obtain ⟨hbN0, hbA0, hbsq, hbG, hbrinv, hbr⟩ := hD.basesmall
    have hNi : ∀ i, 1 ≤ i → i ≤ k → T'.pl.N i = T.pl.N i := fun i _ hik ↦ (hsc i hik).2.2.2.1
    have hlogmono : ∀ n, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
      intro n hn hnk
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; exact le_rfl
        · have hprev := ih hpos (by omega)
          have hg := (hSR.S7_gauge n hpos (by omega)).2.2.2
          have hn4 : 0 ≤ Real.log (T.pl.N n) := by
            rw [← hNi n hpos (by omega)]; exact Real.log_nonneg (hGsmall n hpos (by omega)).2.2
          linarith
    have hlog1m : Real.log (T.pl.N 1) ≤ Real.log (T'.pl.N m) := by
      rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
      · rw [hNi m hm (by omega)]; exact hlogmono m hm (by omega)
      · have hm' : m = k + 1 := by omega
        subst hm'
        have h1 := hlogmono k hD.hk le_rfl
        have h2 := hlam.2.1
        have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
        have hk0 : 0 ≤ Real.log (T.pl.N k) := by
          rw [← hNi k hD.hk le_rfl]; exact Real.log_nonneg (hGsmall k hD.hk (by omega)).2.2
        rw [hN']; linarith
    have hl2 : 2 ≤ Real.log (T'.pl.N m) := by
      have := olderBackground_C2_along_run_aux_log (hAbsCn m hm hmk) hβ hβ'; linarith
    refine ⟨hl2, by rw [hbase]; exact hbN0.trans hlog1m, by rw [hbase]; exact hbA0.trans hlog1m,
      by rw [hbase]; exact hbsq.trans hlog1m, hbG.trans hlog1m, hbr.trans hlog1m,
        hbrinv.trans hlog1m, fun u hu' ↦ ?_⟩
    rcases le_or_gt (T.pl.t k) u with hku | huk
    · exact pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hD.hk hag.pl hSR
          (fun s hs ↦ (hcar s hs).1.1) u ⟨hku, hu'.2⟩
    · have h1 := hSR.abs_Om0_le u ⟨h0.trans hu'.1 |> fun h ↦ ?_, huk.le⟩
      · rw [(hψOm u huk.le).2, hbase]; exact h1
      · have : T'.pl.tIn m = T.pl.tIn m := (hag.pl.times (m - 1) (by omega)).1
        linarith [hu'.1, h0]
  have hA3 : ∀ u ∈ Icc (T'.pl.tIn m) t₁, |deriv T'.pl.ψ u| ≤ Real.log (T'.pl.N m) := fun u hu' ↦
    (hψdot u ⟨h0.trans hu'.1, hu'.2⟩).trans (by linarith [hA2.1])
  have hSAR : T'.SteerAlongRun η t₁ := ⟨hsteer.1, fun t ht ↦ hsteer.2 t ht⟩
  have hA5 : ∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.pl.N i ∧
      T'.pl.N i ≤ (Real.log (T'.pl.N m) / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
      T'.pl.N i ^ 2 ≤ T'.pl.N (i + 1) ∧
      0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.pl.P i).β =
        2 ^ h * (T'.pl.P m).β := by
    have hSR := hD.state.1
    obtain ⟨hsc, -, -, -, -, -, -⟩ :=
      Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hD.hk hSR.t_zero hSR.t_mono
    have hPi : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hsc i hi).2.2.1
    have hNi : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := fun i hi ↦ (hsc i hi).2.2.2.1
    have hlogstep : ∀ n, 1 ≤ n → n + 1 ≤ k → Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) := by
      intro n hn hnk
      rw [hNi n (by omega), hNi (n + 1) hnk]
      have hg := (hSR.S7_gauge n hn hnk).2.2.2
      have h0 : 0 ≤ Real.log (T.pl.N n) := by
        rw [← hNi n (by omega)]; exact Real.log_nonneg (hGsmall n hn (by omega)).2.2
      linarith
    have hlogk1 : m = k + 1 → Real.log (T'.pl.N k) ≤ Real.log (T'.pl.N (k + 1)) := by
      intro _
      have h2 := hlam.2.1
      have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      have h0 : 0 ≤ Real.log (T.pl.N k) := by
        rw [← hNi k le_rfl]; exact Real.log_nonneg (hGsmall k hD.hk (by omega)).2.2
      rw [hNi k le_rfl, hN']; linarith
    have hlogle : ∀ i, 1 ≤ i → i < m → Real.log (T'.pl.N (i + 1)) ≤ Real.log (T'.pl.N m) := by
      intro i hi him
      have key : ∀ d : ℕ, ∀ n, 1 ≤ n → n + d ≤ k + 1 → n + d ≤ m → m ≤ k + 1 →
          Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + d)) := by
        intro d
        induction d with
        | zero => intro n _ _ _ _; simp
        | succ d ih =>
          intro n hn hnd hndm hmk1
          have h1 := ih n hn (by omega) (by omega) hmk1
          rcases Nat.lt_or_ge (n + d + 1) (k + 1) with hlt | hge
          · have h2 := hlogstep (n + d) (by omega) (by omega)
            rw [show n + (d + 1) = n + d + 1 by ring]; exact h1.trans h2
          · have he : n + d = k := by omega
            have hm' : m = k + 1 := by omega
            rw [show n + (d + 1) = n + d + 1 by ring, he]
            rw [he] at h1
            exact h1.trans (hlogk1 hm')
      have := key (m - (i + 1)) (i + 1) (by omega) (by omega) (by omega) hmk
      rwa [show i + 1 + (m - (i + 1)) = m by omega] at this
    intro i hi him
    have hik : i ≤ k := by omega
    have he : Real.exp 1 ≤ T'.pl.N i := by
      have h80 := olderBackground_C2_along_run_aux_log (hAbsCn i hi (by omega)) (T'.pl.P i).β_pos
          (T'.pl.P i).β_le
      have := Real.exp_le_exp.2 (show (1 : ℝ) ≤ Real.log (T'.pl.N i) by linarith)
      rwa [Real.exp_log (hNpos i hi)] at this
    refine ⟨he, ?_, ?_, (T'.pl.P i).β_pos, (T'.pl.P i).β_le, ?_⟩
    · have hlad : T'.pl.N i ≤ (Real.log (T'.pl.N (i + 1)) / (2 * (T'.pl.P (i + 1)).β)) ^
          (4 / (T'.pl.P i).β) := by
        rcases Nat.lt_or_ge (i + 1) (k + 1) with hlt | hge
        · rw [hNi i hik, hNi (i + 1) (by omega), hPi i hik, hPi (i + 1) (by omega)]
          exact (hSR.S7_gauge i hi (by omega)).2.1
        · have hik' : i = k := by omega
          subst hik'
          have hN' : T'.pl.N (i + 1) = (T'.pl.P (i + 1)).N := by simp [Tower.TowerData.N]
          rw [hNi i le_rfl, hPi i le_rfl, hN']; exact hlam.2.2.2.2.1
      refine hlad.trans (Real.rpow_le_rpow ?_ ?_ ?_)
      · have h80 := olderBackground_C2_along_run_aux_log (hAbsCn (i + 1) (by omega) (by omega))
            (T'.pl.P (i + 1)).β_pos
          (T'.pl.P (i + 1)).β_le
        exact div_nonneg (by linarith) (by linarith [(T'.pl.P (i + 1)).β_pos])
      · exact div_le_div_of_nonneg_right (hlogle i hi him) (by linarith [(T'.pl.P (i + 1)).β_pos])
      · exact div_nonneg (by norm_num) (T'.pl.P i).β_pos.le
    · have h2 : 2 * Real.log (T'.pl.N i) ≤ Real.log (T'.pl.N (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (k + 1) with hlt | hge
        · rw [hNi i hik, hNi (i + 1) (by omega)]; exact (hSR.S7_gauge i hi (by omega)).2.2.2
        · have hik' : i = k := by omega
          subst hik'
          have hN' : T'.pl.N (i + 1) = (T'.pl.P (i + 1)).N := by simp [Tower.TowerData.N]
          rw [hNi i le_rfl, hN']; exact hlam.2.1
      have hpos := hNpos i hi
      have hpos1 := hNpos (i + 1) (by omega)
      have : Real.log (T'.pl.N i ^ 2) ≤ Real.log (T'.pl.N (i + 1)) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (by positivity) hpos1).1 this
    · rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
      · obtain ⟨-, -, h, hh⟩ := hSR.beta_dyadic i m hi him.le (by omega)
        exact ⟨h, by rw [hPi i hik, hPi m (by omega)]; exact hh⟩
      · have hm' : m = k + 1 := by omega
        subst hm'
        obtain ⟨-, -, h, hh⟩ := hSR.beta_dyadic i k hi hik le_rfl
        rw [hPi i hik, hβpin]
        rcases hD.beta with hb | hb
        · exact ⟨h, by rw [hh, hb]⟩
        · exact ⟨h + 1, by rw [hh, hb, pow_succ]; ring⟩
  have hB : ∀ j, 1 ≤ j → j < m → T'.StagePDEAtRing Cr j t₁ ∧
      T'.StageSizesAtRing K hK χ₀ hχ Cr j t₁ := by
    intro j hj hjm
    obtain ⟨hPDE, hSZ⟩ := hpre t₁ ⟨hkt₁, le_rfl⟩
    exact ⟨(hPDE j hj (by omega)).1, hSZ j hj (by omega)⟩
  have hBm : T'.StagePDEAtRing Cr m t₁ := by
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact ((hpre t₁ ⟨hkt₁, le_rfl⟩).1 m hm (by omega)).1
    · have hm' : m = k + 1 := by omega
      have hg := (hgrow (hguard hm')).1
      subst hm'; exact hg
  have hC : ∀ j, 1 ≤ j → j < m → ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ‖T'.nodeRel j u‖ ≤ T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL En j := by
    intro j hj hjm u hu'
    have hjk : j ≤ k := by omega
    have htInj : T'.pl.tIn j ≤ T'.pl.tIn m := by
      change T'.pl.t (j - 1) ≤ T'.pl.t (m - 1)
      rw [(hag.pl.times (j - 1) (by omega)).1, (hag.pl.times (m - 1) (by omega)).1]
      exact hD.state.1.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
    rcases lt_or_eq_of_le hkt₁ with hlt' | heq
    · exact (hLnEn hlt' j hj hjk).dist u ⟨htInj.trans hu'.1, hu'.2⟩
    · have huk : u ≤ T.pl.t k := heq ▸ hu'.2
      have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j hjk).1
      have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, show j ≠ 0 by omega, hPj]
      have hrelEq : T'.nodeRel j u = T.nodeRel j u := by
        unfold TowerData.nodeRel; rw [hag.nodes j hjk u huk, hag.site u huk]
      have hGe : T'.gaugeL En j = T.gaugeL En j := by unfold TowerData.gaugeL; rw [hPj]
      have hβe : T'.betaL j = T.betaL j := by unfold TowerData.betaL; rw [hPj]
      have htInj' : T.pl.tIn j ≤ u := by
        have e1 : T'.pl.tIn j = T.pl.tIn j := (hag.pl.times (j - 1) (by omega)).1
        rw [← e1]; exact htInj.trans hu'.1
      rw [hrelEq, hNj, hGe, hβe]
      rcases Nat.lt_or_ge j k with hjk' | hjk'
      · exact (hD.lnodeStrict j hj (by omega)).dist u ⟨htInj', huk⟩
      · have hj' : j = k := le_antisymm hjk hjk'
        subst hj'
        have hd := (hD.lnodeGrowStrict hj).dist u ⟨htInj', huk⟩
        refine hd.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ?_ _))
        · have hNj' : T.pl.N j = (T.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
          unfold TowerData.gaugeL Layer.LayerParams.gauge
          have hl1 : 1 ≤ Real.log (T.pl.P j).N := by
            rw [← hNj', ← hNj]
            have := olderBackground_C2_along_run_aux_log (hAbsCn j hj (by omega)) (T'.pl.P j).β_pos
                (T'.pl.P j).β_le
            linarith
          exact Real.rpow_le_rpow_of_exponent_le hl1 ((hD.cd _ (T.pl.P j).β_pos (T.pl.P j).β_le).2)
        · rw [← hNj]; exact (hNpos j hj).le
  have hhalfj : ∀ j, 1 ≤ j → j < m → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2 :=
    fun j hj hjm ↦ hhalf j hj (by omega)
  have hDpark : ∀ j, j < m → T'.pl.t j ≤ T'.pl.tIn m := by
    intro j hjm
    have hSR := hD.state.1
    change T'.pl.t j ≤ T'.pl.t (m - 1)
    rw [(hag.pl.times j (by omega)).1, (hag.pl.times (m - 1) (by omega)).1]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
  have hDwin : ∀ j, 1 ≤ j → j < m → ∀ u ∈ Icc (T'.pl.tIn m) t₁, |T'.pl.Omega j u| ≤
      3.3 * T'.pl.sigmaFlat j := by
    intro j hj hjm u hu'
    have hjk : j ≤ k := by omega
    have htj : T'.pl.t j ≤ u := (hDpark j hjm).trans hu'.1
    have htInj : T'.pl.tIn j ≤ u := by
      have : T'.pl.tIn j ≤ T'.pl.t j := by
        change T'.pl.t (j - 1) ≤ T'.pl.t j
        rw [(hag.pl.times (j - 1) (by omega)).1, (hag.pl.times j hjk).1]
        exact hD.state.1.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
      exact this.trans htj
    rcases le_or_gt (T.pl.t k) u with hku | huk
    · have hcar := ((hcar u ⟨hku, hu'.2⟩)).1
      have hL := ((hcar.1).2.2.1 j hj hjk).1
      exact hL.Omega_le u ⟨htInj, le_rfl⟩ htj
    · have hSR := hD.state.1
      obtain ⟨hsc, -, -, -, -, hfl, -⟩ :=
        Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hD.hk hSR.t_zero hSR.t_mono
      have hΩe : T'.pl.Omega j u = T.pl.Omega j u := (hfl j hjk u huk.le).2.2.2.2.1
      have hσe : T'.pl.sigmaFlat j = T.pl.sigmaFlat j := (hsc j hjk).2.2.2.2.2.2.2.1
      have htInj' : T.pl.tIn j ≤ u := by
        have : T'.pl.tIn j = T.pl.tIn j := (hag.pl.times (j - 1) (by omega)).1
        rw [← this]; exact htInj
      have htj' : T.pl.t j ≤ u := by rw [← (hag.pl.times j hjk).1]; exact htj
      have hL := (hD.state.2.L j hj hjk).Omega_le u ⟨htInj', huk.le⟩ htj'
      rw [hΩe, hσe]; exact hL
  have hE : ∀ j, 1 ≤ j → j < m → T'.pl.sigmaFlat j ≤
      6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j) ∧ 1 ≤ T'.pl.sigmaFlat j := by
    intro j hj hjm
    have hjk : j ≤ k := by omega
    obtain ⟨hPDEj, hSZj⟩ := hB j hj hjm
    have htInj : T'.pl.tIn j ≤ T'.pl.t j := by
      change T'.pl.t (j - 1) ≤ T'.pl.t j
      rw [(hag.pl.times (j - 1) (by omega)).1, (hag.pl.times j hjk).1]
      exact hD.state.1.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
    have htj : T'.pl.t j ≤ t₁ := by
      rw [(hag.pl.times j hjk).1];
          exact (hD.state.1.t_mono.monotoneOn (by simp; omega) (by simp) hjk).trans hkt₁
    refine ⟨sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr j t₁ hj htInj htj hSZj hPDEj, ?_⟩
    have hSR := hD.state.1
    obtain ⟨hsc, -, -, -, -, -, -⟩ :=
      Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hD.hk hSR.t_zero hSR.t_mono
    have hσe : T'.pl.sigmaFlat j = T.pl.sigmaFlat j := (hsc j hjk).2.2.2.2.2.2.2.1
    rw [hσe]; exact hSR.one_le_sigmaFlat j hjk
  have hEm : 1 ≤ T'.pl.sigmaFlat (m - 1) := by
    have hSR := hD.state.1
    have hC := chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext Λnext aPrevNext
      hD c T' t₁ hrun t₁ ⟨hkt₁, le_rfl⟩
    have hlay := hC.2.2.2.2.2.2.2.2.2.1
    have hσe : T'.pl.sigmaFlat (m - 1) = T.pl.sigmaFlat (m - 1) :=
      ((hlay (m - 1) (by omega)).2.2.2.1)
    rw [hσe]; exact hSR.one_le_sigmaFlat (m - 1) (by omega)
  have hrelAll : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T'.pl.tIn j) t₁,
      ‖T'.nodeRel j u‖ ≤ T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j := by
    intro j hj hjk u hu'
    rcases le_or_gt (T.pl.t k) u with hku | huk
    · have hcar := (hcar u ⟨hku, hu'.2⟩)
      rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
      · exact (hcar.2.1 j hj (by omega)).dist u ⟨hu'.1, le_rfl⟩
      · have hj' : j = k + 1 := by omega
        subst hj'; exact hcar.2.2.1 u ⟨hu'.1, le_rfl⟩
    · have hjk' : j ≤ k := by
        by_contra hc
        have hj' : j = k + 1 := by omega
        subst hj'
        have : T'.pl.tIn (k + 1) = T.pl.t k := by
          change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, (hag.pl.times k le_rfl).1]
        rw [this] at hu'; linarith [hu'.1]
      have hL := (hD.state.2.Lnode j hj hjk').dist u ⟨by
        have : T'.pl.tIn j = T.pl.tIn j := by
          change T'.pl.t (j - 1) = T.pl.t (j - 1); exact (hag.pl.times (j - 1) (by omega)).1
        rw [← this]; exact hu'.1, huk.le⟩
      have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j hjk').1
      have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, show j ≠ 0 by omega, hPj]
      have hrelEq : T'.nodeRel j u = T.nodeRel j u := by
        unfold TowerData.nodeRel; rw [hag.nodes j hjk' u huk.le, hag.site u huk.le]
      have hGe : T'.gaugeL Cn j = T.gaugeL Cn j := by unfold TowerData.gaugeL; rw [hPj]
      have hβe : T'.betaL j = T.betaL j := by unfold TowerData.betaL; rw [hPj]
      rw [hrelEq, hNj, hGe, hβe]; exact hL
  have hrel0 : ∀ u ∈ Icc 0 t₁, ‖T'.nodeRel 0 u‖ ≤
      2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
    intro u hu'
    rcases le_or_gt (T.pl.t k) u with hku | huk
    · have hcar := (hcar u ⟨hku, hu'.2⟩)
      have := hcar.2.2.2.2.1.dist u ⟨hu'.1, le_rfl⟩
      linarith
    · have hL := hD.state.2.Lnode0.dist u ⟨hu'.1, huk.le⟩
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hD.hk).1
      have hN1 : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
      have hrelEq : T'.nodeRel 0 u = T.nodeRel 0 u := by
        unfold TowerData.nodeRel; rw [hag.nodes 0 (Nat.zero_le _) u huk.le, hag.site u huk.le]
      have hGe : T'.gaugeL Cn 1 = T.gaugeL Cn 1 := by unfold TowerData.gaugeL; rw [hP1]
      have hβe : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
      rw [hrelEq, hN1, hGe, hβe]; linarith
  have hrel0' : ∀ u ∈ Icc 0 t₁, ‖T'.nodeRel 0 u‖ ≤ g.R₀ / 10 := by
    intro u hu'
    have h3 := hrel0 u hu'
    have h5 := mul_le_mul_of_nonneg_left (hR20 1 le_rfl (by omega)) (show (0 : ℝ) ≤ 2 by norm_num)
    have h6 : 2 * (g.R₀ / 20) ≤ g.R₀ / 10 := by linarith
    exact h3.trans (h5.trans h6)
  have hNK : T'.NodeKinematics k t₁ := hnode
  have hxc20 : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ g.R₀ / 20 := by
    have hsite := chainR_burnin_aux_site T' k t₁ hnode hB'.xc_zero
    have hdT : T'.dTot 0 t₁ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
      (hcar t₁ ⟨hkt₁, le_rfl⟩).2.2.2.2.2.2.1
    intro u hu'
    exact (((hsite u hu').1.trans (hsite u hu').2).trans hdT).trans (hR20 1 le_rfl (by omega))
  have hxc : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ g.R₀ / 4 := by
    intro u hu'; exact (hxc20 u hu').trans (by linarith [g.R₀_pos])
  have hnodes : ∀ j, j < m → ∀ u ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j u‖ ≤ g.R₀ / 4 := by
    intro j hjm u hu'
    have htInj0 : 0 ≤ T'.pl.tIn j := by
      have e1 : T'.pl.tIn j = T.pl.t (j - 1) := (hag.pl.times (j - 1) (by omega)).1
      rw [e1, ← hD.state.1.t_zero]
      exact hD.state.1.t_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le _)
    have hu0 : u ∈ Icc 0 t₁ := ⟨htInj0.trans hu'.1, hu'.2⟩
    have e : T'.node j u = T'.xc u + T'.nodeRel j u := by unfold TowerData.nodeRel; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := hxc20 u hu0
    have hR0 := g.R₀_pos
    have h2 : ‖T'.nodeRel j u‖ ≤ g.R₀ / 10 := by
      rcases Nat.lt_or_ge j 1 with hj0 | hj1
      · have hj0' : j = 0 := by omega
        rw [hj0']; exact hrel0' u hu0
      · exact (hrelAll j hj1 (by omega) u hu').trans ((hR20 j hj1 (by omega)).trans (by linarith))
    exact (add_le_add h1 h2).trans (by linarith)
  have hrel : ∀ u ∈ Icc (T'.pl.tIn m) t₁, ‖T'.nodeRel m u‖ ≤ 1 := by
    intro u hu'
    obtain ⟨hG1, hG2, -⟩ := hGsmall m hm hmk
    exact (hrelAll m hm hmk u hu').trans (hG1.trans hG2)
  have hUK : T'.UsesKOn K (m - 1) t₁ := by
    exact ⟨fun j hj t ht htin y hy ↦ hK'.1 j (by omega) t ht htin y hy,
        fun t ht y hy ↦ hK'.2 t ht y hy⟩
  exact hOB T' Cn En k m t₁ hm hmk htIn hN3 hβ hβ' h0 hA2 hB' hA3 hSAR hA5 hB hBm hC hhalfj hCrCn
      hDpark hDwin hE hEm hNK hxc hnodes
    hrel hUK u hu x hx

/-- A first iterated partial derivative is the directional derivative along a basis vector. -/
private theorem olderBackground_C2_along_run_of_rows_s_for_2_aux_iterPartial_one (g' : R2 → ℝ)
    (j : Fin 2) (x : R2) :
    iteratedPartialDeriv [j] g' x = fderiv ℝ g' x (e j) := rfl

/-- A second iterated partial derivative is the directional derivative of a directional
derivative. -/
private theorem olderBackground_C2_along_run_of_rows_s_for_2_aux_iterPartial_two (g' : R2 → ℝ)
    (l j : Fin 2) (x : R2) :
    iteratedPartialDeriv [l, j] g' x = fderiv ℝ (fun x' ↦ fderiv ℝ g' x' (e j)) x (e l) := rfl

/-- From the background rows, the node background velocity `U u` is twice differentiable on the ball
of radius 2 inside the half-plane, with gradient at most `4 gaugeL Cr m ²` and Hessian at most
`8 gaugeL Cr m ³`. -/
private theorem olderBackground_C2_along_run_of_rows_s_for_2_aux_C1jets (T' : TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k' m : ℕ) (t₁ : ℝ) (hm : m ≠ 0)
    (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow)
    (hRA : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cg Nrow b k' m t₁)
    (hWF : (T'.nbg m t₁).WellFormed) :
    ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ∀ y ∈ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t₁).xc u),
      DifferentiableAt ℝ ((T'.nbg m t₁).U u) y ∧
      DifferentiableAt ℝ (fderiv ℝ ((T'.nbg m t₁).U u)) y ∧
      ‖fderiv ℝ ((T'.nbg m t₁).U u) y‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ ((T'.nbg m t₁).U u)) y‖ ≤ 8 * T'.gaugeL Cr m ^ 3 := by
  intro u hu y hy
  set B := T'.nbg m t₁
  set H : Set R2 := Layer.halfPlaneN g (B.xc u)
  set S : Set R2 := Metric.ball (0 : R2) 2 ∩ H
  have hyS : y ∈ S := hy
  obtain ⟨hC1, -, hr0P, -, -⟩ := hrows T' Cg k' m t₁ hRA
  set P : ℝ := Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β with hPdef
  have hPg : P = T'.gaugeL Cr m := by
    rw [hPdef]; unfold TowerData.gaugeL LayerParams.gauge Tower.TowerData.N; rw [ite_eq_right hm]
  have hP0 : 0 ≤ P := le_trans (le_trans (by norm_num) g.four_le_r₀) hr0P
  have hkmax : 2 ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2) := by omega
  have h1 := (hC1 u hu 1 (le_trans (by norm_num) hkmax)).1
  have h2 := (hC1 u hu 2 hkmax).1
  have hHo : IsOpen H := by
    have hc : Continuous (fun x : R2 ↦ g.radN (B.xc u) x) := by
      unfold RingGeom.radN RingGeom.rad
      exact continuous_const.add
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_const.add continuous_id))
    exact isOpen_lt continuous_const hc
  have hSo : IsOpen S := Metric.isOpen_ball.inter hHo
  have hu' : u ∈ Icc B.tIn B.τ := hu
  have hι : ContDiff ℝ ∞ (fun x : R2 ↦ ((u, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun x : R2 ↦ ((u, x) : ℝ × R2)) H
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ Layer.halfPlaneN g (B.xc z.1)} :=
    fun x hx ↦ ⟨hu', hx⟩
  have hU : ContDiffOn ℝ ∞ (B.U u) H := hWF.smoothU.comp hι.contDiffOn hmaps
  have hUS : ContDiffOn ℝ ∞ (B.U u) S := hU.mono inter_subset_right
  have hUS3 : ContDiffOn ℝ 3 (B.U u) S := hUS.of_le (by norm_cast)
  have hSy : S ∈ nhds y := hSo.mem_nhds hyS
  have hdiff : DifferentiableAt ℝ (B.U u) y :=
    (hUS3.differentiableOn (by norm_num)).differentiableAt hSy
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (B.U u)) y :=
    ((hUS3.fderiv_of_isOpen (m := 2) hSo (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt hSy
  have hb1 : ∀ i j : Fin 2, |fderiv ℝ (fun x ↦ B.U u x i) y (e j)| ≤ P ^ 2 := by
    intro i j
    have h := Evolution.abs_iterPartial_le_of_cnormOn (pow_nonneg hP0 2) (h1 i) [j] (by simp) y hyS
    rwa [olderBackground_C2_along_run_of_rows_s_for_2_aux_iterPartial_one] at h
  have hb2 : ∀ i j l : Fin 2, |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ B.U u x' i) x (e j)) y (e l)| ≤
      P ^ 3 := by
    intro i j l
    have h := Evolution.abs_iterPartial_le_of_cnormOn (pow_nonneg hP0 3) (h2 i)
        [l, j] (by simp) y hyS
    rwa [olderBackground_C2_along_run_of_rows_s_for_2_aux_iterPartial_two] at h
  refine ⟨hdiff, hdiff2, ?_, ?_⟩
  · rw [← hPg]; exact olderBackground_C2_near_site_aux_opnorm1 hdiff (pow_nonneg hP0 2) hb1
  · rw [← hPg]; exact olderBackground_C2_near_site_aux_opnorm2 hSo hyS hUS3 (pow_nonneg hP0 3) hb2

/-- The `C²` bounds of `olderBackground_C2_along_run`, derived from the background rows of each
layer. -/
theorem olderBackground_C2_along_run_of_rows
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre : ∀ s ∈ Icc (T.pl.t k) t₁,
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → (m = k + 1 → T.pl.t k < t₁) → ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
        DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
          8 * T'.gaugeL Cr m ^ 3 := by
  obtain ⟨hη', ρ', hρ', hf1', hrows', hκ', hCr', _, _, -, -⟩ := hNR
  intro m hm hmk hguard u hu x hx
  have hrun' := hrun
  obtain ⟨hag, hβpin, _, hkt₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrun'
  have hNpos : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j hj ↦ by
    have : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
    rw [this]; exact Real.exp_pos _
  have hNe2 : ∀ j, 1 ≤ j → j ≤ k + 1 → Real.exp 2 ≤ T'.pl.N j := fun j hj hjk ↦ by
    have h4 := hlogN4 j hj hjk
    have h := Real.exp_le_exp.2 (show (2 : ℝ) ≤ Real.log (T'.pl.N j) by linarith)
    rwa [Real.exp_log (hNpos j hj)] at h
  have hN1 : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ T'.pl.N j := fun j hj hjk ↦
    le_trans
      (by have := Real.one_lt_exp_iff.2 (show (0 : ℝ) < 2 by norm_num);
           linarith [Real.add_one_le_exp (2 : ℝ)]) (hNe2 j hj hjk)
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    obtain ⟨_, hβk80, -⟩ := hD.state.1.beta_dyadic k k hD.hk le_rfl le_rfl
    rcases hD.beta with hb | hb <;> rw [hb] <;> linarith
  have hAbsCn : ∀ j, 1 ≤ j → j ≤ k + 1 →
      AbsExplicitRing (T'.pl.P j).β (Cn (T'.pl.P j).β) (T'.pl.N j) Kc := by
    intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j (by omega)).1
      have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, show j ≠ 0 by omega, hPj]
      rw [hPj, hNj]; exact (hD.absRing j hj (by omega)).2.1
    · have hj' : j = k + 1 := by omega
      subst hj'
      have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      have h8 : (0 : ℝ) < 8 / βnext := by positivity
      have hCr0 : 0 < Cr βnext := by have h1 := hD.cg βnext hβn0 hβn80; linarith
      have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hD.cn βnext)
      have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
        ((hD.ndom βnext hβn0 hβn80).2).trans (by rw [hN']; exact hlam.1)
      rw [hβpin]; exact (nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS).2
  have hGsmall : ∀ j, 1 ≤ j → j ≤ k + 1 →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j ≤
        T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ≤ 1 := by
    intro j hj hjk
    have hA := hAbsCn j hj hjk
    have h1 := hA.abs5R_drift.1
    have hP : T'.gaugeL Cn j = Tower.gaugeP (Cn (T'.pl.P j).β) (T'.pl.N j) := by
      have hNj' : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
      unfold TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hNj']
    exact ⟨by rw [hP]; exact h1,
        Real.rpow_le_one_of_one_le_of_nonpos (hN1 j hj hjk) (by linarith [(T'.pl.P j).β_le])⟩
  have hoff1 : ∀ v ∈ Icc (T'.pl.tIn m) t₁, ‖T'.nodeRel m v‖ ≤
      T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m := by
    intro v hv
    have hc := hcar t₁ ⟨hkt₁, le_rfl⟩
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact (hc.2.1 m hm (by omega)).dist v hv
    · have hm' : m = k + 1 := by omega
      subst hm'
      exact hc.2.2.1 v hv
  have hoff : ∀ v ∈ Icc (T'.pl.tIn m) t₁, ‖T'.nodeRel m v‖ ≤ 1 := fun v hv ↦
    ((hoff1 v hv).trans (hGsmall m hm hmk).1).trans (hGsmall m hm hmk).2
  rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
  · have hPDE : T'.StagePDEAtRing Cr m t₁ := ((hpre t₁ ⟨hkt₁, le_rfl⟩).1 m hm (by omega)).1
    exact pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2 Cr T' m t₁ hPDE (hNe2 m hm hmk) hoff u hu x hx
  · have hm' : m = k + 1 := by omega
    subst hm'
    have htk : T.pl.t k < t₁ := hguard rfl
    have hRA : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b
        k (k + 1) t₁ :=
      rowAnteRing_child_along_run K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun hB' hcar hpre hlam hlogN4
    have htIn : T'.pl.tIn (k + 1) < t₁ := by
      change T'.pl.t (k + 1 - 1) < t₁
      rw [Nat.add_sub_cancel, (hag.pl.times k le_rfl).1]; exact htk
    have hWF : (T'.nbg (k + 1) t₁).WellFormed :=
      (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
        (k + 1) (by omega) le_rfl htIn).1
    have hJ := olderBackground_C2_along_run_of_rows_s_for_2_aux_C1jets K hK χ₀ hχ η Cr Nrow b T' Cn
        k (k + 1) t₁ (by omega) hrows' hRA hWF u hu
    set B := T'.nbg (k + 1) t₁ with hB
    set nR := T'.nodeRel (k + 1) u with hnR
    set cc : R2 := derivWithin (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) t₁) u with hcc
    set gU : R2 → R2 := B.U u with hgU
    set Uo : Set R2 := Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g (B.xc u) with hUo
    have hok : g.NodeOK (B.xc u) := hWF.node_ok u (by simpa [hB, Tower.TowerData.nbg] using hu)
    have hhalf' := Layer.isOpen_halfPlaneN_radN_ne_zero g (B.xc u) hok
    have hUopen : IsOpen Uo := Metric.isOpen_ball.inter hhalf'.1
    have hmin : min u t₁ = u := min_eq_left hu.2
    have hmax : max (min u t₁) (T'.pl.tIn (k + 1)) = u := by rw [hmin]; exact max_eq_left hu.1
    have hUz : ∀ z, gU z = T'.Vlt (k + 1) u (nR + z) - cc := by
      intro z
      change T'.Vlt (k + 1) (min u t₁)
          (T'.nodeRel (k + 1) (max (min u t₁) (T'.pl.tIn (k + 1))) + z) -
        derivWithin (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) t₁)
          (max (min u t₁) (T'.pl.tIn (k + 1))) = _
      rw [hmax, hmin]
    have hV : T'.Vlt (k + 1) u = fun z ↦ gU (z - nR) + cc := by
      funext z; rw [hUz]; simp
    have hN4 : (4 : ℝ) ≤ T'.pl.N (k + 1) := by
      have h : (4 : ℝ) ≤ Real.exp 2 := by cega
      exact h.trans (hNe2 (k + 1) hm hmk)
    have hρ : T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ≤ 1 / 4 := by
      have hexp : -2 + 9 / 4 * (T'.pl.P (k + 1)).β ≤ -1 := by linarith [(T'.pl.P (k + 1)).β_le]
      calc T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ≤ T'.pl.N (k + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = (T'.pl.N (k + 1))⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hx2 : ‖x‖ ≤ 1 / 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have hyn : ‖x - nR‖ ≤ 3 / 2 :=
      (norm_sub_le _ _).trans (by linarith [hoff u hu])
    have hyU : x - nR ∈ Uo := by
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, ?_⟩
      exact hhalf'.2.1 (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [g.one_le_R₀])
    have hgd : ∀ z ∈ Uo, DifferentiableAt ℝ gU z := fun z hz ↦ (hJ z hz).1
    have hgd2 : ∀ z ∈ Uo, DifferentiableAt ℝ (fderiv ℝ gU) z := fun z hz ↦ (hJ z hz).2.1
    have hpre' : IsOpen {z : R2 | z - nR ∈ Uo} :=
      hUopen.preimage (continuous_id.sub continuous_const)
    have hfd : ∀ z, z - nR ∈ Uo → HasFDerivAt (T'.Vlt (k + 1) u) (fderiv ℝ gU (z - nR)) z := by
      intro z hz
      rw [hV]
      have h1 :=
        ((hgd (z - nR) hz).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const nR)).add_const cc
      simpa using h1
    have hfdeq : fderiv ℝ (T'.Vlt (k + 1) u) =ᶠ[nhds x] fun z ↦ fderiv ℝ gU (z - nR) := by
      filter_upwards [hpre'.mem_nhds (show x ∈ {z : R2 | z - nR ∈ Uo} from hyU)] with z hz
      exact (hfd z hz).fderiv
    have hfd2 : HasFDerivAt (fderiv ℝ (T'.Vlt (k + 1) u)) (fderiv ℝ (fderiv ℝ gU) (x - nR)) x := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hfdeq
      have h1 := (hgd2 (x - nR) hyU).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const nR)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    obtain ⟨-, -, hb1, hb2⟩ := hJ (x - nR) hyU
    refine ⟨(hfd x hyU).differentiableAt, hfd2.differentiableAt, ?_, ?_⟩
    · rw [(hfd x hyU).fderiv]; exact hb1
    · rw [hfd2.fderiv]; exact hb2

end Chain
end Tower
end EulerBlowup.Ring
