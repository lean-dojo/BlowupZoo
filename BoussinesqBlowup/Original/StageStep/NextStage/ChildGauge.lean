/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.StageStep.ControlSmooth
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Complex.ExponentialBounds

public import BoussinesqBlowup.Original.StageStep.NextStage.ChildGauge.GaugeScalars

/-!
# The next ramp and gauge

The ramp and gauge rows pass to the next stage (`StateNextInputs.ramp_next`,
`StateNextInputs.gauge_next`), and the landed run is a stage run of itself and a self run at
stage `k + 1` (`StateNextInputs.selfRun`). The child's gauge scalars, the strain bound of the
stage and `StateNextInputs` are in `BoussinesqBlowup.StageStep.NextStage.ChildGauge.GaugeScalars`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The child's ramp is over at its parking time. -/
theorem StateNextInputs.ramp_next {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.tIn (k + 1) + (T'.N k)⁻¹ ≤ T'.t (k + 1) := by
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have hκ : 0 < κ := H.hD.kpos
  have htk : T'.t k = T.t k := (H.run.agrees.times k le_rfl).1
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  obtain ⟨hsc, -, -, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees H.hD.state.1.t_mono
  have hmem : T'.t (k + 1) ∈ Icc (T.t k) (T'.t (k + 1) + ε) :=
    ⟨(hms1.trans hms2).le, le_add_of_nonneg_right H.ε_pos.le⟩
  obtain ⟨-, -, -, -, -, hwin, -⟩ := (H.records (T'.t (k + 1)) hmem).2.1
  have hlow := hwin hk hms2.le
  have hσeq : T.sigmaFlat (k - 1) = T'.sigmaFlat (k - 1) :=
    ((hsc (k - 1) (by omega)).2.2.2.2.2.2.2.1).symm
  have hσpos : 0 < T'.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega)))
  have hNpos : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
  have hσN : T'.sigmaFlat (k - 1) ≤ 0.7 * T'.N k := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hb := H.hD.basesmall.2.2
      have hN1 : T'.N 1 = T.N 1 := (hsc 1 le_rfl).2.2.2.1
      have hσ0 : T'.sigmaFlat 0 = Real.sqrt (κ * T.base.A0) := by
        unfold Tower.TowerData.sigmaFlat;
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, hbase]
      rw [show (1 - 1 : ℕ) = 0 from rfl, hσ0, hN1]
      have hNpos' : 0 < T.N 1 := by rw [← hN1]; exact hNpos
      have hlog : Real.log (T.N 1) ≤ T.N 1 / Real.exp 1 := by
        have h1 : Real.log (T.N 1) = Real.log (T.N 1 / Real.exp 1) + 1 := by cas
        have h2 := Real.log_le_sub_one_of_pos (div_pos hNpos' (Real.exp_pos 1))
        linarith
      have he : (2.5 : ℝ) ≤ Real.exp 1 := by cega
      have h3 : T.N 1 / Real.exp 1 ≤ 0.7 * T.N 1 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
      linarith
    · obtain ⟨-, -, hA31, -⟩ := hSR.S7_gauge (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hA31
      set p := T'.P k with hp
      have hNk : T'.N k = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      have hβpos := p.β_pos
      have hβle := p.β_le
      have hPk : T'.P k = T.P k := (hsc k le_rfl).2.2.1
      have hthr : NStar p.β ≤ p.N := by
        have := H.hD.thr k hk le_rfl
        rw [← hPk, ← (hsc k le_rfl).2.2.2.1, hNk] at this
        exact this
      have hnabs := H.hD.nabs p.β hβpos
      obtain ⟨hNe, -, hsmall⟩ := nthrAbs_spec p.β (Cε p.β) p.N (hnabs.trans hthr) hβpos hβle
      have hN1 : 1 < p.N := lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) hNe
      have hNpos' : 0 < p.N := by linarith
      have hlogpos : 0 < Real.log p.N := Real.log_pos hN1
      have hlog1 : 1 ≤ Real.log p.N := by
        rw [Real.le_log_iff_exp_le hNpos']; exact hNe
      have hC0 : 0 ≤ Cε p.β := by
        have h1 := H.hD.cg p.β hβpos hβle
        have h2 := H.hD.ceps p.β
        have : 0 ≤ 8 / p.β + 4 := by positivity
        linarith
      have hPge : 1 ≤ Real.log p.N ^ Cε p.β := Real.one_le_rpow hlog1 hC0
      have hsq : (Real.log p.N / p.β) ^ 2 ≤ 1e-6 * p.N ^ (p.β / 2) := by
        have hx : 0 ≤ (Real.log p.N / p.β) ^ 2 := sq_nonneg _
        have h1 : p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2 ≤ 1e-6 := by
          calc p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2
              ≤ p.N ^ (-(p.β / 2)) * Real.log p.N ^ Cε p.β * (Real.log p.N / p.β) ^ 2 := by
                have := Real.rpow_nonneg hNpos'.le (-(p.β / 2))
                nlinarith [mul_nonneg this hx]
            _ ≤ 1e-6 := hsmall
        have hpow : p.N ^ (-(p.β / 2)) * p.N ^ (p.β / 2) = 1 := by cas
        have hpos2 : 0 < p.N ^ (p.β / 2) := Real.rpow_pos_of_pos hNpos' _
        have := mul_le_mul_of_nonneg_right h1 hpos2.le
        calc (Real.log p.N / p.β) ^ 2 = p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2 * p.N ^
              (p.β / 2) := by
              grind
          _ ≤ 1e-6 * p.N ^ (p.β / 2) := this
      set y := p.N ^ (p.β / 4) with hy
      have hy0 : 0 < y := Real.rpow_pos_of_pos hNpos' _
      have hy1 : 1 ≤ y := Real.one_le_rpow hN1.le (by positivity)
      have h4 : p.N ^ (p.β / 2) = y ^ 2 := by
        rw [sq, hy, ← Real.rpow_add hNpos']; ring_nf
      have hL0 : 0 ≤ Real.log p.N / (5 * p.β) := by positivity
      have hL : Real.log p.N / (5 * p.β) ≤ y := by
        have h6 : Real.log p.N / p.β ≤ y := by
          by_contra hc; push Not at hc
          nlinarith [hc, hy0]
        have h7 : Real.log p.N / (5 * p.β) ≤ Real.log p.N / p.β := by
          rw [div_le_div_iff₀ (by positivity) hβpos]; nlinarith
        linarith
      have hfr : T'.frakA (k - 1) ≤ y ^ (3.1 : ℝ) := by
        rw [hNk] at hA31
        exact hA31.trans (Real.rpow_le_rpow hL0 hL (by norm_num))
      have hσy : T'.sigmaFlat (k - 1) ≤ y ^ (1.55 : ℝ) := by
        unfold Tower.TowerData.sigmaFlat
        rw [show κ * T'.Aflat (k - 1) = T'.frakA (k - 1) from rfl, Real.sqrt_eq_rpow]
        calc T'.frakA (k - 1) ^ (1 / 2 : ℝ) ≤ (y ^ (3.1 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))).le hfr (by norm_num)
          _ = y ^ (1.55 : ℝ) := by rw [← Real.rpow_mul hy0.le]; norm_num
      have hexp : y ^ (1.55 : ℝ) = p.N ^ (1.55 * p.β / 4) := by
        rw [hy, ← Real.rpow_mul hNpos'.le]; ring_nf
      have hsmallexp : p.N ^ (1.55 * p.β / 4) ≤ p.N ^ (0.0049 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
      have hsplit : p.N = p.N ^ (0.0049 : ℝ) * p.N ^ (0.9951 : ℝ) := by cas
      have hbig : (1.99 : ℝ) ≤ p.N ^ (0.9951 : ℝ) := by
        have h1 : Real.exp 1 ^ (0.9951 : ℝ) ≤ p.N ^ (0.9951 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le hNe (by norm_num)
        rw [Real.exp_one_rpow] at h1
        have h2 : (1.9951 : ℝ) ≤ Real.exp 0.9951 := by cega
        linarith
      have hq : 0 ≤ p.N ^ (0.0049 : ℝ) := Real.rpow_nonneg hNpos'.le _
      rw [hNk]
      calc T'.sigmaFlat (k - 1) ≤ p.N ^ (0.0049 : ℝ) := by linarith [hσy, hexp ▸ hsmallexp]
        _ ≤ 0.7 * (p.N ^ (0.0049 : ℝ) * p.N ^ (0.9951 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hbig hq
            linarith
        _ = 0.7 * p.N := by rw [← hsplit]
  have h1 : (T'.N k)⁻¹ ≤ 0.7 / T'.sigmaFlat (k - 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hNpos hσpos]; linarith
  unfold Tower.TowerData.tIn
  rw [Nat.add_sub_cancel, htk]
  rw [hσeq] at hlow
  linarith

/-- The frequency gauge relations between the parent and the child, the next instance of `S7_gauge`.
-/
theorem StateNextInputs.gauge_next {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.N k ≤ (Real.log (T'.N (k + 1)) / (2 * (T'.P (k + 1)).β)) ^ (4 / (T'.P k).β) ∧
    T'.frakA k ≤ (Real.log (T'.N (k + 1)) / (5 * (T'.P (k + 1)).β)) ^ (3.1 : ℝ) ∧
    2 * Real.log (T'.N k) ≤ Real.log (T'.N (k + 1)) := by
  have hD := H.hD
  have hr := H.run
  have hk : 1 ≤ k := hD.hk
  have hk0 : k ≠ 0 := by omega
  have hκ : 0 < κ := hD.kpos
  have hS : T.State Cg k := hD.state
  have hBT : T.BaseOK := hD.base
  have hR := hS.1
  have hag := hr.agrees
  have hPk : T'.P k = T.P k := (hag.params k le_rfl).1
  have hNk' : T'.N k = T.N k := by simp [TowerData.N, hk0, hPk]
  have hβ : (T'.P (k + 1)).β = βnext := hr.beta
  set p := T'.P (k + 1) with hp
  have hβpos : 0 < βnext := hβ ▸ p.β_pos
  have hβle : βnext ≤ 1 / 80 := hβ ▸ p.β_le
  have hNk1 : T'.N (k + 1) = p.N := by rw [hp]; simp [TowerData.N]
  obtain ⟨_, _, _, hρ10, _, hf14, hA2, -⟩ :=
    child_gauge_scalars_aux_ladder Cg T k hk hS hBT hD.klog
  obtain ⟨hNkpos, _, _, _, hNβA, -⟩ := child_gauge_scalars_aux_parked Cg T k hk hS hBT
  have hρpos : 0 < T.rho k := by linarith
  have hρhnn : 0 ≤ T.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρpos.le _
  have hβk : 0 < (T.P k).β := (T.P k).β_pos
  have hmono : T.t (k - 1) ≤ T.t k :=
    hR.t_mono.monotoneOn (show k - 1 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
      (Nat.sub_le k 1)
  have hAfk' : T'.Aflat k = T.Aflat k :=
    (stepFacts_suppliers_aux_aflat_eq T T' k c βnext _ hmono H.overrun).1
  have hfrk' : T'.frakA k = T.frakA k := by unfold TowerData.frakA; rw [hAfk']
  have hgain := H.gain.2
  have hΛ : 0 ≤ p.Λ := le_trans (mul_nonneg (by norm_num) hρhnn) hgain
  obtain ⟨_, h8, _⟩ := child_gauge_scalars_aux_logN p hΛ
  set L := Real.log (T'.N (k + 1)) with hL
  have hLp : Real.log p.N = L := by rw [hL, hNk1]
  rw [hLp, hβ] at h8
  have hL507 : 5.07 * βnext * T.rho k ^ (1 / 2 : ℝ) ≤ L := by
    have hg8 : 8 * βnext * (0.634 * T.rho k ^ (1 / 2 : ℝ)) ≤ 8 * βnext * p.Λ :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    have : 0 ≤ βnext * T.rho k ^ (1 / 2 : ℝ) := mul_nonneg hβpos.le hρhnn
    linarith
  have hCg : 8 / βnext + 4 ≤ Cg βnext := hD.cg βnext hβpos hβle
  have hCg0 : 0 ≤ Cg βnext := le_trans (by positivity) hCg
  obtain ⟨-, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg βnext (T'.N (k + 1)) hβpos hCg0
    ((hD.ndom βnext hβpos).trans H.Nthr)
  obtain ⟨h6400, hβinv, h16, -, -, _⟩ :=
    child_gauge_scalars_aux_abs14 βnext L hβpos hβle habsE.abs14
  have hLpos : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * (1 / βnext) / 5.07 := ⟨_, rfl⟩
  have hW1 : T.rho k ^ (1 / 2 : ℝ) ≤ W := by
    have h1 : T.rho k ^ (1 / 2 : ℝ) * (5.07 * βnext) ≤ L := by linarith
    rw [hW, le_div_iff₀ (by norm_num), show L * (1 / βnext) =
        L / βnext by ring, le_div_iff₀ hβpos]; linarith
  have hWnn : 0 ≤ W := hρhnn.trans hW1
  have hρh2 : (T.rho k ^ (1 / 2 : ℝ)) ^ 2 = T.rho k := by cas
  have hρW : T.rho k ≤ W ^ 2 := by rw [← hρh2]; exact pow_le_pow_left₀ hρhnn hW1 2
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = L / (2 * βnext) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = L / (5 * βnext) := ⟨_, rfl⟩
  have hWV : W ≤ V := by
    rw [hW, hV, show L * (1 / βnext) / 5.07 = L / (5.07 * βnext) by field_simp]
    exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hVY : V ≤ Y := by
    rw [hV, hY]; exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hWY : W ≤ Y := hWV.trans hVY
  have hW80 : 1 ≤ W := by
    rw [hW, le_div_iff₀ (by norm_num)]
    have h80 : (80 : ℝ) ≤ 1 / βnext := by rw [le_div_iff₀ hβpos]; linarith
    have := mul_le_mul h6400 h80 (by norm_num) hLpos.le
    linarith
  have hV1 : 1 ≤ V := hW80.trans hWV
  have hYpos : 0 < Y := by linarith
  have hYL2 : Y ≤ L ^ 2 := by
    rw [hY, div_le_iff₀ (by positivity)]
    have h1 : L * (1 / βnext) ≤ L * (L / 80) := mul_le_mul_of_nonneg_left hβinv hLpos.le
    have h2 : L = L * (1 / βnext) * βnext := by field_simp
    calc L = L * (1 / βnext) * βnext := h2
      _ ≤ L * (L / 80) * βnext := mul_le_mul_of_nonneg_right h1 hβpos.le
      _ = L ^ 2 * (2 * βnext) * (1 / 160) := by ring
      _ ≤ L ^ 2 * (2 * βnext) := mul_le_of_le_one_right (by positivity) (by norm_num)
  have hNβY : T.N k ^ (T.P k).β ≤ Y ^ 4 := by
    calc T.N k ^ (T.P k).β ≤ T.Aflat k := hNβA
      _ ≤ T.rho k ^ 2 := hA2
      _ ≤ (W ^ 2) ^ 2 := pow_le_pow_left₀ hρpos.le hρW 2
      _ = W ^ 4 := by ring
      _ ≤ Y ^ 4 := pow_le_pow_left₀ hWnn hWY 4
  have h11ii : T.N k ≤ Y ^ (4 / (T.P k).β) := by
    have h1 : (T.N k ^ (T.P k).β) ^ (1 / (T.P k).β) ≤ (Y ^ 4) ^ (1 / (T.P k).β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hNkpos.le _) hNβY (by positivity)
    rw [← Real.rpow_mul hNkpos.le, mul_one_div_cancel hβk.ne', Real.rpow_one] at h1
    rw [show (Y ^ 4 : ℝ) = Y ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)] at h1
    rwa [show (4 : ℝ) * (1 / (T.P k).β) = 4 / (T.P k).β by ring] at h1
  have hiii : T.frakA k ≤ V ^ (3.1 : ℝ) := by
    have hρV : T.rho k ≤ V ^ 2 := hρW.trans (pow_le_pow_left₀ hWnn hWV 2)
    have hVnn : 0 ≤ V := by linarith
    calc T.frakA k ≤ T.rho k ^ (1.4 : ℝ) := hf14
      _ ≤ (V ^ 2) ^ (1.4 : ℝ) := Real.rpow_le_rpow hρpos.le hρV (by norm_num)
      _ = V ^ (2.8 : ℝ) := by
          rw [show (V ^ 2 : ℝ) = V ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hVnn]; norm_num
      _ ≤ V ^ (3.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hβkge : βnext ≤ (T.P k).β := by
    rcases hD.beta with h | h <;> rw [h]; linarith
  have hlnNk : Real.log (T.N k) ≤ 8 / βnext * Real.log L := by
    have h1 : (T.P k).β * Real.log (T.N k) ≤ 4 * Real.log Y := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hNkpos _) hNβY
      rw [Real.log_rpow hNkpos, Real.log_pow] at this; push_cast at this; linarith
    have h2 : Real.log Y ≤ 2 * Real.log L := by
      have := Real.log_le_log hYpos hYL2
      rw [Real.log_pow] at this; push_cast at this; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hβpos]
    have hβkle : (T.P k).β ≤ 1 / 80 := (T.P k).β_le
    have hCgk : 0 ≤ Cg (T.P k).β := le_trans (by positivity) (hD.cg _ hβk hβkle)
    obtain ⟨-, habsEk⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T.P k).β (T.N k) hβk hCgk
      ((hD.ndom _ hβk).trans (hD.thr k hk le_rfl))
    obtain ⟨-, h6400k, -, -, -⟩ := child_gauge_scalars_aux_layerk Cg T k hk hS hBT habsEk
    have hlogpos : 0 ≤ Real.log (T.N k) := by linarith
    have := mul_le_mul_of_nonneg_left hβkge hlogpos
    linarith
  have hiv : 2 * Real.log (T.N k) ≤ L := by
    have : 8 / βnext * Real.log L * 2 ≤ L := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hβpos]; linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hNk', hPk, hβ, ← hY]; exact h11ii
  · rw [hfrk', hβ, ← hV]; exact hiii
  · rw [hNk']; exact hiv

/-- Every tower agrees with itself. -/
private theorem StateNextInputs.selfRun_aux_refl {κ : ℝ} {Pr : Profiles}
    (T' : TowerData κ Pr) (k : ℕ) :
    T'.AgreesUpTo T' k :=
  ⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
    fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- A partial run of `T` is a partial run of itself when the two have the same `t k` and scheduled
steering. -/
private theorem StateNextInputs.selfRun_aux_partial {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (htk : T.t k = T'.t k)
    (hss : T.steerSched (k + 1) = T'.steerSched (k + 1)) (h : IsPartialRun T T' k c βnext t₁) :
    IsPartialRun T' T' k c βnext t₁ := by
  have h' := h
  unfold IsPartialRun at h' ⊢
  rw [htk, hss] at h'
  obtain ⟨-, rest⟩ := h'
  exact ⟨StateNextInputs.selfRun_aux_refl T' k, rest⟩

/-- A stage run of `T` is a stage run of itself under the same conditions. -/
private theorem StateNextInputs.selfRun_aux_stage {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext : ℝ) (htk : T.t k = T'.t k)
    (hss : T.steerSched (k + 1) = T'.steerSched (k + 1))
    (h : T.IsStageRun flatScheme T' k c βnext) :
    T'.IsStageRun flatScheme T' k c βnext := by
  have a2 := h.tD_gt; have a7 := h.window_law; have a8 := h.win_pos; have a9 := h.slope_in
  have a10 := h.slope_first; have a14 := h.smooth_ends; have a5 := h.sched
  rw [htk] at a2 a7 a8 a9 a10 a14
  rw [hss] at a5
  exact ⟨StateNextInputs.selfRun_aux_refl T' k, a2, h.beta, h.dsel, a5, h.lam, a7, a8, a9,
      a10, h.slope_out,
    h.manoeuvre, h.smooth, a14, h.kin_cont, h.kin, h.realised⟩

/-- The landed run is a stage run of itself and a self run at stage `k + 1`. -/
theorem StateNextInputs.selfRun {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.IsStageRun flatScheme T' k c βnext ∧ T'.SelfRun (k + 1) := by
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have htk : T.t k = T'.t k := ((H.run.agrees.times k le_rfl).1).symm
  obtain ⟨-, hss', -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees H.hD.state.1.t_mono
  have hss : T.steerSched (k + 1) = T'.steerSched (k + 1) := ((hss' (k + 1) le_rfl).1).symm
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  have htk0 : 0 < T'.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at this
  have hself := StateNextInputs.selfRun_aux_stage T T' k c βnext htk hss H.run
  have hβ1 : (T'.P (k + 1)).β = βnext := H.run.beta
  obtain ⟨hW0, -⟩ := H.W
  have hε := H.ε_pos
  obtain ⟨-, -, -, -, ⟨hCinf, -, -⟩, -, -⟩ :=
    TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext (T'.t (k + 1) + ε) H.overrun
  have hmid : T'.t (k + 1) + ε / 2 ∈ Icc (T.t k) (T'.t (k + 1) + ε) :=
    ⟨by rw [htk]; linarith, by linarith⟩
  have hdiff : DifferentiableAt ℝ T'.ψ (T'.t (k + 1) + ε / 2) :=
    (hCinf.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (by linarith) (by linarith))
  have hpart := Evolution.Tower.isPartialRun_restrict T T' k c βnext (T'.t (k + 1) + ε)
      (T'.t (k + 1) + ε / 2) H.overrun
    H.hD.state.1.t_mono.monotoneOn hmid hdiff
  have hpartS := StateNextInputs.selfRun_aux_partial T T' k c βnext _ htk hss hpart
  have hwf : (T'.bg (k + 1) (T'.t (k + 1) + ε)).WellFormed :=
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext H.hD c T' (T'.t (k + 1) + ε) H.overrun
      (T'.t (k + 1) + ε)
      ⟨by rw [htk]; linarith, le_rfl⟩ (fun s hs ↦ (H.records s hs).2.2.1)).1
  have hβpos : 0 < βnext := by rw [← hβ1]; exact (T'.P (k + 1)).β_pos
  have hψle : T'.psi0 (k + 1) ≤ 0.01 := H.psi0_small.trans (by norm_num)
  obtain ⟨hlaw, hlaw0⟩ := hold_is_window_law Cg Cε T T' k hk c βnext (T'.t (k + 1) + ε)
      H.run H.overrun
    (by linarith) H.records H.hD.state hwf hβpos hψle
  refine ⟨hself, ?_⟩
  unfold TowerData.SelfRun
  simp only [Nat.add_sub_cancel]
  refine ⟨c, hβ1 ▸ hself, ?_, ε / 2, by linarith, hβ1 ▸ hpartS,
      hCinf.mono (Icc_subset_Icc_right (by linarith)), ?_⟩
  · unfold TowerData.landingFn
    split_ifs <;> simp [hW0]
  · intro t' ht'
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · rw [← h0]
      exact hlaw0.mono (fun x hx ↦ hx.1)
    · exact (hlaw t' ⟨h0, by linarith [ht'.2]⟩).hasDerivWithinAt

end Tower
end BoussinesqBlowup
