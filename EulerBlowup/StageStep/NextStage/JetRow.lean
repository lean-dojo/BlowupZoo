/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

public import EulerBlowup.StageStep.NextStage.JetRow.PhaseCurvature

/-!
# Row 12, the jet bounds at the nodes

`pdeR_row12_Ljets` proves row 12: at each time of the stage a layer satisfies the jet bounds
`Ljets` at its node, on the derivatives of its background vorticity, swirl and velocity and on the
second derivative of its phase. The proof here gives the jet part
(`pdeR_row12_Ljets_s_pr_1_aux_A9`), the centre speed and the crude velocity bounds of the layers at
the centre (`pdeR_row12_Ljets_s_pot_0_aux_A12iv`, `pdeR_row12_Ljets_s_nr_2_aux_A12iii`). The row
context and the phase-curvature part are in `EulerBlowup.StageStep.NextStage.JetRow.PhaseCurvature`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- For `L ≥ 4`, every `x` is at most `L ^ logb 4 (max 1 x)`. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_le_logpow {x L : ℝ} (hL : 4 ≤ L) :
    x ≤ L ^ Real.logb 4 (max 1 x) := by
  have hm1 : 1 ≤ max 1 x := le_max_left _ _
  have hm0 : 0 < max 1 x := lt_of_lt_of_le one_pos hm1
  have hlb : 0 ≤ Real.logb 4 (max 1 x) := Real.logb_nonneg (by norm_num) hm1
  calc x ≤ max 1 x := le_max_right _ _
    _ = (4 : ℝ) ^ Real.logb 4 (max 1 x) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hm0]
    _ ≤ L ^ Real.logb 4 (max 1 x) := Real.rpow_le_rpow (by norm_num) hL hlb

/-- Absorbs `C L^C · 6 L^r` into `L ^ e` for `e ≥ r + C + logb 4 (max 1 C) + 2`. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_pay6 {C L r e : ℝ} (hL : 4 ≤ L)
    (he : r + (C + Real.logb 4 (max 1 C)) + 2 ≤ e) :
    C * L ^ C * (6 * L ^ r) ≤ L ^ e := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx := pdeR_row12_Ljets_s_pot_0_aux_le_logpow (x := C) hL
  have h6 : (6 : ℝ) ≤ L ^ (2 : ℝ) := by cas
  calc C * L ^ C * (6 * L ^ r)
      ≤ L ^ Real.logb 4 (max 1 C) * L ^ C * (L ^ (2 : ℝ) * L ^ r) := by
        have h1 : C * L ^ C ≤ L ^ Real.logb 4 (max 1 C) * L ^ C :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hL0.le _)
        have h2 : 6 * L ^ r ≤ L ^ (2 : ℝ) * L ^ r :=
          mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hL0.le _)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = L ^ (r + (C + Real.logb 4 (max 1 C)) + 2) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    _ ≤ L ^ e := Real.rpow_le_rpow_of_exponent_le hL1 he

/-- Absorbs `24 C L^C L^r` into `L ^ e` for `e ≥ r + C + logb 4 (max 1 (6 C)) + 1`. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_pay24 {C L r e : ℝ} (hC : 0 ≤ C) (hL : 4 ≤ L)
    (he : r + (C + Real.logb 4 (max 1 (6 * C))) + 1 ≤ e) :
    24 * (C * L ^ C) * L ^ r ≤ L ^ e := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx := pdeR_row12_Ljets_s_pot_0_aux_le_logpow (x := 6 * C) hL
  have h4 : (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hL
  calc 24 * (C * L ^ C) * L ^ r = 4 * (6 * C) * (L ^ C * L ^ r) := by ring
    _ ≤ L ^ (1 : ℝ) * L ^ Real.logb 4 (max 1 (6 * C)) * (L ^ C * L ^ r) := by
        have : 4 * (6 * C) ≤ L ^ (1 : ℝ) * L ^ Real.logb 4 (max 1 (6 * C)) :=
          mul_le_mul h4 hx (by positivity) (Real.rpow_nonneg hL0.le _)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = L ^ (r + (C + Real.logb 4 (max 1 (6 * C))) + 1) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    _ ≤ L ^ e := Real.rpow_le_rpow_of_exponent_le hL1 he

/-- Crude velocity bound of a parked layer `j` at the centre:
`‖uL j u 0‖ ≤ N j ^ (-2 + 4 betaL j) gaugeL Cn j` on its life. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_siteCrude {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr Cn : ℝ → ℝ) (T' : TowerData g κc Pr)
    (j : ℕ) (ts : ℝ)
    (hj : 1 ≤ j) (hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80) (he : Real.exp 1 ≤ T'.pl.N j)
    (hszj : T'.StageSizesAtRing K hK χ₀ hχ Cr j ts) (htj : T'.pl.t j ≤ ts)
    (hdist : ∀ u ∈ Icc (T'.pl.tIn j) ts, ‖T'.nodeRel j u‖ ≤
      T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)
    (hSL : T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4))
    (hσ : T'.pl.sigmaFlat j ≤ 6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j))
    (hCrCn : ∀ β, Cr β ≤ Cn β)
    (hpay : 0 ≤ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ →
      CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ * Real.log (T'.pl.N j) ^
        CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        (6 * T'.gaugeL Cr j) ≤ T'.gaugeL Cn j) :
    ∀ u ∈ Icc (T'.pl.tIn j) ts, ‖T'.pl.uL j u 0‖ ≤
      T'.pl.N j ^ (-2 + 4 * T'.betaL j) * T'.gaugeL Cn j := by
  intro u hu
  have hβL : T'.betaL j = (T'.pl.P j).β := rfl
  have hN : T'.pl.N j = (T'.pl.P j).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  set N : ℝ := T'.pl.N j
  set β : ℝ := (T'.pl.P j).β
  set Csh : ℝ := CshRingOf g K hK Pr β (Cr β) χ₀ hχ
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) he
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  obtain ⟨hG0, hGmono⟩ := pdeR_row12_Ljets_s_cyl_8_aux_gauge_mono T' Cr Cn j hj he hCrCn
  have hG0' : 0 ≤ T'.gaugeL Cn j := hG0.trans hGmono
  obtain ⟨R, _, tv, hSO, hσid, -, -, -, huL, -⟩ := hszj
  have hσnext : Layer.sigmaNext κc Pr (T'.pl.P j) R (T'.pl.N (j - 1)) (T'.pl.t j) =
      T'.pl.sigmaFlat j := hσid htj
  have hδ : ‖-T'.nodeRel j u‖ ≤ (T'.pl.P j).N ^ (-2 + 9 / 4 * (T'.pl.P j).β) := by
    rw [norm_neg, ← hN]
    refine (hdist u hu).trans ?_
    rw [hβL]
    calc N ^ (-2 + 2 * β) * T'.gaugeL Cn j ≤ N ^ (-2 + 2 * β) * N ^ (β / 4) :=
          mul_le_mul_of_nonneg_left hSL (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-2 + 9 / 4 * β) := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hv := hSO.node_vel u hu (-T'.nodeRel j u) hδ
  rw [hσnext, ← hN] at hv
  have heq : T'.pl.uL j u 0 =
      Layer.vLayer K Pr (T'.pl.P j) R (T'.pl.N (j - 1)) χ₀ u (-T'.nodeRel j u) := by
    cas
  rw [heq]
  refine hv.trans ?_
  have hσ0 : 0 ≤ T'.pl.sigmaFlat j := by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hpow0 : 0 ≤ N ^ (-2 + 11 / 4 * β) := Real.rpow_nonneg hN0.le _
  have hmono : N ^ (-2 + 13 / 4 * β) ≤ N ^ (-2 + 4 * T'.betaL j) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hβL]; linarith [hβ.1])
  rcases lt_or_ge Csh 0 with hneg | hCsh0
  · have hL0 : 0 ≤ Real.log N ^ Csh := Real.rpow_nonneg (Real.log_nonneg hN1) _
    have h1 : Csh * Real.log N ^ Csh * T'.pl.sigmaFlat j * N ^ (-2 + 11 / 4 * β) ≤ 0 := by
      have : Csh * Real.log N ^ Csh ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hL0
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this hσ0) hpow0
    exact h1.trans (mul_nonneg (Real.rpow_nonneg hN0.le _) hG0')
  have hp := hpay hCsh0
  have hL0 : 0 ≤ Real.log N ^ Csh := Real.rpow_nonneg (Real.log_nonneg hN1) _
  have e1 : N ^ (β / 2) * N ^ (-2 + 11 / 4 * β) = N ^ (-2 + 13 / 4 * β) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  calc Csh * Real.log N ^ Csh * T'.pl.sigmaFlat j * N ^ (-2 + 11 / 4 * β)
      ≤ Csh * Real.log N ^ Csh * (6 * (N ^ (β / 2) * T'.gaugeL Cr j)) * N ^ (-2 + 11 / 4 * β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ (mul_nonneg hCsh0 hL0)) hpow0
    _ = (Csh * Real.log N ^ Csh * (6 * T'.gaugeL Cr j)) *
        (N ^ (β / 2) * N ^ (-2 + 11 / 4 * β)) := by ring
    _ ≤ T'.gaugeL Cn j * (N ^ (β / 2) * N ^ (-2 + 11 / 4 * β)) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg hN0.le _) hpow0)
    _ = N ^ (-2 + 13 / 4 * β) * T'.gaugeL Cn j := by rw [e1]; ring
    _ ≤ N ^ (-2 + 4 * T'.betaL j) * T'.gaugeL Cn j := mul_le_mul_of_nonneg_right hmono hG0'

/-- Gauge room in a row context: `log N j ≥ 4`, `gaugeL Cr j = log (N j) ^ Cr β`, and
`log (N j) ^ Cd β ≤ gaugeL Cn j` with the right side nonnegative. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_roomGauge
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (j : ℕ)
    (hj : 1 ≤ j) (hjk : j ≤ k + 1) :
    4 ≤ Real.log (T'.pl.N j) ∧ T'.gaugeL Cr j = Real.log (T'.pl.N j) ^ Cr (T'.pl.P j).β ∧
    Real.log (T'.pl.N j) ^ Cd (T'.pl.P j).β ≤ T'.gaugeL Cn j ∧ 0 ≤ T'.gaugeL Cn j := by
  obtain ⟨-, -, hlog4, -, _⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hL4 := hlog4 j hj hjk
  have hL1 : 1 ≤ Real.log (T'.pl.N j) := by linarith
  have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
  have hCdEn : Cd (T'.pl.P j).β ≤ En (T'.pl.P j).β := (h.hyps.cd _ hβ.1 hβ.2).2
  have hEn : T'.gaugeL En j = Real.log (T'.pl.N j) ^ En (T'.pl.P j).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' En j (by omega)
  have hCn : T'.gaugeL Cn j = Real.log (T'.pl.N j) ^ Cn (T'.pl.P j).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega)
  have hG0 : 0 ≤ T'.gaugeL Cn j := by rw [hCn]; exact Real.rpow_nonneg (by linarith) _
  have hhalf := h.half j hj hjk
  refine ⟨hL4, pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr j (by omega), ?_, hG0⟩
  calc Real.log (T'.pl.N j) ^ Cd (T'.pl.P j).β ≤ Real.log (T'.pl.N j) ^ En (T'.pl.P j).β :=
        Real.rpow_le_rpow_of_exponent_le hL1 hCdEn
    _ = T'.gaugeL En j := hEn.symm
    _ ≤ T'.gaugeL Cn j / 2 := hhalf
    _ ≤ T'.gaugeL Cn j := by linarith

/-- The crude velocity bound `‖uL i u 0‖ ≤ N i ^ (-2 + 4 betaL i) gaugeL Cn i` for every parked
layer `1 ≤ i ≤ m`, given room for the shear and velocity constants in `Cd`. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_parkedCore
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hcensus : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 →
      Cr β' + (max 0 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
        Real.logb 4 (max 1 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ))) +
        (max 0 (NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
          Real.logb 4 (max 1 (6 * NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ))) + 4 ≤ Cd β') :
    ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc (T'.pl.tIn i) ts,
      ‖T'.pl.uL i u 0‖ ≤ T'.pl.N i ^ (-2 + 4 * T'.betaL i) * T'.gaugeL Cn i := by
  have hag : T.AgreesUpTo T' k := h.run.1
  have hSR := h.hyps.state.1
  have hmk : m ≤ k := h.hm
  obtain ⟨htk, _, htks, _, _⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  obtain ⟨-, -, _, -, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hSLall := pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
      NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hcar := h.carried ts ⟨h.ts_mem.1, le_rfl⟩
  have hsumN : ∀ β' : ℝ, 0 ≤ max 0 (NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
      Real.logb 4 (max 1 (6 * NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ)) :=
    fun β' ↦ add_nonneg (le_max_left _ _) (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  intro j hj1 hjm
  have hjk : j ≤ k := hjm.trans hmk
  have hjk1 : j ≤ k + 1 := by omega
  have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
  obtain ⟨hL4, hCr, hCdCn, _⟩ :=
    pdeR_row12_Ljets_s_pot_0_aux_roomGauge K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
        b T T' k βnext Λnext aPrevNext c t₁ ts m h j hj1 hjk1
  have hNj := hNpos j hj1 hjk1
  have he : Real.exp 1 ≤ T'.pl.N j := by
    calc Real.exp 1 ≤ Real.exp (Real.log (T'.pl.N j)) := Real.exp_le_exp.2 (by linarith)
      _ = T'.pl.N j := Real.exp_log hNj
  have hszj : T'.StageSizesAtRing K hK χ₀ hχ Cr j ts := hsz j hj1 hjm
  have hpdej : T'.StagePDEAtRing Cr j ts := hpde j hj1 hjm
  have htInj : T'.pl.tIn j ≤ T'.pl.t j := by
    change T'.pl.t (j - 1) ≤ T'.pl.t j
    rw [(hag.pl.times (j - 1) (by omega)).1, (hag.pl.times j hjk).1]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
  have htjk : T'.pl.t j ≤ T'.pl.t k := by
    rw [(hag.pl.times j hjk).1, htk]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp) hjk
  have htj : T'.pl.t j ≤ ts := htjk.trans htks
  have hσ := sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr j ts hj1 htInj htj hszj hpdej
  have hdist := (hcar.2.1 j hj1 hjk).dist
  have hSL : T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := hSLall j hj1 hjk1
  have hpay : 0 ≤ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ →
      CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ * Real.log (T'.pl.N j) ^
        CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        (6 * T'.gaugeL Cr j) ≤ T'.gaugeL Cn j := by
    intro hC
    have hroom := hcensus (T'.pl.P j).β hβ.1 hβ.2
    rw [max_eq_right hC] at hroom
    have he' : Cr (T'.pl.P j).β + (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ +
        Real.logb 4 (max 1 (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ))) + 2 ≤
          Cd (T'.pl.P j).β := by
      grind
    rw [hCr]
    exact (pdeR_row12_Ljets_s_pot_0_aux_pay6 hL4 he').trans hCdCn
  exact pdeR_row12_Ljets_s_pot_0_aux_siteCrude K hK χ₀ hχ Cr Cn T' j ts hj1 hβ he hszj htj hdist hSL
      hσ h.hyps.cn hpay

/-- The crude velocity bound for every layer `2 ≤ j ≤ k + 1` on the step, the child included. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_crudeSites
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
        (hvlip : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
          T'.IsKinOnRing (k + 1) ts R →
      (∀ u ∈ Icc (T.pl.t k) ts, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) ts, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))))
    (hcensus : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 →
      Cr β' + (max 0 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
              Real.logb 4 (max 1 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ))) +
        (max 0 (NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
              Real.logb 4 (max 1 (6 * NvlCRingOf g K hK Pr β' (Cr β') χ₀ hχ))) + 4 ≤ Cd β')
    (hmk : m = k) :
    ∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T'.pl.t k) ts,
      ‖T'.pl.uL j u 0‖ ≤ T'.pl.N j ^ (-2 + 4 * T'.betaL j) * T'.gaugeL Cn j := by
  obtain ⟨htk, _, htks, hts1, htIn⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  obtain ⟨-, -, _, -, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hSLall := pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
      NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hcar := h.carried ts ⟨h.ts_mem.1, le_rfl⟩
  have hsumC : ∀ β' : ℝ, 0 ≤ max 0 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ) +
      Real.logb 4 (max 1 (CshRingOf g K hK Pr β' (Cr β') χ₀ hχ)) :=
    fun β' ↦ add_nonneg (le_max_left _ _) (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  intro j hj2 hjk1 u hu
  have hj1 : 1 ≤ j := by omega
  have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
  obtain ⟨hL4, hCr, hCdCn, hG0⟩ :=
    pdeR_row12_Ljets_s_pot_0_aux_roomGauge K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
        b T T' k βnext Λnext aPrevNext c t₁ ts m h j hj1 hjk1
  have hNj := hNpos j hj1 hjk1
  have he : Real.exp 1 ≤ T'.pl.N j := by
    calc Real.exp 1 ≤ Real.exp (Real.log (T'.pl.N j)) := Real.exp_le_exp.2 (by linarith)
      _ = T'.pl.N j := Real.exp_log hNj
  have hN1 : 1 ≤ T'.pl.N j := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  rcases Nat.lt_or_ge j (k + 1) with hlt | hge
  · have hjm : j ≤ m := by omega
    obtain ⟨htInj, -, htjk⟩ :=
      pdeR_row4_interval_form_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
          Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h j hj1 (by omega)
    have hle : T'.pl.tIn j ≤ u := by rw [htInj]; exact htjk.trans (by rw [← htk]; exact hu.1)
    exact pdeR_row12_Ljets_s_pot_0_aux_parkedCore K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde hcensus j hj1 hjm u ⟨hle, hu.2⟩
  · have hj' : j = k + 1 := le_antisymm hjk1 hge
    subst hj'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, hkin, -⟩ := h.run
    have hR : ∃ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
        T'.IsKinOnRing (k + 1) ts R := by
      have hR1 : T'.RealisedAtRing K χ₀ (k + 1) t₁ := hreal (k + 1) (by omega) le_rfl
      have hτ : T'.pl.tIn (k + 1) ≤ t₁ := by rw [htIn, ← htk]; exact htks.trans hts1
      rcases eq_or_lt_of_le (show T'.pl.tIn (k + 1) ≤
          ts by rw [htIn, ← htk]; exact htks) with heq | hlt
      · obtain ⟨R, hR, -⟩ := realisedAtRing_at_tIn K hK χ₀ T' (k + 1) t₁ hτ hR1
        rw [← heq]; exact ⟨R, hR⟩
      · have hreg : ∀ u' ∈ Icc (T'.pl.tIn (k + 1)) t₁,
            DifferentiableWithinAt ℝ (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) t₁) u' :=
          fun u' hu' ↦ ((hkin.nodes_C1 (k + 1) le_rfl).differentiableOn one_ne_zero) u' hu'
        obtain ⟨R, hR, -⟩ := realisedAtRing_restrict K χ₀ T' (k + 1) t₁ ts
            ⟨hlt.le, hts1⟩ hlt hreg hR1
        exact ⟨R, hR⟩
    have hnodeRel : ∀ u ∈ Icc (T.pl.t k) ts,
        ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
          T'.gaugeL Cn (k + 1) :=
      fun u hu ↦ hcar.2.2.1 u ⟨by rw [htIn]; exact hu.1, hu.2⟩
    have hSL : T'.gaugeL Cn (k + 1) ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4) :=
      hSLall (k + 1) (by omega) le_rfl
    have hCn : T'.gaugeL Cn (k + 1) = Real.log (T'.pl.N (k + 1)) ^ Cn (T'.pl.P (k + 1)).β :=
      pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega)
    have hPn : 1 ≤ T'.gaugeL Cn (k + 1) := by
      rw [hCn]
      refine Real.one_le_rpow (by linarith) ?_
      have h1 := h.hyps.cg _ hβ.1 hβ.2
      have h2 := h.hyps.cn (T'.pl.P (k + 1)).β
      have : (0 : ℝ) < 8 / (T'.pl.P (k + 1)).β := by have := hβ.1; positivity
      linarith
    have hthr : 24 * (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
        Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
          (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
        T'.gaugeL Cr (k + 1) ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4) := by
      set C : ℝ := NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ
      rcases lt_or_ge C 0 with hneg | hC
      · have hL0 : 0 < Real.log (T'.pl.N (k + 1)) ^ C := Real.rpow_pos_of_pos (by linarith) _
        have hGr : 0 ≤ T'.gaugeL Cr (k + 1) := by rw [hCr]; exact Real.rpow_nonneg (by linarith) _
        have : 24 * (C * Real.log (T'.pl.N (k + 1)) ^ C) * T'.gaugeL Cr (k + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg hneg.le hL0.le)) hGr
        exact this.trans (Real.rpow_nonneg hNj.le _)
      · have hroom := hcensus (T'.pl.P (k + 1)).β hβ.1 hβ.2
        rw [max_eq_right hC] at hroom
        have he' : Cr (T'.pl.P (k + 1)).β + (C + Real.logb 4 (max 1 (6 * C))) + 1 ≤
            Cd (T'.pl.P (k + 1)).β := by
          grind
        rw [hCr]
        exact ((pdeR_row12_Ljets_s_pot_0_aux_pay24 hC hL4 he').trans hCdCn).trans hSL
    have hgrow := pdeR_row12_Ljets_s_pr_2_aux_growSite (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ)
        (T := T) (T' := T') (k := k) (ts := ts)
      (Cr := Cr) (Cn := Cn) (hvlip := hvlip) (hR := hR) (hnodeRel := hnodeRel) (hSL := hSL)
        (hPn := hPn) (hN := hN1) (hβ := hβ) (hthr := hthr)
    have hu' : u ∈ Icc (T.pl.t k) ts := ⟨by rw [← htk]; exact hu.1, hu.2⟩
    refine (hgrow u hu').trans (mul_le_mul_of_nonneg_right ?_ hG0)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by
      change -2 + 13 / 4 * (T'.pl.P (k + 1)).β ≤ -2 + 4 * (T'.pl.P (k + 1)).β
      linarith [hβ.1])

/-- Velocity part (iv) of row 12: the crude velocity bound for every layer `2 ≤ j ≤ k + 1` on the
step. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_A12iv
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hCdRoom : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → censusRoom g K hK Pr χ₀ hχ Cr β' ≤ Cd β')
    (hvlip : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
      T'.IsKinOnRing (k + 1) ts R →
      (∀ u ∈ Icc (T.pl.t k) ts, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) ts, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))))
    (hmk2 : m = k) :
    ∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T'.pl.t k) ts,
      ‖T'.pl.uL j u 0‖ ≤ T'.pl.N j ^ (-2 + 4 * T'.betaL j) * T'.gaugeL Cn j := by
  exact pdeR_row12_Ljets_s_pot_0_aux_crudeSites K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde hvlip
    (fun β' h1 h2 ↦ by simpa only [censusRoom] using hCdRoom β' h1 h2) hmk2

/-- The crude velocity bound for the parked layers when the census room is below `Cd`. -/
private theorem pdeR_row12_Ljets_s_pot_0_aux_parkedSites
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hCdRoom : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → censusRoom g K hK Pr χ₀ hχ Cr β' ≤ Cd β') :
    ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc (T'.pl.tIn i) ts,
      ‖T'.pl.uL i u 0‖ ≤ T'.pl.N i ^ (-2 + 4 * T'.betaL i) * T'.gaugeL Cn i :=
  pdeR_row12_Ljets_s_pot_0_aux_parkedCore K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
    b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde
    (fun β' h1 h2 ↦ by simpa only [censusRoom] using hCdRoom β' h1 h2)

/-- The older layers move slowly at the centre: `‖uL i u 0‖ ≤ 1` for `i ≤ m` on the life of layer
`m + 1`. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_hsite
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hCdRoom : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → censusRoom g K hK Pr χ₀ hχ Cr β' ≤ Cd β') :
    ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.pl.uL i u 0‖ ≤ 1 := by
  intro i hi him u hu
  have hmk : m + 1 ≤ k + 1 := Nat.succ_le_succ h.hm
  have hord :=
    (pdeR_row4_interval_form_s_cyl_6_aux_schedAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    (m + 1) (by omega) hmk).2.2.1 i (by omega)
  have hP := pdeR_row12_Ljets_s_pot_0_aux_parkedSites K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    hsz hpde hCdRoom i hi him u ⟨hord.trans hu.1, hu.2⟩
  refine hP.trans ?_
  have hSL := pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
      NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h i hi (by omega)
  obtain ⟨-, -, h4, -, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hN : 0 < T'.pl.N i := hNpos i hi (by omega)
  have hN1 : 1 ≤ T'.pl.N i := by
    have hl : 0 ≤ Real.log (T'.pl.N i) := by linarith [h4 i hi (by omega)]
    rwa [Real.log_nonneg_iff hN] at hl
  have hβ := (T'.pl.P i).β_le
  have hβ0 := (T'.pl.P i).β_pos
  have hb : T'.betaL i = (T'.pl.P i).β := rfl
  have hA : 0 ≤ T'.pl.N i ^ (-2 + 4 * T'.betaL i) := Real.rpow_nonneg hN.le _
  calc T'.pl.N i ^ (-2 + 4 * T'.betaL i) * T'.gaugeL Cn i
      ≤ T'.pl.N i ^ (-2 + 4 * T'.betaL i) * T'.pl.N i ^ ((T'.pl.P i).β / 4) :=
        mul_le_mul_of_nonneg_left hSL hA
    _ = T'.pl.N i ^ (-2 + 4 * T'.betaL i + (T'.pl.P i).β / 4) := by rw [← Real.rpow_add hN]
    _ ≤ T'.pl.N i ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hb]; linarith)
    _ = 1 := Real.rpow_zero _

/-- A `C^∞` function of time and space restricts to a `C^∞` function of space at a fixed time. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_slice {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (F : ℝ → R2 → X)
    (D : Set (ℝ × R2)) (hF : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ F p.1 p.2) D) (u : ℝ)
    (a : R2) (A : Set R2)
    (hA : ∀ y ∈ A, (u, a + y) ∈ D) : ContDiffOn ℝ ∞ (fun y ↦ F u (a + y)) A := by
  have hf : ContDiffOn ℝ ∞ (fun y : R2 ↦ ((u, a + y) : ℝ × R2)) A :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  exact hF.comp hf (fun y hy ↦ hA y hy)

/-- Along a regular run the swirl `Th u` of a node background is `C^∞` in space. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_sliceTh {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (t₁ : ℝ)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (s u : ℝ) (hu : u ∈ Icc (T'.pl.tIn m) s)
    (hs : s ≤ t₁) :
    ContDiff ℝ ∞ ((T'.nbg m s).Th u) := by
  obtain ⟨-, hThx, -, -, -, -, -⟩ := pdeR_row12_Ljets_s_nr_2_aux_nbg_on_era T' m s u hu
  have hut : u ≤ t₁ := hu.2.trans hs
  have hGB : ContDiff ℝ ∞ (fun y ↦ T'.GamBarS u y) := by
    change ContDiff ℝ ∞ (fun y ↦ T'.GamBar (T'.xc u + y))
    exact hreg.gamBar.comp (contDiff_const.add contDiff_id)
  have hθ : ∀ i ∈ Finset.range m, ContDiff ℝ ∞ (fun y ↦ T'.pl.θL i u y) := by
    intro i hi
    have him : i ≤ k + 1 := (Finset.mem_range.1 hi).le.trans hm
    have hti : T'.pl.tIn i ≤ u := (hreg.tIn_mono i m (Finset.mem_range.1 hi).le hm).trans hu.1
    rw [← contDiffOn_univ]
    have h := pdeR_row12_Ljets_s_pr_1_aux_slice (fun t y ↦ T'.pl.θL i t y) _
        (hreg.thL i him) u 0 univ
      (fun y _ ↦ Set.mk_mem_prod ⟨hti, hut⟩ (mem_univ _))
    simpa using h
  have hG : ContDiff ℝ ∞ (fun y ↦ T'.GamFlat m u y) := by
    change ContDiff ℝ ∞ (fun y ↦ T'.GamBarS u y + ∑ i ∈ Finset.range m, T'.pl.θL i u y)
    exact hGB.add (ContDiff.sum hθ)
  have heq : (T'.nbg m s).Th u = fun x ↦ T'.GamFlat m u (T'.nodeRel m u + x) := funext (hThx)
  rw [heq]
  exact hG.comp (contDiff_const.add contDiff_id)

/-- Along a regular run the vorticity `Om u` of a node background is `C^∞` in space. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_sliceOm {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (t₁ : ℝ)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (s u : ℝ) (hu : u ∈ Icc (T'.pl.tIn m) s)
    (hs : s ≤ t₁) :
    ContDiff ℝ ∞ ((T'.nbg m s).Om u) := by
  obtain ⟨-, -, hOmx, -, -, -, -⟩ := pdeR_row12_Ljets_s_nr_2_aux_nbg_on_era T' m s u hu
  have ht0 : 0 ≤ u := (hreg.tIn_nonneg m hm).trans hu.1
  have hut : u ≤ t₁ := hu.2.trans hs
  have hst : ContDiff ℝ ∞ (fun y ↦ T'.omStS u y) := by
    change ContDiff ℝ ∞ (fun y ↦ T'.omSt u (T'.xc u + y))
    rw [← contDiffOn_univ]
    exact pdeR_row12_Ljets_s_pr_1_aux_slice (fun t y ↦ T'.omSt t y) _ hreg.omSt u (T'.xc u) univ
      (fun y _ ↦ Set.mk_mem_prod ⟨ht0, hut⟩ (mem_univ _))
  have hω : ∀ i ∈ Finset.range m, ContDiff ℝ ∞ (fun y ↦ T'.pl.omL i u y) := by
    intro i hi
    have him : i ≤ k + 1 := (Finset.mem_range.1 hi).le.trans hm
    have hti : T'.pl.tIn i ≤ u := (hreg.tIn_mono i m (Finset.mem_range.1 hi).le hm).trans hu.1
    rw [← contDiffOn_univ]
    have h := pdeR_row12_Ljets_s_pr_1_aux_slice (fun t y ↦ T'.pl.omL i t y) _
        (hreg.omL i him) u 0 univ
      (fun y _ ↦ Set.mk_mem_prod ⟨hti, hut⟩ (mem_univ _))
    simpa using h
  have hW : ContDiff ℝ ∞ (fun y ↦ T'.Wlt m u y) := by
    change ContDiff ℝ ∞ (fun y ↦ T'.omStS u y + ∑ i ∈ Finset.range m, T'.pl.omL i u y)
    exact hst.add (ContDiff.sum hω)
  have heq : (T'.nbg m s).Om u = fun x ↦ T'.Wlt m u (T'.nodeRel m u + x) := funext (hOmx)
  rw [heq]
  exact hW.comp (contDiff_const.add contDiff_id)

/-- Along a regular run each component of the velocity `U u` of a node background is `C^∞` on its
half-plane. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_sliceU {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (t₁ : ℝ)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (s u : ℝ) (hu : u ∈ Icc (T'.pl.tIn m) s)
    (hs : s ≤ t₁) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg m s).U u x i) (Layer.halfPlaneN g ((T'.nbg m s).xc u)) := by
  obtain ⟨hxcn, -, -, hUx, -, -, -⟩ := pdeR_row12_Ljets_s_nr_2_aux_nbg_on_era T' m s u hu
  have ht0 : 0 ≤ u := (hreg.tIn_nonneg m hm).trans hu.1
  have hut : u ≤ t₁ := hu.2.trans hs
  have hst : ContDiffOn ℝ ∞ (fun y ↦ T'.vStS u y) (Layer.halfPlaneN g (T'.xc u)) := by
    change ContDiffOn ℝ ∞ (fun y ↦ T'.vSt u (T'.xc u + y)) _
    refine pdeR_row12_Ljets_s_pr_1_aux_slice (fun t y ↦ T'.vSt t y) _ hreg.vSt u (T'.xc u) _
        (fun y hy ↦ ⟨⟨ht0, hut⟩, ?_⟩)
    simpa [Layer.halfPlaneN, RingGeom.radN] using hy
  have hul : ∀ j ∈ Finset.range m,
      ContDiffOn ℝ ∞ (fun y ↦ T'.pl.uL j u y) (Layer.halfPlaneN g (T'.xc u)) := by
    intro j hj
    have hjm : j ≤ k + 1 := (Finset.mem_range.1 hj).le.trans hm
    have htj : T'.pl.tIn j ≤ u := (hreg.tIn_mono j m (Finset.mem_range.1 hj).le hm).trans hu.1
    have h := pdeR_row12_Ljets_s_pr_1_aux_slice (fun t y ↦ T'.pl.uL j t y) _ (hreg.uL j hjm) u 0
        (Layer.halfPlaneN g (T'.xc u))
      (fun y hy ↦ ⟨⟨htj, hut⟩, by simpa using hy⟩)
    simpa using h
  have hV : ContDiffOn ℝ ∞ (fun y ↦ T'.Vlt m u y) (Layer.halfPlaneN g (T'.xc u)) := by
    change ContDiffOn ℝ ∞ (fun y ↦ T'.vStS u y + ∑ j ∈ Finset.range m, T'.pl.uL j u y) _
    exact hst.add (ContDiffOn.sum hul)
  have hmaps : MapsTo (fun x : R2 ↦ T'.nodeRel m u + x) (Layer.halfPlaneN g ((T'.nbg m s).xc u))
      (Layer.halfPlaneN g (T'.xc u)) := by
    intro x hx
    rw [hxcn] at hx
    have e : T'.xc u + (T'.nodeRel m u + x) = T'.node m u + x := by unfold TowerData.nodeRel; abel
    change 0 < g.radN (T'.xc u) (T'.nodeRel m u + x)
    unfold RingGeom.radN; rw [e]; exact hx
  have hVt : ContDiffOn ℝ ∞ (fun x ↦ T'.Vlt m u (T'.nodeRel m u + x))
      (Layer.halfPlaneN g ((T'.nbg m s).xc u)) :=
    hV.comp (contDiffOn_const.add contDiffOn_id) hmaps
  have hVi := (contDiffOn_euclidean.1 hVt) i
  have heq : (fun x ↦ (T'.nbg m s).U u x i) =
      fun x ↦ T'.Vlt m u (T'.nodeRel m u + x) i -
        (derivWithin (T'.node m) (Icc (T'.pl.tIn m) s) u) i := by
    cas
  rw [heq]
  exact hVi.sub contDiffOn_const

/-- If `log N 1 ≥ 4` and the frequencies grow at least quadratically, then `log N j ≥ j + 3`. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_logCount (N : ℕ → ℝ) (k : ℕ)
    (hpos : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < N j)
    (h4 : 4 ≤ Real.log (N 1)) (hgrow : ∀ j, 1 ≤ j → j ≤ k → N j ^ 2 ≤ N (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → (j : ℝ) + 3 ≤ Real.log (N j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos'
    · subst h0; norm_num; linarith
    · have h1 := ih hpos' (by omega)
      have h2 : Real.log (N n ^ 2) ≤ Real.log (N (n + 1)) :=
        Real.log_le_log (pow_pos (hpos n hpos' (by omega)) 2) (hgrow n hpos' (by omega))
      rw [Real.log_pow] at h2
      push_cast at h1 h2 ⊢
      linarith

/-- The velocity of layer `m + 1` in the centre frame is small at the centre:
`|Vtil (m + 1) u 0 i| ≤ gaugeL Cr (m + 1) + 2 log (N (m + 1))²`. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_frameSpeed28
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hxc : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ min (b.ell0 / 4) (g.r₀ / 2))
    (hOm : ∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (κc * T'.pl.base.A0))
    (hsite : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.pl.uL i u 0‖ ≤ 1)
    (hlogm : (m : ℝ) + 1 ≤ Real.log (T'.pl.N (m + 1))) :
    ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ∀ i : Fin 2,
      |T'.Vtil (m + 1) u 0 i| ≤ T'.gaugeL Cr (m + 1) + 2 * Real.log (T'.pl.N (m + 1)) ^ 2 := by
  intro u hu i
  have hmk : m ≤ k := h.hm
  have hag := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have htm : T'.pl.t m = T.pl.t m := (hsc m hmk).1
  have hmonoT : ∀ a b', a ≤ b' → b' ≤ k → T.pl.t a ≤ T.pl.t b' := fun a b' hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have hu0 : 0 ≤ u := by
    have h1 : T'.pl.tIn (m + 1) = T.pl.t m := by
      change T'.pl.t (m + 1 - 1) = _; rw [Nat.add_sub_cancel, htm]
    have h2 := hmonoT 0 m (Nat.zero_le _) hmk
    rw [hSR.t_zero] at h2
    linarith [hu.1]
  have huI : u ∈ Icc 0 ts := ⟨hu0, hu.2⟩
  have hxcDot : ‖T'.xcDot u‖ ≤ 1 := h.norm_xcDot_le_one u huI
  have hbase : ‖T'.pl.uL 0 u 0‖ ≤ 13.2 := by
    have hb := pdeR_row12_Ljets_s_ba_2_aux_baseSiteCrude Cn b T' h.baseRun u hu0 (hxc u huI)
    obtain ⟨-, -, -, hN0pos⟩ :=
      pdeR_row12_Ljets_s_ba_2_aux_baseSiteForm Cn b T' h.baseRun u hu0 (hxc u huI)
    have hN0 := h.baseRun.N0_ge
    have hO := hOm u huI
    refine hb.trans ?_
    rw [div_le_iff₀ hN0pos]
    nlinarith
  have hrunSteer : T'.SteerAlongRun η t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvSt0 : T'.vStS u 0 = 0 := by
    unfold TowerData.vStS
    rw [add_zero, (hrunSteer.2 u ⟨hu0, hu.2.trans h.ts_mem.2⟩).1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hrunSteer.1 T'.xc T'.pl.ψ u
        ((hxc u huI).trans (min_le_right _ _))).2.1
  have hsum : ‖∑ j ∈ Finset.range (m + 1), T'.pl.uL j u 0‖ ≤ 13.2 + m := by
    rw [Finset.sum_range_succ']
    refine (norm_add_le _ _).trans ?_
    have hS : ‖∑ j ∈ Finset.range m, T'.pl.uL (j + 1) u 0‖ ≤ m := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ j ∈ Finset.range m, ‖T'.pl.uL (j + 1) u 0‖ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hsite (j + 1) (by omega) (by simp at hj; omega) u hu
      simpa using this
    linarith
  have hcomp : |T'.Vtil (m + 1) u 0 i| ≤ ‖T'.Vtil (m + 1) u 0‖ := by
    have h := PiLp.norm_apply_le (T'.Vtil (m + 1) u 0) i; rwa [Real.norm_eq_abs] at h
  have hVtil : ‖T'.Vtil (m + 1) u 0‖ ≤ 13.2 + m + 1 := by
    unfold TowerData.Vtil TowerData.Vlt
    rw [hvSt0, zero_add]
    exact (norm_sub_le _ _).trans (add_le_add hsum hxcDot)
  have hlogm1 := h.logN4 (m + 1) (by omega) (by omega)
  have hG1 : 1 ≤ T'.gaugeL Cr (m + 1) := by
    have hNP : (T'.pl.P (m + 1)).N = T'.pl.N (m + 1) := by simp [Tower.TowerData.N]
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    rw [hNP]
    refine Real.one_le_rpow (by linarith) ?_
    have := h.hyps.cg (T'.pl.P (m + 1)).β (T'.pl.P (m + 1)).β_pos (T'.pl.P (m + 1)).β_le
    have : 0 < 8 / (T'.pl.P (m + 1)).β := div_pos (by norm_num) (T'.pl.P (m + 1)).β_pos
    linarith
  refine hcomp.trans (hVtil.trans ?_)
  have hL0 : 0 ≤ Real.log (T'.pl.N (m + 1)) := by linarith
  have hLL : Real.log (T'.pl.N (m + 1)) * 4 ≤
      Real.log (T'.pl.N (m + 1)) * Real.log (T'.pl.N (m + 1)) :=
    mul_le_mul_of_nonneg_left hlogm1 hL0
  nlinarith [hlogm, hlogm1, hG1, hLL]

/-- Jet part of row 12: on the life of layer `m + 1`, the `n`-th derivatives at the centre of its
swirl, vorticity and frame velocity are at most `2^n gaugeL Cr (m + 1) ^ (n + 1)`, and the frame
velocity itself is at most `gaugeL Cr (m + 1) + 2 log (N (m + 1))²`. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_A9
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar
    Cr Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow)
    (hA1 : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (m + 1) ts)
    (hreg : T'.RunRegular k t₁)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hsite : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.pl.uL i u 0‖ ≤ 1) :
    ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ∀ n ≤ (T'.pl.P (m + 1)).M,
      ‖iteratedFDeriv ℝ n (T'.GamFlat (m + 1) u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr (m + 1) ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T'.Wlt (m + 1) u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr (m + 1) ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T'.Vtil (m + 1) u x i) 0‖ ≤
        2 ^ n * T'.gaugeL Cr (m + 1) ^ (n + 1)) ∧
      (∀ i : Fin 2, |T'.Vtil (m + 1) u 0 i| ≤ T'.gaugeL Cr (m + 1) +
        2 * Real.log (T'.pl.N (m + 1)) ^ 2) := by
  intro u hu n hn
  obtain ⟨-, -, -, hβ0, hβ1, htIn0, -, hL, -, -, -, -, -, hmk, -, -, -, hdist,
      -, hSLm, hxc4, -, -, -⟩ := id hA1
  obtain ⟨-, -, -, hts1, -⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  obtain ⟨hC1, -, -⟩ := hrows T' Cn k (m + 1) ts hA1
  have hnk : n ≤ (T'.pl.P (m + 1)).m0 + 2 + ((T'.pl.P (m + 1)).M + 1) *
      (2 * (T'.pl.P (m + 1)).M + 2) := by
    nlinarith
  obtain ⟨hU, hTh, hOm⟩ := hC1 u hu n hnk
  have hgP : T'.gaugeL Cr (m + 1) = Real.log (T'.pl.N (m + 1)) ^ Cr (T'.pl.P (m + 1)).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr (m + 1) (by omega)
  rw [← hgP] at hU hTh hOm
  have hlog2 : 2 ≤ Real.log (T'.pl.N (m + 1)) := hL.1
  have hG0 : 0 ≤ T'.gaugeL Cr (m + 1) := by cas
  have hGn : 0 ≤ T'.gaugeL Cr (m + 1) ^ (n + 1) := pow_nonneg hG0 _
  have he : Real.exp 1 ≤ T'.pl.N (m + 1) := by
    have hN : 0 < T'.pl.N (m + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (m + 1)
    have : Real.exp 2 ≤ T'.pl.N (m + 1) := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) hN, Real.log_exp]; exact hlog2
    exact (Real.exp_le_exp.2 (by norm_num)).trans this
  have hu0 : u ∈ Icc 0 ts := ⟨htIn0.trans hu.1, hu.2⟩
  have hxS := pdeR_row12_Ljets_s_cyl_8_aux_siteInBall T' Cn (m + 1) ts u hu he
      ⟨hβ0, hβ1⟩ (hdist u hu)
    (hSLm (m + 1) (by omega) le_rfl) (hxc4 u hu0)
  have hSo : IsOpen (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (m + 1) ts).xc u)) :=
    pdeR_row12_Ljets_s_cyl_8_aux_siteSet_open g _
  obtain ⟨-, -, -, -, hThf, hOmf, -⟩ := pdeR_row12_Ljets_s_nr_2_aux_nbg_on_era T' (m + 1) ts u hu
  have hmk' : m + 1 ≤ k + 1 := hmk
  have hThs : ContDiffOn ℝ n ((T'.nbg (m + 1) ts).Th u) (Metric.ball (0 : R2) 2) :=
    ((pdeR_row12_Ljets_s_pr_1_aux_sliceTh T' k t₁ hreg (m + 1) hmk' ts u hu hts1).of_le
      (by exact_mod_cast le_top)).contDiffOn
  have hOms : ContDiffOn ℝ n ((T'.nbg (m + 1) ts).Om u) (Metric.ball (0 : R2) 2 ∩
      Layer.halfPlaneN g ((T'.nbg (m + 1) ts).xc u)) :=
    ((pdeR_row12_Ljets_s_pr_1_aux_sliceOm T' k t₁ hreg (m + 1) hmk' ts u hu hts1).of_le
      (by exact_mod_cast le_top)).contDiffOn
  have hUs : ∀ i : Fin 2, ContDiffOn ℝ n (fun x ↦ (T'.nbg (m + 1) ts).U u x i)
      (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (m + 1) ts).xc u)) := fun i ↦
    ((pdeR_row12_Ljets_s_pr_1_aux_sliceU T' k t₁ hreg (m + 1) hmk' ts u hu hts1 i).of_le
      (by exact_mod_cast le_top)).mono
      Set.inter_subset_right
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb := pdeR_row12_Ljets_s_pr_1_aux_bridge_translate Metric.isOpen_ball n hThs hGn hTh
        (-T'.nodeRel (m + 1) u) hxS.1
    rwa [hThf] at hb
  · have hb := pdeR_row12_Ljets_s_pr_1_aux_bridge_translate hSo n hOms hGn hOm
        (-T'.nodeRel (m + 1) u) hxS
    rwa [hOmf] at hb
  · intro hn1 i
    obtain ⟨-, hjet, -⟩ := pdeR_row12_Ljets_s_pr_2_aux_frame T' (m + 1) ts u hu
    rw [hjet i n hn1]
    exact pdeR_row12_Ljets_s_pr_1_aux_bridge_local hSo n (hUs i) hGn (hU i)
        (-T'.nodeRel (m + 1) u) hxS
  · have hOm0 := pdeR_row4_interval_form_s_cyl_6_aux_Om0all K hK χ₀ hχ η NStar Cr Cd Cn Cε En
        EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    obtain ⟨-, -, h4, -, hNpos⟩ :=
      pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
          Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    have hgrow := pdeR_row4_interval_form_s_cyl_6_aux_grow K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
        NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    have hlogm : (m : ℝ) + 1 ≤ Real.log (T'.pl.N (m + 1)) := by
      have := pdeR_row12_Ljets_s_pr_1_aux_logCount T'.pl.N k hNpos (h4 1 le_rfl (by omega)) hgrow
          (m + 1) (by omega) hmk'
      push_cast at this; linarith
    have hOm' : ∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (κc * T'.pl.base.A0) :=
      fun u hu ↦ by
        simpa only [show (33 / 10 : ℝ) = 3.3 by norm_num] using hOm0 u hu
    have hxc := pdeR_row12_Ljets_s_pr_1_aux_coreWin28 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
        NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hcoreCn
    exact pdeR_row12_Ljets_s_pr_1_aux_frameSpeed28 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
      hxc hOm' hsite hlogm u hu

/-- Absorbs the velocity constant into the gauge: `max C 0 · L ^ max C 0 ≤ L ^ E` under the room
condition on `E`. -/
private theorem pdeR_row12_Ljets_s_nr_2_aux_roomCL (L Crb Csh C E : ℝ) (hL : 4 ≤ L) (hCr : 0 ≤ Crb)
    (hE : Crb + (max 0 Csh + Real.logb 4 (max 1 Csh)) +
      (max 0 C + Real.logb 4 (max 1 (6 * C))) + 4 ≤ E) :
    max C 0 * L ^ max C 0 ≤ L ^ E := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsh : 0 ≤ max 0 Csh + Real.logb 4 (max 1 Csh) :=
    add_nonneg (le_max_left _ _) (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  have hlb : 0 ≤ Real.logb 4 (max 1 (6 * C)) := Real.logb_nonneg (by norm_num) (le_max_left _ _)
  have hE' : max C 0 + Real.logb 4 (max 1 (6 * C)) ≤ E := by grind
  have h1 : L ^ (max C 0 + Real.logb 4 (max 1 (6 * C))) ≤ L ^ E :=
    Real.rpow_le_rpow_of_exponent_le hL1 hE'
  rw [Real.rpow_add hL0] at h1
  have h2 : max 1 (6 * C) ≤ L ^ Real.logb 4 (max 1 (6 * C)) := by
    have hx : 0 < max 1 (6 * C) := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc max 1 (6 * C) = (4 : ℝ) ^
          Real.logb 4 (max 1 (6 * C)) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ L ^ Real.logb 4 (max 1 (6 * C)) := Real.rpow_le_rpow (by norm_num) hL hlb
  have h3 : max C 0 ≤ max 1 (6 * C) := by grind
  have hp0 : 0 ≤ L ^ max C 0 := Real.rpow_nonneg hL0.le _
  calc max C 0 * L ^ max C 0 ≤ L ^ Real.logb 4 (max 1 (6 * C)) * L ^ max C 0 :=
        mul_le_mul_of_nonneg_right (h3.trans h2) hp0
    _ = L ^ max C 0 * L ^ Real.logb 4 (max 1 (6 * C)) := mul_comm _ _
    _ ≤ L ^ E := h1

/-- Velocity part (iii) of row 12: the velocity of layer 1 at the centre is at most
`6 N 1 ^ (betaL 1 / 2) gaugeL (2 En + 2) 1 · N 1 ^ (-2 + 3 betaL 1 / 2)` on the step. -/
private theorem pdeR_row12_Ljets_s_nr_2_aux_A12iii
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hnode : ∀ j, 1 ≤ j → j ≤ m → T'.Lnode En j (T'.pl.tIn j) ts)
    (hCdRoom : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → censusRoom g K hK Pr χ₀ hχ Cr β' ≤ Cd β')
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hmk2 : m = k) :
    ∀ u ∈ Icc (T'.pl.t k) ts,
      ‖T'.pl.uL 1 u 0‖ ≤ 6 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 2) 1) *
        T'.pl.N 1 ^ (-2 + 3 / 2 * T'.betaL 1) := by
  classical
  have hk : 1 ≤ k := h.hyps.hk
  have hk1 : 1 ≤ m := by omega
  have hag : T.AgreesUpTo T' k := h.run.1
  obtain ⟨htkk, ht0k, htks, -, -⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  obtain ⟨htIn2, ht10, ht1k⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 2 (by norm_num) (by omega)
  have e21 : (2 : ℕ) - 1 = 1 := rfl
  rw [e21] at htIn2 ht10 ht1k
  have ht1' : T'.pl.t 1 = T.pl.t 1 := (hag.pl.times 1 hk).1
  have htIn1 : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; exact h.baseRun.t_zero
  obtain ⟨hPeq, hNeq, hlog4, -, hNposAll⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hNm : T'.pl.N 1 = (T'.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hβL : T'.betaL 1 = (T'.pl.P 1).β := rfl
  have hβpos : 0 < (T'.pl.P 1).β := (T'.pl.P 1).β_pos
  have hβle : (T'.pl.P 1).β ≤ 1 / 80 := (T'.pl.P 1).β_le
  have hN0 : 0 < T'.pl.N 1 := hNposAll 1 le_rfl (by omega)
  have hL4 : 4 ≤ Real.log (T'.pl.N 1) := hlog4 1 le_rfl (by omega)
  have hL1 : 1 ≤ Real.log (T'.pl.N 1) := by linarith
  have hN1 : 1 ≤ T'.pl.N 1 := by
    have hNe : Real.exp 1 ≤ T'.pl.N 1 := by rw [← Real.exp_log hN0]; exact Real.exp_le_exp.mpr hL1
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  obtain ⟨hCrCd, hCdEn⟩ := h.hyps.cd (T'.pl.P 1).β hβpos hβle
  have hCr0 : 0 ≤ Cr (T'.pl.P 1).β := by
    have h1 := h.hyps.cg (T'.pl.P 1).β hβpos hβle
    have : (0 : ℝ) < 8 / (T'.pl.P 1).β := by positivity
    linarith
  have hgauge : ∀ X : ℝ → ℝ, T'.gaugeL X 1 = Real.log (T'.pl.N 1) ^ X (T'.pl.P 1).β := fun X ↦ by
    rfl
  have hGr1 : 1 ≤ T'.gaugeL Cr 1 := by rw [hgauge]; exact Real.one_le_rpow hL1 hCr0
  have hCrEn : T'.gaugeL Cr 1 ≤ T'.gaugeL En 1 := by
    rw [hgauge, hgauge]; exact Real.rpow_le_rpow_of_exponent_le hL1 (hCrCd.trans hCdEn)
  have hCn : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ (T'.betaL 1 / 4) :=
    pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 1 le_rfl (by omega)
  have hNS : NStar (T'.pl.P 1).β ≤ T'.pl.N 1 := by
    rw [hPeq 1 hk, hNeq 1 le_rfl hk]; exact h.hyps.thr 1 le_rfl hk
  have hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ ≤ (T'.pl.P 1).N := by
    grind
  have hp1 : T'.StagePDEAtRing Cr 1 ts := hpde 1 le_rfl hk1
  have hs1 : T'.StageSizesAtRing K hK χ₀ hχ Cr 1 ts := hsz 1 le_rfl hk1
  have hσ6 : T'.pl.sigmaFlat 1 ≤ 6 * T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL Cr 1 := by
    have hσ := sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr 1 ts le_rfl (by rw [htIn1, ht1']; exact ht10)
      (by rw [ht1']; exact ht1k.trans (htkk ▸ htks)) hs1 hp1
    rw [mul_assoc]; exact hσ
  obtain ⟨R₀, hKin₀, hAmp, Kc', hRec, -, ε, -, hDress⟩ := hp1
  obtain ⟨Rs, hKins, tv, -, -, hOmId, -, -, huL, -⟩ := hs1
  have e10 : (1 : ℕ) - 1 = 0 := rfl
  rw [e10] at hRec huL hOmId
  have hκ : 0 < κc := h.hyps.kpos
  have hcong := layerR_congr_of_isKinOnRing K T' 1 ts (T'.pl.N 0) χ₀ Rs R₀ hKins hKin₀
  have hCg0 : max (Cr (T'.pl.P 1).β) 0 = Cr (T'.pl.P 1).β := max_eq_left hCr0
  have hGL : T'.gaugeL Cr 1 = (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0) := by rw [hCg0]; rfl
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T'.pl.P 1).β (max (Cr (T'.pl.P 1).β) 0)
      (le_max_right (Cr (T'.pl.P 1).β) 0) χ₀ hχ))
  have hS := hspec (T'.pl.P 1) rfl hthr' R₀ Kc' (T'.pl.N 0)
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R₀ Kc' _ (le_max_left _ 0) hRec) hAmp
  have hCL0 : 0 ≤ (max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 *
      Real.log (T'.pl.N 1) ^ max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  have hCC : NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.P 1).N ^
      NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ ≤
      (max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 * Real.log (T'.pl.N 1) ^
        max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0) := by
    rw [← hNm]
    rcases le_or_gt (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 with hc | hc
    · rw [max_eq_right hc]
      have : NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
          NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg (by linarith) _)
      exact this.trans (mul_nonneg le_rfl (Real.rpow_nonneg (by linarith) _))
    · rw [max_eq_left hc.le]
  have hCL : (max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 *
      Real.log (T'.pl.N 1) ^ max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0) ≤
      T'.gaugeL En 1 := by
    rw [hgauge]
    have hroom := (hCdRoom (T'.pl.P 1).β hβpos hβle).trans hCdEn
    unfold censusRoom at hroom
    exact pdeR_row12_Ljets_s_nr_2_aux_roomCL (Real.log (T'.pl.N 1)) (Cr (T'.pl.P 1).β) _
        (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ)
        (En (T'.pl.P 1).β) hL4 hCr0 hroom
  have hmem : ∀ u ∈ Icc (T.pl.t k) ts, u ∈ Icc (T'.pl.tIn 1) ts ∧ T'.pl.t 1 ≤ u ∧
      T'.pl.tIn 2 ≤ u := fun u hu ↦
    ⟨⟨by rw [htIn1]; exact ht0k.trans (htkk ▸ hu.1), hu.2⟩, by rw [ht1']; exact ht1k.trans hu.1,
      by rw [htIn2]; exact ht1k.trans hu.1⟩
  have hmem' : ∀ u ∈ Icc (T.pl.t k) ts, u ∈ Icc (T'.nbg 1 ts).tIn (T'.nbg 1 ts).τ :=
    fun u hu ↦ (hmem u hu).1
  have hxi : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.xi 1 u = R₀.xi (T'.pl.P 1).N u := fun u hu ↦ by
    change T'.pl.N 1 • T'.pl.xiN 1 u = (T'.pl.P 1).N • R₀.xiN u
    rw [hNm, hKin₀.xiN_eq u (hmem u hu).1]
  have hread : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.uL 1 u 0 =
      Layer.vLayer K Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u (-T'.nodeRel 1 u) := by
    intro u hu
    rw [huL u (hmem u hu).1 0, zero_sub, (hcong u (hmem u hu).1 _).2.2.1]
  have hA0 : 0 ≤ (T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0) := by
    refine mul_nonneg (Real.rpow_nonneg ?_ _) ?_
    · rw [← hNm]; exact hN0.le
    · rw [← hGL]; exact zero_le_one.trans hGr1
  have hv0 : ∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u 0‖ ≤
      (max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 * Real.log (T'.pl.N 1) ^
        max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0) *
        (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) * T'.pl.N 1 ^ (-2 + T'.betaL 1) := by
    intro u hu
    obtain ⟨-, hsite, -, -⟩ := hS u (hmem' u hu)
    refine hsite.trans ?_
    rw [hβL, hGL, hNm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hA0)
        (Real.rpow_nonneg (hNm ▸ hN0).le _)
  have hexp : ∀ u ∈ Icc (T.pl.t k) ts, ∀ d : R2, ‖d‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * T'.betaL 1) →
      ‖Layer.vLayer K Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u d -
        Layer.vLayer K Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u 0 +
          R₀.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed u •
            Layer.shearCLM (T'.pl.xi 1 u) d‖ ≤
        (max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 *
          Real.log (T'.pl.N 1) ^ max
          (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0) *
          (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) *
          (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * ‖d‖ + T'.pl.N 1 * ‖d‖ ^ 2) := by
    intro u hu d hd
    obtain ⟨-, -, -, hlip⟩ := hS u (hmem' u hu)
    have hd' : ‖d‖ ≤ (T'.pl.P 1).N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := by rw [← hNm]; exact hd
    have h1 := hlip d hd'
    rw [hxi u hu, hβL, hGL, hNm]
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hA0) ?_)
    have := hNm ▸ hN0
    positivity
  have hΩ : ∀ u ∈ Icc (T.pl.t k) ts,
      |R₀.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0))
      (T'.pl.P 1).thetaSeed u| ≤ 34 / 10 * T'.pl.sigmaFlat 1 := by
    intro u hu
    obtain ⟨huI, ht1u, -⟩ := hmem u hu
    have hcar := (h.carried u hu).1.1
    have hL33 : |T'.pl.Omega 1 u| ≤ 3.3 * T'.pl.sigmaFlat 1 :=
      ((hcar.2.2.1 1 le_rfl hk).1).Omega_le u ⟨huI.1, le_rfl⟩ ht1u
    have hid : T'.pl.Omega 1 u = Tower.TowerData.sgnAmp * Real.exp (-(T'.nbg 1 ts).imu u) *
        R₀.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0))
          (T'.pl.P 1).thetaSeed u := by
      rw [hOmId le_rfl u huI, (hcong u huI 0).2.2.2.2.2.2]
    have himu : |(T'.nbg 1 ts).imu u| ≤ 1e-7 :=
      pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_of (T'.nbg 1 ts) hDress.mu_cont
        hDress.mu_small u (hmem' u hu)
    have hexp1 : Real.exp ((T'.nbg 1 ts).imu u) ≤ 34 / 33 := by cega
    have hΩeq : R₀.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0))
        (T'.pl.P 1).thetaSeed
        u = -(Real.exp ((T'.nbg 1 ts).imu u) * T'.pl.Omega 1 u) := by
      rw [hid]; unfold Tower.TowerData.sgnAmp
      rw [show (-1 : ℝ) * Real.exp (-(T'.nbg 1 ts).imu u) * R₀.Omega (T'.pl.P 1).N
          (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed u =
          -(Real.exp (-(T'.nbg 1 ts).imu u) * R₀.Omega (T'.pl.P 1).N
            (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed u) by ring,
        mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, neg_neg]
    rw [hΩeq, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ((T'.nbg 1 ts).imu u) * |T'.pl.Omega 1 u| ≤ 34 / 33 * (3.3 * T'.pl.sigmaFlat 1) :=
          mul_le_mul hexp1 hL33 (abs_nonneg _) (by norm_num)
      _ = 34 / 10 * T'.pl.sigmaFlat 1 := by ring
  have hLn1 : T'.Lnode En 1 (T'.pl.tIn 1) ts := hnode 1 le_rfl hk1
  have hsepN : ∀ u ∈ Icc (T.pl.t k) ts, T'.Nprime 1 u * |T'.sepPerp 1 u| ≤
      T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) * T'.gaugeL En 1 :=
    fun u hu ↦ hLn1.sep_normal u (hmem u hu).1 (hmem u hu).2.2
  have hNp : ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N 1 ≤ T'.Nprime 1 u := by
    intro u hu
    change (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N 1 ≤ ‖T'.pl.xi 1 u‖
    rw [hxi u hu, show R₀.xi (T'.pl.P 1).N u = (T'.pl.P 1).N • R₀.xiN u from rfl, norm_smul,
        Real.norm_eq_abs,
      abs_of_pos (hNm ▸ hN0), ← hNm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hRec.stretch u (hmem' u hu)).1 hN0.le
  have hd1 : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel 1 u‖ ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := fun u hu ↦
    ((h.carried u hu).2.1 1 le_rfl hk).dist u ⟨(hmem u hu).1.1, le_rfl⟩
  have hN2sq : T'.pl.N 1 ^ 2 ≤ T'.pl.N 2 :=
    pdeR_row4_interval_form_s_cyl_6_aux_grow K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 1 le_rfl hk
  have hN20 : 0 < T'.pl.N 2 := hNposAll 2 (by norm_num) (by omega)
  have hN21 : 1 ≤ T'.pl.N 2 := le_trans (by nlinarith [hN1]) hN2sq
  have hSL2 : T'.gaugeL Cn 2 ≤ T'.pl.N 2 ^ ((T'.pl.P 2).β / 4) :=
    pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 2 (by norm_num) (by omega)
  have hd2raw : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel 2 u‖ ≤
      T'.pl.N 2 ^ (-2 + 2 * T'.betaL 2) * T'.gaugeL Cn 2 := by
    intro u hu
    rcases Nat.lt_or_ge 1 k with h2k | hk1'
    · exact ((h.carried u hu).2.1 2 (by norm_num) h2k).dist u ⟨(hmem u hu).2.2, le_rfl⟩
    · have hk1e : k = 1 := le_antisymm hk1' hk
      have hcar3 := (h.carried u hu).2.2.1
      rw [hk1e] at hcar3
      exact hcar3 u ⟨(hmem u hu).2.2, le_rfl⟩
  have hd2 : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel 2 u‖ ≤ T'.pl.N 1 ^ (-(3 : ℝ)) := by
    intro u hu
    refine (hd2raw u hu).trans ?_
    have hβ2 := (T'.pl.P 2).β_le
    have hβ2L : T'.betaL 2 = (T'.pl.P 2).β := rfl
    calc T'.pl.N 2 ^ (-2 + 2 * T'.betaL 2) * T'.gaugeL Cn 2
        ≤ T'.pl.N 2 ^ (-2 + 2 * T'.betaL 2) * T'.pl.N 2 ^ ((T'.pl.P 2).β / 4) :=
          mul_le_mul_of_nonneg_left hSL2 (Real.rpow_nonneg hN20.le _)
      _ = T'.pl.N 2 ^ (-2 + 9 / 4 * (T'.pl.P 2).β) := by
        rw [← Real.rpow_add hN20, hβ2L]; congr 1; ring
      _ ≤ T'.pl.N 2 ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN21 (by linarith)
      _ ≤ (T'.pl.N 1 ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN2sq (by norm_num)
      _ = T'.pl.N 1 ^ (-(3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hL316 : 316 ≤ Real.log (T'.pl.N 1) := by
    obtain ⟨-, -, -, ⟨-, -, -, hsq, -⟩, -⟩ :=
      pdeR_row4_interval_form_s_cyl_6_aux_schedAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
          Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 1 le_rfl (by omega)
    have hn : κc * T'.pl.base.A0 = 1e5 := h.baseRun.normalisation
    rw [hn] at hsq
    refine le_trans ?_ hsq
    calc (316 : ℝ) = Real.sqrt (316 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 1e5 := Real.sqrt_le_sqrt (by norm_num)
  have hβ : 0 < T'.betaL 1 ∧ T'.betaL 1 ≤ 1 / 80 := ⟨hβpos, hβle⟩
  intro u hu
  have hu' : u ∈ Icc (T.pl.t k) ts := by rw [htkk] at hu; exact hu
  exact pdeR_row12_Ljets_s_nr_2_aux_siteSpeed1 K χ₀ Cr Cn En T T' k ts R₀ hread
      ((max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0 * Real.log (T'.pl.N 1) ^
        max (NvlCRingOf g K hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ) 0))
      (R₀.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 ts) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed) hv0
      hexp hΩ hσ6 hsepN hNp hd2 hd1
    hβ hL316 hGr1 hCrEn hCL hCn u hu'

/-- Centre-speed part (ii) of row 12: up to `t k` the centre speed is at most
`12 N 1 ^ (betaL 1 / 2) gaugeL (2 En + 21) 1 · N 1 ^ (-2 + 3 betaL 1 / 2)`. -/
private theorem pdeR_row12_Ljets_s_ar_1_aux_A12ii
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ u ∈ Icc 0 (T'.pl.t k), ‖T'.xcDot u‖ ≤
      12 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 21) 1) * T'.pl.N 1 ^
        (-2 + 3 / 2 * T'.betaL 1) := by
  intro u hu
  have hk := h.hyps.hk
  have hag := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hle : u ≤ T.pl.t k := by rw [← htk]; exact hu.2
  have h0 := h.hyps.siteSpeed u ⟨hu.1, hle⟩
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
  have hg : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = T.gaugeL C 1 := fun C ↦ by
    unfold TowerData.gaugeL; rw [hP1]
  have hxd : T'.xcDot u = T.xcDot u := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · unfold TowerData.xcDot nodeVel
      have hev : T'.xc =ᶠ[nhds u] T.xc :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv ↦ hag.site v (le_of_lt hv)
      exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hag.site _ hle)
    · rw [heq]; exact hag.site_deriv
  have hNP : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
  have hL4 := h.logN4 1 le_rfl (by omega)
  have hN0 : 0 < T'.pl.N 1 := by rw [← hNP]; exact Real.exp_pos _
  set L := Real.log (T'.pl.N 1) with hL
  have hL0 : 0 < L := by linarith
  have hgg : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = L ^ C (T'.pl.P 1).β := fun C ↦ by rfl
  have hβeq : T'.betaL 1 = (T'.pl.P 1).β := rfl
  have hsq : T'.gaugeL (speedLetter En) 1 ^ 2 = L ^ (2 * En (T'.pl.P 1).β + 20) := by
    rw [hgg, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; unfold speedLetter; norm_num; ring_nf
  have hkey : 16 * T'.gaugeL (speedLetter En) 1 ^ 2 ≤ 12 * T'.gaugeL (fun β ↦ 2 * En β + 21) 1 := by
    rw [hsq, hgg]
    have : L ^ ((2 * En (T'.pl.P 1).β + 21 : ℝ)) = L ^ (2 * En (T'.pl.P 1).β + 20) * L := by
      rw [show (2 * En (T'.pl.P 1).β + 21 : ℝ) = (2 * En (T'.pl.P 1).β + 20) + 1 by ring,
          Real.rpow_add_one hL0.ne']
    rw [this]
    nlinarith [Real.rpow_nonneg hL0.le (2 * En (T'.pl.P 1).β + 20), hL4]
  have hpow : T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.pl.N 1 ^ (-2 + 3 / 2 * T'.betaL 1) =
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hX0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := Real.rpow_nonneg hN0.le _
  rw [← hN1, ← hβ1, ← hg (speedLetter En)] at h0
  rw [hxd]
  calc ‖T.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := h0
    _ = (16 * T'.gaugeL (speedLetter En) 1 ^ 2) * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := by ring
    _ ≤ (12 * T'.gaugeL (fun β ↦ 2 * En β + 21) 1) * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) :=
      mul_le_mul_of_nonneg_right hkey hX0
    _ = 12 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 21) 1) * T'.pl.N 1 ^
        (-2 + 3 / 2 * T'.betaL 1) := by
        grind

/-- Row 12: in a row context layer `m + 1` satisfies the jet bounds `Ljets En` at its node from its
birth to `ts`. At the end of the stage (`m = k`, `ts > t k`) the total drift of the centre is also
at most `N 1 ^ (-2 + 2 betaL 1) gaugeL (excLetter En) 1`. -/
theorem pdeR_row12_Ljets (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hreg : T'.RunRegular k t₁)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts)
    (hnode : ∀ j, 1 ≤ j → j ≤ m → T'.Lnode En j (T'.pl.tIn j) ts)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlip : m = k → T.pl.t k < ts →
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
      T'.IsKinOnRing (k + 1) ts R →
      (∀ u ∈ Icc (T.pl.t k) ts, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) ts, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2)))) :
    T'.Ljets En (m + 1) (T'.pl.tIn (m + 1)) ts ∧
      (m = k → T.pl.t k < ts → T'.dTot 0 ts ≤
              T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1) := by
  obtain ⟨hη, ρ, hρ, hf1, hrows, _, _, hFloorEq, hThrEq, hCd13, _, hCdRoom⟩ := hNR
  have hmk : m + 1 ≤ k + 1 := Nat.succ_le_succ h.hm
  have hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows β' ≤ En β' := by
    intro β' h1 h2; have h3 := h.enFloor β' h1 h2; rw [hFloorEq] at h3; exact h3
  have hEe : ∀ β', 0 < β' → β' ≤ 1 / 80 → 0 ≤ (fun β ↦ 2 * En β + 21) β' ∧
      (fun β ↦ 2 * En β + 21) β' + 16 ≤ excLetter En β' := by
    intro β' h1 h2
    obtain ⟨hc1, hc2⟩ := h.hyps.cd β' h1 h2
    have h3 := h.hyps.cg β' h1 h2
    have h4 : (0 : ℝ) < 8 / β' := by positivity
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ 2 * En β' + 21; linarith
    · change 2 * En β' + 21 + 16 ≤ excLetter En β'; unfold excLetter; linarith
  obtain ⟨htkk, ht0, htks, _, _⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hts : T'.pl.tIn (m + 1) ≤ ts := by
    obtain ⟨h1, _, h3⟩ := pdeR_row4_interval_form_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε
        En EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h (m + 1) (by omega) hmk
    rw [h1]; exact h3.trans h.ts_mem.1
  have hts2 : ts ≤ 2 * Real.log (T'.pl.N 1) := by
    have he := pdeR_row4_interval_form_s_cyl_6_aux_eraAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
        NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 1 le_rfl (by omega)
    have h0 : T'.pl.tIn 1 = 0 := by
      change T'.pl.t (1 - 1) = 0
      exact h.baseRun.t_zero
    rw [h0, sub_zero] at he; exact he
  have hA1 : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (m + 1) ts :=
    pdeR_row12_Ljets_s_cyl_6_aux_rowAnte K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b
      T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde
  have hA2 : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) :=
    pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hA3 : ∀ j, 1 ≤ j → j ≤ m + 1 →
      nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
        (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj hjm; have h3 := h.thrEn j hj (hjm.trans hmk); rw [hThrEq] at h3; exact h3
  have hA4 := pdeR_row12_Ljets_s_pot_12_aux_olderKin K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hA5 := pdeR_row12_Ljets_s_pot_12_aux_olderSizes K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz
  have hcar := h.carried ts ⟨by rw [← htkk]; exact htks, le_rfl⟩
  have hA6 : ∀ j, 1 ≤ j → j ≤ m → T'.Lnode Cn j (T'.pl.tIn j) ts :=
    fun j hj hjm ↦ hcar.2.1 j hj (hjm.trans h.hm)
  have hA7 : T'.Lnode0 Cn 0 ts := hcar.2.2.2.2.1
  have hA8 := pdeR_row12_Ljets_s_pot_12_aux_A8 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hγ hrows hA1 hreg hts2
  have hsite := pdeR_row12_Ljets_s_pr_1_aux_hsite K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde hCdRoom
  have hA9 := pdeR_row12_Ljets_s_pr_1_aux_A9 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hrows hA1 hreg hcoreCn hsite
  have hA10 : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 :=
    fun j _ _ ↦ ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
  have hA11 : T'.NodeKinematics k ts :=
    pdeR_row4_interval_form_s_cyl_6_aux_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hA12 : (m = k → 1 ≤ k → T'.pl.t k < ts →
      (∀ u ∈ Icc 0 (T'.pl.t k), ‖T'.xcDot u‖ ≤
        12 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 21) 1) * T'.pl.N 1 ^
        (-2 + 3 / 2 * T'.betaL 1)) ∧
      (∀ u ∈ Icc (T'.pl.t k) ts,
        ‖T'.pl.uL 1 u 0‖ ≤
          6 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 21) 1) * T'.pl.N 1 ^
          (-2 + 3 / 2 * T'.betaL 1)) ∧
      (∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T'.pl.t k) ts,
        ‖T'.pl.uL j u 0‖ ≤ T'.pl.N j ^ (-2 + 4 * T'.betaL j) * T'.gaugeL Cn j) ∧
      (∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T'.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 ts,
        ‖T'.pl.uL 0 u 0‖ ≤ Kb * |T'.pl.Om0 u| * |T'.basePhaseOff u| ∧
        inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u 0) = 0) ∧
      (∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0)) ∧
      (∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) ∧
      ts ≤ 2 * Real.log (T'.pl.N 1)) := by
    intro hmk2 hk htk'
    refine ⟨pdeR_row12_Ljets_s_ar_1_aux_A12ii K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h, ?_,
        pdeR_row12_Ljets_s_pot_0_aux_A12iv K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
        b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde hCdRoom
        (hvlip hmk2 (by rw [← htkk]; exact htk')) hmk2,
      pdeR_row12_Ljets_s_ba_2_aux_A12v K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T
        T' k βnext Λnext aPrevNext c t₁ ts m h hcoreCn,
        pdeR_row4_interval_form_s_cyl_6_aux_Om0all K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h,
        pdeR_row4_interval_form_s_cyl_6_aux_grow K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h, hts2⟩
    · intro u hu
      have h22 := pdeR_row12_Ljets_s_nr_2_aux_A12iii K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
          NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hsz hpde hnode hCdRoom
          hthrvlR hmk2 u hu
      have hNP : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
      have hL4 := h.logN4 1 le_rfl (by omega)
      have hN0 : 0 < T'.pl.N 1 := by rw [← hNP]; exact Real.exp_pos _
      have hgg : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = Real.log (T'.pl.N 1) ^ C (T'.pl.P 1).β := fun C ↦ by
        rfl
      have hmono : T'.gaugeL (fun β ↦ 2 * En β + 2) 1 ≤ T'.gaugeL (fun β ↦ 2 * En β + 21) 1 := by
        rw [hgg, hgg]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by show 2 * En (T'.pl.P 1).β + 2 ≤ 2 * En (T'.pl.P 1).β + 21; linarith)
      refine h22.trans ?_
      have hY0 : 0 ≤ T'.pl.N 1 ^ (T'.betaL 1 / 2) := Real.rpow_nonneg hN0.le _
      have hX0 : 0 ≤ T'.pl.N 1 ^ (-2 + 3 / 2 * T'.betaL 1) := Real.rpow_nonneg hN0.le _
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hY0) (by norm_num)) hX0
  have hspec := nodeRows12_spec g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows
    En hEn (excLetter En) (fun β ↦ 2 * En β + 21) hEe T' Cn k m hmk ts hts hA1 hA2 hA3 hA4 hA5 hA6
      hA7 hA8 hA9 hA10 hA11 hA12
  refine ⟨hspec.1, fun hmk2 htk ↦ ?_⟩
  have hts0 : 0 ≤ ts := ht0.trans htks
  exact hspec.2 hmk2 h.hyps.hk (by rw [htkk]; exact htk) ts ⟨hts0, le_rfl⟩

end Rows
end Tower
end EulerBlowup.Ring
