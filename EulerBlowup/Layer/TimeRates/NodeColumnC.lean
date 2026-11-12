/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.ModelVelocity
import EulerBlowup.Layer.TimeRates.NodePieces
import EulerBlowup.Layer.TimeRates.PresRows.VelocityParts

public import EulerBlowup.Layer.TimeRates.NodeColumnC.RowsO3O9O10

/-!
# Time rows of the node column, third part

Helpers for `timeRows_nodeColumn_ring`: rows O4 and O13 read at the node, for all pieces at once
(`timeRows_nodeColumn_ring_s_for_2_aux_O4`, `timeRows_nodeColumn_ring_s_for_2_aux_O13`). Row O4 at
the node pairs the vorticity gradient `H` and `H - Ω_c / r_c` with the beyond-frozen model velocity
slots (`timeRows_nodeColumn_ring_s_for_2_aux_O4pt`), since the Taylor polynomials of `Ω` and
`Ω / r` take these values at the node. `timeRows_nodeColumn_ring_s_for_2_aux_allPieces` gives the
node time rows of the swirl and vorticity envelopes of all pieces and of all their partial sums.
Rows O3, O9 and O10 at the node are in `EulerBlowup.Layer.TimeRates.NodeColumnC.RowsO3O9O10`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- The first derivatives at the node of the vorticity Taylor polynomial are the components of `H`.
-/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_PMOm_node {B : NodeBackground g}
    (M : ℕ) (hM : 1 ≤ M)
    (s : ℝ) (c : Fin 2) :
    pd c (B.PMOm M s) 0 = B.H s c := by
  have hH : B.H s c = pd c (B.Om s) 0 := by
    fin_cases c <;> simp [NodeBackground.H, e]
  rw [hH, timeRows_vring_s_pot_6_aux_pd, timeRows_vring_s_pot_6_aux_pd]
  change iteratedPartialDeriv [c] (Analysis.taylorTrunc M (B.Om s)) 0 =
      iteratedPartialDeriv [c] (B.Om s) 0
  fin_cases c
  · have h := Analysis.D3_1_jet M (B.Om s) 1 0
    rw [ite_eq_left (by omega)] at h
    simpa [Analysis.mixedPartial, List.replicate] using h
  · have h := Analysis.D3_1_jet M (B.Om s) 0 1
    rw [ite_eq_left (by omega)] at h
    simpa [Analysis.mixedPartial, List.replicate] using h

/-- The Taylor polynomial of `Ω / r` at the node takes the value `Ω_c / r_c`. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_PMOmOverR_node {B : NodeBackground g}
    (M : ℕ) (s : ℝ) :
    B.PMOmOverR M s 0 = B.OmC s / B.rc s := by
  have h := Analysis.D3_1_jet M (fun x ↦ B.Om s x / B.rad s x) 0 0
  have h1 : Analysis.taylorTrunc M (fun x ↦ B.Om s x / B.rad s x) 0 = B.Om s 0 / B.rad s 0 := by cas
  change Analysis.taylorTrunc M (fun x ↦ B.Om s x / B.rad s x) 0 = B.OmC s / B.rc s
  rw [h1]
  have hr : B.rad s 0 = B.rc s := by
    change g.radN (B.xc s) 0 = B.rc s
    change g.rad (B.xc s + 0) = g.rad (B.xc s); rw [add_zero]
  rw [hr]; rfl

/-- Row O4 at the node: `H` and `H - Ω_c / r_c` against the beyond-frozen model velocity slots. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_O4pt {κ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ) :
    (Def46r.FtO_advTaylor B R N Z j).g l q s 0 =
      if l ≤ (Z j).om.L then
        B.H s 0 * (wMpres g B.xc M R.X N (R.xi N) (Z j).om 0).g l q s 0 +
          (B.H s 1 - B.OmC s / B.rc s) * (wMpres g B.xc M R.X N (R.xi N) (Z j).om 1).g l q s 0
      else 0 := by
  have h0 := timeRows_nodeColumn_ring_s_for_2_aux_PMOm_node (B := B) M hM s 0
  have h1 := timeRows_nodeColumn_ring_s_for_2_aux_PMOm_node (B := B) M hM s 1
  have h2 := timeRows_nodeColumn_ring_s_for_2_aux_PMOmOverR_node (B := B) M s
  dsimp only [Def46r.FtO_advTaylor, Def46r.FtO_advectBg, Def46r.FtO_Hline, wMpres,
      Analysis.Pres.add,
      Analysis.Pres.neg, Analysis.Pres.coef,
    Analysis.Pres.smulFun, piece_bands_ring_s_unq_2_aux_LvM, vMpres]
  simp only [piece_bands_ring_s_unq_2_aux_LuFr, max_self, h0, h1, h2]
  split_ifs with hl <;> ring

set_option maxHeartbeats 400000 in
-- 277875 heartbeats: 38 `positivity`, 18 `linarith`; 379-line proof, 19-line statement
/-- Time rows at the node of row O4 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_O4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨c₁, hc₁2, N₁, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨k, hk1, c₀, hc₀2, Nv, hV⟩ := nodeRows_vM_recipe_ring g β Cg
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ, x = max c₀ c₁ := ⟨_, rfl⟩
  have hc₀c : c₀ ≤ c := hcdef ▸ le_max_left _ _
  have hc₁c : c₁ ≤ c := hcdef ▸ le_max_right _ _
  have hc2 : 2 ≤ c := hc₀2.trans hc₀c
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hc₁0 : 0 ≤ c₁ := by linarith
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hr0 : 0 < g.r₀ := g.r₀_pos
  obtain ⟨Nlam, hNlam⟩ := Layer.polylog_absorb c c (1 - 2 * β) (by linarith)
  obtain ⟨c', hc'⟩ : ∃ x : ℝ, x = c ^ k := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := hc' ▸ one_le_pow₀ hc1
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := hc2.trans hcc'
  have hc'0 : 0 ≤ c' := by linarith
  obtain ⟨Frm, hFrm⟩ : ∃ x : ℝ, x =
      (7 * g.r₀ / 8)⁻¹ * ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^ m0β * Layer.rowG 2 m0β :=
    ⟨_, rfl⟩
  have hFrm0 : 0 ≤ Frm := by rw [hFrm]; unfold Layer.rowG; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x = 3 * c' ^ 6 * (2 * (c' * c)) * (1 + 2 ^ m0β * Frm) *
      Layer.rowG c' m0β * (c' * c) ^ m0β := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; unfold Layer.rowG; positivity
  obtain ⟨E, hE⟩ : ∃ x : ℝ, x = 2 * Cg + c' + c := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨A₀ + E + 1, by linarith, max (max N₁ Nv) (max Nlam (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hNv : Nv ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hNlamN : Nlam ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hGg := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hGg.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP2L : K.P ^ 2 ≤ L := hBT.planar.P2_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLLtot : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hLtot0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLLtot
  have hwf := hH.wf
  have hτ : B.tIn < B.τ := hwf.tIn_lt
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hGg.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hm0 : p.m0 = m0β := by rw [hm0β]; simp [Layer.LayerParams.m0, hpβ]
  have him : i ≤ m0β := hm0 ▸ him0
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hM1 : 1 ≤ p.M := hj.trans hjM
  have hlc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog1 hc0
  have hlc₁ : Real.log p.N ^ c₁ ≤ Real.log p.N ^ c := Real.rpow_le_rpow_of_exponent_le hlog1 hc₁c
  have hlc₁0 : 0 ≤ Real.log p.N ^ c₁ := Real.rpow_nonneg hlog0 _
  have hlc0 : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlog0 _
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by linarith
  by_cases hlL : ¬ l ≤ (piece Pr p R Nprev j).om.L
  · have hz : (fun s ↦ (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) =
        fun _ ↦ 0 := by
      funext s
      rw [timeRows_nodeColumn_ring_s_for_2_aux_O4pt hM1]
      exact ite_eq_right hlL
    rw [hz]
    refine ⟨contDiffOn_const, fun j' _ t ht ↦ ?_⟩
    have hgr := (hA t (Icc_subset_Icc_left ht₁a ht)).1
    have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have hes1 : 0 ≤ envScale p R 1 t := by unfold envScale; positivity
    have hrhs : 0 ≤ B.nu κ p.N * l *
        ((A₀ + E + 1) * Real.log p.N ^ (A₀ + E + 1) * (L + bbar * B.sigma κ) ^ j' *
          envScale p R 1 t * p.N ^ (-1 + p.β)) := by
      positivity
    rw [iteratedDerivWithin_const]
    simpa using hrhs
  push Not at hlL
  obtain ⟨aP, haP⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦
      |B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j tt|) := ⟨_, rfl⟩
  have haP0 : ∀ tt, 0 ≤ aP tt := fun tt ↦ by rw [haP]; positivity
  obtain ⟨ΛP, hΛP⟩ : ∃ x : ℝ, x = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨RP, hRP⟩ : ∃ x : ℝ, x = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hLamPlam : Layer.lamPow p 1 ≤ ΛP := by
    rw [hΛP]
    calc Layer.lamPow p 1 = 1 * Layer.lamPow p 1 := (one_mul _).symm
      _ ≤ (c * Real.log p.N ^ c) * Layer.lamPow p 1 :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hc1 hlc1) hlam0
  have hΛPN : ΛP ≤ p.N := by
    rw [hΛP]
    have h := hNlam p.N hNlamN
    have h2 : p.N ^ (1 - 2 * β) * Layer.lamPow p 1 = p.N := by
      unfold Layer.lamPow; rw [← Real.rpow_add hNpos, hpβ]; norm_num
    calc c * Real.log p.N ^ c * Layer.lamPow p 1 ≤
          p.N ^ (1 - 2 * β) * Layer.lamPow p 1 := mul_le_mul_of_nonneg_right h hlam0
      _ = p.N := h2
  have hRPle : L + K.P ^ 2 ≤ RP := by
    rw [hRP]
    calc L + K.P ^ 2 ≤ L + L := by linarith
      _ = 2 * L := by ring
      _ ≤ c * (L + bbar * B.sigma κ) := mul_le_mul hc2 hLLtot hL0 hc0
  have hpiece : ∀ q' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev j).om.g l q')
      (i + 1) (0 + 1 + 2 * p.M)
      (fun jj m tt ↦ aP tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj)) := by
    intro q'
    have h0 : 0 + 1 + 2 * p.M ≤ 2 * p.M + 3 + (p.M - j) * (2 * p.M + 2) := by omega
    have hraw :=
      ((hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q'
          (0 + 1 + 2 * p.M) h0).1).2
    refine Layer.nodeRows_mono hraw le_rfl le_rfl fun jj _ m _ tt _ ↦ ?_
    rw [haP, hΛP, hRP]
    change |B.nu κ p.N * l| * ((c₁ * Real.log p.N ^ c₁ * envScale p R j tt) *
        (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m *
        (Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj)) ≤
      |B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j tt|) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
    have hn : 0 ≤ |B.nu κ p.N * l| := abs_nonneg _
    have e1 : c₁ * Real.log p.N ^ c₁ * envScale p R j tt ≤
        c * Real.log p.N ^ c * |envScale p R j tt| := by
      have := le_abs_self (envScale p R j tt)
      calc c₁ * Real.log p.N ^ c₁ * envScale p R j tt ≤
            c₁ * Real.log p.N ^ c₁ * |envScale p R j tt| :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hc₁0 hlc₁0)
        _ ≤ c * Real.log p.N ^ c * |envScale p R j tt| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hc₁c hlc₁ hlc₁0 hc0) (abs_nonneg _)
    have e2 : (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m ≤
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul hc₁c hlc₁ hlc₁0 hc0) hlam0) m
    have e3 : Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj ≤
        Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj := by
      unfold Layer.rowG
      exact mul_le_mul (pow_le_pow_left₀ hc₁0 hc₁c _)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁c hLtot0) _)
        (by positivity) (by positivity)
    calc |B.nu κ p.N * l| * ((c₁ * Real.log p.N ^ c₁ * envScale p R j tt) *
        (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m *
          (Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj))
        ≤ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * |envScale p R j tt|) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by
          refine mul_le_mul_of_nonneg_left ?_ hn
          have h4 : 0 ≤ c * Real.log p.N ^ c * |envScale p R j tt| := by positivity
          exact mul_le_mul (mul_le_mul e1 e2 (by positivity) h4) e3
              (by unfold Layer.rowG; positivity)
              (by positivity)
      _ = _ := by ring
  have hW := fun d : Fin 2 ↦
      (hV p hpβ hNv R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows c hc₀c
        (piece Pr p R Nprev j).om
    (i + 1) le_rfl 0 (Nat.zero_le _) l aP haP0 ΛP RP hLamPlam hΛPN hRPle hpiece d q).2.2.2.1
  obtain ⟨ag, hag⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦
      c' * Real.log p.N ^ c' * p.N⁻¹ * aP tt * (ΛP * p.N⁻¹) := ⟨_, rfl⟩
  have hag0 : ∀ tt, 0 ≤ ag tt := fun tt ↦ by
    rw [hag]; have := haP0 tt; have : 0 ≤ ΛP := hlam0.trans hLamPlam; positivity
  have hWs : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((wMpres g B.xc p.M R.X p.N (R.xi p.N) (piece Pr p R Nprev j).om d).g l q) i 0
      (fun jj m tt ↦ ag tt * (c' * Real.log p.N ^ c' * ΛP) ^ m *
        (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
    intro d
    refine Layer.nodeRows_mono (hW d) (Nat.le_succ i) le_rfl fun jj _ m hm tt _ ↦ ?_
    have hm0' : m = 0 := Nat.le_zero.mp hm
    subst hm0'
    have hif : (if 1 ≤ 0 then ΛP⁻¹ else (0 : ℝ)) = 0 := ite_eq_right (by norm_num)
    rw [hif, zero_add, hag, hc', pow_zero, mul_one]
  have hwin : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  obtain ⟨hH0, hOm⟩ := trow_O3_s_unq_1_aux_Hrows p B K i L hwf hBT 0
  obtain ⟨hH1, -⟩ := trow_O3_s_unq_1_aux_Hrows p B K i L hwf hBT 1
  obtain ⟨Fr, hFr⟩ : ∃ cc : ℝ, cc =
      (7 * g.r₀ / 8)⁻¹ * ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^ i * Layer.rowG 2 i :=
        ⟨_, rfl⟩
  have hFr0 : 0 ≤ Fr := by rw [hFr]; unfold Layer.rowG; positivity
  have hFrle : Fr ≤ Frm := by
    rw [hFr, hFrm]
    have hq1 : (1 : ℝ) ≤ (|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8) := by
      rw [le_div_iff₀ (by positivity)]; have := le_abs_self g.r₀; linarith
    have h1 : ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^ i ≤
        ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^ m0β :=
      pow_le_pow_right₀ hq1 him
    have h2 : Layer.rowG 2 i ≤ Layer.rowG 2 m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (by unfold Layer.rowG; positivity) (by positivity)
  have hrc := trow_O3_s_unq_1_aux_rcInv p B K i L hwf hBT
  rw [← hFr] at hrc
  have hOr := trow_O3_s_unq_1_aux_mul hτ _ _ i K.P Fr L hP0 hFr0 hL0 hOm hrc
  have hOr' := trow_O3_s_unq_1_aux_smul hτ _ i _ L (-1) hOr
  have hK1 := trow_O3_s_unq_1_aux_add hτ _ _ i _ _ L hH1 hOr'
  obtain ⟨FK, hFK⟩ : ∃ x : ℝ, x = K.P ^ 2 + |(-1 : ℝ)| * (2 ^ i * K.P * Fr) := ⟨_, rfl⟩
  have hFK0 : 0 ≤ FK := by rw [hFK]; positivity
  have hFKle : FK ≤ (1 + 2 ^ m0β * Frm) * Real.log p.N ^ (2 * Cg) := by
    rw [hFK, abs_neg, abs_one, one_mul]
    have hPg : K.P ≤ Real.log p.N ^ Cg := hgauge ▸ hGg.P
    have hPg2 : K.P ^ 2 ≤ Real.log p.N ^ (2 * Cg) := by
      calc K.P ^ 2 ≤ (Real.log p.N ^ Cg) ^ 2 := pow_le_pow_left₀ hP0 hPg 2
        _ = Real.log p.N ^ (2 * Cg) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
    have hPg1 : K.P ≤ Real.log p.N ^ (2 * Cg) := (le_self_pow₀ hP1 (by norm_num)).trans hPg2
    have h2i : (2 : ℝ) ^ i ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) him
    have hl2 : 0 ≤ Real.log p.N ^ (2 * Cg) := Real.rpow_nonneg hlog0 _
    calc K.P ^ 2 + 2 ^ i * K.P * Fr ≤ Real.log p.N ^ (2 * Cg) + 2 ^ m0β * Real.log p.N ^
          (2 * Cg) * Frm :=
          add_le_add hPg2 (mul_le_mul (mul_le_mul h2i hPg1 hP0 (by positivity)) hFrle
            hFr0 (by positivity))
      _ = (1 + 2 ^ m0β * Frm) * Real.log p.N ^ (2 * Cg) := by ring
  have hP2le : K.P ^ 2 ≤ FK := by rw [hFK]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨af, haf⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ FK := ⟨_, rfl⟩
  have haf0 : ∀ tt, 0 ≤ af tt := fun tt ↦ by rw [haf]; exact hFK0
  have hLcR : L ≤ c' * RP := by
    rw [hRP]
    calc L = 1 * (1 * L) := by ring
      _ ≤ c' * (c * (L + bbar * B.sigma κ)) :=
        mul_le_mul hc'1 (mul_le_mul hc1 hLLtot hL0 hc0) (by positivity) hc'0
  have hcR0 : 0 ≤ c' * RP := hL0.trans hLcR
  have hcoefW : ∀ (Kf : ℝ → ℝ) (F : ℝ), 0 ≤ F → F ≤ FK →
      Layer.FunTimeRows (Icc B.tIn B.τ) Kf i (fun a ↦ F * L ^ a) →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ Kf t) i 0 (fun jj m tt ↦
        af tt * (0 : ℝ) ^ m * (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
    intro Kf F _ hFle hKf
    have hKfW : Layer.FunTimeRows (Icc t₁ B.τ) Kf i (fun a ↦ F * L ^ a) := by
      refine ⟨hKf.1.mono (Icc_subset_Icc_left ht₁a), fun a ha s hs ↦ ?_⟩
      rw [timeRows_nodeColumn_ring_s_for_2_aux_restrict ht₁a ht₁τ hKf.1 a s hs]
      exact hKf.2 a ha s (Icc_subset_Icc_left ht₁a hs)
    refine Layer.nodeRows_mono (Layer.nodeRows_time hKfW 0) le_rfl le_rfl fun jj _ m hm tt _ ↦ ?_
    have hm0' : m = 0 := Nat.le_zero.mp hm
    subst hm0'
    change (if (0 : ℕ) = 0 then F * L ^ jj else 0) ≤
        af tt * (0 : ℝ) ^ 0 * (Layer.rowG c' jj * (c' * RP) ^ jj)
    rw [ite_eq_left rfl, pow_zero, mul_one, haf]
    have h1 : (1 : ℝ) ≤ Layer.rowG c' jj := by unfold Layer.rowG; exact one_le_pow₀ hc'1
    have h2 : L ^ jj ≤ (c' * RP) ^ jj := pow_le_pow_left₀ hL0 hLcR jj
    have h3 : 0 ≤ L ^ jj := pow_nonneg hL0 _
    calc F * L ^ jj = F * (1 * L ^ jj) := by ring
      _ ≤ FK * (Layer.rowG c' jj * (c' * RP) ^ jj) :=
        mul_le_mul hFle (mul_le_mul h1 h2 h3 (by linarith)) (by positivity) hFK0
      _ = (fun _ : ℝ ↦ FK) tt * (Layer.rowG c' jj * (c' * RP) ^ jj) := rfl
  have hT0 := hcoefW (fun t ↦ B.H t 0) (K.P ^ 2) (by positivity) hP2le hH0
  have hT1 := hcoefW _ FK hFK0 le_rfl (by rw [hFK]; exact hK1)
  have hΛ'0 : 0 ≤ c' * Real.log p.N ^ c' * ΛP := by
    have : 0 ≤ ΛP := hlam0.trans hLamPlam; positivity
  have hprod0 := Layer.nodeRows_parT_step_aux_mul ht₁τ hc'2 haf0 hag0 le_rfl hΛ'0 hΛ'0 le_rfl
      hcR0 hT0 (hWs 0)
  have hprod1 := Layer.nodeRows_parT_step_aux_mul ht₁τ hc'2 haf0 hag0 le_rfl hΛ'0 hΛ'0 le_rfl
      hcR0 hT1 (hWs 1)
  have hsum := Layer.nodeRows_add ht₁τ hprod0 hprod1
  have hfun : (fun s ↦ iteratedPartialDeriv []
      (fun x ↦
        B.H s 0 * (wMpres g B.xc p.M R.X p.N (R.xi p.N) (piece Pr p R Nprev j).om 0).g l q s x +
        (B.H s 1 + (-1) * (B.OmC s * (B.rc s)⁻¹)) *
          (wMpres g B.xc p.M R.X p.N (R.xi p.N) (piece Pr p R Nprev j).om 1).g l q s x) 0) =
      fun s ↦ (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 := by
    funext s
    rw [timeRows_nodeColumn_ring_s_for_2_aux_O4pt hM1,
      show pieceFam Pr p R Nprev j j = piece Pr p R Nprev j from rfl, ite_eq_left hlL]
    simp only [iteratedPartialDeriv_word, div_eq_mul_inv]
    change _ = B.H s 0 * (wMpres g B.xc p.M R.X p.N (R.xi p.N) (piece Pr p R Nprev j).om 0).g
        l q s 0 +
      (B.H s 1 - B.OmC s * (B.rc s)⁻¹) *
        (wMpres g B.xc p.M R.X p.N (R.xi p.N) (piece Pr p R Nprev j).om 1).g l q s 0
    ring
  refine ⟨?_, fun j' hj' t ht ↦ ?_⟩
  · have hsm := Layer.nodeRows_smooth ht₁τ hsum []
    rw [hfun] at hsm
    exact hsm
  have hj'm : j' ≤ m0β := hj'.trans him
  have hrowT := hsum.2 [] (by simp) j' hj' t ht
  rw [hfun] at hrowT
  refine hrowT.trans ?_
  clear hrowT hfun hsum hprod0 hprod1 hT0 hT1 hcoefW hWs hW hpiece hK1 hOr' hOr hrc hH0 hH1 hOm hP
      hV hbrows hNlam
  change 3 * c' ^ 6 * (af t * ag t) * (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ (0 : ℕ) *
      (Layer.rowG c' j' * (c' * RP) ^ j') +
      3 * c' ^ 6 * (af t * ag t) * (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ (0 : ℕ) *
        (Layer.rowG c' j' * (c' * RP) ^ j') ≤ _
  rw [haf, hag, haP, pow_zero, mul_one]
  change 3 * c' ^ 6 *
      (FK * (c' * Real.log p.N ^ c' * p.N⁻¹ *
        (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j t|)) * (ΛP * p.N⁻¹))) *
        (Layer.rowG c' j' * (c' * RP) ^ j') +
      3 * c' ^ 6 *
        (FK * (c' * Real.log p.N ^ c' * p.N⁻¹ *
          (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j t|)) * (ΛP * p.N⁻¹))) *
        (Layer.rowG c' j' * (c' * RP) ^ j') ≤ _
  have hes0 : 0 ≤ envScale p R j t := by
    have := (hA t (Icc_subset_Icc_left ht₁a ht)).1
    have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold envScale; positivity
  rw [abs_of_nonneg hes0, abs_of_nonneg (mul_nonneg hν0 (Nat.cast_nonneg l)), hRP]
  obtain ⟨-, hesle⟩ := envScale_le_envScale_one_ring p R t
      (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 j hj
  have hes1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t
        (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 1 le_rfl).1
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
  have hX0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLtot0 _
  have hlc'0 : 0 ≤ Real.log p.N ^ c' := Real.rpow_nonneg hlog0 _
  have hl2 : 0 ≤ Real.log p.N ^ (2 * Cg) := Real.rpow_nonneg hlog0 _
  have hN0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hNi0 : 0 ≤ p.N⁻¹ := inv_nonneg.2 hNpos.le
  have hΛNN : p.N⁻¹ * (ΛP * p.N⁻¹) ≤ p.N ^ (-1 + p.β) := by
    have h1 : ΛP * p.N⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hNpos, one_mul]; exact hΛPN
    have h2 : p.N⁻¹ ≤ p.N ^ (-1 + p.β) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1
          (le_add_of_nonneg_right p.β_pos.le)
    calc p.N⁻¹ * (ΛP * p.N⁻¹) ≤ p.N⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hNi0
      _ ≤ p.N ^ (-1 + p.β) := by rw [mul_one]; exact h2
  have hrowG : Layer.rowG c' j' * (c' * (c * (L + bbar * B.sigma κ))) ^ j' ≤
      Layer.rowG c' m0β * (c' * c) ^ m0β * (L + bbar * B.sigma κ) ^ j' := by
    rw [show c' * (c * (L + bbar * B.sigma κ)) = (c' * c) * (L + bbar * B.sigma κ) by ring, mul_pow]
    have h1 : Layer.rowG c' j' ≤ Layer.rowG c' m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc'1 (Nat.pow_le_pow_left (by omega) 2)
    have hcc1 : 1 ≤ c' * c := one_le_mul_of_one_le_of_one_le hc'1 hc1
    have h2 : (c' * c) ^ j' ≤ (c' * c) ^ m0β := pow_le_pow_right₀ hcc1 hj'm
    calc Layer.rowG c' j' * ((c' * c) ^ j' * (L + bbar * B.sigma κ) ^ j') =
          (Layer.rowG c' j' * (c' * c) ^ j') * (L + bbar * B.sigma κ) ^ j' := by ring
      _ ≤ (Layer.rowG c' m0β * (c' * c) ^ m0β) * (L + bbar * B.sigma κ) ^ j' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (pow_nonneg (by positivity) _)
              (by unfold Layer.rowG; exact pow_nonneg hc'0 _)) hX0
  have hL :
      3 * c' ^ 6 *
      (FK * (c' * Real.log p.N ^ c' * p.N⁻¹ *
        (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R j t)) * (ΛP * p.N⁻¹))) *
        (Layer.rowG c' j' * (c' * (c * (L + bbar * B.sigma κ))) ^ j') +
      3 * c' ^ 6 *
        (FK * (c' * Real.log p.N ^ c' * p.N⁻¹ *
          (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R j t)) * (ΛP * p.N⁻¹))) *
        (Layer.rowG c' j' * (c' * (c * (L + bbar * B.sigma κ))) ^ j')
      = B.nu κ p.N * l * ((3 * c' ^ 6 * (2 * (c' * c))) * FK *
        (Real.log p.N ^ c' * Real.log p.N ^ c) * envScale p R j t *
          (p.N⁻¹ * (ΛP * p.N⁻¹)) * (Layer.rowG c' j' *
            (c' * (c * (L + bbar * B.sigma κ))) ^ j')) := by ring
  rw [hL]
  refine mul_le_mul_of_nonneg_left ?_ hνl
  have h3c : 0 ≤ 3 * c' ^ 6 * (2 * (c' * c)) := by positivity
  have h1 : (3 * c' ^ 6 * (2 * (c' * c))) * FK * (Real.log p.N ^ c' * Real.log p.N ^ c) *
      envScale p R j t * (p.N⁻¹ * (ΛP * p.N⁻¹)) *
        (Layer.rowG c' j' * (c' * (c * (L + bbar * B.sigma κ))) ^ j')
      ≤ (3 * c' ^ 6 * (2 * (c' * c))) * ((1 + 2 ^ m0β * Frm) * Real.log p.N ^ (2 * Cg)) *
        (Real.log p.N ^ c' * Real.log p.N ^ c) *
          envScale p R 1 t * p.N ^ (-1 + p.β) *
            (Layer.rowG c' m0β * (c' * c) ^ m0β * (L + bbar * B.sigma κ) ^ j') := by
    have hΛN0 : 0 ≤ p.N⁻¹ * (ΛP * p.N⁻¹) := by have : 0 ≤ ΛP := hlam0.trans hLamPlam; positivity
    exact mul_le_mul (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFKle h3c)
          (mul_nonneg hlc'0 hlc0))
      hesle hes0 (by positivity)) hΛNN hΛN0 (by positivity)) hrowG
        (by unfold Layer.rowG; positivity)
        (by positivity)
  refine h1.trans ?_
  have h2 : (3 * c' ^ 6 * (2 * (c' * c))) * ((1 + 2 ^ m0β * Frm) * Real.log p.N ^ (2 * Cg)) *
      (Real.log p.N ^ c' * Real.log p.N ^ c) *
          envScale p R 1 t * p.N ^ (-1 + p.β) *
            (Layer.rowG c' m0β * (c' * c) ^ m0β * (L + bbar * B.sigma κ) ^ j')
      = A₀ * (Real.log p.N ^ (2 * Cg) * Real.log p.N ^ c' * Real.log p.N ^ c) *
        (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t *
          p.N ^ (-1 + p.β) := by rw [hA₀]; ring
  rw [h2]
  have hlogpow : Real.log p.N ^ (2 * Cg) * Real.log p.N ^ c' * Real.log p.N ^ c ≤
      Real.log p.N ^ (A₀ + E + 1) := by
    rw [← Real.rpow_add (lt_of_lt_of_le one_pos hlog1),
        ← Real.rpow_add (lt_of_lt_of_le one_pos hlog1), hE]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [hA₀0])
  have hA₀le : A₀ ≤ A₀ + E + 1 := by linarith only [hE0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hA₀le hlogpow (mul_nonneg (mul_nonneg hl2 hlc'0) hlc0)
      (by linarith only [hA₀0, hE0])) hX0) hes1) hN0

/-- Node time rows of the swirl and vorticity envelopes of all pieces and of all their partial sums
at once. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_allPieces (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jtop : ℕ), jtop ≤ p.M → ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 →
      (∀ (i' l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev jtop i').th.g l₁ q') (i + 1) mt
          (fun j m t ↦ (c * Real.log p.N ^ c * |envScale p R 1 t|) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev jtop i').om.g l₁ q') (i + 1) mt
          (fun j m t ↦ (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) ∧
      (∀ (n : ℕ) (l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ)
          ((sumTo (pieceFam Pr p R Nprev jtop) n).th.g l₁ q') (i + 1) mt
          (fun j m t ↦ ((n : ℝ) * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
          ((sumTo (pieceFam Pr p R Nprev jtop) n).om.g l₁ q') (i + 1) mt
          (fun j m t ↦
            ((n : ℝ) * (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  obtain ⟨c, hc2, N₁, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  refine ⟨c, hc2, max N₁ (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows jtop hjtop mt hmt
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hGg := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one ((Real.le_log_iff_exp_le hNpos).2 hNe)
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hGg.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans K.P_one) hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hA0 : ∀ j' m (t : ℝ), 0 ≤
      (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
      (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
    intro j' m t; unfold Layer.rowG Layer.lamPow; positivity
  have hA0θ : ∀ j' m (t : ℝ), 0 ≤ (c * Real.log p.N ^ c * |envScale p R 1 t|) *
      (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
    intro j' m t; unfold Layer.rowG Layer.lamPow; positivity
  have hone : ∀ n, 1 ≤ n → n ≤ p.M → ∀ (l₁ : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l₁ q') (i + 1) mt
        (fun j m t ↦ (c * Real.log p.N ^ c * |envScale p R 1 t|) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l₁ q') (i + 1) mt
        (fun j m t ↦ (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
    intro n hn hnM l₁ q'
    have hmt' : mt ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := hmt.trans (Nat.le_add_right _ _)
    obtain ⟨⟨hth, hom⟩, -⟩ :=
      hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows n hn hnM l₁ q' mt hmt'
    by_cases hl₁ : l₁ ≤ 2 ^ n
    · have h2 : (2 : ℝ) ^ n ≤ 2 ^ p.M := pow_le_pow_right₀ (by norm_num) hnM
      have hl₁r : (l₁ : ℝ) ≤ 2 ^ p.M := le_trans (by exact_mod_cast hl₁) h2
      have hνl : |B.nu κ p.N * l₁| ≤ |B.nu κ p.N| * 2 ^ p.M := by
        rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hl₁r (abs_nonneg _)
      have henv : ∀ t ∈ Icc t₁ B.τ, c * Real.log p.N ^ c * envScale p R n t ≤
          c * Real.log p.N ^ c * |envScale p R 1 t| := by
        intro t ht
        obtain ⟨-, hle⟩ := envScale_le_envScale_one_ring p R t
            (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 n hn
        exact mul_le_mul_of_nonneg_left (hle.trans (le_abs_self _)) (by positivity)
      constructor
      · refine Layer.nodeRows_mono hth le_rfl le_rfl fun jj _ m _ tt htt ↦ ?_
        have h0 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj) := by
          unfold Layer.rowG Layer.lamPow; positivity
        have h1 : c * Real.log p.N ^ c * envScale p R n tt ≤
            c * Real.log p.N ^ c * |envScale p R 1 tt| := henv tt htt
        calc c * Real.log p.N ^ c * envScale p R n tt *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
            = (c * Real.log p.N ^ c * envScale p R n tt) *
              ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by ring
          _ ≤ (c * Real.log p.N ^ c * |envScale p R 1 tt|) *
              ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^
                jj)) := mul_le_mul_of_nonneg_right h1 h0
          _ = _ := by ring
      · refine Layer.nodeRows_mono hom le_rfl le_rfl fun jj _ m _ tt htt ↦ ?_
        have h0 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj) := by
          unfold Layer.rowG Layer.lamPow; positivity
        have h1 : |B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R n tt) ≤
            |B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 tt|) :=
          mul_le_mul hνl (henv tt htt) (by
            have := (hA tt (Icc_subset_Icc_left ht₁a htt)).1
            have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
            unfold envScale; positivity) (by positivity)
        calc |B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R n tt *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj))
            = (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R n tt)) *
              ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by ring
          _ ≤ (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 tt|)) *
              ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^
                jj)) := mul_le_mul_of_nonneg_right h1 h0
          _ = _ := by ring
    · push Not at hl₁
      obtain ⟨hLth, hLom, -⟩ := piece_bands_ring Pr p R Nprev n hn
      obtain ⟨hcth, hcom, -⟩ := piece_bands_clean_ring Pr p R Nprev n hn
      have hzth : (piece Pr p R Nprev n).th.g l₁ q' = fun _ _ ↦ (0 : ℝ) := by grind
      have hzom : (piece Pr p R Nprev n).om.g l₁ q' = fun _ _ ↦ (0 : ℝ) := by grind
      rw [hzth, hzom]
      exact ⟨Layer.nodeRows_zero_le _ fun j' _ m _ t _ ↦
          hA0θ j' m t, Layer.nodeRows_zero_le _ fun j' _ m _ t _ ↦ hA0 j' m t⟩
  have hfam : ∀ (i' l₁ : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev jtop i').th.g l₁ q') (i + 1) mt
        (fun j m t ↦ (c * Real.log p.N ^ c * |envScale p R 1 t|) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev jtop i').om.g l₁ q') (i + 1) mt
        (fun j m t ↦ (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
    intro i' l₁ q'
    have hzero : Layer.NodeTimeRows (Icc t₁ B.τ) (Layer.Pres2.zero.th.g l₁ q') (i + 1) mt
        (fun j m t ↦ (c * Real.log p.N ^ c * |envScale p R 1 t|) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (Layer.Pres2.zero.om.g l₁ q') (i + 1) mt
        (fun j m t ↦ (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 t|)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) :=
      ⟨Layer.nodeRows_zero_le _ fun j' _ m _ t _ ↦
        hA0θ j' m t, Layer.nodeRows_zero_le _ fun j' _ m _ t _ ↦ hA0 j' m t⟩
    rcases Nat.lt_or_ge jtop i' with hlt | hle
    · rw [(hstab jtop i').2 hlt]; exact hzero
    · rw [(hstab jtop i').1 hle]
      rcases Nat.eq_zero_or_pos i' with h0 | hpos
      · subst h0
        have : piece Pr p R Nprev 0 = Layer.Pres2.zero := rfl
        rw [this]; exact hzero
      · exact hone i' hpos (hle.trans hjtop) l₁ q'
  refine ⟨hfam, fun n l₁ q' ↦ ?_⟩
  have hth := Layer.nodeRows_pres2Sum_th ht₁τ (fun i' ↦ pieceFam Pr p R Nprev jtop (i' + 1)) l₁ q'
      (fun i' ↦ (hfam (i' + 1) l₁ q').1) n
  have hom := Layer.nodeRows_pres2Sum ht₁τ (fun i' ↦ pieceFam Pr p R Nprev jtop (i' + 1)) l₁ q'
      (fun i' ↦ (hfam (i' + 1) l₁ q').2) n
  refine ⟨Layer.nodeRows_mono hth le_rfl le_rfl fun jj _ m _ tt _ ↦ le_of_eq ?_,
    Layer.nodeRows_mono hom le_rfl le_rfl fun jj _ m _ tt _ ↦ le_of_eq ?_⟩ <;>
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Under the gauge hypotheses `ν ≤ N gauge`. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_nuLe (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} {K : Layer.S4Const} {Nprev Cg : ℝ}
    (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg) : B.nu κ p.N ≤ p.N * p.gauge Cg := by
  obtain ⟨hk0, hk1, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hNpos : 0 < p.N := p.N_pos
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg
  refine mul_le_mul_of_nonneg_left ?_ hNpos.le
  have h1 : κ / B.Aflat ≤ p.gauge Cg := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
    _ ≤ p.gauge Cg := by cas

/-- The members of the piece family and their partial sums have at most `2 ^ M` modes. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_sumL (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (jtop : ℕ) (hjtop : jtop ≤ p.M) :
    (∀ i', (pieceFam Pr p R Nprev jtop i').th.L ≤ 2 ^ p.M ∧
      (pieceFam Pr p R Nprev jtop i').om.L ≤ 2 ^ p.M) ∧
    ∀ n, (sumTo (pieceFam Pr p R Nprev jtop) n).th.L ≤ 2 ^ p.M ∧
    (sumTo (pieceFam Pr p R Nprev jtop) n).om.L ≤ 2 ^ p.M := by
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev
  have hfam : ∀ i', (pieceFam Pr p R Nprev jtop i').th.L ≤ 2 ^ p.M ∧
      (pieceFam Pr p R Nprev jtop i').om.L ≤ 2 ^ p.M := by
    intro i'
    rcases Nat.lt_or_ge jtop i' with hlt | hle
    · rw [(hstab jtop i').2 hlt]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · rw [(hstab jtop i').1 hle]
      rcases Nat.eq_zero_or_pos i' with h0 | hpos
      · subst h0; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev i' hpos
        exact ⟨h1.trans (Nat.pow_le_pow_right (by norm_num) (hle.trans hjtop)),
          h2.trans (Nat.pow_le_pow_right (by norm_num) (hle.trans hjtop))⟩
  refine ⟨hfam, fun n ↦ ?_⟩
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
      change (Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev jtop (i + 1)) n).th
          (pieceFam Pr p R Nprev jtop (n + 1)).th).L ≤ 2 ^ p.M ∧
        (Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev jtop (i + 1)) n).om
          (pieceFam Pr p R Nprev jtop (n + 1)).om).L ≤ 2 ^ p.M
      exact ⟨max_le ih.1 (hfam (n + 1)).1, max_le ih.2 (hfam (n + 1)).2⟩

set_option maxHeartbeats 400000 in
-- 252841 heartbeats: 55 `positivity`, 23 `linarith`; 484-line proof, 20-line statement
/-- Time rows at the node of row O13 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_O13 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
            (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨c₁, hc₁2, N₁, hAP⟩ := timeRows_nodeColumn_ring_s_for_2_aux_allPieces g Pr β Cg hCg
  obtain ⟨k, hk1, c₀, hc₀2, Nv, hV⟩ := nodeRows_vM_recipe_ring g β Cg
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ, x = max c₀ c₁ := ⟨_, rfl⟩
  have hc₀c : c₀ ≤ c := hcdef ▸ le_max_left _ _
  have hc₁c : c₁ ≤ c := hcdef ▸ le_max_right _ _
  have hc2 : 2 ≤ c := hc₀2.trans hc₀c
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hc₁0 : 0 ≤ c₁ := by linarith
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hR0 : 0 < g.R₀ := g.R₀_pos
  obtain ⟨Nlam, hNlam⟩ := Layer.polylog_absorb c c (1 - 2 * β) (by linarith)
  obtain ⟨c', hc'⟩ : ∃ x : ℝ, x = c ^ k := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := hc' ▸ one_le_pow₀ hc1
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := hc2.trans hcc'
  have hc'0 : 0 ≤ c' := by linarith
  obtain ⟨W₁, hW₁⟩ : ∃ x : ℝ, x = (g.r₀ + g.R₀ / 2 + 1 + 1) * (7 * g.r₀ / 8)⁻¹ + 1 := ⟨_, rfl⟩
  have hW₁1 : 1 ≤ W₁ := by
    have h : 0 ≤ (g.r₀ + g.R₀ / 2 + 1 + 1) * (7 * g.r₀ / 8)⁻¹ := by positivity
    rw [hW₁]; linarith
  have hW₁0 : 0 ≤ W₁ := by linarith
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x =
      3 * c' ^ 6 * ((7 * g.r₀ / 8)⁻¹ * (2 * (2 * (2 ^ Mβ + 1) * (2 ^ Mβ + 1) * (3 * c' ^ 6)))) *
      (c' * ((Mβ : ℝ) * 2 ^ Mβ * c) * ((Mβ : ℝ) * 2 ^ Mβ * c)) * 32 * Layer.rowG c' m0β *
        (3 * c' ^ 6 * W₁ * c') ^ m0β * c ^ m0β := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; unfold Layer.rowG; positivity
  obtain ⟨E, hE⟩ : ∃ x : ℝ, x = c' + c + c + Cg + Cg * m0β + 1 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨A₀ + E + 1, by linarith, max (max N₁ Nv) (max Nlam (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hNv : Nv ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hNlamN : Nlam ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hGg := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hGg.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP2L : K.P ^ 2 ≤ L := hBT.planar.P2_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLLtot : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hLtot0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLLtot
  have hwf := hH.wf
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hGg.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hm0 : p.m0 = m0β := by rw [hm0β]; simp [Layer.LayerParams.m0, hpβ]
  have him : i ≤ m0β := hm0 ▸ him0
  have hMeq : p.M = Mβ := by rw [hMβ]; simp [Layer.LayerParams.M, hpβ]
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hM1 : 1 ≤ p.M := hj.trans hjM
  have hlc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog1 hc0
  have hlc₁ : Real.log p.N ^ c₁ ≤ Real.log p.N ^ c := Real.rpow_le_rpow_of_exponent_le hlog1 hc₁c
  have hlc₁0 : 0 ≤ Real.log p.N ^ c₁ := Real.rpow_nonneg hlog0 _
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by linarith
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (fun s ↦ (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0) =
        fun _ ↦ 0 := by
      rfl
    rw [hz]
    refine ⟨contDiffOn_const, fun j' _ t _ ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    simp
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  obtain ⟨aω, haω⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦
      (Mβ : ℝ) * (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 tt|)) := ⟨_, rfl⟩
  have haω0 : ∀ tt, 0 ≤ aω tt := fun tt ↦ by rw [haω]; positivity
  obtain ⟨ΛP, hΛP⟩ : ∃ x : ℝ, x = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨RP, hRP⟩ : ∃ x : ℝ, x = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hΛP0 : 0 ≤ ΛP := by rw [hΛP]; positivity
  have hRP0 : 0 ≤ RP := by rw [hRP]; positivity
  have hLamPlam : Layer.lamPow p 1 ≤ ΛP := by
    rw [hΛP]
    calc Layer.lamPow p 1 = 1 * Layer.lamPow p 1 := (one_mul _).symm
      _ ≤ (c * Real.log p.N ^ c) * Layer.lamPow p 1 :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hc1 hlc1) hlam0
  have hΛPN : ΛP ≤ p.N := by
    rw [hΛP]
    have h := hNlam p.N hNlamN
    have h2 : p.N ^ (1 - 2 * β) * Layer.lamPow p 1 = p.N := by
      unfold Layer.lamPow; rw [← Real.rpow_add hNpos, hpβ]; norm_num
    calc c * Real.log p.N ^ c * Layer.lamPow p 1 ≤
          p.N ^ (1 - 2 * β) * Layer.lamPow p 1 := mul_le_mul_of_nonneg_right h hlam0
      _ = p.N := h2
  have hRPle : L + K.P ^ 2 ≤ RP := by
    rw [hRP]
    calc L + K.P ^ 2 ≤ L + L := by linarith
      _ = 2 * L := by ring
      _ ≤ c * (L + bbar * B.sigma κ) := mul_le_mul hc2 hLLtot hL0 hc0
  have hmaj : ∀ (a : ℝ), 0 ≤ a → a ≤ (Mβ : ℝ) → ∀ (jj m : ℕ) (tt : ℝ),
      (a * (|B.nu κ p.N| * 2 ^ p.M * (c₁ * Real.log p.N ^ c₁ * |envScale p R 1 tt|))) *
        (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m *
          (Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj) ≤
      aω tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj) := by
    intro a _ haM jj m tt
    rw [haω, hΛP, hRP]
    have e1 : a * (|B.nu κ p.N| * 2 ^ p.M * (c₁ * Real.log p.N ^ c₁ * |envScale p R 1 tt|)) ≤
        (Mβ : ℝ) * (|B.nu κ p.N| * 2 ^ p.M * (c * Real.log p.N ^ c * |envScale p R 1 tt|)) :=
      mul_le_mul haM (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul hc₁c hlc₁ hlc₁0 hc0) (abs_nonneg _))
        (by positivity)) (by positivity) (by positivity)
    have e2 : (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m ≤
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul hc₁c hlc₁ hlc₁0 hc0) hlam0) m
    have e3 : Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj ≤
        Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj := by
      unfold Layer.rowG
      exact mul_le_mul (pow_le_pow_left₀ hc₁0 hc₁c _)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁c hLtot0) _)
        (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3
        (by unfold Layer.rowG; positivity) (by positivity)
  obtain ⟨hfam, hsum⟩ := hAP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hjM
      (0 + 1 + 2 * p.M) (by omega)
  have hMβr : (p.M : ℝ) = Mβ := by exact_mod_cast hMeq
  have hZrows : ∀ (l₁ : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev j j).om.g l₁ q') (i + 1)
      (0 + 1 + 2 * p.M)
      (fun jj m tt ↦ aω tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj)) := by
    intro l₁ q'
    refine Layer.nodeRows_mono ((hfam j l₁ q').2) le_rfl le_rfl fun jj _ m _ tt _ ↦ ?_
    have h := hmaj 1 zero_le_one (by rw [← hMβr]; exact_mod_cast hM1) jj m tt
    rw [one_mul] at h; exact h
  have hSrows : ∀ (n : ℕ), n ≤ p.M → ∀ (l₁ : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((sumTo (pieceFam Pr p R Nprev j) n).om.g l₁ q') (i + 1)
        (0 + 1 + 2 * p.M)
      (fun jj m tt ↦ aω tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj)) := by
    intro n hn l₁ q'
    refine Layer.nodeRows_mono ((hsum n l₁ q').2) le_rfl le_rfl fun jj _ m _ tt _ ↦ ?_
    exact hmaj n (Nat.cast_nonneg n) (by rw [← hMβr]; exact_mod_cast hn) jj m tt
  obtain ⟨aV, haV⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦ c' * Real.log p.N ^ c' * p.N⁻¹ * aω tt := ⟨_, rfl⟩
  have haV0 : ∀ tt, 0 ≤ aV tt := fun tt ↦ by rw [haV]; have := haω0 tt; positivity
  have hVrows : ∀ (P : Analysis.Pres),
      (∀ (l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) (P.g l₁ q') (i + 1) (0 + 1 + 2 * p.M)
      (fun jj m tt ↦ aω tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj))) →
      ∀ (l₁ : ℕ) (s' : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ)
        ((vMpres g B.xc p.M R.X p.N P 1).g l₁ s') (i + 1) 0
        (fun jj m tt ↦ aV tt * (c' * Real.log p.N ^ c' * ΛP) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
    intro P hProws l₁ s'
    have h :=
      (hV p hpβ hNv R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows c hc₀c P (i + 1) le_rfl 0
          (Nat.zero_le _) l₁ aω haω0
      ΛP RP hLamPlam hΛPN hRPle (hProws l₁) 1 s').1
    rw [haV, hc']; exact h
  have hV1 := hVrows (pieceFam Pr p R Nprev j j).om hZrows
  have hV2 := hVrows (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om (hSrows (j - 1) (by omega))
  have hQrows : ∀ (P : Analysis.Pres),
      (∀ (l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) (P.g l₁ q') (i + 1) (0 + 1 + 2 * p.M)
      (fun jj m tt ↦ aω tt * ΛP ^ m * (Layer.rowG c jj * RP ^ jj))) →
      ∀ (l₂ : ℕ) (s' : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Layer.omToTrig P).g l₂ s') (i + 1) 0
        (fun jj m tt ↦ aω tt * (c' * Real.log p.N ^ c' * ΛP) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
    intro P hProws l₂ s'
    have hre : ∀ q', Layer.NodeTimeRows (Icc t₁ B.τ) (P.g l₂ q') (i + 1) 0
        (fun jj m tt ↦ aω tt * (c' * Real.log p.N ^ c' * ΛP) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
      intro q'
      refine Layer.nodeRows_mono (hProws l₂ q') le_rfl (Nat.zero_le _) fun jj _ m hm tt _ ↦ ?_
      have hm0' : m = 0 := Nat.le_zero.mp hm
      subst hm0'
      simp only [pow_zero, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (haω0 tt)
      unfold Layer.rowG
      exact mul_le_mul (pow_le_pow_left₀ hc0 hcc' _)
          (pow_le_pow_left₀ hRP0 (le_mul_of_one_le_left hRP0 hc'1) _)
        (pow_nonneg hRP0 _) (by positivity)
    exact Layer.nodeRows_omToTrig ht₁τ P l₂ s' (hre 0) (hre 1)
  have hQ1 := hQrows (sumTo (pieceFam Pr p R Nprev j) j).om (hSrows j hjM)
  have hQ2 := hQrows (pieceFam Pr p R Nprev j j).om hZrows
  have hΛ'0 : 0 ≤ c' * Real.log p.N ^ c' * ΛP := by positivity
  have hcR0 : 0 ≤ c' * RP := by positivity
  have hM1prod :=
    Layer.nodeRows_presMul ht₁τ hc'2 (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1)
    (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om) l q haV0 haω0 hΛ'0 le_rfl hΛ'0
      le_rfl hcR0 le_rfl hcR0 le_rfl hV1 hQ1
  have hM2prod :=
    Layer.nodeRows_presMul ht₁τ hc'2
        (vMpres g B.xc p.M R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1)
    (Layer.omToTrig (pieceFam Pr p R Nprev j j).om) l q haV0 haω0 hΛ'0 le_rfl hΛ'0
      le_rfl hcR0 le_rfl
      hcR0 le_rfl hV2 hQ2
  obtain ⟨hLfam, hLsum⟩ := timeRows_nodeColumn_ring_s_for_2_aux_sumL Pr p R Nprev j hjM
  obtain ⟨Lb, hLb⟩ : ∃ x : ℝ, x = 2 ^ Mβ + 1 := ⟨_, rfl⟩
  have hLb0 : 0 ≤ Lb := by rw [hLb]; positivity
  have hLcap : ∀ (P : Analysis.Pres), P.L ≤ 2 ^ p.M → (P.L : ℝ) + 1 ≤ Lb := by
    intro P hP
    rw [hLb, ← hMeq]; exact_mod_cast Nat.add_le_add_right hP 1
  have hL11 : ((vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).L : ℝ) + 1 ≤ Lb :=
    hLcap _ (hLfam j).2
  have hL12 : ((Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om).L : ℝ) + 1 ≤ Lb :=
    hLcap _ (hLsum j).2
  have hL21 :
      ((vMpres g B.xc p.M R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1).L : ℝ) +
      1 ≤ Lb :=
    hLcap _ (hLsum (j - 1)).2
  have hL22 : ((Layer.omToTrig (pieceFam Pr p R Nprev j j).om).L : ℝ) + 1 ≤ Lb :=
    hLcap _ (hLfam j).2
  obtain ⟨aB, haB⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦ 2 * Lb * Lb * (3 * c' ^ 6 * (aV tt * aω tt)) :=
    ⟨_, rfl⟩
  have haB0 : ∀ tt, 0 ≤ aB tt := fun tt ↦ by rw [haB]; have := haV0 tt; have := haω0 tt; positivity
  have hprodB : ∀ {P Q : Analysis.Pres}, ((P.L : ℝ) + 1 ≤ Lb) → ((Q.L : ℝ) + 1 ≤ Lb) →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Analysis.Pres.mul P Q).g l q) (i + 1) 0
        (fun jj m tt ↦ (2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c' ^ 6 * (aV tt * aω tt))) *
          (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Analysis.Pres.mul P Q).g l q) (i + 1) 0
        (fun jj m tt ↦ aB tt * (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := by
    intro P Q hPL hQL h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun jj _ m _ tt _ ↦ ?_
    rw [haB]
    have h0 : 0 ≤ (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
        (Layer.rowG c' jj * (c' * RP) ^ jj) := by
      unfold Layer.rowG; positivity
    have h1 : 2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c' ^ 6 * (aV tt * aω tt)) ≤
        2 * Lb * Lb * (3 * c' ^ 6 * (aV tt * aω tt)) := by
      have := haV0 tt; have := haω0 tt
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hPL (by norm_num)) hQL
          (by positivity) (by positivity))
        (by positivity)
    calc 2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c' ^ 6 * (aV tt * aω tt)) *
          (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)
        = (2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c' ^ 6 * (aV tt * aω tt))) *
          ((2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := by ring
      _ ≤ (2 * Lb * Lb * (3 * c' ^ 6 * (aV tt * aω tt))) *
          ((2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
          (Layer.rowG c' jj * (c' * RP) ^ jj)) := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
  have hB1 := hprodB hL11 hL12 hM1prod
  have hB2 := hprodB hL21 hL22 hM2prod
  have hadd0 := Layer.nodeRows_presAdd ht₁τ _ _ l q hB1 hB2
  obtain ⟨aB2, haB2⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦ 2 * aB tt := ⟨_, rfl⟩
  have haB20 : ∀ tt, 0 ≤ aB2 tt := fun tt ↦ by rw [haB2]; have := haB0 tt; positivity
  have hadd := Layer.nodeRows_mono hadd0 le_rfl le_rfl (A' := fun jj m tt ↦
      aB2 tt * (2 * (c' * Real.log p.N ^ c' * ΛP)) ^ m *
      (Layer.rowG c' jj * (c' * RP) ^ jj)) fun jj _ m _ tt _ ↦ le_of_eq (by rw [haB2]; ring)
  obtain ⟨W, hW⟩ : ∃ x : ℝ, x = max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := hW ▸ le_max_left _ _
  have hW0 : 0 ≤ W := by linarith
  have hWle : W ≤ W₁ * K.P := by
    rw [hW]
    refine max_le (one_le_mul_of_one_le_of_one_le hW₁1 hP1) ?_
    rw [hW₁]
    have h7 : 0 ≤ (7 * g.r₀ / 8)⁻¹ := by positivity
    have hge : 0 ≤ g.r₀ + g.R₀ / 2 + 1 := by positivity
    have : (g.r₀ + g.R₀ / 2 + K.P + 1) ≤ (g.r₀ + g.R₀ / 2 + 1 + 1) * K.P := by
      calc g.r₀ + g.R₀ / 2 + K.P + 1 = (g.r₀ + g.R₀ / 2 + 1) * 1 + K.P := by ring
        _ ≤ (g.r₀ + g.R₀ / 2 + 1) * K.P + K.P := by
            have := mul_le_mul_of_nonneg_left hP1 hge; linarith only [this]
        _ = (g.r₀ + g.R₀ / 2 + 1 + 1) * K.P := by ring
    calc (g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹ ≤
          ((g.r₀ + g.R₀ / 2 + 1 + 1) * K.P) * (7 * g.r₀ / 8)⁻¹ :=
          mul_le_mul_of_nonneg_right this h7
      _ = ((g.r₀ + g.R₀ / 2 + 1 + 1) * (7 * g.r₀ / 8)⁻¹) * K.P := by ring
      _ ≤ ((g.r₀ + g.R₀ / 2 + 1 + 1) * (7 * g.r₀ / 8)⁻¹ + 1) * K.P :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hP0
  have hPM := trow_O11_s_cyl_2_aux_n_PMinvRRows hBT hwf 0 hc'2
  rw [← hW] at hPM
  have hPMw := Layer.nodeRows_sum_aux_neg ht₁τ (Layer.nodeRows_restrict ht₁τ ht₁a le_rfl hPM)
  obtain ⟨ΛT, hΛT⟩ : ∃ x : ℝ, x = 2 * (c' * Real.log p.N ^ c' * ΛP) + 36 * c' ^ 12 * W * 4 ^
      p.M * 1 := ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ x : ℝ, x = 3 * c' ^ 6 * W * (c' * RP) := ⟨_, rfl⟩
  have hΛr0 : 0 ≤ 36 * c' ^ 12 * W * 4 ^ p.M * 1 := by positivity
  have h2Λ0 : 0 ≤ 2 * (c' * Real.log p.N ^ c' * ΛP) := by positivity
  have hΛT1 : 2 * (c' * Real.log p.N ^ c' * ΛP) ≤ ΛT := by rw [hΛT]; linarith
  have hΛT2 : 36 * c' ^ 12 * W * 4 ^ p.M * 1 ≤ ΛT := by rw [hΛT]; linarith
  have hmaxL : max L 1 ≤ c' * RP := by
    refine max_le ?_ ?_
    · rw [hRP]
      calc L = 1 * (1 * L) := by ring
        _ ≤ c' * (c * (L + bbar * B.sigma κ)) :=
          mul_le_mul hc'1 (mul_le_mul hc1 hLLtot hL0 hc0) (by positivity) hc'0
    · rw [hRP]
      calc (1 : ℝ) = 1 * (1 * 1) := by ring
        _ ≤ c' * (c * (L + bbar * B.sigma κ)) :=
          mul_le_mul hc'1 (mul_le_mul hc1 (hL1.trans hLLtot) zero_le_one hc0) (by positivity) hc'0
  have hRr0 : 0 ≤ 3 * c' ^ 6 * W * max L 1 := by positivity
  have hRT1 : 3 * c' ^ 6 * W * max L 1 ≤ RT := by
    rw [hRT]; exact mul_le_mul_of_nonneg_left hmaxL (by positivity)
  have hRT2 : c' * RP ≤ RT := by
    rw [hRT]
    calc c' * RP = 1 * (c' * RP) := (one_mul _).symm
      _ ≤ (3 * c' ^ 6 * W) * (c' * RP) := by
          refine mul_le_mul_of_nonneg_right ?_ hcR0
          have h6 : (1 : ℝ) ≤ c' ^ 6 := one_le_pow₀ hc'1
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ 3 * c' ^ 6 * W := mul_le_mul (mul_le_mul (by norm_num) h6 zero_le_one (by norm_num))
                hW1 zero_le_one (by positivity)
  obtain ⟨af, haf⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ |(-1 : ℝ)| * (7 * g.r₀ / 8)⁻¹ := ⟨_, rfl⟩
  have haf0 : ∀ tt, 0 ≤ af tt := fun tt ↦ by rw [haf]; positivity
  have hPMs : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMinvR p.M t x) (i + 1) 0
      (fun jj m tt ↦ af tt * (36 * c' ^ 12 * W * 4 ^ p.M * 1) ^ m *
        (Layer.rowG c' jj * (3 * c' ^ 6 * W * max L 1) ^ jj)) := by
    refine Layer.nodeRows_mono hPMw le_rfl le_rfl fun jj _ m _ tt _ ↦ le_of_eq ?_
    rw [haf]; ring
  have hsmul := Layer.nodeRows_smulFun ht₁τ hc'2 (fun t x ↦ -B.PMinvR p.M t x) _ l q haf0 haB20 hΛr0
      hΛT2 h2Λ0 hΛT1 hRr0 hRT1 hcR0 hRT2
    hPMs hadd
  have hfin := Layer.nodeRows_Ppos _ l q hsmul
  have hfun :
      (fun s ↦ iteratedPartialDeriv []
        ((Analysis.Pres.Ppos (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR p.M t x)
      (Analysis.Pres.add (Analysis.Pres.mul
        (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1)
        (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1)
        (Layer.omToTrig (pieceFam Pr p R Nprev j j).om))))).g l q s) 0) =
      fun s ↦ (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 := by rfl
  refine ⟨?_, fun j' hj' t ht ↦ ?_⟩
  · have hsm := Layer.nodeRows_smooth ht₁τ hfin []
    rw [hfun] at hsm
    exact hsm
  have hj'm : j' ≤ m0β := hj'.trans him
  have hrowT := (Layer.nodeRows_mono hfin (Nat.le_succ i) le_rfl fun _ _ _ _ _ _ ↦ le_rfl).2 []
      (by simp) j' hj' t ht
  rw [hfun] at hrowT
  refine hrowT.trans ?_
  clear hrowT hfun hfin hsmul hPMs hPMw hPM hadd hB1 hB2 hprodB hM1prod hM2prod hQ1 hQ2 hQrows hV1
      hV2 hVrows hSrows hZrows hfam hsum hmaj
    hAP hV hbrows hNlam
  change 3 * c' ^ 6 * (af t * aB2 t) * (2 * ΛT) ^ (0 : ℕ) * (Layer.rowG c' j' * RT ^ j') ≤ _
  rw [pow_zero, mul_one, haf, haB2, haB, haV, haω, hRT, hRP, abs_neg, abs_one,
      one_mul, abs_of_nonneg hν0]
  dsimp only
  have hgr := (hA t (Icc_subset_Icc_left ht₁a ht)).1
  have hΘ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hes1 : 0 ≤ envScale p R 1 t := by unfold envScale; positivity
  have hea : |envScale p R 1 t| = envScale p R 1 t := abs_of_nonneg hes1
  rw [hea]
  have henv : envScale p R 1 t ≤ 32 * p.N ^ (-1 + p.β) := by
    have h := (hA t (Icc_subset_Icc_left ht₁a ht)).2
    have h1 : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; norm_num
    rw [h1]; exact h.trans (le_of_eq (by unfold Layer.LayerParams.thetaPark; norm_num))
  have hνN : B.nu κ p.N ≤ p.N * Real.log p.N ^ Cg :=
    hgauge ▸ timeRows_nodeColumn_ring_s_for_2_aux_nuLe p hGg
  have hPg : K.P ≤ Real.log p.N ^ Cg := hgauge ▸ hGg.P
  have h2M : (2 : ℝ) ^ p.M = 2 ^ Mβ := by rw [hMeq]
  rw [h2M]
  have hWg : W ≤ W₁ * Real.log p.N ^ Cg := hWle.trans (mul_le_mul_of_nonneg_left hPg hW₁0)
  have hWg1 : 1 ≤ W₁ * Real.log p.N ^ Cg := hW1.trans hWg
  have hX0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLtot0 _
  have hlCg0 : 0 ≤ Real.log p.N ^ Cg := Real.rpow_nonneg hlog0 _
  have hN0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hrate : Layer.rowG c' j' * (3 * c' ^ 6 * W * (c' * (c * (L + bbar * B.sigma κ)))) ^ j' ≤
      (Layer.rowG c' m0β * (3 * c' ^ 6 * W₁ * c') ^ m0β * c ^ m0β * Real.log p.N ^ (Cg * m0β)) *
        (L + bbar * B.sigma κ) ^ j' := by
    have hsplit : (3 * c' ^ 6 * W * (c' * (c * (L + bbar * B.sigma κ)))) ^ j' =
        (3 * c' ^ 6 * c') ^ j' * W ^ j' * c ^ j' * (L + bbar * B.sigma κ) ^ j' := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; ring_nf
    rw [hsplit]
    have h1 : Layer.rowG c' j' ≤ Layer.rowG c' m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc'1 (Nat.pow_le_pow_left (by omega) 2)
    have hb1 : (1 : ℝ) ≤ 3 * c' ^ 6 * c' := by
      have h6 : (1 : ℝ) ≤ c' ^ 6 := one_le_pow₀ hc'1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 3 * c' ^ 6 * c' := mul_le_mul (mul_le_mul (by norm_num) h6 zero_le_one (by norm_num))
            hc'1 zero_le_one (by positivity)
    have h2 : (3 * c' ^ 6 * c') ^ j' ≤ (3 * c' ^ 6 * c') ^ m0β := pow_le_pow_right₀ hb1 hj'm
    have h3 : W ^ j' ≤ (W₁ * Real.log p.N ^ Cg) ^ m0β :=
      (pow_le_pow_left₀ hW0 hWg j').trans (pow_le_pow_right₀ hWg1 hj'm)
    have h3' : (W₁ * Real.log p.N ^ Cg) ^ m0β = W₁ ^ m0β * Real.log p.N ^ (Cg * m0β) := by
      rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ Cg), ← Real.rpow_mul hlog0]
    have h4 : c ^ j' ≤ c ^ m0β := pow_le_pow_right₀ hc1 hj'm
    have hsplit2 : (3 * c' ^ 6 * W₁ * c') ^ m0β = (3 * c' ^ 6 * c') ^ m0β * W₁ ^ m0β := by
      rw [← mul_pow]; ring_nf
    rw [hsplit2]
    calc Layer.rowG c' j' * ((3 * c' ^ 6 * c') ^ j' * W ^ j' * c ^ j' * (L + bbar * B.sigma κ) ^ j')
        = (Layer.rowG c' j' * (3 * c' ^ 6 * c') ^ j' * W ^ j' * c ^ j') *
          (L + bbar * B.sigma κ) ^ j' := by ring
      _ ≤ (Layer.rowG c' m0β * (3 * c' ^ 6 * c') ^ m0β * (W₁ * Real.log p.N ^ Cg) ^ m0β * c ^ m0β) *
          (L + bbar * B.sigma κ) ^ j' := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          exact mul_le_mul (mul_le_mul
              (mul_le_mul h1 h2 (by positivity) (by unfold Layer.rowG; positivity)) h3
                (by positivity)
            (by unfold Layer.rowG; positivity)) h4 (by positivity)
              (by unfold Layer.rowG; positivity)
      _ = (Layer.rowG c' m0β * ((3 * c' ^ 6 * c') ^ m0β * W₁ ^ m0β) * c ^ m0β *
          Real.log p.N ^ (Cg * m0β)) * (L + bbar * B.sigma κ) ^ j' := by
          grind
  have hamp : p.N⁻¹ * (B.nu κ p.N * envScale p R 1 t) * (B.nu κ p.N * envScale p R 1 t) ≤
      B.nu κ p.N * (32 * Real.log p.N ^ Cg * envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    have h1 : p.N⁻¹ * B.nu κ p.N ≤ Real.log p.N ^ Cg := by
      rw [inv_mul_le_iff₀ hNpos]; exact hνN
    have hν1 : 0 ≤ B.nu κ p.N * envScale p R 1 t := mul_nonneg hν0 hes1
    calc p.N⁻¹ * (B.nu κ p.N * envScale p R 1 t) * (B.nu κ p.N * envScale p R 1 t)
        = (B.nu κ p.N * envScale p R 1 t) * ((p.N⁻¹ * B.nu κ p.N) * envScale p R 1 t) := by ring
      _ ≤ (B.nu κ p.N * envScale p R 1 t) * (Real.log p.N ^ Cg * (32 * p.N ^ (-1 + p.β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 henv hes1 hlCg0) hν1
      _ = B.nu κ p.N * (32 * Real.log p.N ^ Cg * envScale p R 1 t * p.N ^ (-1 + p.β)) := by ring
  have hLHS : 3 * c' ^ 6 * ((7 * g.r₀ / 8)⁻¹ * (2 * (2 * Lb * Lb * (3 * c' ^ 6 *
        (c' * Real.log p.N ^ c' * p.N⁻¹ *
          ((Mβ : ℝ) * (B.nu κ p.N * 2 ^ Mβ * (c * Real.log p.N ^ c * envScale p R 1 t))) *
          ((Mβ : ℝ) * (B.nu κ p.N * 2 ^ Mβ * (c * Real.log p.N ^ c * envScale p R 1 t)))))))) *
      (Layer.rowG c' j' * (3 * c' ^ 6 * W * (c' * (c * (L + bbar * B.sigma κ)))) ^ j')
      = (3 * c' ^ 6 * ((7 * g.r₀ / 8)⁻¹ * (2 * (2 * Lb * Lb * (3 * c' ^ 6)))) *
        (c' * ((Mβ : ℝ) * 2 ^ Mβ * c) * ((Mβ : ℝ) * 2 ^ Mβ * c))) *
        (Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c) *
        (p.N⁻¹ * (B.nu κ p.N * envScale p R 1 t) * (B.nu κ p.N * envScale p R 1 t)) *
        (Layer.rowG c' j' * (3 * c' ^ 6 * W * (c' * (c * (L + bbar * B.sigma κ)))) ^ j') := by ring
  rw [hLHS, hLb]
  have hK0 : 0 ≤ 3 * c' ^ 6 *
      ((7 * g.r₀ / 8)⁻¹ * (2 * (2 * (2 ^ Mβ + 1) * (2 ^ Mβ + 1) * (3 * c' ^ 6)))) *
      (c' * ((Mβ : ℝ) * 2 ^ Mβ * c) * ((Mβ : ℝ) * 2 ^ Mβ * c)) := by positivity
  have hl3 : 0 ≤ Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c := by positivity
  have step := mul_le_mul (mul_le_mul_of_nonneg_left hamp (mul_nonneg hK0 hl3)) hrate
      (by unfold Layer.rowG; positivity)
    (mul_nonneg (mul_nonneg hK0 hl3) (by positivity))
  refine step.trans ?_
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hlpos
  have hre :
      3 * c' ^ 6 * ((7 * g.r₀ / 8)⁻¹ * (2 * (2 * (2 ^ Mβ + 1) * (2 ^ Mβ + 1) * (3 * c' ^ 6)))) *
        (c' * ((Mβ : ℝ) * 2 ^ Mβ * c) * ((Mβ : ℝ) * 2 ^ Mβ * c)) *
        (Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c) *
        (B.nu κ p.N * (32 * Real.log p.N ^ Cg * envScale p R 1 t * p.N ^ (-1 + p.β))) *
        (Layer.rowG c' m0β * (3 * c' ^ 6 * W₁ * c') ^ m0β * c ^ m0β * Real.log p.N ^ (Cg * m0β) *
          (L + bbar * B.sigma κ) ^ j')
      = B.nu κ p.N * l * (A₀ * (Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c *
        Real.log p.N ^ Cg * Real.log p.N ^ (Cg * m0β)) *
      (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) * (1 / l) := by
    rw [hA₀]; field_simp
  rw [hre]
  have hinv : 1 / (l : ℝ) ≤ 1 := by rw [div_le_one hl0]; exact hl1
  have hνl : 0 ≤ B.nu κ p.N * l := by positivity
  have hlogpow : Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ Cg *
      Real.log p.N ^ (Cg * m0β) ≤
      Real.log p.N ^ (A₀ + E + 1) := by
    have hl := lt_of_lt_of_le one_pos hlog1
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl, hE]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [hA₀0])
  have hl5 : 0 ≤ Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ Cg *
      Real.log p.N ^ (Cg * m0β) := by positivity
  have hA₀le : A₀ ≤ A₀ + E + 1 := by linarith only [hE0]
  have hmain : A₀ * (Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ Cg *
      Real.log p.N ^ (Cg * m0β)) *
      (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) ≤
      (A₀ + E + 1) * Real.log p.N ^ (A₀ + E + 1) * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t *
        p.N ^ (-1 + p.β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hA₀le hlogpow hl5 (by linarith only [hA₀0, hE0])) hX0) hes1) hN0
  have hpos : 0 ≤ B.nu κ p.N * l *
      ((A₀ + E + 1) * Real.log p.N ^ (A₀ + E + 1) * (L + bbar * B.sigma κ) ^ j' *
      envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    have h0 : 0 ≤ A₀ + E + 1 := by linarith only [hA₀0, hE0]
    exact mul_nonneg hνl (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg h0 (Real.rpow_nonneg hlog0 _)) hX0) hes1) hN0)
  calc B.nu κ p.N * l * (A₀ *
      (Real.log p.N ^ c' * Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ Cg *
        Real.log p.N ^ (Cg * m0β)) *
        (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) * (1 / l)
      ≤ B.nu κ p.N * l * ((A₀ + E + 1) * Real.log p.N ^ (A₀ + E + 1) * (L + bbar * B.sigma κ) ^ j' *
        envScale p R 1 t * p.N ^ (-1 + p.β)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmain hνl) hinv (by positivity) hpos
    _ = _ := mul_one _

end Layer
end Ring
end EulerBlowup
