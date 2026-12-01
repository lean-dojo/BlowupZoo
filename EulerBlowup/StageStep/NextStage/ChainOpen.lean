/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles
import EulerBlowup.TowerEstimates.Angles
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.ChainOpen.BaseNode

/-!
# The open half of the ring chain step

If the carried facts hold at `ts`, they hold on `[ts, ts + ε)` for some `ε > 0` (`chainR_open`).
The proof reads its bounds from the Theorem R inputs and the records at `ts`, which are strictly
better than the carried facts: the ring carried conditions near `ts` (`chainR_open_aux_ring`), the
monotone clocks of the older layers and the child conditions (`chainR_open_aux_child`). The base
node bounds and the planar carried conditions are in
`EulerBlowup.StageStep.NextStage.ChainOpen.BaseNode`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The ring carried conditions near `ts`: the node and jet bounds of every layer, the base node and
jets, the total drift and the centre speed keep their bounds for `s` near `ts`. -/
private theorem chainR_open_aux_ring {Tr : TowerData g κc Pr} {Cg' Cgh' : ℝ → ℝ}
    {kk : ℕ} {ts t₁ : ℝ}
    (hts1 : ts ≤ t₁) (htkts : Tr.pl.t kk ≤ ts)
    (htin : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ ts) (htle : ∀ m, m ≤ kk → Tr.pl.t m ≤ ts) (ht0 : 0 ≤ ts)
    (hhalf : ∀ j, 1 ≤ j → j ≤ kk + 1 → Tr.gaugeL Cgh' j ≤ Tr.gaugeL Cg' j / 2)
    (hgpos : ∀ j, 1 ≤ j → j ≤ kk + 1 → 0 < Tr.gaugeL Cg' j)
    (hhalfExc : Tr.gaugeL (excLetter Cgh') 1 ≤ Tr.gaugeL Cg' 1 / 2)
    (hgposE : 0 < Tr.gaugeL (excLetter Cgh') 1)
    (hgposS : 0 < Tr.gaugeL (speedLetter Cgh') 1)
    (hspeedLe : Tr.gaugeL (speedLetter Cgh') 1 ≤ Tr.gaugeL (excLetter Cgh') 1)
    (hσ : ∀ m, m ≤ kk → 0 < Tr.pl.sigmaFlat m) (hN : ∀ m, 0 < Tr.pl.N m) (hk1 : 1 ≤ kk)
    (hcarR : (∀ m, 1 ≤ m → m ≤ kk → Tr.Lnode Cg' m (Tr.pl.tIn m) ts) ∧
      (∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) ts,
          ‖Tr.nodeRel (kk + 1) u‖ ≤ Tr.pl.N (kk + 1) ^ (-2 + 2 * Tr.betaL (kk + 1)) *
            Tr.gaugeL Cg' (kk + 1)) ∧
      (∀ m, 1 ≤ m → m ≤ kk + 1 → (m ≤ kk ∨ Tr.pl.tIn m < ts) → Tr.Ljets Cg' m (Tr.pl.tIn m) ts) ∧
      Tr.Lnode0 Cg' 0 ts ∧ Tr.LjetsBase Cg' 0 ts ∧
      Tr.dTot 0 ts ≤ Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ∧
      (∀ u ∈ Icc (Tr.pl.t kk) ts, ‖Tr.xcDot u‖ ≤
        16 * Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ^ 2))
    (hnodes : StageNodes Cgh' Tr kk ts)
    (hL0vel : ∀ u ∈ Icc ts t₁, ‖Tr.nodeRel 0 u‖ ≤
      2 * (2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1)) →
      (∀ v ∈ Icc 0 u, Tr.dTot 0 v ≤
        2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1)) →
      (∀ v ∈ Icc 0 u, |deriv Tr.pl.ψ v| ≤ 1) →
      ‖Tr.vNode 0 u‖ ≤ |Tr.pl.Om0 u| * (Tr.pl.N 1 ^ (-4 + 4 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ^ 3))
    (hψev : ∀ᶠ s in 𝓝[Icc ts t₁] ts, ∀ v ∈ Icc 0 s, |deriv Tr.pl.ψ v| ≤ 1)
    (hdTmono : MonotoneOn (fun u ↦ Tr.dTot 0 u) (Icc 0 t₁))
    (hvN : ∀ m, m ≤ kk → ContinuousWithinAt (fun u ↦ Tr.vNode m u) (Icc ts t₁) ts)
    (hxi : ∀ m, 1 ≤ m → m ≤ kk →
      ContinuousWithinAt (fun u ↦ Tr.pl.xi m u) (Icc ts t₁) ts ∧ Tr.pl.xi m ts ≠ 0)
    (hsV : ∀ m, m ≤ kk → Tr.pl.tIn (m + 1) ≤ ts →
      ContinuousWithinAt (fun u ↦ Tr.sepVec m u) (Icc ts t₁) ts)
    (hnR : ∀ m, m ≤ kk + 1 → ContinuousWithinAt (fun u ↦ Tr.nodeRel m u) (Icc ts t₁) ts)
    (hjets : ∀ m, m ≤ kk + 1 → ∀ j : ℕ,
      ContinuousWithinAt (fun u ↦ iteratedFDeriv ℝ j (Tr.Wlt m u) 0) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ iteratedFDeriv ℝ j (Tr.GamFlat m u) 0) (Icc ts t₁) ts ∧
      ∀ i : Fin 2, ContinuousWithinAt (fun u ↦ iteratedFDeriv ℝ j (fun x ↦ Tr.Vtil m u x i) 0)
        (Icc ts t₁) ts)
    (hcurv : ∀ m, 1 ≤ m → m ≤ kk + 1 →
      ContinuousWithinAt (fun u ↦ iteratedFDeriv ℝ 2 (Tr.pl.X m u) 0) (Icc ts t₁) ts)
    (hdT : ContinuousWithinAt (fun u ↦ Tr.dTot 0 u) (Icc ts t₁) ts)
    (hxcD : ContinuousWithinAt (fun u ↦ ‖Tr.xcDot u‖) (Icc ts t₁) ts) :
    ∀ᶠ s in 𝓝[Icc ts t₁] ts,
      (∀ m, 1 ≤ m → m ≤ kk → Tr.Lnode Cg' m (Tr.pl.tIn m) s) ∧
      (∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) s,
          ‖Tr.nodeRel (kk + 1) u‖ ≤ Tr.pl.N (kk + 1) ^ (-2 + 2 * Tr.betaL (kk + 1)) *
            Tr.gaugeL Cg' (kk + 1)) ∧
      (∀ m, 1 ≤ m → m ≤ kk + 1 → (m ≤ kk ∨ Tr.pl.tIn m < s) → Tr.Ljets Cg' m (Tr.pl.tIn m) s) ∧
      Tr.Lnode0 Cg' 0 s ∧ Tr.LjetsBase Cg' 0 s ∧
      Tr.dTot 0 s ≤ Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ∧
      (∀ u ∈ Icc (Tr.pl.t kk) s, ‖Tr.xcDot u‖ ≤
        16 * Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ^ 2) := by
  obtain ⟨hLc, hGc, _, hL0c, hJBc, _, hXc⟩ := hcarR
  obtain ⟨hLh, hGh, hJh', hL0h, hJBh, hdh, hXh, -⟩ := hnodes
  have hlt : ∀ j, 1 ≤ j → j ≤ kk + 1 → ∀ a : ℝ, 0 < a → a * Tr.gaugeL Cgh' j <
      a * Tr.gaugeL Cg' j :=
    fun j hj1 hj a ha ↦ by have := hhalf j hj1 hj; have := hgpos j hj1 hj; nlinarith
  have hlt' : ∀ j, 1 ≤ j → j ≤ kk + 1 → Tr.gaugeL Cgh' j < Tr.gaugeL Cg' j := fun j hj1 hj ↦ by
    grind
  have hrp : ∀ m (a : ℝ), 0 < Tr.pl.N m ^ a := fun m a ↦ Real.rpow_pos_of_pos (hN m) a
  have ejets : ∀ m M i, m ≤ kk + 1 → 1 ≤ i → i ≤ kk + 1 →
      (∀ j ≤ M, ‖iteratedFDeriv ℝ j (Tr.Wlt m ts) 0‖ ≤ Tr.gaugeL Cgh' i ∧
        ‖iteratedFDeriv ℝ j (Tr.GamFlat m ts) 0‖ ≤ Tr.gaugeL Cgh' i ∧
        ∀ c : Fin 2, ‖iteratedFDeriv ℝ j (fun x ↦ Tr.Vtil m ts x c) 0‖ ≤ Tr.gaugeL Cgh' i) →
      ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ j, j < M + 1 →
        ‖iteratedFDeriv ℝ j (Tr.Wlt m u) 0‖ < Tr.gaugeL Cg' i ∧
        ‖iteratedFDeriv ℝ j (Tr.GamFlat m u) 0‖ < Tr.gaugeL Cg' i ∧
        ∀ c : Fin 2, ‖iteratedFDeriv ℝ j (fun x ↦ Tr.Vtil m u x c) 0‖ < Tr.gaugeL Cg' i := by
    intro m M i hm hi1 hi hAt
    refine Tower.chain_open_aux_monotone_aux_fin fun j hj ↦ ?_
    have hjM : j ≤ M := by omega
    obtain ⟨hW, hG, hV⟩ := hjets m hm j
    obtain ⟨bW, bG, bV⟩ := hAt j hjM
    have a1 := Tower.chain_open_aux_monotone_aux_lt hW.norm (bW.trans_lt (hlt' i hi1 hi))
    have a2 := Tower.chain_open_aux_monotone_aux_lt hG.norm (bG.trans_lt (hlt' i hi1 hi))
    have a3 := Tower.chain_open_aux_monotone_aux_lt (hV 0).norm ((bV 0).trans_lt (hlt' i hi1 hi))
    have a4 := Tower.chain_open_aux_monotone_aux_lt (hV 1).norm ((bV 1).trans_lt (hlt' i hi1 hi))
    filter_upwards [a1, a2, a3, a4] with u h1 h2 h3 h4
    refine ⟨h1, h2, fun c ↦ ?_⟩
    fin_cases c
    · exact h3
    · exact h4
  have ejetsL : ∀ m, 1 ≤ m → m ≤ kk + 1 → ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ j, j < (Tr.pl.P m).M + 1 →
      ‖iteratedFDeriv ℝ j (Tr.Wlt m u) 0‖ < Tr.gaugeL Cg' m ∧
      ‖iteratedFDeriv ℝ j (Tr.GamFlat m u) 0‖ < Tr.gaugeL Cg' m ∧
      ∀ c : Fin 2, ‖iteratedFDeriv ℝ j (fun x ↦ Tr.Vtil m u x c) 0‖ < Tr.gaugeL Cg' m := by
    intro m h1 hm
    have hJ : Tr.Ljets Cgh' m (Tr.pl.tIn m) ts := hJh' m h1 hm (htin m hm)
    have htsE : ts ∈ Icc (Tr.pl.tIn m) ts := ⟨htin m hm, le_rfl⟩
    exact ejets m _ m (by omega) h1 hm fun j hj ↦
        ⟨hJ.vort ts htsE j hj, hJ.swirl ts htsE j hj, hJ.vel ts htsE j hj⟩
  have ejets0 := ejets 0 ((Tr.pl.P 1).M) 1 (Nat.zero_le _) le_rfl (by omega) fun j hj ↦
      hJBh ts ⟨ht0, le_rfl⟩ j hj
  have ecurv : ∀ m, 1 ≤ m → m ≤ kk + 1 → ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      ‖iteratedFDeriv ℝ 2 (Tr.pl.X m u) 0‖ < Tr.gaugeL Cg' m := by
    intro m h1 hm
    have hJ : Tr.Ljets Cgh' m (Tr.pl.tIn m) ts := hJh' m h1 hm (htin m hm)
    exact Tower.chain_open_aux_monotone_aux_lt (hcurv m h1 hm).norm
      ((hJ.curv ts ⟨htin m (by omega), le_rfl⟩).trans_lt (hlt' m h1 hm))
  have enode : ∀ m, 1 ≤ m → m ≤ kk → ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      ‖Tr.vNode m u‖ < Tr.pl.sigmaFlat m * Tr.pl.N m ^ (-2 + 3 / 2 * Tr.betaL m) * Tr.gaugeL Cg' m ∧
      |inner ℝ (Tr.xiHat m u) (Tr.vNode m u)| < Tr.pl.sigmaFlat m * Tr.pl.N m ^ (-2 + Tr.betaL m) *
          Tr.gaugeL Cg' m ∧
      |inner ℝ (Tr.xiHat m u) (Tr.vNode m u)| <
          Tr.pl.sigmaFlat m * Tr.pl.N m ^ (-2 + Tr.betaL m / 2) * Tr.gaugeL Cg' m ∧
      (Tr.pl.tIn (m + 1) ≤ u → Tr.Nprime m u * |Tr.sepPerp m u| <
          Tr.pl.N m ^ (-1 + 3 / 2 * Tr.betaL m) * Tr.gaugeL Cg' m) ∧
      (Tr.pl.tIn (m + 1) ≤ u → ‖Tr.sepVec m u‖ <
          Tr.pl.N m ^ (-2 + 2 * Tr.betaL m) * Tr.gaugeL Cg' m) ∧
      ‖Tr.nodeRel m u‖ < Tr.pl.N m ^ (-2 + 2 * Tr.betaL m) * Tr.gaugeL Cg' m := by
    intro m h1 hm
    have hLm := hLh m h1 hm
    have hpm : Tr.pl.t m ≤ ts := htle m hm
    have htsE : ts ∈ Icc (Tr.pl.tIn m) ts := ⟨htin m (by omega), le_rfl⟩
    have guard : ∀ {P : ℝ → Prop}, (Tr.pl.tIn (m + 1) ≤ ts → ∀ᶠ u in 𝓝[Icc ts t₁] ts, P u) →
        ∀ᶠ u in 𝓝[Icc ts t₁] ts, Tr.pl.tIn (m + 1) ≤ u → P u := by
      intro P h
      by_cases htn : Tr.pl.tIn (m + 1) ≤ ts
      · exact (h htn).mono fun u hu _ ↦ hu
      · exact (Tower.chain_open_aux_monotone_aux_lt
            (continuousWithinAt_id (s := Icc ts t₁) (x := ts)) (not_le.1 htn)).mono
          fun u hu hle ↦ absurd hle (not_le.2 hu)
    obtain ⟨hxc, hxz⟩ := hxi m h1 hm
    have hNc : ContinuousWithinAt (fun u ↦ Tr.Nprime m u) (Icc ts t₁) ts := hxc.norm
    have hN0 : Tr.Nprime m ts ≠ 0 := by unfold Tower.TowerData.Nprime; exact norm_ne_zero_iff.2 hxz
    have hhat : ContinuousWithinAt (fun u ↦ Tr.xiHat m u) (Icc ts t₁) ts := by
      unfold Tower.TowerData.xiHat; exact (hNc.inv₀ hN0).smul hxc
    have hinn : ContinuousWithinAt (fun u ↦ |inner ℝ (Tr.xiHat m u) (Tr.vNode m u)|)
        (Icc ts t₁) ts :=
      (hhat.inner (hvN m hm)).abs
    have hsp : Tr.pl.tIn (m + 1) ≤ ts →
        ContinuousWithinAt (fun u ↦ Tr.Nprime m u * |Tr.sepPerp m u|) (Icc ts t₁) ts :=
      fun htn ↦ by unfold Tower.TowerData.sepPerp; exact hNc.mul (hhat.inner (hsV m hm htn)).abs
    have hσm := hσ m hm
    have a1 := Tower.chain_open_aux_monotone_aux_lt (hvN m hm).norm
      ((hLm.vel hpm ts htsE).trans_lt (hlt m h1 (by omega) _ (mul_pos hσm (hrp m _))))
    have a2 := Tower.chain_open_aux_monotone_aux_lt hinn
      ((hLm.vel_normal hpm ts htsE).trans_lt (hlt m h1 (by omega) _ (mul_pos hσm (hrp m _))))
    have a3 := Tower.chain_open_aux_monotone_aux_lt hinn
      ((hLm.vel_normal_fine hpm ts htsE).trans_lt (hlt m h1 (by omega) _ (mul_pos hσm (hrp m _))))
    have a4 := guard fun htn ↦ Tower.chain_open_aux_monotone_aux_lt (hsp htn)
      ((hLm.sep_normal ts htsE htn).trans_lt (hlt m h1 (by omega) _ (hrp m _)))
    have a5 := guard fun htn ↦ Tower.chain_open_aux_monotone_aux_lt (hsV m hm htn).norm
      ((hLm.sep ts htsE htn).trans_lt (hlt m h1 (by omega) _ (hrp m _)))
    have a6 := Tower.chain_open_aux_monotone_aux_lt (hnR m (by omega)).norm
        ((hLm.dist ts htsE).trans_lt (hlt m h1 (by omega) _ (hrp m _)))
    filter_upwards [a1, a2, a3, a4, a5, a6] with u h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have e0 : ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      ‖Tr.nodeRel (kk + 1) u‖ < Tr.pl.N (kk + 1) ^ (-2 + 2 * Tr.betaL (kk + 1)) *
        Tr.gaugeL Cg' (kk + 1) ∧
      ‖Tr.sepVec 0 u‖ < 2 * Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ∧
      ‖Tr.nodeRel 0 u‖ < 2 * Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ∧
      Tr.dTot 0 u < Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ∧
      ‖Tr.xcDot u‖ < 16 * Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL Cg' 1 ^ 2 ∧
      ‖Tr.nodeRel 0 u‖ <
        2 * (2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1)) ∧
      Tr.dTot 0 u < 2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1) := by
    have htsE : ts ∈ Icc (0 : ℝ) ts := ⟨ht0, le_rfl⟩
    have h11 : 1 ≤ kk + 1 := by omega
    have hDposE : 0 < Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1 :=
      mul_pos (hrp 1 _) hgposE
    have hEC : Tr.gaugeL (excLetter Cgh') 1 < Tr.gaugeL Cg' 1 := by
      linarith [hhalfExc, hgpos 1 le_rfl h11]
    have a6 := Tower.chain_open_aux_monotone_aux_lt (hnR 0 (Nat.zero_le _)).norm
      (show ‖Tr.nodeRel 0 ts‖ <
        2 * (2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1)) by
        have := hL0h.dist ts htsE; nlinarith)
    have a7 := Tower.chain_open_aux_monotone_aux_lt hdT
      (show Tr.dTot 0 ts < 2 * (Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) *
        Tr.gaugeL (excLetter Cgh') 1) by linarith [hdh, hDposE])
    have aD := Tower.chain_open_aux_monotone_aux_lt (hnR (kk + 1) le_rfl).norm
      ((hGh.dist ts ⟨htin (kk + 1) le_rfl, le_rfl⟩).trans_lt
        (hlt (kk + 1) (by omega) le_rfl _ (hrp _ _)))
    have a1 := Tower.chain_open_aux_monotone_aux_lt (hsV 0 (by omega) (htin 1 (by omega))).norm
      ((hL0h.sep ts htsE (htin 1 (by omega))).trans_lt
        (mul_lt_mul_of_pos_left hEC (mul_pos two_pos (hrp 1 _))))
    have a2 := Tower.chain_open_aux_monotone_aux_lt (hnR 0 (Nat.zero_le _)).norm
      ((hL0h.dist ts htsE).trans_lt (mul_lt_mul_of_pos_left hEC (mul_pos two_pos (hrp 1 _))))
    have a3 := Tower.chain_open_aux_monotone_aux_lt hdT
      (hdh.trans_lt (mul_lt_mul_of_pos_left hEC (hrp 1 _)))
    have a4 := Tower.chain_open_aux_monotone_aux_lt hxcD
      ((hXh ts ⟨htkts, le_rfl⟩).trans_lt (mul_lt_mul_of_pos_left
        (show Tr.gaugeL (speedLetter Cgh') 1 ^ 2 <
          Tr.gaugeL Cg' 1 ^ 2 by nlinarith [hspeedLe, hEC, hgposS])
          (mul_pos (by norm_num) (hrp 1 _))))
    filter_upwards [aD, a1, a2, a3, a4, a6, a7] with u hD h1 h2 h3 h4 h6 h7
    exact ⟨hD, h1, h2, h3, h4, h6, h7⟩
  have hall := Tower.chain_open_aux_monotone_aux_Icc
    ((((Tower.chain_open_aux_monotone_aux_fin fun m (hm : m < kk + 2) ↦
        show ∀ᶠ u in 𝓝[Icc ts t₁] ts, 1 ≤ m → _ from by
          by_cases h1 : 1 ≤ m
          · exact ((ejetsL m h1 (by omega)).and (ecurv m h1 (by omega))).mono fun u hu _ ↦ hu
          · exact Filter.Eventually.of_forall fun u h ↦ absurd h h1).and
      (Tower.chain_open_aux_monotone_aux_fin fun m (hm : m < kk + 1) ↦
        show ∀ᶠ u in 𝓝[Icc ts t₁] ts, 1 ≤ m → _ from by
          by_cases h1 : 1 ≤ m
          · exact (enode m h1 (by omega)).mono fun u hu _ ↦ hu
          · exact Filter.Eventually.of_forall fun u h ↦ absurd h h1)).and e0).and ejets0)
  filter_upwards [hall, self_mem_nhdsWithin, hψev] with s hs hsI hψs
  have FJ := fun u (hu : u ∈ Icc ts s) m (h1 : 1 ≤ m) (hm : m ≤ kk + 1) ↦
      ((hs u hu).1.1.1 m (by omega) h1).1
  have FC := fun u (hu : u ∈ Icc ts s) m (h1 : 1 ≤ m) (hm : m ≤ kk + 1) ↦
      ((hs u hu).1.1.1 m (by omega) h1).2
  have FN := fun u (hu : u ∈ Icc ts s) m (h1 : 1 ≤ m) (hm : m ≤ kk) ↦
      (hs u hu).1.1.2 m (by omega) h1
  have F0 := fun u (hu : u ∈ Icc ts s) ↦ (hs u hu).1.2
  have FB := fun u (hu : u ∈ Icc ts s) ↦ (hs u hu).2
  have hle' : ∀ j, 1 ≤ j → j ≤ kk + 1 → Tr.gaugeL Cgh' j ≤ Tr.gaugeL Cg' j := fun j hj1 hj ↦ by
    have := hhalf j hj1 hj; have := hgpos j hj1 hj; linarith
  have hJts : ∀ m, 1 ≤ m → m ≤ kk + 1 → Tr.Ljets Cg' m (Tr.pl.tIn m) ts := by
    intro m h1 hm
    have hJ := hJh' m h1 hm (htin m hm)
    exact ⟨fun u hu j hj ↦ (hJ.vort u hu j hj).trans (hle' m h1 hm), fun u hu j hj ↦
        (hJ.swirl u hu j hj).trans (hle' m h1 hm),
      fun u hu j hj i ↦ (hJ.vel u hu j hj i).trans (hle' m h1 hm), fun u hu ↦
        (hJ.curv u hu).trans (hle' m h1 hm)⟩
  have hLjets : ∀ m, 1 ≤ m → m ≤ kk + 1 → ∀ s₀, Tr.Ljets Cg' m s₀ ts → Tr.Ljets Cg' m s₀ s := by
    intro m h1 hm s₀ hJ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Tower.chain_open_aux_split hJ.vort fun u hu j hj ↦
          ((FJ u hu m h1 hm) j (Nat.lt_succ_of_le hj)).1.le
    · exact Tower.chain_open_aux_split hJ.swirl fun u hu j hj ↦
          ((FJ u hu m h1 hm) j (Nat.lt_succ_of_le hj)).2.1.le
    · exact Tower.chain_open_aux_split hJ.vel fun u hu j hj i ↦
          (((FJ u hu m h1 hm) j (Nat.lt_succ_of_le hj)).2.2 i).le
    · exact Tower.chain_open_aux_split hJ.curv fun u hu ↦ (FC u hu m h1 hm).le
  refine ⟨fun m h1 hm ↦ ?_, ?_,
    fun m h1 hm _ ↦ hLjets m h1 hm _ (hJts m h1 hm), ?_, ?_, (F0 s ⟨hsI.1, le_rfl⟩).2.2.2.1.le, ?_⟩
  · have hL := hLc m h1 hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ ↦ Tower.chain_open_aux_split (hL.vel (htle m hm)) fun u hu ↦
          (FN u hu m h1 hm).1.le
    · exact fun _ ↦ Tower.chain_open_aux_split (hL.vel_normal (htle m hm)) fun u hu ↦
          (FN u hu m h1 hm).2.1.le
    · exact fun _ ↦ Tower.chain_open_aux_split (hL.vel_normal_fine (htle m hm)) fun u hu ↦
          (FN u hu m h1 hm).2.2.1.le
    · exact Tower.chain_open_aux_split hL.sep_normal fun u hu hg ↦ ((FN u hu m h1 hm).2.2.2.1 hg).le
    · exact Tower.chain_open_aux_split hL.sep fun u hu hg ↦ ((FN u hu m h1 hm).2.2.2.2.1 hg).le
    · exact Tower.chain_open_aux_split hL.dist fun u hu ↦ (FN u hu m h1 hm).2.2.2.2.2.le
  · exact Tower.chain_open_aux_split hGc fun u hu ↦ (F0 u hu).1.le
  · refine ⟨?_, ?_, ?_⟩
    · exact Tower.chain_open_aux_split hL0c.vel fun u hu ↦
        hL0vel u ⟨hu.1, hu.2.trans hsI.2⟩ (F0 u hu).2.2.2.2.2.1.le (fun v hv ↦ by
          rcases le_or_gt v ts with hvts | hvts
          · have hm := hdTmono ⟨hv.1, hvts.trans hts1⟩ ⟨ht0, hts1⟩ hvts
            have hP : 0 < Tr.pl.N 1 ^ (-2 + 2 * Tr.betaL 1) * Tr.gaugeL (excLetter Cgh') 1 :=
              mul_pos (hrp 1 _) hgposE
            simp only at hm; linarith [hdh]
          · exact ((F0 v ⟨hvts.le, hv.2.trans hu.2⟩).2.2.2.2.2.2).le)
          fun v hv ↦ hψs v ⟨hv.1, hv.2.trans hu.2⟩
    · exact Tower.chain_open_aux_split hL0c.sep fun u hu _ ↦ (F0 u hu).2.1.le
    · exact Tower.chain_open_aux_split hL0c.dist fun u hu ↦ (F0 u hu).2.2.1.le
  · exact Tower.chain_open_aux_split hJBc fun u hu j hj ↦
      ⟨((FB u hu) j (Nat.lt_succ_of_le hj)).1.le, ((FB u hu) j (Nat.lt_succ_of_le hj)).2.1.le,
        fun i ↦ (((FB u hu) j (Nat.lt_succ_of_le hj)).2.2 i).le⟩
  · exact Tower.chain_open_aux_split hXc fun u hu ↦ (F0 u hu).2.2.2.2.1.le

/-- The clocks of the older layers do not decrease just after `ts`. -/
private theorem chainR_open_aux_monotone {pde : PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    {T₀ Tr : TowerData g κc Pr}
    {bb : RingBaseParams g} {Kth : ThrConsts} {kk : ℕ} {cc : Tower.ControlMember Tower.flatScheme}
    {βn Λn aPn ts : ℝ} {Cg' Cε' : ℝ → ℝ} {C : ℕ → ℝ} {εr : ℝ}
    (H : RInputsRing pde Kop T₀ Tr bb Kth kk cc βn Λn aPn ts Cg' Cε' C εr) {t₁ : ℝ}
    (hts : ts ∈ Icc (T₀.pl.t kk) t₁) (hκ : 0 < κc)
    (hsmooth : ContDiffOn ℝ ∞ Tr.pl.ψ (Icc 0 t₁)) (hψts : |Tr.pl.ψ ts| < 1 / 4)
    (hkinT : ∀ m, 1 ≤ m → m ≤ kk → ∃ R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m t₁),
      Tr.IsKinOnRing m t₁ R)
    (hμ : ∀ m, 1 ≤ m → m ≤ kk → ContinuousOn (Tr.nbg m t₁).mu (Icc (Tr.pl.tIn m) t₁))
    (hκC : ∀ m, 1 ≤ m → m + 1 ≤ kk →
      ContinuousWithinAt (Tr.nbg m t₁).kappaC (Icc ts t₁) ts ∧ 0 < (Tr.nbg m t₁).kappaC ts)
    (hc1 : ∀ m, m ≤ kk →
      ContinuousOn (Tr.pl.Omega m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (Tr.pl.Agrad m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc (T₀.pl.t kk) t₁))
    (hc2 : ∀ m, m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.tauTilt m) (Icc ts t₁) ts ∧
      ContinuousWithinAt (Tr.pl.delta m) (Icc ts t₁) ts)
    (hphic : ∀ m, m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.phiAng m) (Icc ts t₁) ts)
    (hxiNc : ∀ m, m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.xiN m) (Icc ts t₁) ts)
    (hGW : ∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (Tr.pl.whatD m) (Icc (T₀.pl.t kk) t₁)) :
    ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ m, m + 1 ≤ kk → Tr.pl.clock m ts ≤ Tr.pl.clock m u := by
  have hSR := H.state.1
  have hA := H.run.1.pl
  have htk' : Tr.pl.t kk = T₀.pl.t kk := (hA.times kk le_rfl).1
  have hle : ∀ i j, i ≤ j → j ≤ kk → Tr.pl.t i ≤ Tr.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have htk : Tr.pl.t kk ≤ ts := htk' ▸ hts.1
  have ht0 : 0 ≤ T₀.pl.t kk := by rw [← htk', ← hSR.t_zero]; exact hle 0 kk (Nat.zero_le _) le_rfl
  obtain ⟨hang, hnz⟩ := H.angles
  have htsI : ts ∈ Icc (Tr.pl.t kk) ts := ⟨htk, le_rfl⟩
  have hψ := H.durations.2.2.2.2.1
  suffices hfin : ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ m, m < kk → Tr.pl.clock m ts ≤ Tr.pl.clock m u by grind
  apply Tower.chain_open_aux_monotone_aux_fin
  intro m hmk
  have hm : m + 1 ≤ kk := hmk
  have cwa : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ Tower.chain_open_aux_monotone_aux_cwa hf ha hts.2
  have hψm := hψ (m + 1) (by omega) hm
  obtain ⟨-, -, -, -, hτ0, hτhi, -⟩ := hang m hm ts htsI
  have hτlt : Tr.pl.tauTilt m ts < 0.312 * Tr.pl.psi0 (m + 1) := by
    norm_num at hτhi ⊢; nlinarith [hψm.1]
  have htm : Tr.pl.t m ≤ ts := (hle m kk (by omega) le_rfl).trans htk
  obtain ⟨hΘneg, -, -⟩ := H.feed m (by omega) ts ⟨htm, le_rfl⟩
  obtain ⟨hz, hphi⟩ := hnz m (by omega) ts htsI
  have hΩc : ContinuousWithinAt (Tr.pl.Omega m) (Icc ts t₁) ts := cwa (hc1 m (by omega)).1 hts.1
  have hτc : ContinuousWithinAt (Tr.pl.tauTilt m) (Icc ts t₁) ts := (hc2 m hm).1
  have hΘc : ContinuousWithinAt (Tr.pl.Theta m) (Icc ts t₁) ts := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have heq : Tr.pl.Theta 0 = fun _ ↦ Tr.pl.base.Theta0 := by
        funext s; simp [Tower.TowerData.Theta]
      rw [heq]; exact continuousWithinAt_const
    · have heq : Tr.pl.Theta m = fun s ↦
          Tower.TowerData.sgnAmp * (Tr.pl.ramp m s * (Tr.pl.P m).thetaSeed * Tr.pl.growth m s) := by
        funext s; simp [Tower.TowerData.Theta, Nat.pos_iff_ne_zero.1 hpos]
      have hramp : Continuous (Tr.pl.ramp m) :=
        Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hG : ContinuousWithinAt (Tr.pl.growth m) (Icc ts t₁) ts :=
        cwa (hGW m hpos (by omega)).1 hts.1
      rw [heq]
      exact continuousWithinAt_const.mul
          ((hramp.continuousWithinAt.mul continuousWithinAt_const).mul hG)
  have ev2 := Tower.chain_open_aux_monotone_aux_lt hΘc hΘneg
  have ev4 := Tower.chain_open_aux_monotone_aux_gt hτc hτ0
  have ev5 := Tower.chain_open_aux_monotone_aux_lt hτc hτlt
  have ev6 := Tower.chain_open_aux_monotone_aux_gt (hphic m hm) hphi.1
  have ev7 : ∀ᶠ v in 𝓝[Icc ts t₁] ts, Tr.pl.xiN m v ≠ 0 :=
    ((hxiNc m hm).norm.eventually_ne (norm_ne_zero_iff.2 hz)).mono fun v hv h ↦
      hv (by rw [h, norm_zero])
  have ev8 : ∀ᶠ v in 𝓝[Icc ts t₁] ts, 1 ≤ m → 0 < (Tr.nbg m t₁).kappaC v := by
    by_cases h1 : 1 ≤ m
    · exact (Tower.chain_open_aux_monotone_aux_gt (hκC m h1 hm).1 (hκC m h1 hm).2).mono
          fun v hv _ ↦ hv
    · exact Filter.Eventually.of_forall fun v h ↦ absurd h h1
  have ev9 : ∀ᶠ v in 𝓝[Icc ts t₁] ts, |Tr.pl.ψ v| < Real.pi / 2 := by
    have hψc : ContinuousWithinAt Tr.pl.ψ (Icc ts t₁) ts :=
      cwa (hsmooth.continuousOn.mono (Icc_subset_Icc (ht0.trans hts.1) le_rfl)) le_rfl
    exact Tower.chain_open_aux_monotone_aux_lt
        (continuous_abs.continuousAt.comp_continuousWithinAt hψc)
      (by linarith [Real.pi_gt_three] : |Tr.pl.ψ ts| < Real.pi / 2)
  have evI :=
    Tower.chain_open_aux_monotone_aux_Icc
        ((ev2.and (ev4.and ev5)).and (((ev6.and ev7).and ev8).and ev9))
  filter_upwards [evI, self_mem_nhdsWithin] with u hu huI
  have hcontΩ : ContinuousOn (Tr.pl.Omega m) (Icc ts u) :=
    (hc1 m (by omega)).1.mono (Icc_subset_Icc hts.1 huI.2)
  have hode : ∀ v ∈ Ioo ts u, ∃ r : ℝ, HasDerivAt (Tr.pl.Omega m) r v ∧ 0 ≤ r := by
    intro v hv
    have hvt₁ : v < t₁ := lt_of_lt_of_le hv.2 huI.2
    obtain ⟨⟨hΘv, hτ0v, hτ1v⟩, ⟨⟨hφv, hzv⟩, hκv⟩, hψv⟩ := hu v ⟨hv.1.le, hv.2.le⟩
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hψc0 : ContinuousOn Tr.pl.ψ (Icc 0 t₁) := hsmooth.continuousOn
      have hsinc : ContinuousOn (fun τ ↦ Real.sin (Tr.pl.ψ τ)) (Icc 0 t₁) :=
        Real.continuous_sin.comp_continuousOn hψc0
      have hΩdef : Tr.pl.Omega 0 = fun s ↦ κc * Tr.pl.base.A0 * ∫ τ in (0 : ℝ)..s,
          Real.sin (Tr.pl.ψ τ) := by
        rfl
      have hv0 : 0 < v := lt_of_le_of_lt (ht0.trans hts.1) hv.1
      have hint : IntervalIntegrable (fun τ ↦ Real.sin (Tr.pl.ψ τ)) MeasureTheory.volume 0 v :=
        (hsinc.mono (Icc_subset_Icc_right hvt₁.le)).intervalIntegrable_of_Icc hv0.le
      have hF : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (Tr.pl.ψ τ))
          (Real.sin (Tr.pl.ψ v)) v := by
        apply intervalIntegral.integral_hasDerivAt_right hint
        · exact (hsinc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hv0, hvt₁⟩
        · exact hsinc.continuousAt (Icc_mem_nhds hv0 hvt₁)
      refine ⟨κc * Tr.pl.base.A0 * Real.sin (Tr.pl.ψ v), by rw [hΩdef]; exact hF.const_mul _, ?_⟩
      have hψ1 := hψ 1 le_rfl (by omega)
      have hτψ : Tr.pl.tauTilt 0 v = Tr.pl.ψ v :=
        Tower.chain_closed_aux_base_tilt Tr.pl v ⟨by linarith [(abs_lt.1 hψv).1, Real.pi_gt_three],
          by linarith [(abs_lt.1 hψv).2, Real.pi_gt_three]⟩
      have hA0 : 0 ≤ Tr.pl.base.A0 := zero_le_one.trans Tr.pl.base.A0_ge
      have hs : 0 ≤ Real.sin (Tr.pl.ψ v) := by
        rw [← hτψ]
        exact Real.sin_nonneg_of_nonneg_of_le_pi hτ0v.le (by nlinarith [Real.pi_gt_three, hψ1.2])
      exact mul_nonneg (mul_nonneg hκ.le hA0) hs
    · obtain ⟨R, hK⟩ := hkinT m hpos (by omega)
      have hm0 : m ≠ 0 := by omega
      have hN : 0 < Tr.pl.N (m - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos Tr.pl (m - 1)
      have hramp_end := hSR.ramp_end m hpos (by omega)
      have hst : Tr.pl.tIn m < v := by
        have : Tr.pl.tIn m + (Tr.pl.N (m - 1))⁻¹ ≤ Tr.pl.t m := hramp_end
        have hinv : 0 < (Tr.pl.N (m - 1))⁻¹ := inv_pos.2 hN
        linarith [htm, hv.1]
      have hvJ : v ∈ Icc (Tr.pl.tIn m) t₁ := ⟨hst.le, hvt₁.le⟩
      have hsJ : Tr.pl.tIn m ∈ Icc (Tr.pl.tIn m) t₁ := ⟨le_rfl, hst.le.trans hvt₁.le⟩
      have hJ : Icc (Tr.pl.tIn m) t₁ ∈ nhds v := Icc_mem_nhds hst hvt₁
      have hramp : ∀ᶠ τ in nhds v, Tr.pl.ramp m τ = 1 := by
        have h1v : Tr.pl.tIn m + (Tr.pl.N (m - 1))⁻¹ < v := by linarith [htm, hv.1]
        filter_upwards [Ioi_mem_nhds h1v] with τ hτ
        unfold Tower.TowerData.ramp
        apply Pr.hw.one
        have h1 : (Tr.pl.N (m - 1))⁻¹ < τ - Tr.pl.tIn m := by have := Set.mem_Ioi.1 hτ; linarith
        have h2 := mul_lt_mul_of_pos_left h1 hN
        rw [mul_inv_cancel₀ hN.ne'] at h2
        exact h2.le
      have hprop := (Layer.Rtil_prop R (hμ m hpos (by omega))).eqn (Tr.pl.tIn m) hsJ v hvJ
      have hRT : HasDerivWithinAt (fun τ ↦ Tr.pl.Rhat m τ (Tr.pl.tIn m))
          ((((Tr.nbg m t₁).sigma κc • Layer.ampGen (R.ac v) (R.bc v))).comp
            (R.Rtil v (Tr.pl.tIn m)))
            (Icc (Tr.pl.tIn m) t₁) v :=
        hprop.congr_of_mem (fun τ hτ ↦ (hK.Rtil_eq (Tr.pl.tIn m) hsJ τ hτ).symm) hvJ
      have hRY : Tr.pl.Rhat m v (Tr.pl.tIn m) = R.Rtil v (Tr.pl.tIn m) :=
        (hK.Rtil_eq _ hsJ _ hvJ).symm
      have hvec : HasDerivWithinAt (fun τ ↦ Tr.pl.Rhat m τ (Tr.pl.tIn m) (e 0))
          (((((Tr.nbg m t₁).sigma κc • Layer.ampGen (R.ac v) (R.bc v))).comp
            (R.Rtil v (Tr.pl.tIn m))) (e 0))
          (Icc (Tr.pl.tIn m) t₁) v := by
        simpa using hRT.clm_apply (hasDerivWithinAt_const v (Icc (Tr.pl.tIn m) t₁) (e 0))
      have hwhat : HasDerivWithinAt (Tr.pl.whatD m)
          ((Tr.nbg m t₁).sigma κc * (R.bc v * Tr.pl.growth m v)) (Icc (Tr.pl.tIn m) t₁) v := by
        have hg := Tower.hasDerivWithinAt_apply_coord hvec 1
        have hfun : Tr.pl.whatD m = fun τ ↦ Tr.pl.Rhat m τ (Tr.pl.tIn m) (e 0) 1 := rfl
        rw [hfun]
        refine hg.congr_deriv ?_
        rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
          (ampGen_opNorm_apply_aux _ _ _).2, ← hRY]
        rfl
      have hOmega_ev : Tr.pl.Omega m =ᶠ[nhds v]
          fun τ ↦ Tower.TowerData.sgnAmp *
            (Tr.pl.nu m * (1 * (Tr.pl.P m).thetaSeed * Tr.pl.whatD m τ)) := by
        filter_upwards [hramp] with τ hτ
        rw [Tower.TowerData.Omega, ite_eq_right hm0, hτ]
      have hOmAt : HasDerivAt (Tr.pl.Omega m)
          (Tower.TowerData.sgnAmp * (Tr.pl.nu m * (1 * (Tr.pl.P m).thetaSeed *
            ((Tr.nbg m t₁).sigma κc * (R.bc v * Tr.pl.growth m v))))) v :=
        ((((hwhat.hasDerivAt hJ).const_mul (1 * (Tr.pl.P m).thetaSeed)).const_mul
          (Tr.pl.nu m)).const_mul
          Tower.TowerData.sgnAmp).congr_of_eventuallyEq hOmega_ev
      refine ⟨_, hOmAt, ?_⟩
      have hΘv' : Tr.pl.Theta m v =
          Tower.TowerData.sgnAmp * (1 * (Tr.pl.P m).thetaSeed * Tr.pl.growth m v) := by
        rw [Tower.TowerData.Theta, ite_eq_right hm0, hramp.self_of_nhds]
      have hre : Tower.TowerData.sgnAmp * (Tr.pl.nu m * (1 * (Tr.pl.P m).thetaSeed *
            ((Tr.nbg m t₁).sigma κc * (R.bc v * Tr.pl.growth m v)))) =
          (Tr.pl.nu m * (Tr.nbg m t₁).sigma κc) * (R.bc v * Tr.pl.Theta m v) := by rw [hΘv']; ring
      rw [hre]
      have hν : 0 ≤ Tr.pl.nu m := by
        unfold Tower.TowerData.nu; exact mul_nonneg
            (TowerEstimates.TowerData.amp_ode_aux_N_pos Tr.pl m).le
            (Real.sqrt_nonneg _)
      have hσ : 0 ≤ (Tr.nbg m t₁).sigma κc := Real.sqrt_nonneg _
      refine mul_nonneg (mul_nonneg hν hσ) ?_
      have hex := hK.exact v hvJ
      have hb0 : R.b0 v = Tr.pl.xiN m v 0 := by
        change Layer.bCoef R.Xt v = _
        rw [Layer.bCoef, ← show R.xiN v = Layer.xiN R.Xt v from rfl, ← hK.xiN_eq v hvJ]
      have hbd : R.bd v = (Tr.nbg m t₁).kappaC v * R.b0 v / κc := by
        have h2 := hex.2
        have : R.b v = R.bd v := rfl
        rw [this] at h2
        field_simp; linarith
      obtain ⟨hcos, -, harg⟩ := TowerEstimates.tilt_geometry (Tr.pl.xiN m v) hzv
      have hφ : Tr.pl.phiAng m v = Complex.arg ⟨Tr.pl.xiN m v 0, Tr.pl.xiN m v 1⟩ := rfl
      have hτφ : Tr.pl.tauTilt m v = Tr.pl.phiAng m v - Real.pi / 2 := by
        rw [hφ, ← harg (by rw [← hφ]; linarith [Real.pi_gt_three])]; rfl
      have hφlo : Real.pi / 2 < Tr.pl.phiAng m v := by linarith
      have hφhi : Tr.pl.phiAng m v ≤ Real.pi := by rw [hφ]; exact Complex.arg_le_pi _
      have hcos_neg : Real.cos (Tr.pl.phiAng m v) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hφlo (by linarith [Real.pi_gt_three])
      have hb0neg : R.b0 v < 0 := by
        rw [hb0, hcos, ← hφ]
        exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hzv) hcos_neg
      have hbdneg : R.bd v < 0 := by
        rw [hbd]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hκv hpos) hb0neg) hκ
      have hbcneg : R.bc v < 0 := by
        unfold Layer.NodeRecipeKin.bc; exact mul_neg_of_neg_of_pos hbdneg (Real.exp_pos _)
      nlinarith
  have hmono : MonotoneOn (Tr.pl.Omega m) (Icc ts u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ts u) hcontΩ ?_ ?_
    · rw [interior_Icc]; intro v hv; obtain ⟨r, hr, -⟩ := hode v hv;
          exact hr.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro v hv; obtain ⟨r, hr, h0⟩ := hode v hv; rw [hr.deriv]; exact h0
  have h0 := hmono ⟨le_rfl, huI.1⟩ ⟨huI.1, le_rfl⟩ huI.1
  obtain ⟨-, hσS2⟩ := H.past.2.1 m hm
  unfold Tower.TowerData.clock
  exact div_le_div_of_nonneg_right h0 hσS2.le

/-- Continuity facts used by the open step: tilts, angle gaps and angles of the older layers are
continuous at `ts`, `ψ` is continuous, and the child growth and `whatD` are continuous. -/
private theorem chainR_open_aux_continuity {Tr : TowerData g κc Pr} {kk : ℕ} {tk ts t₁ : ℝ}
    (hts : ts ∈ Icc tk t₁)
    (hkt₁ : tk ≤ t₁) (ht0 : 0 ≤ tk) (htin : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ tk)
    (hsmooth : ContDiffOn ℝ ∞ Tr.pl.ψ (Icc 0 t₁))
    (hkc : ∀ m, 1 ≤ m → m ≤ kk + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁))
    (hkin : ∀ m, 1 ≤ m → m ≤ kk + 1 → ∃ R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m t₁),
      Tr.IsKinOnRing m t₁ R)
    (hslit : ∀ m, m + 1 ≤ kk → Tr.pl.zc m ts * (starRingEnd ℂ) (Tr.pl.zc (m + 1) ts) ∈
      Complex.slitPlane ∧
      Tr.pl.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane)
    (hslit' : ∀ m, m + 1 ≤ kk → Tr.pl.zc m ts ∈ Complex.slitPlane) :
    (∀ m, m ≤ kk + 1 →
      ContinuousOn (Tr.pl.Omega m) (Icc tk t₁) ∧ ContinuousOn (Tr.pl.Agrad m) (Icc tk t₁) ∧
      ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc tk t₁) ∧ ContinuousOn (Tr.pl.xiN m) (Icc tk t₁)) ∧
    (∀ m, m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.tauTilt m) (Icc ts t₁) ts ∧
      ContinuousWithinAt (Tr.pl.delta m) (Icc ts t₁) ts ∧
      ContinuousWithinAt (Tr.pl.phiAng m) (Icc ts t₁) ts) ∧
    ContinuousOn Tr.pl.ψ (Icc tk t₁) ∧
    (∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc tk t₁) ∧
      ContinuousOn (Tr.pl.whatD m) (Icc tk t₁)) := by
  have hsub : Icc tk t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have hψc : ContinuousOn Tr.pl.ψ (Icc tk t₁) := hsmooth.continuousOn.mono hsub
  have hxiN : ∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.xiN m) (Icc tk t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have heq : Tr.pl.xiN 0 = fun s ↦ frameE2 (Tr.pl.ψ s) := by
        funext s; simp [Tower.TowerData.xiN]
      rw [heq]
      unfold frameE2
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    · obtain ⟨R, hR⟩ := hkin m hpos hm
      have hsubm : Icc tk t₁ ⊆ Icc (Tr.pl.tIn m) t₁ := Icc_subset_Icc (htin m (by omega)) le_rfl
      have hXc : ContinuousOn R.Xt (Icc (Tr.pl.tIn m) t₁) :=
        fun s hs ↦ (R.phase.solves s hs).continuousWithinAt
      have hlin : ContinuousOn (fun s ↦ Analysis.Poly.linVec (R.Xt s)) (Icc (Tr.pl.tIn m) t₁) := by
        have h1 : Continuous (fun G : Analysis.Poly (Tr.pl.P m).M ↦ Analysis.Poly.linVec G) :=
          Evolution.reg_uFrPres_pkg_aux_linVec_cont (Tr.pl.P m).M
        exact h1.comp_continuousOn hXc
      refine (hlin.mono hsubm).congr fun s hs ↦ ?_
      rw [hR.xiN_eq s (hsubm hs)]; rfl
  have hGW : ∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc tk t₁) ∧
      ContinuousOn (Tr.pl.whatD m) (Icc tk t₁) := by
    intro m hm1 hm
    obtain ⟨-, hRc⟩ := hkc m hm1 hm
    have htin' : Tr.pl.tIn m ≤ tk := htin m (by omega)
    have hmaps : MapsTo (fun t : ℝ ↦ (t, Tr.pl.tIn m)) (Icc tk t₁)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) :=
      fun t ht ↦ ⟨⟨htin'.trans ht.1, ht.2⟩, ⟨le_rfl, htin'.trans (ht.1.trans ht.2)⟩⟩
    have hsl : ContinuousOn (fun t ↦ Tr.pl.Rhat m t (Tr.pl.tIn m)) (Icc tk t₁) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    have hv : ContinuousOn (fun t ↦ Tr.pl.Rhat m t (Tr.pl.tIn m) (e 0)) (Icc tk t₁) :=
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hsl
    exact ⟨(continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv),
      (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv)⟩
  have hramp : ∀ m, ContinuousOn (Tr.pl.ramp m) (Icc tk t₁) := fun m ↦
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hTheta : ∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.Theta m) (Icc tk t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; have : Tr.pl.Theta 0 = fun _ ↦
          Tr.pl.base.Theta0 := by funext s; simp [Tower.TowerData.Theta]
      rw [this]; exact continuousOn_const
    · have heq : Tr.pl.Theta m = fun s ↦
          Tower.TowerData.sgnAmp * (Tr.pl.ramp m s * (Tr.pl.P m).thetaSeed * Tr.pl.growth m s) := by
        funext s; simp [Tower.TowerData.Theta, Nat.pos_iff_ne_zero.1 hpos]
      rw [heq]
      exact continuousOn_const.mul
          ((((hramp m).mul continuousOn_const)).mul (hGW m hpos (by omega)).1)
  have hOm0 : ContinuousOn Tr.pl.Om0 (Icc tk t₁) := by
    have hfun : Tr.pl.Om0 = fun t' ↦ κc * Tr.pl.base.A0 * ∫ τ in (0 : ℝ)..t',
        Real.sin (Tr.pl.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (Tr.pl.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le (ht0.trans hkt₁)]
      exact (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (ht0.trans hkt₁)] at hprim
    exact (continuousOn_const.mul hprim).mono hsub
  have hOmega : ∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.Omega m) (Icc tk t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; have : Tr.pl.Omega 0 = Tr.pl.Om0 := by funext s; simp [Tower.TowerData.Omega]
      rw [this]; exact hOm0
    · have heq : Tr.pl.Omega m = fun s ↦
          Tower.TowerData.sgnAmp * (Tr.pl.nu m *
            (Tr.pl.ramp m s * (Tr.pl.P m).thetaSeed * Tr.pl.whatD m s)) := by
        funext s; simp [Tower.TowerData.Omega, Nat.pos_iff_ne_zero.1 hpos]
      rw [heq]
      exact continuousOn_const.mul
          (continuousOn_const.mul ((((hramp m).mul continuousOn_const)).mul
            (hGW m hpos (by omega)).2))
  have hxi : ∀ m, m ≤ kk + 1 → ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc tk t₁) := fun m hm ↦ by
    change ContinuousOn (fun u ↦ ‖Tr.pl.N m • Tr.pl.xiN m u‖) (Icc tk t₁)
    exact ((hxiN m hm).const_smul (Tr.pl.N m)).norm
  refine ⟨fun m hm ↦ ⟨hOmega m hm, ?_, hxi m hm, hxiN m hm⟩, fun m hm ↦ ?_, hψc, hGW⟩
  · change ContinuousOn (fun u ↦ |Tr.pl.Theta m u| * ‖Tr.pl.xi m u‖) (Icc tk t₁)
    exact ContinuousOn.mul (continuous_abs.comp_continuousOn (hTheta m hm)) (hxi m hm)
  · have hsub' : Icc ts t₁ ⊆ Icc tk t₁ := Icc_subset_Icc hts.1 le_rfl
    have hts' : ts ∈ Icc ts t₁ := ⟨le_rfl, hts.2⟩
    have hzc : ∀ j, j ≤ kk → ContinuousWithinAt (Tr.pl.zc j) (Icc ts t₁) ts := fun j hj ↦
      (TowerEstimates.TowerData.angle_continuity_aux_zc Tr.pl j _
        ((hxiN j (by omega)).mono hsub')) ts hts'
    obtain ⟨hs1, hs2⟩ := hslit m hm
    have hg1 : ContinuousWithinAt (fun u ↦ Tr.pl.zc m u * (starRingEnd ℂ) Complex.I)
        (Icc ts t₁) ts :=
      ContinuousWithinAt.mul (hzc m (by omega)) continuousWithinAt_const
    have hg2 : ContinuousWithinAt (fun u ↦ Tr.pl.zc m u * (starRingEnd ℂ) (Tr.pl.zc (m + 1) u))
        (Icc ts t₁) ts :=
      ContinuousWithinAt.mul (hzc m (by omega))
        ((Complex.continuous_conj.continuousAt).comp_continuousWithinAt (hzc (m + 1) hm))
    refine ⟨?_, ?_, ?_⟩
    · change ContinuousWithinAt (fun u ↦
          Complex.arg (Tr.pl.zc m u * (starRingEnd ℂ) Complex.I)) (Icc ts t₁) ts
      exact (Complex.continuousAt_arg hs2).comp_continuousWithinAt (f := fun u ↦
          Tr.pl.zc m u * (starRingEnd ℂ) Complex.I) hg1
    · change ContinuousWithinAt (fun u ↦
          Complex.arg (Tr.pl.zc m u * (starRingEnd ℂ) (Tr.pl.zc (m + 1) u))) (Icc ts t₁) ts
      exact (Complex.continuousAt_arg hs1).comp_continuousWithinAt
        (f := fun u ↦ Tr.pl.zc m u * (starRingEnd ℂ) (Tr.pl.zc (m + 1) u)) hg2
    · change ContinuousWithinAt (fun u ↦ Complex.arg (Tr.pl.zc m u)) (Icc ts t₁) ts
      exact (Complex.continuousAt_arg (hslit' m hm)).comp_continuousWithinAt
          (f := fun u ↦ Tr.pl.zc m u) (hzc m (by omega))

/-- The child conditions near `ts`: for `s` near `ts` with `s > t k` the child has its H2 and H1
bounds and the lever normal row of the parent holds with constant
`2 N k ^ (-(1 - 6β) - 5β/4) sigmaFlat k`. -/
private theorem chainR_open_aux_child {T₀ Tr : TowerData g κc Pr} {Cε : ℝ → ℝ} {kk : ℕ} {ts t₁ : ℝ}
    (hts : ts ∈ Icc (T₀.pl.t kk) t₁) (hk1 : 1 ≤ kk) (htk' : Tr.pl.t kk = T₀.pl.t kk)
    (htinT : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ ts) (hreg : Tr.RunRegular kk t₁)
    (hΦc : ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi (kk + 1) p.1 p.2)
      (Icc (Tr.pl.tIn (kk + 1)) t₁ ×ˢ Icc (Tr.pl.tIn (kk + 1)) t₁))
    (hRc : ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat (kk + 1) p.1 p.2)
      (Icc (Tr.pl.tIn (kk + 1)) t₁ ×ˢ Icc (Tr.pl.tIn (kk + 1)) t₁))
    (hcyc : ∀ s ∈ Icc (Tr.pl.tIn (kk + 1)) t₁, ∀ t' ∈ Icc (Tr.pl.tIn (kk + 1)) t₁,
      IsUnit (Tr.pl.Phi (kk + 1) s (Tr.pl.tIn (kk + 1))) ∧
      Tr.pl.Phi (kk + 1) t' s =
        (Tr.pl.Phi (kk + 1) t' (Tr.pl.tIn (kk + 1))).comp
        (Ring.inverse (Tr.pl.Phi (kk + 1) s (Tr.pl.tIn (kk + 1)))) ∧
      IsUnit (Tr.pl.Rhat (kk + 1) s (Tr.pl.tIn (kk + 1))) ∧
      Tr.pl.Rhat (kk + 1) t' s =
        (Tr.pl.Rhat (kk + 1) t' (Tr.pl.tIn (kk + 1))).comp
        (Ring.inverse (Tr.pl.Rhat (kk + 1) s (Tr.pl.tIn (kk + 1)))))
    (hH2c : T₀.pl.t kk < ts → Tr.pl.H2m (kk + 1) ts)
    (hH1s : ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / Tr.pl.psi0 (kk + 1) ^ 2 ∧ Tr.pl.H1m (kk + 1) C' ts)
    (hH2s : (∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) ts, ‖Tr.pl.Phi (kk + 1) u ts‖ <
      10 / Tr.pl.psi0 (kk + 1) ∧ ‖Tr.pl.Phi (kk + 1) ts u‖ < 10 / Tr.pl.psi0 (kk + 1)) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Tr.pl.N (kk + 1) < ‖Tr.pl.xi (kk + 1) ts‖ ∧
      ‖Tr.pl.xi (kk + 1) ts‖ < 6.5 * Tr.pl.N (kk + 1) / Tr.pl.psi0 (kk + 1))
    (hnrs : ∀ v : R2,
      |inner ℝ (Tower.unitVec (Tr.pl.xi kk ts))
        ((fderiv ℝ (Tr.pl.uL kk ts) 0 -
          (Tr.conjFactor kk ts * Tr.pl.Omega kk ts) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (Tr.pl.xi kk ts)))
              (perp (Tower.unitVec (Tr.pl.xi kk ts)))) v)| ≤
      Tr.epsJRing Cε kk * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β)) * Tr.pl.sigmaFlat kk * ‖v‖)
    (hslackCε : Tr.gaugeL Cε kk ≤ Tr.pl.N kk ^ ((Tr.pl.P kk).β / 4))
    (hcontG : ContinuousOn (Tr.pl.growth (kk + 1)) (Icc (T₀.pl.t kk) t₁))
          (hcontXi : ContinuousOn (fun u ↦ ‖Tr.pl.xi (kk + 1) u‖) (Icc (T₀.pl.t kk) t₁))
    (hgpos : 0 < Tr.gaugeL Cε kk) (hσk : 0 < Tr.pl.sigmaFlat kk) (hNk : 0 < Tr.pl.N kk)
    (hxk : ContinuousOn (Tr.pl.xi kk) (Icc (Tr.pl.tIn kk) t₁) ∧
          ∀ u ∈ Icc (Tr.pl.tIn kk) t₁, Tr.pl.xi kk u ≠ 0)
    (hΩc : ContinuousOn (Tr.pl.Omega kk) (Icc (T₀.pl.t kk) t₁)) :
    ∀ᶠ s in 𝓝[Icc ts t₁] ts, (T₀.pl.t kk < s → Tr.pl.H2m (kk + 1) s) ∧
    (T₀.pl.t kk < s → Tr.pl.H1m (kk + 1) (1000 / Tr.pl.psi0 (kk + 1) ^ 2) s) ∧
    (T₀.pl.t kk < s → ∀ v : R2,
      |inner ℝ (Tower.unitVec (Tr.pl.xi kk s))
        ((fderiv ℝ (Tr.pl.uL kk s) 0 -
          (Tr.conjFactor kk s * Tr.pl.Omega kk s) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (Tr.pl.xi kk s)))
              (perp (Tower.unitVec (Tr.pl.xi kk s)))) v)| ≤
      2 * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β) - 5 / 4 * (Tr.pl.P kk).β) *
          Tr.pl.sigmaFlat kk * ‖v‖) := by
  have cwa : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ Tower.chain_open_aux_monotone_aux_cwa hf ha hts.2
  have cwaV : ∀ {E : Type} [TopologicalSpace E] {f : ℝ → E} {a : ℝ},
      ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ (hf ts ⟨ha, hts.2⟩).mono (Icc_subset_Icc_left ha)
  have htInK : Tr.pl.tIn (kk + 1) = T₀.pl.t kk := by cas
  have haK : Tr.pl.tIn (kk + 1) ≤ ts := htinT (kk + 1) le_rfl
  have E1 : ∀ᶠ t in 𝓝[Icc ts t₁] ts, ∀ s ∈ Icc (Tr.pl.tIn (kk + 1)) t,
      ∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) t,
      ‖Tr.pl.Phi (kk + 1) u s‖ ≤ 10 / Tr.pl.psi0 (kk + 1) := by
    have hf : ContinuousOn (fun p : ℝ × ℝ ↦ ‖Tr.pl.Phi (kk + 1) p.2 p.1‖)
        (Icc (Tr.pl.tIn (kk + 1)) t₁ ×ˢ Icc (Tr.pl.tIn (kk + 1)) t₁) :=
      (hΦc.comp continuous_swap.continuousOn (fun p hp ↦ ⟨And.right hp, And.left hp⟩)).norm
    have hX : ∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) ts,
        (fun p : ℝ × ℝ ↦ ‖Tr.pl.Phi (kk + 1) p.2 p.1‖) (u, ts) < 10 / Tr.pl.psi0 (kk + 1) ∧
        (fun p : ℝ × ℝ ↦ ‖Tr.pl.Phi (kk + 1) p.2 p.1‖) (ts, u) < 10 / Tr.pl.psi0 (kk + 1) :=
      fun u hu ↦ ⟨(hH2s.1 u hu).2, (hH2s.1 u hu).1⟩
    have hold : ∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) ts, ∀ s ∈ Icc (Tr.pl.tIn (kk + 1)) ts,
        (fun p : ℝ × ℝ ↦ ‖Tr.pl.Phi (kk + 1) p.2 p.1‖) (u, s) ≤ 10 / Tr.pl.psi0 (kk + 1) := by
      intro u hu s hs
      change ‖Tr.pl.Phi (kk + 1) s u‖ ≤ 10 / Tr.pl.psi0 (kk + 1)
      rcases eq_or_lt_of_le hu.2 with hu' | hu'
      · rw [hu']; exact (hH2s.1 s hs).1.le
      rcases eq_or_lt_of_le hs.2 with hs' | _
      · rw [hs']; exact (hH2s.1 u hu).2.le
      have hlt : T₀.pl.t kk < ts := by rw [← htInK]; exact hu.1.trans_lt hu'
      exact (hH2c hlt).1 u hu s hs
    exact chainR_open_aux_sqOpen (f := fun p : ℝ × ℝ ↦ ‖Tr.pl.Phi (kk + 1) p.2 p.1‖) haK
        hts.2 hf hold hX
  have E2 : ∀ᶠ t in 𝓝[Icc ts t₁] ts, ∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) t,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Tr.pl.N (kk + 1) ≤ ‖Tr.pl.xi (kk + 1) u‖ ∧
        ‖Tr.pl.xi (kk + 1) u‖ ≤ 6.5 * Tr.pl.N (kk + 1) / Tr.pl.psi0 (kk + 1) := by
    have hc : ContinuousWithinAt (fun u ↦ ‖Tr.pl.xi (kk + 1) u‖) (Icc ts t₁) ts := cwa hcontXi hts.1
    have hev : ∀ᶠ u in 𝓝[Icc ts t₁] ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Tr.pl.N (kk + 1) <
        ‖Tr.pl.xi (kk + 1) u‖ ∧
        ‖Tr.pl.xi (kk + 1) u‖ < 6.5 * Tr.pl.N (kk + 1) / Tr.pl.psi0 (kk + 1) :=
      (hc.tendsto.eventually_const_lt hH2s.2.1).and (hc.tendsto.eventually_lt_const hH2s.2.2)
    filter_upwards [Tower.chain_open_aux_monotone_aux_Icc hev] with t ht u hu
    rcases le_or_gt u ts with hle | hgt
    · rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]; exact ⟨hH2s.2.1.le, hH2s.2.2.le⟩
      · have hlt : T₀.pl.t kk < ts := by rw [← htInK]; exact hu.1.trans_lt hlt'
        exact (hH2c hlt).2 u ⟨hu.1, hle⟩
    · exact ⟨(ht u ⟨hgt.le, hu.2⟩).1.le, (ht u ⟨hgt.le, hu.2⟩).2.le⟩
  have E3 : ∀ᶠ t in 𝓝[Icc ts t₁] ts, Tr.pl.H1m (kk + 1) (1000 / Tr.pl.psi0 (kk + 1) ^ 2) t := by
    obtain ⟨C', hC'0, hC'lt, hH1'⟩ := hH1s
    have hG : ContinuousOn (Tr.pl.growth (kk + 1)) (Icc (Tr.pl.tIn (kk + 1)) t₁) := by
      rw [htInK]; exact hcontG
    have hf : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖Tr.pl.Rhat (kk + 1) p.1 p.2‖ * Tr.pl.growth (kk + 1) p.2 -
          1000 / Tr.pl.psi0 (kk + 1) ^ 2 * Tr.pl.growth (kk + 1) p.1)
        (Icc (Tr.pl.tIn (kk + 1)) t₁ ×ˢ Icc (Tr.pl.tIn (kk + 1)) t₁) :=
      (hRc.norm.mul (hG.comp continuousOn_snd fun p hp ↦ hp.2)).sub
        (continuousOn_const.mul (hG.comp continuousOn_fst fun p hp ↦ hp.1))
    have htI : Tr.pl.tIn (kk + 1) ∈ Icc (Tr.pl.tIn (kk + 1)) t₁ := ⟨le_rfl, haK.trans hts.2⟩
    have hR11 : Tr.pl.Rhat (kk + 1) (Tr.pl.tIn (kk + 1)) (Tr.pl.tIn (kk + 1)) = 1 := by
      obtain ⟨-, -, hU, hco⟩ := hcyc _ htI _ htI
      rw [hco, ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hU]
    have hG1 : Tr.pl.growth (kk + 1) (Tr.pl.tIn (kk + 1)) = 1 := by
      unfold Tower.TowerData.growth; rw [hR11]; simp [e]
    have hGpos' : ∀ u ∈ Icc (Tr.pl.tIn (kk + 1)) ts, 0 < Tr.pl.growth (kk + 1) u := by
      intro u hu
      have huI : u ∈ Icc (Tr.pl.tIn (kk + 1)) t₁ := ⟨hu.1, hu.2.trans hts.2⟩
      obtain ⟨-, -, hU, -⟩ := hcyc u huI u huI
      have hnz : Tr.pl.Rhat (kk + 1) u (Tr.pl.tIn (kk + 1)) ≠ 0 := by
        intro h0
        have h1 := Ring.mul_inverse_cancel _ hU
        rw [h0, zero_mul] at h1
        have h2 := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (e 0) 0) h1
        simp [e] at h2
      have hpos : 0 < ‖Tr.pl.Rhat (kk + 1) u (Tr.pl.tIn (kk + 1))‖ := norm_pos_iff.2 hnz
      have h1 := hH1' (Tr.pl.tIn (kk + 1)) ⟨le_rfl, haK⟩ u hu
      rw [hG1, mul_one] at h1
      nlinarith
    have hX : ∀ s ∈ Icc (Tr.pl.tIn (kk + 1)) ts, ∀ u ∈ Icc s ts,
        (fun p : ℝ × ℝ ↦ ‖Tr.pl.Rhat (kk + 1) p.1 p.2‖ * Tr.pl.growth (kk + 1) p.2 -
          1000 / Tr.pl.psi0 (kk + 1) ^ 2 * Tr.pl.growth (kk + 1) p.1) (u, s) < 0 := by
      intro s hs u hu
      have h1 := hH1' s hs u hu
      have h2 := hGpos' u ⟨hs.1.trans hu.1, hu.2⟩
      change ‖Tr.pl.Rhat (kk + 1) u s‖ * Tr.pl.growth (kk + 1) s - 1000 / Tr.pl.psi0 (kk + 1) ^ 2 *
          Tr.pl.growth (kk + 1) u < 0
      nlinarith
    filter_upwards [chainR_open_aux_triOpen haK hts.2 hf hX] with t ht
    intro s hs u hu
    have h : ‖Tr.pl.Rhat (kk + 1) u s‖ * Tr.pl.growth (kk + 1) s - 1000 / Tr.pl.psi0 (kk + 1) ^ 2 *
        Tr.pl.growth (kk + 1) u ≤ 0 :=
      ht s hs u hu
    linarith
  have E4 : ∀ᶠ s in 𝓝[Icc ts t₁] ts, ∀ v : R2,
      |inner ℝ (Tower.unitVec (Tr.pl.xi kk s))
        ((fderiv ℝ (Tr.pl.uL kk s) 0 -
          (Tr.conjFactor kk s * Tr.pl.Omega kk s) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (Tr.pl.xi kk s)))
              (perp (Tower.unitVec (Tr.pl.xi kk s)))) v)| ≤
      2 * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β) - 5 / 4 * (Tr.pl.P kk).β) *
          Tr.pl.sigmaFlat kk * ‖v‖ := by
    have hNk0 : 0 < Tr.pl.N kk := hNk
    have hεeq : Tr.epsJRing Cε kk = Tr.pl.N kk ^ (-(3 * (Tr.pl.P kk).β / 2)) * Tr.gaugeL Cε kk := by
      unfold Tower.TowerData.epsJRing; rw [ite_eq_right (by omega)]
    have hε0 : 0 ≤ Tr.epsJRing Cε kk := by
      rw [hεeq]; exact mul_nonneg (Real.rpow_nonneg hNk0.le _) (hgpos).le
    have hε1 : Tr.epsJRing Cε kk ≤ Tr.pl.N kk ^ (-(3 * (Tr.pl.P kk).β / 2)) * Tr.pl.N kk ^
        ((Tr.pl.P kk).β / 4) := by
      nlinarith
    have hε2 : Tr.pl.N kk ^ (-(3 * (Tr.pl.P kk).β / 2)) * Tr.pl.N kk ^ ((Tr.pl.P kk).β / 4) *
        Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β)) =
        Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β) - 5 / 4 * (Tr.pl.P kk).β) := by
      rw [← Real.rpow_add hNk0, ← Real.rpow_add hNk0]; congr 1; ring
    have h0 : 0 ≤ Tr.epsJRing Cε kk * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β)) *
        Tr.pl.sigmaFlat kk :=
      mul_nonneg (mul_nonneg hε0 (Real.rpow_nonneg hNk0.le _)) hσk.le
    have hC : Tr.epsJRing Cε kk * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β)) * Tr.pl.sigmaFlat kk <
        2 * Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β) - 5 / 4 * (Tr.pl.P kk).β) *
          Tr.pl.sigmaFlat kk := by
      have h3 :=
        mul_le_mul_of_nonneg_right hε1 (Real.rpow_nonneg hNk0.le (-(1 - 6 * (Tr.pl.P kk).β)))
      rw [hε2] at h3
      have h4 : 0 < Tr.pl.N kk ^ (-(1 - 6 * (Tr.pl.P kk).β) - 5 / 4 * (Tr.pl.P kk).β) :=
        Real.rpow_pos_of_pos hNk0 _
      have h5 := hσk
      nlinarith [mul_pos h4 h5]
    have hxk := hxk
    have htkI : Tr.pl.tIn kk ≤ ts := htinT kk (by omega)
    have hx : ContinuousWithinAt (fun s ↦ Tr.pl.xi kk s) (Icc ts t₁) ts := cwaV hxk.1 htkI
    have hw : ContinuousWithinAt (fun s ↦ Tower.unitVec (Tr.pl.xi kk s)) (Icc ts t₁) ts := by
      have hn : ContinuousWithinAt (fun s ↦ 1 / ‖Tr.pl.xi kk s‖) (Icc ts t₁) ts :=
        continuousWithinAt_const.div hx.norm (norm_ne_zero_iff.2 (hxk.2 ts ⟨htkI, hts.2⟩))
      change ContinuousWithinAt (fun s ↦ (1 / ‖Tr.pl.xi kk s‖) • Tr.pl.xi kk s) (Icc ts t₁) ts
      exact hn.smul hx
    obtain ⟨hgrad', hconj'⟩ := chainR_open_aux_rowCont hreg kk (by omega)
    have hgrad : ContinuousWithinAt (fun s ↦ fderiv ℝ (Tr.pl.uL kk s) 0) (Icc ts t₁) ts :=
      cwaV hgrad' htkI
    have hconj : ContinuousWithinAt (Tr.conjFactor kk) (Icc ts t₁) ts := cwaV hconj' htkI
    have hΩ : ContinuousWithinAt (Tr.pl.Omega kk) (Icc ts t₁) ts := cwa hΩc hts.1
    have hPcont : Continuous fun u : R2 ↦ ContinuousLinearMap.smulRight (innerSL ℝ u) (perp u) :=
      isBoundedBilinearMap_smulRight.continuous.comp
        ((innerSL ℝ).continuous.prodMk Tower.frame2D_facts_aux_perp_continuous)
    have hF : ContinuousWithinAt (fun s ↦ fderiv ℝ (Tr.pl.uL kk s) 0 -
        (Tr.conjFactor kk s * Tr.pl.Omega kk s) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (Tr.pl.xi kk s)))
            (perp (Tower.unitVec (Tr.pl.xi kk s))))
        (Icc ts t₁) ts :=
      hgrad.sub ((hconj.mul hΩ).smul (hPcont.continuousAt.comp_continuousWithinAt hw))
    exact chainR_open_aux_rowOpen (F := fun s ↦ fderiv ℝ (Tr.pl.uL kk s) 0 -
        (Tr.conjFactor kk s * Tr.pl.Omega kk s) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (Tr.pl.xi kk s)))
            (perp (Tower.unitVec (Tr.pl.xi kk s))))
      (w := fun s ↦ Tower.unitVec (Tr.pl.xi kk s)) h0 hC hF hw hnrs
  filter_upwards [E1, E2, E3, E4] with s h1 h2 h3 h4
  exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ h3, fun _ ↦ h4⟩

set_option maxHeartbeats 800000 in
-- 407651 heartbeats: 55 `omega`, 20 `simp`, 16 `linarith`; 418-line proof, 44-line statement
/-- The open half of the ring chain step: if the carried facts hold at `ts`, there is `ε > 0` such
that they hold at every `s ∈ [ts, ts + ε)` with `s ≤ t₁`. -/
theorem chainR_open (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (ts : ℝ)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2)
    (C : ℕ → ℝ) (εring : ℝ)
    (H : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext
      aPrevNext ts Cn Cε C εring)
    (hnodes : StageNodes En T' k ts)
    (hH1s : ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' ts)
    (hH2s : (∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.pl.Phi (k + 1) u ts‖ < 10 / T'.pl.psi0 (k + 1) ∧
      ‖T'.pl.Phi (k + 1) ts u‖ < 10 / T'.pl.psi0 (k + 1)) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < ‖T'.pl.xi (k + 1) ts‖ ∧ ‖T'.pl.xi (k + 1) ts‖ <
        6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1))
    (hnrs : ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k ts))
        ((fderiv ℝ (T'.pl.uL k ts) 0 -
          (T'.conjFactor k ts * T'.pl.Omega k ts) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k ts)))
              (perp (Tower.unitVec (T'.pl.xi k ts)))) v)| ≤
      T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k * ‖v‖)
    (hslackCε : T'.gaugeL Cε k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4))
    (hcontG : ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) t₁))
          (hcontXi : ContinuousOn (fun u ↦ ‖T'.pl.xi (k + 1) u‖) (Icc (T.pl.t k) t₁))
    (hdrive : Tower.StageDrive T.pl T'.pl k ts)
    (hwin : ts < T'.pl.manStart (k + 1) → ts - T.pl.t k < 1.09 / T.pl.sigmaFlat (k - 1))
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1)
    (hψhalf : |deriv T'.pl.ψ ts| ≤ 1 / 2)
    (hL0core : 3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤
          ρ * b.ell0 ∧
      2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2)
    (hL0room : 16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1)
    (hcar : StageCarried Cn T T' k ts) :
    ∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s := by
  rcases eq_or_lt_of_le hts.2 with hEq | hlt1
  · refine ⟨1, one_pos, fun s hs hst ↦ ?_⟩
    have hsts : s = ts := le_antisymm (hEq ▸ hst) hs.1
    rw [hsts]; exact hcar
  have hκ : 0 < κc := hD.kpos
  have hk1 : 1 ≤ k := hD.hk
  have hSR := H.state.1
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, hprop, -, -, hreal, _, -⟩ := id hrun
  have hAp := hA.pl
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAp (by
    intro i hi j hj hij
    rw [← (hAp.times i hi).1, ← (hAp.times j hj).1]; exact hSR.t_mono hi hj hij)
  have htk' : T'.pl.t k = T.pl.t k := (hsc1 k le_rfl).1
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have htk : T'.pl.t k ≤ ts := htk' ▸ hts.1
  have ht00 : T'.pl.t 0 = 0 := hSR.t_zero
  have ht0 : 0 ≤ T.pl.t k := by rw [← htk', ← ht00]; exact hle 0 k (Nat.zero_le _) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [← htk']; exact hle (m - 1) k (by omega) le_rfl
  have htinT : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ ts := fun m hm ↦ (htin m hm).trans hts.1
  have htIn0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact ht00
  obtain ⟨hang, hnz⟩ := H.angles
  have htsI : ts ∈ Icc (T'.pl.t k) ts := ⟨htk, le_rfl⟩
  have hψ := H.durations.2.2.2.2.1
  have hN : ∀ m, 0 < T'.pl.N m := fun m ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
  have hkinT : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₁), T'.IsKinOnRing m t₁ R := by
    intro m h1 hm
    obtain ⟨R, hK, -⟩ := hreal m h1 hm
    exact ⟨R, hK⟩
  have hREG := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext
      aPrevNext t₁ hrun hreg
  have hnreg : ∀ m, 1 ≤ m → m ≤ k + 1 → (T'.nbg m t₁).WellFormed ∧
      ContinuousOn (T'.nbg m t₁).mu (Icc (T'.pl.tIn m) t₁) ∧
      ContinuousOn (fun t ↦ (T'.nbg m t₁).G t) (Icc (T'.pl.tIn m) t₁) ∧
      ContinuousOn (T'.nbg m t₁).kappaC (Icc (T'.pl.tIn m) t₁) :=
    fun m h1 hm ↦ hREG m h1 hm ((htinT m hm).trans_lt hlt1)
  have hz : ∀ m, m ≤ k → T'.pl.xiN m ts ≠ 0 := fun m hm ↦ (hnz m hm ts htsI).1
  have hzc : ∀ m, m ≤ k → T'.pl.zc m ts ≠ 0 := by
    intro m hm h
    apply hz m hm
    unfold Tower.TowerData.zc at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Fin.isValue, Complex.zero_re, Complex.zero_im] at h0 h1
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hslit : ∀ m, m + 1 ≤ k → T'.pl.zc m ts * (starRingEnd ℂ) (T'.pl.zc (m + 1) ts) ∈
      Complex.slitPlane ∧
      T'.pl.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
    intro m hm
    obtain ⟨hψ0, hψ1⟩ := hψ (m + 1) (by omega) hm
    obtain ⟨-, hδhi, -, -, -, hτhi, -⟩ := hang m hm ts htsI
    constructor
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by rw [map_ne_zero]; exact hzc (m + 1) hm)⟩
      change T'.pl.delta m ts ≠ Real.pi
      intro h; rw [h] at hδhi; norm_num at hδhi; nlinarith [Real.pi_gt_three]
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by simp)⟩
      change T'.pl.tauTilt m ts ≠ Real.pi
      intro h; rw [h] at hτhi; norm_num at hτhi; nlinarith [Real.pi_gt_three]
  have hslit' : ∀ m, m + 1 ≤ k → T'.pl.zc m ts ∈ Complex.slitPlane := by
    intro m hm
    have hφ := (hnz m (by omega) ts htsI).2
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, hzc m (by omega)⟩
    change T'.pl.phiAng m ts ≠ Real.pi
    exact hφ.2.ne
  obtain ⟨hc1, hc2, _, hGW⟩ :=
    chainR_open_aux_continuity (Tr := T') (kk := k) hts (hts.1.trans hts.2) ht0 htin hsmooth
    (fun m h1 hm ↦ ⟨(hprop m h1 hm).1, (hprop m h1 hm).2.1⟩) hkinT hslit hslit'
  have cwa : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ Tower.chain_open_aux_monotone_aux_cwa hf ha hts.2
  have cwaV : ∀ {E : Type} [TopologicalSpace E] {f : ℝ → E} {a : ℝ},
      ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ (hf ts ⟨ha, hts.2⟩).mono (Icc_subset_Icc_left ha)
  have hGpos : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.pl.growth m ts := by
    intro m h1 hm
    have htm : T'.pl.t m ≤ ts := (hle m k hm le_rfl).trans htk
    have htinm : T'.pl.tIn m ≤ ts := htinT m (by omega)
    obtain ⟨Rs, hKs, -, -, -⟩ := H.kin ts htsI m h1 hm
    have hwf := (H.wfAt m h1 hm).1
    have hunit : IsUnit (T'.pl.Rhat m (T'.pl.t m) (T'.pl.tIn m)) :=
      ((hprop m h1 (by omega)).2.2 (T'.pl.t m) ⟨hle (m - 1) m (by omega) hm, htm.trans hts.2⟩
        (T'.pl.tIn m) ⟨le_rfl, (hle (m - 1) m (by omega) hm).trans (htm.trans hts.2)⟩).2.2.1
    have hK4 := K4_theta_sign_ring T' m ts (C m) (fun _ ↦ ⟨Rs, hKs, hwf⟩) (fun _ ↦ H.H1own m h1 hm)
      (fun _ ↦ hSR.ramp_end m h1 hm) htm (fun u hu ↦ (H.feed m hm u hu).1.ne) (fun _ ↦ hunit)
    exact ((hK4 ts ⟨htm, le_rfl⟩).2 h1).1
  have hκC : ∀ m, 1 ≤ m → m + 1 ≤ k →
      ContinuousWithinAt (T'.nbg m t₁).kappaC (Icc ts t₁) ts ∧ 0 < (T'.nbg m t₁).kappaC ts := by
    intro m h1 hm
    have htinm : T'.pl.tIn m ≤ ts := htinT m (by omega)
    refine ⟨cwa (hnreg m h1 (by omega)).2.2.2 htinm, ?_⟩
    obtain ⟨Rs, hKs, hd, -, -⟩ := H.kin ts htsI m h1 (by omega)
    obtain ⟨εb, hεb, hb⟩ := hd.dress_b ts ⟨htinm, le_rfl⟩
    have hex := (hKs.exact ts ⟨htinm, le_rfl⟩).2
    have hb0 : Rs.b0 ts = T'.pl.xiN m ts 0 := by
      change Layer.bCoef Rs.Xt ts = _
      rw [Layer.bCoef, ← show Rs.xiN ts = Layer.xiN Rs.Xt ts from rfl,
          ← hKs.xiN_eq ts ⟨htinm, le_rfl⟩]
    obtain ⟨-, -, -, -, hτ0, hτhi, -⟩ := hang m hm ts htsI
    have hψm := hψ (m + 1) (by omega) hm
    obtain ⟨hcos, -, harg⟩ := TowerEstimates.tilt_geometry (T'.pl.xiN m ts) (hz m (by omega))
    have hφ : T'.pl.phiAng m ts = Complex.arg ⟨T'.pl.xiN m ts 0, T'.pl.xiN m ts 1⟩ := rfl
    have hφpos := (hnz m (by omega) ts htsI).2.1
    have hτφ : T'.pl.tauTilt m ts = T'.pl.phiAng m ts - Real.pi / 2 := by
      rw [hφ, ← harg (by rw [← hφ]; linarith [Real.pi_gt_three])]; rfl
    have hcos_neg : Real.cos (T'.pl.phiAng m ts) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
        (by rw [hφ]; linarith [Complex.arg_le_pi (⟨T'.pl.xiN m ts 0, T'.pl.xiN m ts 1⟩ : ℂ),
             Real.pi_gt_three])
    have hb0neg : Rs.b0 ts < 0 := by
      rw [hb0, hcos, ← hφ]; exact mul_neg_of_pos_of_neg (norm_pos_iff.2 (hz m (by omega))) hcos_neg
    have hb' : Rs.b ts = Rs.b0 ts * (1 + εb) := hb
    have hκts : (T'.nbg m ts).kappaC ts = κc * (1 + εb) := by
      have h := hex
      rw [hb'] at h
      have hb0ne : Rs.b0 ts ≠ 0 := hb0neg.ne
      field_simp at h ⊢
      nlinarith [h]
    have hεr := H.εring_le
    have hpos : 0 < (T'.nbg m ts).kappaC ts := by
      rw [hκts]; have := (abs_le.1 hεb).1; nlinarith
    have hclamp : (T'.nbg m t₁).kappaC ts = (T'.nbg m ts).kappaC ts := by
      unfold Layer.NodeBackground.kappaC Layer.NodeBackground.GamC
          Layer.NodeBackground.rc RingGeom.rc
          Tower.TowerData.nbg
      simp only [min_eq_left hts.2, min_self, max_eq_left htinm, sub_self, zero_smul, add_zero]
    rw [hclamp]; exact hpos
  have hNP : ∀ m, 1 ≤ m → m ≤ k →
      1e-8 * (1 + 1.1e-5) + T'.pl.N m ^ (-(1 : ℝ)) * T'.pl.gaugeJ Cn m < 2e-8 := by
    intro m h1 hm
    have h := hD.absTheta m h1 hm
    have hNe : T'.pl.N m = T.pl.N m := (hsc1 m hm).2.2.2.1
    have hPe : T'.pl.P m = T.pl.P m := (hsc1 m hm).2.2.1
    have hJ : T'.pl.gaugeJ Cn m = T.pl.gaugeJ Cn m := by
      unfold Tower.TowerData.gaugeJ; rw [hNe, hPe]
    rw [hNe, hJ]; norm_num at h ⊢; linarith
  obtain ⟨hψts, -, -⟩ := chainR_open_aux_psits H htk (hcar.1.1.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩)
  have E0 := chainR_open_aux_monotone H hts hκ hsmooth hψts (fun m h1 hm ↦ hkinT m h1 (by omega))
    (fun m h1 hm ↦ (hnreg m h1 (by omega)).2.1) hκC (fun m hm ↦
      ⟨(hc1 m (by omega)).1, (hc1 m (by omega)).2.1, (hc1 m (by omega)).2.2.1⟩)
    (fun m hm ↦ ⟨(hc2 m hm).1, (hc2 m hm).2.1⟩) (fun m hm ↦ (hc2 m hm).2.2)
    (fun m hm ↦ cwaV (hc1 m (by omega)).2.2.2 hts.1) hGW
  have EP := chainR_open_aux_planar H hts hlt1 hκ hprop hsmooth hcar.1 hNP
    (fun m hm ↦ ⟨(hc1 m (by omega)).1, (hc1 m (by omega)).2.1, (hc1 m (by omega)).2.2.1⟩)
    (fun m hm ↦ ⟨(hc2 m hm).1, (hc2 m hm).2.1⟩) hGW E0 (fun m hm v hv ↦
      H.angles_margin m hm ts htsI v hv)
    (by have h := hdrive.2.2.2.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩;
         linarith [abs_nonneg (deriv T'.pl.ψ ts)]) hwin hGpos
  have hxiE : ∀ m, m ≤ k + 1 → ContinuousOn (T'.pl.xi m) (Icc (T'.pl.tIn m) t₁) ∧
      ∀ u ∈ Icc (T'.pl.tIn m) t₁, T'.pl.xi m u ≠ 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0
      have hψc0 : ContinuousOn T'.pl.ψ (Icc (T'.pl.tIn 0) t₁) :=
        hsmooth.continuousOn.mono (by rw [htIn0])
      refine ⟨?_, fun u _ ↦ ?_⟩
      · have hxiN0 : ContinuousOn (T'.pl.xiN 0) (Icc (T'.pl.tIn 0) t₁) := by
          have heq : T'.pl.xiN 0 = fun s ↦ frameE2 (T'.pl.ψ s) := by
            funext s; simp [Tower.TowerData.xiN]
          rw [heq]; unfold frameE2
          exact ((Real.continuous_sin.comp_continuousOn hψc0).neg.smul continuousOn_const).add
            ((Real.continuous_cos.comp_continuousOn hψc0).smul continuousOn_const)
        change ContinuousOn (fun u ↦ T'.pl.N 0 • T'.pl.xiN 0 u) (Icc (T'.pl.tIn 0) t₁)
        exact ContinuousOn.smul (continuousOn_const (c := T'.pl.N 0)) hxiN0
      · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T'.pl u).1
        change T'.pl.N 0 • T'.pl.xiN 0 u ≠ 0
        refine smul_ne_zero (hN 0).ne' fun h ↦ ?_
        rw [h, norm_zero] at h1; exact zero_ne_one h1
    · obtain ⟨R, hK⟩ := hkinT m h1 hm
      exact ⟨hreg.xi m h1 hm, fun u hu h ↦
          (K1_xiN_transport_ring T' m t₁ R hK (hnreg m h1 hm).1).2.2 u hu (by
        have : T'.pl.N m • T'.pl.xiN m u = 0 := h
        rcases smul_eq_zero.1 this with h' | h'
        · exact absurd h' (hN m).ne'
        · exact h')⟩
  have hord : ∀ m, m ≤ k + 1 → ∀ i, i ≤ m + 1 → 0 ≤ T'.pl.tIn i ∧
      (i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m) ∧
      T'.pl.tIn m ≤ T'.pl.tIn (m + 1) := by
    intro m hm i hi
    refine ⟨?_, fun him ↦ ?_, ?_⟩
    · change 0 ≤ T'.pl.t (i - 1); rw [← ht00]
      rcases Nat.lt_or_ge (i - 1) (k + 1) with hlt | hge
      · exact hle 0 (i - 1) (Nat.zero_le _) (by omega)
      · have : i - 1 = k + 1 := by omega
        rw [this]; exact (hle 0 k (Nat.zero_le _) le_rfl).trans hreg.t_next.le
    · change T'.pl.t (i - 1) ≤ T'.pl.t (m - 1); exact hle (i - 1) (m - 1) (by omega) (by omega)
    · change T'.pl.t (m - 1) ≤ T'.pl.t m
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact hle (m - 1) m (by omega) (by omega)
      · have : m = k + 1 := by omega
        subst this; simpa using hreg.t_next.le
  have hLq := fun m (hm : m ≤ k + 1) ↦
      Lnode_quantities_continuousOn K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg m hm
    t₁ ⟨(htinT m hm).trans hts.2, le_rfl⟩ (hord m hm) (hxiE m hm).1 (hxiE m hm).2
  have hgposG : ∀ (G : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 < T'.gaugeL G j := by
    intro G j h1 hj
    have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
    have hNst : NStar (T'.pl.P j).β ≤ (T'.pl.P j).N := by
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have hPe : T'.pl.P j = T.pl.P j := (hsc1 j (by omega)).2.2.1
        have h := hD.thr j h1 (by omega)
        have hNj : T.pl.N j = (T.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
        rw [hPe, ← hNj]; exact h
      · have hjk : j = k + 1 := by omega
        subst hjk
        have hβe : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
        rw [hβe]; exact hlam.1
    have he : Real.exp 1 ≤ (T'.pl.P j).N :=
      (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβ.1).trans hNst) hβ.1 hβ.2).1
    have hlog : 0 < Real.log (T'.pl.P j).N := by
      have h1 : 1 ≤ Real.log (T'.pl.P j).N := by
        rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
      linarith
    change 0 < (T'.pl.P j).gauge (G (T'.pl.P j).β)
    unfold LayerParams.gauge
    exact Real.rpow_pos_of_pos hlog _
  have hgpos : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < T'.gaugeL Cn j := hgposG Cn
  have hσ : ∀ m, m ≤ k → 0 < T'.pl.sigmaFlat m := fun m hm ↦
    Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos m hm))
  have htspos : 0 < ts := by
    have : 0 < T.pl.t k := by rw [← htk', ← ht00]; exact hSR.t_mono (by simp) (by simp) (by omega)
    exact this.trans_le hts.1
  have hxcD : ContinuousWithinAt (fun u ↦ ‖T'.xcDot u‖) (Icc ts t₁) ts := by
    have hsite := hreg.site
    have hdc : ContinuousOn (deriv T'.xc) (Ioo 0 t₁) :=
      (hsite.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
    have heq : ∀ u ∈ Ioo (0 : ℝ) t₁, T'.xcDot u = deriv T'.xc u := by
      intro u hu
      have hd : DifferentiableAt ℝ T'.xc u :=
        ((hsite.differentiableOn (by simp)) u (Ioo_subset_Icc_self hu)).differentiableAt
          (Icc_mem_nhds hu.1 hu.2)
      change derivWithin T'.xc (Ici 0) u = deriv T'.xc u
      exact hd.derivWithin (uniqueDiffOn_Ici 0 u hu.1.le)
    have hca : ContinuousAt (fun u ↦ deriv T'.xc u) ts :=
      hdc.continuousAt (Ioo_mem_nhds htspos hlt1)
    have hca' : ContinuousAt (fun u ↦ T'.xcDot u) ts :=
      hca.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds htspos hlt1) fun u hu ↦ (heq u hu).symm)
    exact hca'.norm.continuousWithinAt
  have hψev : ∀ᶠ s in 𝓝[Icc ts t₁] ts, ∀ v ∈ Icc 0 s, |deriv T'.pl.ψ v| ≤ 1 := by
    have hdc : ContinuousOn (deriv T'.pl.ψ) (Ioo 0 t₁) :=
      (hsmooth.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
    have hca : ContinuousAt (fun u ↦ |deriv T'.pl.ψ u|) ts :=
      (hdc.continuousAt (Ioo_mem_nhds htspos hlt1)).abs
    have hlt : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |deriv T'.pl.ψ u| < 1 :=
      (hca.tendsto.eventually_lt_const (show |deriv T'.pl.ψ ts| < 1 by linarith)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [Tower.chain_open_aux_monotone_aux_Icc hlt] with s hs v hv
    rcases le_or_gt v ts with h | h
    · exact hψ1 v ⟨hv.1, h⟩
    · exact (hs v ⟨h.le, hv.2⟩).le
  have ht1le : (0 : ℝ) ≤ t₁ := (htspos.trans hlt1).le
  have hdTmono : MonotoneOn (fun u ↦ T'.dTot 0 u) (Icc 0 t₁) := by
    have hsite := hreg.site
    have ht1pos : (0 : ℝ) < t₁ := htspos.trans hlt1
    have hcd : ContinuousOn (derivWithin T'.xc (Icc 0 t₁)) (Icc 0 t₁) :=
      hsite.continuousOn_derivWithin (uniqueDiffOn_Icc ht1pos) (by simp)
    have heq : ∀ v ∈ Ico (0 : ℝ) t₁, T'.xcDot v = derivWithin T'.xc (Icc 0 t₁) v := by
      intro v hv
      change derivWithin T'.xc (Ici 0) v = derivWithin T'.xc (Icc 0 t₁) v
      rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds hv.2)]
    have hint : ∀ a b', 0 ≤ a → a ≤ b' → b' ≤ t₁ →
        IntervalIntegrable (fun v ↦ ‖T'.xcDot v‖) volume a b' := by
      intro a b' ha hab hb
      have hg : IntervalIntegrable (fun v ↦ ‖derivWithin T'.xc (Icc 0 t₁) v‖) volume a b' :=
        ((hcd.norm).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 ?_
      have hg' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg
      refine hg'.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
      rw [heq v ⟨(ha.trans_lt hv.1).le, hv.2.trans_le hb⟩]
    intro v hv u hu hvu
    change T'.dTot 0 v ≤ T'.dTot 0 u
    unfold Tower.TowerData.dTot
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 v le_rfl hv.1 hv.2)
        (hint v u hv.1 hvu hu.2)]
    have : 0 ≤ ∫ x in v..u, ‖T'.xcDot x‖ :=
      intervalIntegral.integral_nonneg hvu fun x _ ↦ norm_nonneg _
    linarith
  have hlogP1 : 1 ≤ Real.log (T'.pl.P 1).N := by
    have hβ : 0 < (T'.pl.P 1).β ∧ (T'.pl.P 1).β ≤ 1 / 80 := ⟨(T'.pl.P 1).β_pos, (T'.pl.P 1).β_le⟩
    have hNst : NStar (T'.pl.P 1).β ≤ (T'.pl.P 1).N := by
      have hPe : T'.pl.P 1 = T.pl.P 1 := (hsc1 1 hk1).2.2.1
      have h := hD.thr 1 le_rfl hk1
      have hNj : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
      rw [hPe, ← hNj]; exact h
    have he : Real.exp 1 ≤ (T'.pl.P 1).N :=
      (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβ.1).trans hNst) hβ.1 hβ.2).1
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
  have hEn0 : 0 ≤ En (T'.pl.P 1).β := by
    have hβ : 0 < (T'.pl.P 1).β ∧ (T'.pl.P 1).β ≤ 1 / 80 := ⟨(T'.pl.P 1).β_pos, (T'.pl.P 1).β_le⟩
    have h8 := hD.cg _ hβ.1 hβ.2
    have hcd := hD.cd _ hβ.1 hβ.2
    have : 0 < 8 / (T'.pl.P 1).β := div_pos (by norm_num) hβ.1
    linarith [hcd.1, hcd.2]
  have hspeedLe : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL (excLetter En) 1 := by
    change (T'.pl.P 1).gauge (speedLetter En (T'.pl.P 1).β) ≤
        (T'.pl.P 1).gauge (excLetter En (T'.pl.P 1).β)
    unfold LayerParams.gauge speedLetter excLetter
    exact Real.rpow_le_rpow_of_exponent_le hlogP1 (by linarith)
  have hg3 : T'.gaugeL (fun β ↦ 3 * Cn β) 1 = T'.gaugeL Cn 1 ^ 3 := by
    change (T'.pl.P 1).gauge (3 * Cn (T'.pl.P 1).β) = (T'.pl.P 1).gauge (Cn (T'.pl.P 1).β) ^ 3
    unfold LayerParams.gauge
    rw [show (3 : ℝ) * Cn (T'.pl.P 1).β = Cn (T'.pl.P 1).β * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul (by linarith), Real.rpow_natCast]
  have hL0velP : ∀ u ∈ Icc ts t₁, ‖T'.nodeRel 0 u‖ ≤
      2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) →
      (∀ v ∈ Icc 0 u, T'.dTot 0 v ≤
        2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) →
      (∀ v ∈ Icc 0 u, |deriv T'.pl.ψ v| ≤ 1) →
      ‖T'.vNode 0 u‖ ≤ |T'.pl.Om0 u| *
        (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) := by
    intro u hu hn hd hψu
    have hu0 : u ∈ Icc (0 : ℝ) t₁ := ⟨(ht0.trans hts.1).trans hu.1, hu.2⟩
    have hxc : ‖T'.xc u‖ ≤ 2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1) :=
      (site_within_dTot T' u hu0.1 hB'.xc_zero
        ((hreg.site.of_le (mod_cast le_top)).mono (Icc_subset_Icc le_rfl hu.2))).1.trans
        (hd u ⟨hu0.1, le_rfl⟩)
    have hTV : ∫ v in (0 : ℝ)..u, |deriv T'.pl.ψ v| ≤ t₁ := by
      by_cases hint : IntervalIntegrable (fun v ↦ |deriv T'.pl.ψ v|) volume 0 u
      · have h1 : ∫ v in (0 : ℝ)..u, |deriv T'.pl.ψ v| ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hu0.1 hint (by simp) fun v hv ↦ hψu v hv
        simp at h1; linarith [hu0.2]
      · rw [intervalIntegral.integral_undef hint]; exact hu0.1.trans hu0.2
    have hphase := base_nodeline_offset_le K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext
        t₁ hrun hB' u hu0
      t₁ (hu0.1.trans hu0.2) hTV (fun v hv ↦ by have := hd v hv; linarith [hL0core.2])
    have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by simp [Tower.TowerData.N]
    have hN1pos : 0 < T'.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
    have hgE0 : 0 ≤ T'.gaugeL (excLetter En) 1 := (hgposG (excLetter En) 1 le_rfl (by omega)).le
    have hgC : 0 < T'.gaugeL Cn 1 := hgposG Cn 1 le_rfl (by omega)
    have hsq : 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * t₁ * T'.dTot 0 u ^ 2 ≤
        T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 / 2 := by
      have hdu := hd u ⟨hu0.1, le_rfl⟩
      have hd0 : 0 ≤ T'.dTot 0 u := by
        have := hdTmono ⟨le_rfl, ht1le⟩ hu0 hu0.1
        have h00 : T'.dTot 0 0 = 0 := by unfold Tower.TowerData.dTot; simp
        simp only [h00] at this; exact this
      have hc0 : 0 ≤ 1 + T'.pl.base.N0 + g.r₀⁻¹ := by
        have := T'.pl.base.N0_pos; have := inv_pos.2 g.r₀_pos; linarith
      have ht1' : 0 ≤ t₁ := hu0.1.trans hu0.2
      have hNN : (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1)) ^ 2 = T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN1pos.le]; norm_num; ring_nf
      have hx0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) := Real.rpow_nonneg hN1pos.le _
      have h2 : T'.dTot 0 u ^ 2 ≤
          (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ^ 2 :=
        pow_le_pow_left₀ hd0 hdu 2
      have h2' : T'.dTot 0 u ^ 2 ≤ 4 * T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) *
          T'.gaugeL (excLetter En) 1 ^ 2 := by
        rw [← hNN]
        calc T'.dTot 0 u ^ 2 ≤
              (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ^ 2 := h2
          _ = 4 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1)) ^ 2 * T'.gaugeL (excLetter En)
              1 ^ 2 := by ring
      have hroom' : 32 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * t₁ ≤ 2 * T'.gaugeL Cn 1 := by linarith
      have hE2 : T'.gaugeL (excLetter En) 1 ^ 2 ≤ T'.gaugeL Cn 1 ^ 2 / 4 :=
        calc T'.gaugeL (excLetter En) 1 ^ 2 ≤
              (T'.gaugeL Cn 1 / 2) ^ 2 := pow_le_pow_left₀ hgE0 hhalfExc 2
          _ = T'.gaugeL Cn 1 ^ 2 / 4 := by ring
      calc 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * t₁ * T'.dTot 0 u ^ 2
          ≤ 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * t₁ *
            (4 * T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 ^ 2) :=
            mul_le_mul_of_nonneg_left h2' (mul_nonneg (mul_nonneg (by norm_num) hc0) ht1')
        _ = (32 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * t₁) *
            (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 ^ 2) := by ring
        _ ≤ (2 * T'.gaugeL Cn 1) *
            (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 ^ 2) :=
            mul_le_mul_of_nonneg_right hroom' (mul_nonneg hx0 (sq_nonneg _))
        _ ≤ (2 * T'.gaugeL Cn 1) * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * (T'.gaugeL Cn 1 ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 hx0) (by linarith [hgC.le])
        _ = T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 / 2 := by ring
    have hv := Lnode0_vel_pointwise Cn (fun β ↦ 3 * Cn β) b T' k t₁ hB' hreg ρ hf1 u hu0
      (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) hxc hn hL0core
        (by rw [hg3]; exact hphase.trans hsq)
    rw [hg3] at hv; exact hv
  have ER := chainR_open_aux_ring (Cgh' := En) hts.2 htk htinT (fun m hm ↦
      (hle m k hm le_rfl).trans htk)
    (ht0.trans hts.1) hhalf hgpos hhalfExc (hgposG (excLetter En) 1 le_rfl (by omega))
    (hgposG (speedLetter En) 1 le_rfl (by omega)) hspeedLe hσ hN hk1 ⟨hcar.2.1, hcar.2.2.1,
      hcar.2.2.2.1, hcar.2.2.2.2.1, hcar.2.2.2.2.2.1, hcar.2.2.2.2.2.2.1, hcar.2.2.2.2.2.2.2.1⟩
      hnodes hL0velP hψev hdTmono
    (fun m hm ↦ cwaV (hLq m (by omega)).1 (htinT m (by omega)))
    (fun m _ hm ↦ ⟨cwaV (hxiE m (by omega)).1 (htinT m (by omega)),
      (hxiE m (by omega)).2 ts ⟨htinT m (by omega), hts.2⟩⟩)
    (fun m hm htn ↦
      cwaV ((hLq m (by omega)).2.1 ((hreg.nodes (m + 1) (by omega)).of_le (mod_cast le_top))).1 htn)
    (fun m hm ↦ cwaV (hLq m hm).2.2.2.1 (htinT m hm))
    (fun m hm j ↦ ⟨cwaV ((hLq m hm).2.2.2.2.1 j).1 (htinT m hm),
      cwaV ((hLq m hm).2.2.2.2.1 j).2.1 (htinT m hm),
      fun i ↦ cwaV (((hLq m hm).2.2.2.2.1 j).2.2 i) (htinT m hm)⟩)
    (fun m h1 hm ↦ cwaV ((hLq m hm).2.2.2.2.2.1 h1) (htinT m hm))
      (cwa (hLq 0 (Nat.zero_le _)).2.2.2.2.2.2 (ht0.trans hts.1)) hxcD
  have EH : ∀ᶠ s in 𝓝[Icc ts t₁] ts, (T.pl.t k < s → T'.pl.H2m (k + 1) s) ∧
      (T.pl.t k < s → T'.pl.H1m (k + 1) (1000 / T'.pl.psi0 (k + 1) ^ 2) s) ∧
      (T.pl.t k < s → ∀ v : R2,
        |inner ℝ (Tower.unitVec (T'.pl.xi k s))
          ((fderiv ℝ (T'.pl.uL k s) 0 -
            (T'.conjFactor k s * T'.pl.Omega k s) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k s)))
                (perp (Tower.unitVec (T'.pl.xi k s)))) v)| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
            T'.pl.sigmaFlat k * ‖v‖) := by
    obtain ⟨hΦc, hRc, hcyc⟩ := hprop (k + 1) (by omega) le_rfl
    exact chainR_open_aux_child (T₀ := T)
        (Cε := Cε) hts hk1 htk' htinT hreg hΦc hRc hcyc hcar.2.2.2.2.2.2.2.2.1 hH1s
        hH2s hnrs hslackCε
      hcontG hcontXi (hgposG Cε k hk1 (by omega)) (hσ k le_rfl) (hN k) (hxiE k (by omega))
        (hc1 k (by omega)).1
  apply Tower.chain_open_aux_monotone_aux_eps'
  filter_upwards [EP, ER, EH] with s hP hRs hH
  exact ⟨hP, hRs.1, hRs.2.1, hRs.2.2.1, hRs.2.2.2.1, hRs.2.2.2.2.1, hRs.2.2.2.2.2.1,
      hRs.2.2.2.2.2.2, hH.1, hH.2.1, hH.2.2⟩

end Chain
end Tower
end EulerBlowup.Ring
