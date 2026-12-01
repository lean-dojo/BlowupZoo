/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.TiltsAndDrifts

/-!
# Tilt drifts across the blend and the slope ratio cores

We bound the drift of the relative tilt of the new layer across the blend
(`b1_vthTop_drift_blend_of_standing`) and the previous tilt over the blend: its cone
(`b1_phiPrev_cone_of_standing`), the condition `α ℓ ≤ 1` (`b1_phiPrev_alpha_of_standing`) and its
forcing (`b1_phiPrev_f0_of_standing`). Section `P` proves the real cores of the slope ratio and
clock fields (`rb_num_pos_core`, `s_clock_dom_core`, `rb_cap_core`) and the numerical facts of the
letters (`plantingLetters_of_standing`, `floor_blend_of_standing`).
-/

public section

noncomputable section
open Set
namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitBSFactsBOfStanding
open Protocol
section R
open Protocol BoxesGeneric

/-- Under the sub-standing, `Σ σ_q oldTiltSumB q` is at most a sum of `s_l σ_l`. -/
theorem sum_sig_oldTilt_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) (hv : 0
    ≤ d.cB.carried.vthOldHiA)
    (hB : ∀ l : Fin (d.j + 1), 0 ≤ tiltScaleAt d.pd l) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ≤
      d.cB.carried.vthOldHiA / (1 - d.epsS) *
        ∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
          tiltScaleAt d.pd l * d.S.sigma l.val else 0 := by
  have hε : 0 < 1 - d.epsS := by have := hst.hsmall.epss_le_half; linarith
  have hL : (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) =
      ∑ l : Fin (d.j + 1), ∑ q : Fin (d.j + 1),
        if q < l ∧ l ≤ prevIdx d.j then sigAt d.pd q.val * (d.cB.carried.vthOldHiA
            * tiltScaleAt d.pd l)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    unfold BlendRates.oldTiltSumB
    by_cases hq : q < prevIdx d.j
    · rw [ite_eq_left hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : q < l ∧ l ≤ prevIdx d.j
      · rw [ite_eq_left hl, ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hl, mul_zero]
    · rw [ite_eq_right hq]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hq (lt_of_lt_of_le h1 h2)
  rw [hL, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  by_cases hl : 0 < l.val ∧ l ≤ prevIdx d.j
  · rw [ite_eq_left hl]
    have hinner : (∑ q : Fin (d.j + 1), if q < l ∧ l ≤ prevIdx d.j then
          sigAt d.pd q.val * (d.cB.carried.vthOldHiA * tiltScaleAt d.pd l) else 0) =
        (d.cB.carried.vthOldHiA * tiltScaleAt d.pd l) *
          ∑ q : Fin (d.j + 1), if q < l then sigAt d.pd q.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q < l
      · rw [ite_eq_left ⟨hq, hl.2⟩, ite_eq_left hq, mul_comm]
      · rw [ite_eq_right (fun h ↦ hq h.1), ite_eq_right hq, mul_zero]
    rw [hinner]
    have hs := sum_sig_lt_le d hst l
    have hs' : (∑ q : Fin (d.j + 1), if q < l then sigAt d.pd q.val else 0) ≤
        d.S.sigma l.val / (1 - d.epsS) := by
      rw [le_div_iff₀ hε]; linarith
    have hc : 0 ≤ d.cB.carried.vthOldHiA * tiltScaleAt d.pd l := mul_nonneg hv (hB l)
    calc (d.cB.carried.vthOldHiA * tiltScaleAt d.pd l) *
          (∑ q : Fin (d.j + 1), if q < l then sigAt d.pd q.val else 0)
        ≤ (d.cB.carried.vthOldHiA * tiltScaleAt d.pd l) * (d.S.sigma l.val / (1 - d.epsS)) :=
          mul_le_mul_of_nonneg_left hs' hc
      _ = d.cB.carried.vthOldHiA / (1 - d.epsS) * (tiltScaleAt d.pd l * d.S.sigma l.val) := by ring
  · rw [ite_eq_right hl, mul_zero]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).le
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hl ⟨by have := Fin.lt_def.1 h1; omega, h2⟩

/-- The previous-layer sum of `tiltScaleAt l * sigma l` over `Fin (j + 1)` is the sum of
`tiltAlong i * sigma (i - 1)` over `2 ≤ i ≤ j`. -/
theorem sum_prev_tiltScaleAt_sigma_eq (d : Leaves.LeafData) :
    (∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
        tiltScaleAt d.pd l * d.S.sigma l.val else 0) =
      ∑ i ∈ Finset.Icc 2 d.j, tiltAlong d.P d.N1 d.k d.S.sigma i * d.S.sigma (i - 1) := by
  have hg : ∀ l : Fin (d.j + 1), (if 0 < l.val ∧ l ≤ prevIdx d.j then
      tiltScaleAt d.pd l * d.S.sigma l.val else 0) =
      (fun n : ℕ ↦ if 0 < n ∧ n ≤ d.j - 1 then tiltScaleAt d.pd n * d.S.sigma n else 0) l.val
          := by
    intro l
    have : (l ≤ prevIdx d.j) = (l.val ≤ d.j - 1) := by rw [Fin.le_def]; rfl
    simp only [this]
  rw [Finset.sum_congr rfl (fun l _ ↦ hg l), Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    if 0 < n ∧ n ≤ d.j - 1 then tiltScaleAt d.pd n * d.S.sigma n else 0) (d.j + 1)]
  · rw [← Finset.sum_filter]
    have hset : (Finset.range (d.j + 1)).filter (fun l ↦ 0 < l ∧ l ≤ d.j - 1) =
        Finset.Ico 1 d.j := by grind
    rw [hset, show Finset.Icc 2 d.j = Finset.Ico (1 + 1) (d.j + 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) l).sAngle * d.S.sigma l = _
    rw [← ReadoutDict.readout_sTilt_succ, Nat.add_sub_cancel]
    rfl

/-- Under the sub-standing, `(1 - εs) Σ s_l σ_l ≤ (1 + εs) εs Γ` over the layers up to the previous
one. -/
private theorem sum_tilt_sigma_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 - d.epsS) * (∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
        tiltScaleAt d.pd l * d.S.sigma l.val else 0) ≤
      (1 + d.epsS) * (d.epsS * d.S.Gam d.P d.N1 d.k (d.j + 1)) := by
  have hj := hst.one_le
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have h10 := hall.2.2.2.2.2.2.2.2.2.1
  have hεs := hst.hεs
  have hconv := sum_prev_tiltScaleAt_sigma_eq d
  rcases Nat.lt_or_ge d.j 2 with hlt | _
  · rw [hconv, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    have := hst.sched.Gam_pos
    have : 0 ≤ 1 + d.epsS := by linarith
    positivity
  · have hS := (h10.2 d.j hj (Nat.le_succ _)).2.2.2
    have hG := (h10.1 d.j hj le_rfl).1
    rw [hconv]
    have hGj : rateAlong d.P d.N1 d.k d.S.sigma d.j ≤ d.epsS * rateAlong d.P d.N1 d.k d.S.sigma
        (d.j + 1) := hG
    have hε1 : 0 ≤ 1 + d.epsS := by linarith
    calc (1 - d.epsS) *
          ∑ i ∈ Finset.Icc 2 d.j, tiltAlong d.P d.N1 d.k d.S.sigma i * d.S.sigma (i - 1)
        ≤ (1 + d.epsS) * rateAlong d.P d.N1 d.k d.S.sigma d.j := hS
      _ ≤ (1 + d.epsS) * (d.epsS * rateAlong d.P d.N1 d.k d.S.sigma (d.j + 1)) :=
          mul_le_mul_of_nonneg_left hGj hε1
      _ = (1 + d.epsS) * (d.epsS * d.S.Gam d.P d.N1 d.k (d.j + 1)) := rfl

/-- Under the sub-standing, `(1 - εs) Σ_{q < prev} σ_q ≤ σ_{j-1}`. -/
theorem sum_sig_prev_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 - d.epsS) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤
      d.S.sigma (d.j - 1) := by
  have h := sum_sig_lt_le d hst (prevIdx d.j)
  exact h

/-- Under the sub-standing, `vthTopCap = (1 + 2 blendInnerDrift εs) s_j`. -/
theorem vthTopCap_eq (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    BlendCaps.vthTopCap d.cG d.cB d.pd d.j =
      (1 + 2 * (blendInnerDrift d.W d.L * d.epsS)) * tiltScaleAt d.pd d.j := by
  unfold BlendCaps.vthTopCap
  have hLo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have hHi : d.cG.box.vthTopHiR = 1 := by rw [hst.hcGeq]; rfl
  have hD : d.cB.vthTopDriftA = 2 * (blendInnerDrift d.W d.L * d.epsS) := by rw [hst.hcBeq]; rfl
  rw [hLo, hHi, hD]
  have h1 := hst.hsmall.blend_chi1
  have h2 := hst.hDom.kBlendDrift_dom
  have h3 := hst.hL.kGrowthDrift_pos; have h4 := hst.hL.kBlendPrev_pos
  have h5 := hst.hL.kE23_pos; have h6 := hst.hL.kE1_pos
  have hεs := hst.hεs
  have hCv : 0 ≤ d.W.Cvth := zero_le_one.trans hst.hW.Cvth_gt.le
  have hBD : 0 ≤ d.L.kBlendDrift := by nlinarith
  have hgd : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by nlinarith
  rw [abs_of_nonneg (by nlinarith), abs_one, max_eq_right (by nlinarith)]

/-- Under the sub-standing with `εs ≤ 1/16`, the old strain sum of the blend over `Γ` is small. -/
private theorem sum_sig_oldTilt_le_Gam (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) (hε16 : d.epsS
    ≤ 1 / 16) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ≤ 3 * d.W.Cvth * (d.epsS *
            (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
  have hεs := hst.hεs
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have hvth : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  have hCv := hst.hW.Cvth_gt
  have hP2 := sum_sig_oldTilt_le d hst (by rw [hvth]; linarith)
    (fun l ↦ by
      rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
      rcases Nat.lt_or_ge (l.val + 1) 2 with hlt | hge
      · have : l.val + 1 = 1 := by omega
        rw [this]
        change 0 ≤ stageTilt d.P 1 (logGain d.P d.N1 d.k 1) (d.S.sigma (1 - 2)) (d.S.sigma (1 - 1))
        unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos.le
      · exact ((hall.2.2.1).1 (l.val + 1) hge (by omega)).1.le)
  have hP3 := sum_tilt_sigma_le d hst
  rw [hvth] at hP2
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hG : 0 < (d.S.Gam d.P d.N1 d.k (d.j + 1)) := hst.sched.Gam_pos
  have hT : (∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
      tiltScaleAt d.pd l * d.S.sigma l.val else 0) ≤
      (1 + d.epsS) * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1))) / (1 - d.epsS) := by
    rw [le_div_iff₀ h1ε]; linarith
  have hnum : 2 * d.W.Cvth / (1 - d.epsS) * ((1 + d.epsS) * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j
      + 1))) / (1 - d.epsS)) ≤
      3 * d.W.Cvth * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos h1ε h1ε)]
    have hq : (17 / 16 : ℝ) ≤ 3 / 2 * ((1 - d.epsS) * (1 - d.epsS)) := by nlinarith
    have hpos : 0 ≤ d.W.Cvth * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq hpos]
  exact hP2.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans hnum)

/-- Under the sub-standing with `εs ≤ 1/16`, the old clock sizes times `vthTopCap` over `Γ` are at
most `2 εs`. -/
private theorem sum_sig_prev_le_Gam (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) (hε16 : d.epsS
    ≤ 1 / 16) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1 /
        (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤ 2 * d.epsS := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hσp : 0 < d.S.sigma (d.j - 1) := hst.hH.sigma_pos _ (by omega)
  have hGlo := GrowthPlanting.rate_window_of_standing hst.pre
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  obtain ⟨hLpos, hL1, -⟩ := (hall.2.2.2.2.1).1 (d.j + 1) (by omega) le_rfl
  have hB1 : (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤ d.S.sigma
      (d.j - 1) / (1 - d.epsS) := by
    rw [le_div_iff₀ h1ε]; have := sum_sig_prev_le d hst; linarith
  have h1 : 1 / (d.S.Gam d.P d.N1 d.k (d.j + 1)) ≤ 1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j
      + 1) * d.S.sigma (d.j - 1))) :=
    one_div_le_one_div_of_le (by positivity) hGlo
  have hL : 1 / logGain d.P d.N1 d.k (d.j + 1) ≤ d.epsS := by
    rw [div_le_iff₀ hLpos]; linarith
  calc (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1 /
      (d.S.Gam d.P d.N1 d.k (d.j + 1)))
      ≤ d.S.sigma (d.j - 1) / (1 - d.epsS) *
          (1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)))) :=
        mul_le_mul hB1 h1 (by have := hst.sched.Gam_pos; positivity) (div_nonneg hσp.le h1ε.le)
    _ = (1 / logGain d.P d.N1 d.k (d.j + 1)) * (1 / ((1 - d.epsS) * (1 - d.epsS))) := by grind
    _ ≤ d.epsS * 2 := by
        refine mul_le_mul hL ?_ (by positivity) hεs.le
        rw [div_le_iff₀ (by positivity)]; nlinarith
    _ = 2 * d.epsS := by ring

/-- Rewriting of the bracket in `vthTopRate` as old strain sum plus clock sizes times
`vthTopCap`. -/
private theorem vthTopRate_bracket_eq (d : Leaves.LeafData) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (BlendRates.omOldAbsB d.cB) * sigAt d.pd q.val * (2 * BlendRates.oldTiltSumB d.cB d.pd d.j q
            + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) else 0) =
      2 * (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) +
            (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin
            (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q < prevIdx d.j
  · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq]; ring
  · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]; ring

/-- Under the sub-standing, `15 CW Cvth + CW + 2 kBlendPrev ≤ blendInnerDrift`. -/
private theorem coef_le_blendInnerDrift (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    15 * d.W.CW * d.W.Cvth + d.W.CW + 2 * d.L.kBlendPrev ≤ blendInnerDrift d.W d.L := by
  unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
  have hkB := hst.hL.kBlendPrev_pos
  have hkE23 := hst.hDom.kE23_dom; have hkE1 := hst.hDom.kE1_dom
  have hCv := hst.hW.Cvth_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have h1 : d.W.CW ≤ d.W.CW * d.W.Cvth := by nlinarith
  have h2 : d.W.CW * d.W.Cvth ≤ d.W.CW * d.W.Cvth ^ 2 := by nlinarith
  have h3 : 2 * d.L.kBlendPrev ≤ (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := by nlinarith
  nlinarith

/-- Under the sub-standing, the drift of the relative tilt of the new layer across the blend is at
most `vthTopDriftR s`. -/
theorem b1_vthTop_drift_blend_of_standing (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) :
    BlendCaps.vthTopRate d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j /
        (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam ≤
      d.cB.vthTopDriftR * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
          := by
  change BlendCaps.vthTopRate d.cG d.cB d.pd d.j / (setupAt d.pd d.j).inp.Gam ≤
    d.cB.vthTopDriftR * tiltScaleAt d.pd d.j
  rw [Gam_eq]
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hε16, hbid, hbid0⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hR : d.cB.vthTopDriftR = blendInnerDrift d.W d.L * d.epsS := by rw [hst.hcBeq]; rfl
  have hPR : d.cB.omPrevR = d.L.kBlendPrev * d.epsS := by rw [hst.hcBeq]; rfl
  have hω : (BlendRates.omOldAbsB d.cB) ≤ 2 * d.W.CW := by
    rw [hst.hcBeq]
    change max |d.W.cW / 2| |2 * d.W.CW| ≤ 2 * d.W.CW
    have h1 := hst.hW.cW_pos; have h2 := hst.hW.cW_lt; have h3 := hst.hW.CW_gt
    have h4 := hst.hW.vbar_gt
    refine max_le ?_ ?_
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]
  have hω0 : 0 ≤ (BlendRates.omOldAbsB d.cB) := BlendRates.omOldAbsB_nonneg d.cB
  have hkB := hst.hL.kBlendPrev_pos
  have hkE23 := hst.hDom.kE23_dom; have hkE1 := hst.hDom.kE1_dom
  have hCv := hst.hW.Cvth_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have hs0 : 0 ≤ (tiltScaleAt d.pd d.j) := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((hall.2.2.1).1 (d.j + 1) (by omega) le_rfl).1.le
  have hsε : (tiltScaleAt d.pd d.j) ≤ d.epsS := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((hall.2.2.1).1 (d.j + 1) (by omega) le_rfl).2.1
  have hG : 0 < (d.S.Gam d.P d.N1 d.k (d.j + 1)) := hst.sched.Gam_pos
  have hσ' : 0 ≤ sigAt d.pd (d.j - 1) := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
        1 = d.j by omega]
    exact (hst.hH.sigma_pos _ (Nat.lt_succ_self _)).le
  have hsg : (tiltScaleAt d.pd d.j) * sigAt d.pd (d.j - 1) ≤ (1 + d.epsS) * (d.S.Gam d.P d.N1 d.k
      (d.j + 1)) := by
    have h9 := (hall.2.2.2.2.2.2.2.2.1.1 (d.j + 1) (by omega) le_rfl).2.2.2.2.1
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq,
        Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 + 1 =
        d.j + 1 - 1 by omega]
    exact h9
  have hcap : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) = (1 + 2 * (blendInnerDrift d.W d.L
      * d.epsS)) * (tiltScaleAt d.pd d.j) := vthTopCap_eq d hst
  have hc54 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 5 / 4 * (tiltScaleAt d.pd d.j)
      := by rw [hcap]; nlinarith
  have hcap0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by rw [hcap]; positivity
  have hA := sum_sig_oldTilt_le_Gam d hst hε16
  have hB := sum_sig_prev_le_Gam d hst hε16
  have hA0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · refine mul_nonneg ?_ ?_
      · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
        exact (hst.hH.sigma_pos _ (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).le
      · refine Finset.sum_nonneg fun l _ ↦ ?_
        split_ifs with hl
        · have hvth : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
          rw [hvth, GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
          have hl2 : 2 ≤ l.val + 1 := by have := Fin.lt_def.1 hl.1; omega
          exact mul_nonneg (by linarith) ((hall.2.2.1).1 (l.val + 1) hl2 (by omega)).1.le
        · exact le_rfl
    · exact le_rfl
  have piece1 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * (BlendRates.omOldAbsB d.cB) *
      (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)) / (d.S.Gam d.P d.N1 d.k
            (d.j + 1)) ≤ 15 * d.W.CW * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    rw [div_le_iff₀ hG]
    have h1 : 2 * (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ≤ 2 * (2 * d.W.CW) * (3
            * d.W.Cvth * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1)))) :=
      mul_le_mul (by linarith) hA hA0 (by positivity)
    have h2 := mul_le_mul hc54 h1 (mul_nonneg (by positivity) hA0) (by positivity)
    have : 5 / 4 * (tiltScaleAt d.pd d.j) * (2 * (2 * d.W.CW) * (3 * d.W.Cvth * (d.epsS *
        (d.S.Gam d.P d.N1 d.k (d.j + 1))))) =
        15 * d.W.CW * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j)) * (d.S.Gam d.P d.N1 d.k (d.j
            + 1)) := by ring
    linarith
  have piece2 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
      + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) / (d.S.Gam d.P d.N1 d.k (d.j + 1))
      ≤ d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    have e : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
        + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) / (d.S.Gam d.P d.N1 d.k (d.j + 1)) =
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
            (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) * ((∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1 / (d.S.Gam d.P d.N1 d.k
            (d.j + 1)))) := by ring
    rw [e]
    have h1 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) ≤ (5 / 4 * (tiltScaleAt d.pd d.j)) * ((2
        * d.W.CW) * (5 / 4 * (tiltScaleAt d.pd d.j))) :=
      mul_le_mul hc54 (mul_le_mul hω hc54 hcap0 (by positivity)) (mul_nonneg hω0 hcap0)
          (by positivity)
    have hB0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1 /
        (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
      refine mul_nonneg (Finset.sum_nonneg fun q _ ↦ ?_) (by positivity)
      split_ifs with hq
      · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
        exact (hst.hH.sigma_pos _ (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).le
      · exact le_rfl
    have h2 := mul_le_mul h1 hB (hB0) (by positivity)
    have hss : (tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j) ≤ (1 / 16) * (tiltScaleAt d.pd d.j)
        := by nlinarith
    have h3 : (25 / 4) * (d.W.CW * d.epsS) * ((tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j)) ≤
        (25 / 4) * (d.W.CW * d.epsS) * ((1 / 16) * (tiltScaleAt d.pd d.j)) :=
      mul_le_mul_of_nonneg_left hss (by positivity)
    have h4 : 0 ≤ d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j)) := by positivity
    nlinarith
  have piece3 : d.cB.omPrevR * sigAt d.pd (d.j - 1) *
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ^ 2 / (d.S.Gam d.P d.N1 d.k (d.j + 1)) ≤
      2 * d.L.kBlendPrev * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    rw [hPR, div_le_iff₀ hG]
    have h1 : sigAt d.pd (d.j - 1) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ^ 2 ≤ (25 / 16 *
        (tiltScaleAt d.pd d.j)) * ((1 + d.epsS) * (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
      calc sigAt d.pd (d.j - 1) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ^ 2
          ≤ sigAt d.pd (d.j - 1) * (5 / 4 * (tiltScaleAt d.pd d.j)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcap0 hc54 2) hσ'
        _ = (25 / 16 * (tiltScaleAt d.pd d.j)) * ((tiltScaleAt d.pd d.j) * sigAt d.pd (d.j - 1))
            := by ring
        _ ≤ (25 / 16 * (tiltScaleAt d.pd d.j)) * ((1 + d.epsS) * (d.S.Gam d.P d.N1 d.k (d.j
            + 1))) :=
            mul_le_mul_of_nonneg_left hsg (by positivity)
    have h2 : d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) *
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ^ 2 ≤
        d.L.kBlendPrev * d.epsS * ((25 / 16 * (tiltScaleAt d.pd d.j)) * ((1 + d.epsS) *
            (d.S.Gam d.P d.N1 d.k (d.j + 1)))) := by
      rw [mul_assoc (d.L.kBlendPrev * d.epsS)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (25 / 16 : ℝ) * (1 + d.epsS) ≤ 2 := by linarith
    have h4 : d.L.kBlendPrev * d.epsS * ((25 / 16 * (tiltScaleAt d.pd d.j)) * ((1 + d.epsS) *
        (d.S.Gam d.P d.N1 d.k (d.j + 1)))) ≤
        2 * (d.L.kBlendPrev * d.epsS * (tiltScaleAt d.pd d.j) * (d.S.Gam d.P d.N1 d.k (d.j + 1)))
            := by
      have h5 := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ d.L.kBlendPrev * d.epsS * (tiltScaleAt d.pd d.j) * (d.S.Gam d.P d.N1 d.k (d.j
            + 1)) by positivity)
      calc d.L.kBlendPrev * d.epsS * ((25 / 16 * (tiltScaleAt d.pd d.j)) * ((1 + d.epsS) *
          (d.S.Gam d.P d.N1 d.k (d.j + 1))))
          = (25 / 16 * (1 + d.epsS)) * (d.L.kBlendPrev * d.epsS * (tiltScaleAt d.pd d.j) *
              (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by ring
        _ ≤ 2 * (d.L.kBlendPrev * d.epsS * (tiltScaleAt d.pd d.j) * (d.S.Gam d.P d.N1 d.k (d.j
            + 1))) := h5
    have e5 : 2 * d.L.kBlendPrev * (d.epsS * (tiltScaleAt d.pd d.j)) * (d.S.Gam d.P d.N1 d.k (d.j
        + 1)) =
        2 * (d.L.kBlendPrev * d.epsS * (tiltScaleAt d.pd d.j) * (d.S.Gam d.P d.N1 d.k (d.j + 1)))
            := by ring
    rw [e5]
    exact h2.trans h4
  unfold BlendCaps.vthTopRate
  rw [vthTopRate_bracket_eq d, add_div, mul_add, add_div, hR]
  have hcoef := coef_le_blendInnerDrift d hst
  have hεs0 : 0 ≤ d.epsS * (tiltScaleAt d.pd d.j) := by positivity
  have := mul_le_mul_of_nonneg_right hcoef hεs0
  linarith

/-- Under the sub-standing, the blend tilt bands are nonnegative and at most one. -/
private theorem blend_angles_small (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 ≤ d.cB.phiTopVarpiA * varpiAt d.pd d.j + d.cB.phiTopSA * tiltScaleAt d.pd d.j ∧
    d.cB.phiTopVarpiA * varpiAt d.pd d.j + d.cB.phiTopSA * tiltScaleAt d.pd d.j ≤ 1 ∧
    0 ≤ d.cB.phiPrevA * tiltScaleAt d.pd d.j ∧ d.cB.phiPrevA * tiltScaleAt d.pd d.j ≤ 1 := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hε2 := hst.hsmall.epss_le_half
  have hall := hst.hschedF (d.j + 1) (GrowthPlanting.clockLaw_of_standing hst.pre)
  obtain ⟨hs_pos, hs_le, hvarpi, -, -, hcone_s, hcone_v⟩ := (hall.2.2.1).1 (d.j
      + 1) (by omega) le_rfl
  have hV : d.cB.phiTopVarpiA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hst.hcBeq]; rfl
  have hSA : d.cB.phiTopSA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  have hPA : d.cB.phiPrevA = StageAnalysis.blendScale d.W := by rw [hst.hcBeq]; rfl
  have hCv := hst.hW.Cvth_gt
  have hCphi : 0 ≤ d.W.Cphi := by
    have := hst.hPW.Cphi_gt; have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; nlinarith
  have hsStar := hst.hP.sStar_lt_one; have hsStar0 := hst.hP.sStar_pos
  obtain ⟨hε16, -, -⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hϖ : varpiAt d.pd d.j = tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
    unfold varpiAt
    change (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Lam *
        (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).sAngle = _
    rw [← ReadoutDict.readout_Lam_succ, ← ReadoutDict.readout_sTilt_succ]
    change steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) *
        tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) =
      tiltAmplitude d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j + 1 - 2))
        (d.S.sigma (d.j + 1 - 1))
    unfold steerRate tiltAmplitude
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rw [hV, hSA, hPA, hϖ, GrowthFactsBRatesOfLetters.tiltScaleAt_eq,
    show d.S.sTilt d.P d.N1 d.k (d.j + 1) = tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) from rfl]
  have hs : 0 ≤ tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := hs_pos.le
  have hv0 : 0 ≤ tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
    rw [hvarpi]
    exact mul_nonneg ((hall.2.2.2.2.1).1 (d.j + 1) (by omega) le_rfl).1.le hs
  have hbs : 0 < StageAnalysis.blendScale d.W := by unfold StageAnalysis.blendScale; positivity
  have hbs1 : StageAnalysis.blendScale d.W ≤ 1 := by
    unfold StageAnalysis.blendScale; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · have h0 : (d.W.Cphi + d.W.Cvth) * tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) ≤
        (d.W.Cphi + 2 * d.W.Cvth) * tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hv0
    have h2 : d.epsS * d.P.sStar ≤ 1 / 16 * 1 :=
      mul_le_mul hε16 hsStar.le hsStar0.le (by norm_num)
    nlinarith
  · calc StageAnalysis.blendScale d.W * tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1)
        ≤ 1 * tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := mul_le_mul_of_nonneg_right hbs1 hs
      _ ≤ 1 := by rw [one_mul]; exact hs_le.trans (by linarith)

/-- For `0 ≤ x ≤ 1`, `cos x ≥ 1/2`. -/
theorem half_le_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 / 2 ≤ Real.cos x := by cas

/-- Under the sub-standing, the envelope `phiPrevA s + vthTopCap` is nonnegative and small. -/
theorem phiTop_envelope_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 ≤ d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j ∧
    d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤
      21 / 16 * tiltScaleAt d.pd d.j ∧
    21 / 16 * tiltScaleAt d.pd d.j ≤ 1 / 8 := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hε16, hbid, hbid0⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hPA : d.cB.phiPrevA = StageAnalysis.blendScale d.W := by rw [hst.hcBeq]; rfl
  have hCv := hst.hW.Cvth_gt
  have hbs0 : 0 ≤ StageAnalysis.blendScale d.W := by unfold StageAnalysis.blendScale; positivity
  have hbs : StageAnalysis.blendScale d.W ≤ 1 / 16 := by
    unfold StageAnalysis.blendScale
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((sched_at d hst).2.1.1 (d.j + 1) (by omega) le_rfl).1.le
  have hsε : tiltScaleAt d.pd d.j ≤ d.epsS := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((sched_at d hst).2.1.1 (d.j + 1) (by omega) le_rfl).2.1
  have hcap := vthTopCap_eq d hst
  rw [hPA, hcap]
  refine ⟨by positivity, by nlinarith, by nlinarith⟩

/-- Under the sub-standing, the blend previous tilt band plus `vthTopCap` stays below `π/2`. -/
theorem b1_phiPrev_cone_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
        + BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j < Real.pi
        / 2 := by
  obtain ⟨-, h1, h2⟩ := phiTop_envelope_le d hst
  have := Real.pi_gt_three
  change d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j < Real.pi / 2
  linarith

/-- Under the sub-standing, the coefficient `phiPrevAlphaB` of the previous tilt rate times the
blend length `1/Γ` is at most one, the condition `α ℓ ≤ 1` of the sharp previous-layer bound. -/
theorem b1_phiPrev_alpha_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (d.cB.omPrevA * BoxesGeneric.sigAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) (d.j - 1) *
          BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j /
          Real.cos (d.cB.phiPrevA * BoxesGeneric.tiltScaleAt
                (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j + BlendCaps.vthTopCap d.cG d.cB
                (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) +
        BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j /
          Real.cos (d.cB.phiPrevA * BoxesGeneric.tiltScaleAt
                (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j)) *
      (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam) ≤ 1 := by
  change (d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j /
        Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) +
      BlendRates.rhoPrevRateB d.cB d.pd d.j / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j)) *
    (1 / (setupAt d.pd d.j).inp.Gam) ≤ 1
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hφ0, hφ1, hφ2⟩ := phiTop_envelope_le d hst
  obtain ⟨-, -, hθ0', hθ1'⟩ := blend_angles_small d hst
  have hc1 := half_le_cos hφ0 (by linarith)
  have hc2 := half_le_cos hθ0' hθ1'
  obtain ⟨hε16, hbid, hbid0⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hr := rhoPrevRate_over_Gam_le d hst
  have hcap := vthTopCap_le d hst
  have hsg := s_sigma_le_Gam d hst
  have hA : d.cB.omPrevA = 2 * (d.L.kBlendPrev * d.epsS) := by rw [hst.hcBeq]; rfl
  have hG : 0 < (setupAt d.pd d.j).inp.Gam := by rw [Gam_eq]; exact hst.sched.Gam_pos
  have hσ := (sigAt_prev_pos d hst).le
  have hkB := hst.hL.kBlendPrev_pos
  have hCv := hst.hW.Cvth_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hr0 : 0 ≤ BlendRates.rhoPrevRateB d.cB d.pd d.j :=
    BlendRates.rhoPrevRateB_nonneg d.cB d.pd d.j fun i hi ↦ by
      rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
          exact (hst.hH.sigma_pos _ (by omega)).le
  have hcap0 : 0 ≤ BlendCaps.vthTopCap d.cG d.cB d.pd d.j := by
    rw [vthTopCap_eq d hst]
    refine mul_nonneg (by positivity) ?_
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
    exact ((sched_at d hst).2.1.1 (d.j + 1) (by omega) le_rfl).1.le
  have hkBε : d.L.kBlendPrev * d.epsS ≤ 1 / 96 := by
    have h12 : 12 * d.L.kBlendPrev ≤ blendInnerDrift d.W d.L := by
      unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
      have := hst.hL.kE23_pos; have := hst.hL.kE1_pos
      have : 12 * d.L.kBlendPrev ≤ (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := by
        refine mul_le_mul_of_nonneg_right ?_ hkB.le; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right h12 hεs.le
    linarith
  have hCWs : d.W.CW * d.epsS ≤ 1 / 320 := by
    have hkE1 := hst.hDom.kE1_dom
    have h40 : 40 * d.W.CW ≤ d.L.kE1 := by
      have : 40 * d.W.CW ≤ 40 * d.W.CW * d.W.Cvth ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      linarith
    have h1 : 40 * d.W.CW * d.epsS ≤ d.L.kE1 * d.epsS := mul_le_mul_of_nonneg_right h40 hεs.le
    have h2 : d.L.kE1 * d.epsS ≤ blendInnerDrift d.W d.L * d.epsS := by
      refine mul_le_mul_of_nonneg_right ?_ hεs.le
      unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
      have := hst.hL.kE23_pos
      have : 0 ≤ (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := by positivity
      linarith
    linarith
  have hT1 : d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
      (1 / (setupAt d.pd d.j).inp.Gam) ≤ 6 * (d.L.kBlendPrev * d.epsS) := by
    rw [hA]
    have h1 : sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤
        2 * ((1 + d.epsS) * (setupAt d.pd d.j).inp.Gam) := by
      calc sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j
          ≤ sigAt d.pd (d.j - 1) * (2 * tiltScaleAt d.pd d.j) := mul_le_mul_of_nonneg_left hcap hσ
        _ = 2 * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by ring
        _ ≤ 2 * ((1 + d.epsS) * (setupAt d.pd d.j).inp.Gam) :=
            mul_le_mul_of_nonneg_left hsg (by norm_num)
    have h2 : sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
        (1 / (setupAt d.pd d.j).inp.Gam) ≤ 2 * (1 + d.epsS) := by
      rw [mul_one_div, div_le_iff₀ hG]; linarith
    have h3 : 2 * (1 + d.epsS) ≤ 3 := by linarith
    calc 2 * (d.L.kBlendPrev * d.epsS) * sigAt d.pd (d.j - 1) *
          BlendCaps.vthTopCap d.cG d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam)
        = 2 * (d.L.kBlendPrev * d.epsS) * (sigAt d.pd (d.j - 1) *
            BlendCaps.vthTopCap d.cG d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam)) := by ring
      _ ≤ 2 * (d.L.kBlendPrev * d.epsS) * 3 :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = 6 * (d.L.kBlendPrev * d.epsS) := by ring
  have hcos1 : 0 < Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j +
      BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by linarith
  have hcos2 : 0 < Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j) := by linarith
  rw [add_mul]
  have hU1 : d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j /
        Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) ≤ 2 * (6 * (d.L.kBlendPrev * d.epsS)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcos1]
    have hn : 0 ≤ d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
        (1 / (setupAt d.pd d.j).inp.Gam) := by rw [hA]; positivity
    nlinarith
  have hU2 : BlendRates.rhoPrevRateB d.cB d.pd d.j /
        Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) ≤ 2 * (8 * d.W.CW * d.epsS) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcos2]
    have hn : 0 ≤ BlendRates.rhoPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) := by
      positivity
    nlinarith
  linarith

/-- Rewriting of the forcing bracket of the previous tilt rate. -/
theorem phiPrev_f0_brackets_eq (d : Leaves.LeafData) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (BlendRates.omOldAbsB d.cB) * sigAt d.pd q.val *
          ((BlendRates.oldTiltSumB d.cB d.pd d.j q
              + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
            BlendRates.oldTiltSumB d.cB d.pd d.j q) else 0) =
      2 * (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ∧
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (BlendRates.omOldAbsB d.cB) * sigAt d.pd q.val *
          (BlendRates.oldTiltSumB d.cB d.pd d.j q
              + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) else 0) =
      (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q < prevIdx d.j
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq]; ring
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q < prevIdx d.j
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq]; ring
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]; ring

/-- Under the sub-standing, `31 CW Cvth + 2 CW ≤ kF`. -/
private theorem coef_le_kF (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    31 * d.W.CW * d.W.Cvth + 2 * d.W.CW ≤ d.L.kF := by
  have hF := hst.hDom.kF_dom
  have hkE23 := hst.hDom.kE23_dom; have hkE1 := hst.hDom.kE1_dom
  have hCv := hst.hW.Cvth_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have h1 : d.W.CW ≤ d.W.CW * d.W.Cvth := le_mul_of_one_le_right (by linarith) hCv.le
  have h2 : d.W.CW * d.W.Cvth ≤ d.W.CW * d.W.Cvth ^ 2 := by nlinarith
  have h4 : 4 * (d.W.Cvth + 1) * (10 * d.W.CW * d.W.Cvth) ≤ 4 * (d.W.Cvth + 1) * d.L.kE23 :=
    mul_le_mul_of_nonneg_left hkE23 (by positivity)
  nlinarith

/-- Under the sub-standing, the forcing of the previous tilt over the blend fits the recovered edge
`phiPrevR s`. -/
theorem b1_phiPrev_f0_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j *
          (∑ q : Fin (d.j + 1), (if q < BoxesGeneric.prevIdx d.j then
            BlendRates.omOldAbsB d.cB * BoxesGeneric.sigAt
                  (Protocol.protocolData d.W.CS d.P d.N1 d.k) q.val *
              ((BlendRates.oldTiltSumB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k)
                    d.j q +
                  BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) +
                BlendRates.oldTiltSumB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k)
                      d.j q) else 0)) +
        (∑ q : Fin (d.j + 1), (if q < BoxesGeneric.prevIdx d.j then
            BlendRates.omOldAbsB d.cB * BoxesGeneric.sigAt
                  (Protocol.protocolData d.W.CS d.P d.N1 d.k) q.val *
              (BlendRates.oldTiltSumB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k)
                    d.j q +
                BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j)
                      else 0)) *
          ((d.cB.phiPrevA * BoxesGeneric.tiltScaleAt
                (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
              BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) /
            Real.cos (d.cB.phiPrevA * BoxesGeneric.tiltScaleAt
                  (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
              BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j))) *
        (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)
              * Real.exp 1 ≤
      d.cB.phiPrevR * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨e1, e2⟩ := phiPrev_f0_brackets_eq d
  change ((BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j + 1), (if q < prevIdx d.j then
            (BlendRates.omOldAbsB d.cB) * sigAt d.pd q.val *
              ((BlendRates.oldTiltSumB d.cB d.pd d.j q
                  + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
                BlendRates.oldTiltSumB d.cB d.pd d.j q) else 0)) +
        (∑ q : Fin (d.j + 1), (if q < prevIdx d.j then
            (BlendRates.omOldAbsB d.cB) * sigAt d.pd q.val *
              (BlendRates.oldTiltSumB d.cB d.pd d.j q
                  + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) else 0)) *
          ((d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
              / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
              + BlendCaps.vthTopCap d.cG d.cB d.pd d.j))) *
        (1 / (setupAt d.pd d.j).inp.Gam) * Real.exp 1 ≤
      d.cB.phiPrevR * (tiltScaleAt d.pd d.j)
  rw [e1, e2, Gam_eq]
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hε16, hbid, hbid0⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hR : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [hst.hcBeq]; rfl
  have hω : (BlendRates.omOldAbsB d.cB) ≤ 2 * d.W.CW := omOldAbsB_le d hst
  have hω0 : 0 ≤ (BlendRates.omOldAbsB d.cB) := BlendRates.omOldAbsB_nonneg d.cB
  have hCv := hst.hW.Cvth_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hs0 : 0 ≤ (tiltScaleAt d.pd d.j) := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((sched_at d hst).2.1.1 (d.j + 1) (by omega) le_rfl).1.le
  have hsε : (tiltScaleAt d.pd d.j) ≤ d.epsS := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact ((sched_at d hst).2.1.1 (d.j + 1) (by omega) le_rfl).2.1
  have hG : 0 < (d.S.Gam d.P d.N1 d.k (d.j + 1)) := hst.sched.Gam_pos
  have hcap : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) = (1 + 2
      * (blendInnerDrift d.W d.L * d.epsS)) * (tiltScaleAt d.pd d.j) := vthTopCap_eq d hst
  have hc54 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 5 / 4 * (tiltScaleAt d.pd d.j)
      := by rw [hcap]; nlinarith
  have hcap0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by rw [hcap]; positivity
  have hA := sum_sig_oldTilt_le_Gam d hst hε16
  have hB := sum_sig_prev_le_Gam d hst hε16
  have hA0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · refine mul_nonneg ?_ ?_
      · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
        exact (hst.hH.sigma_pos _ (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).le
      · refine Finset.sum_nonneg fun l _ ↦ ?_
        split_ifs with hl
        · have hvth : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
          rw [hvth, GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
          have hl2 : 2 ≤ l.val + 1 := by have := Fin.lt_def.1 hl.1; omega
          exact mul_nonneg (by linarith) (((sched_at d hst).2.1).1 (l.val + 1) hl2 (by omega)).1.le
        · exact le_rfl
    · exact le_rfl
  have hB0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
      / (d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
    refine mul_nonneg (Finset.sum_nonneg fun q _ ↦ ?_) (by positivity)
    split_ifs with hq
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
      exact (hst.hH.sigma_pos _ (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).le
    · exact le_rfl
  obtain ⟨hφ0, hφ1, _⟩ := phiTop_envelope_le d hst
  have hcos := half_le_cos hφ0 (by linarith)
  have hrat : (d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
      / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
      ≤ 21 / 8 * (tiltScaleAt d.pd d.j) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hrat0 : 0 ≤ (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := div_nonneg hφ0 (by linarith)
  have hB0' : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
      exact (hst.hH.sigma_pos _ (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).le
    · exact le_rfl
  have hiG : 0 ≤ 1 / (d.S.Gam d.P d.N1 d.k (d.j + 1)) := by positivity
  have hX0 : 0 ≤ (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) := mul_nonneg (mul_nonneg hω0 hA0) hiG
  have hY0 : 0 ≤ (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
      / (d.S.Gam d.P d.N1 d.k (d.j + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hω0 hcap0) hB0') hiG
  have hωA : (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤ 6 * d.W.CW * d.W.Cvth * d.epsS := by
    rw [mul_one_div, div_le_iff₀ hG]
    have h := mul_le_mul hω hA hA0 (by positivity)
    have e : 2 * d.W.CW * (3 * d.W.Cvth * (d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1))))
        = 6 * d.W.CW * d.W.Cvth * d.epsS * (d.S.Gam d.P d.N1 d.k (d.j + 1)) := by linarith
    linarith
  have hωcB : (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
      / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤ 5 * d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    have h1 : (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
        ≤ (2 * d.W.CW) * (5 / 4 * (tiltScaleAt d.pd d.j))
        := mul_le_mul hω hc54 hcap0 (by positivity)
    have h2 := mul_le_mul h1 hB (hB0) (by positivity)
    have e : (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
        / (d.S.Gam d.P d.N1 d.k (d.j + 1))) = (BlendRates.omOldAbsB d.cB)
        * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((∑ q : Fin (d.j
        + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1 / (d.S.Gam d.P d.N1 d.k (d.j
        + 1)))) := by ring
    rw [e]; linarith
  have hss : (tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j) ≤ (1 / 16) * (tiltScaleAt d.pd d.j)
      := by nlinarith
  have hCεs : 0 ≤ d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j)) := by positivity
  have hCεss : d.W.CW * d.epsS * ((tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j))
      ≤ d.W.CW * d.epsS * ((1 / 16) * (tiltScaleAt d.pd d.j)) :=
    mul_le_mul_of_nonneg_left hss (by positivity)
  have hI : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * (BlendRates.omOldAbsB d.cB)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
      (15 * d.W.CW * d.W.Cvth + d.W.CW) * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    have e : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * (BlendRates.omOldAbsB d.cB)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) =
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * ((BlendRates.omOldAbsB d.cB)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1)))) + (BlendRates.omOldAbsB d.cB)
            * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1)))) := by ring
    rw [e]
    have h1 : 2 * ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1)))) + (BlendRates.omOldAbsB d.cB)
            * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
        2 * (6 * d.W.CW * d.W.Cvth * d.epsS) + 5 * d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j))
            := by linarith
    have h2 := mul_le_mul hc54 h1 (by linarith) (by positivity)
    have e3 : 5 / 4 * (tiltScaleAt d.pd d.j) * (2 * (6 * d.W.CW * d.W.Cvth * d.epsS) + 5 * d.W.CW
        * (d.epsS * (tiltScaleAt d.pd d.j))) =
        15 * d.W.CW * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j)) + 25 / 4 * (d.W.CW * d.epsS
            * ((tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j))) := by ring
    rw [e3] at h2
    linarith [h2, hCεss, hCεs]
  have hII : ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0))
            * ((d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
            + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) * (1 / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
      (16 * d.W.CW * d.W.Cvth + d.W.CW) * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    have e : ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0))
            * ((d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
            + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) * (1 / (d.S.Gam d.P d.N1 d.k (d.j + 1))) =
        ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) + (BlendRates.omOldAbsB d.cB)
            * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1)))) *
          ((d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
              / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
              + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) := by ring
    rw [e]
    have h1 : (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) + (BlendRates.omOldAbsB d.cB)
            * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) * (1
            / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
        6 * d.W.CW * d.W.Cvth * d.epsS + 5 * d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j))
            := by linarith
    have h2 := mul_le_mul h1 hrat hrat0 (by positivity)
    have e3 : (6 * d.W.CW * d.W.Cvth * d.epsS + 5 * d.W.CW * (d.epsS * (tiltScaleAt d.pd d.j)))
        * (21 / 8 * (tiltScaleAt d.pd d.j)) =
        63 / 4 * d.W.CW * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j)) + 105 / 8
            * (d.W.CW * d.epsS * ((tiltScaleAt d.pd d.j) * (tiltScaleAt d.pd d.j))) := by ring
    have hCv0 : 0 ≤ d.W.CW * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j)) := by positivity
    rw [e3] at h2
    linarith [h2, hCεss, hCεs, hCv0]
  rw [hR]
  have hcoef := coef_le_kF d hst
  have hεs0 : 0 ≤ d.epsS * (tiltScaleAt d.pd d.j) := by positivity
  have hsum : ((BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * (BlendRates.omOldAbsB d.cB)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) +
      ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0))
            * ((d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
            + BlendCaps.vthTopCap d.cG d.cB d.pd d.j))) * (1 / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
      d.L.kF * (d.epsS * (tiltScaleAt d.pd d.j)) := by
    rw [add_mul]
    have := mul_le_mul_of_nonneg_right hcoef hεs0
    linarith
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc _ ≤ d.L.kF * (d.epsS * (tiltScaleAt d.pd d.j)) * Real.exp 1
      := mul_le_mul_of_nonneg_right hsum he
    _ = Real.exp 1 * d.L.kF * d.epsS * (tiltScaleAt d.pd d.j) := by ring

end R

section P
open Protocol BoxesGrowth GrowthAdequate

/-- Under the planting standing, the blend old mass `oldMassB` is small against `σ_j² s_{j+1}`. -/
theorem oldMassBlend_le {d : Leaves.LeafData} (hst : GrowthPlanting.PreStanding d)
    (haOld : 0 ≤ 1 + d.cB.carried.aOldTolA) :
    RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      (1 + d.cB.carried.aOldTolA) * (d.epsS / ((1 - d.epsS ^ 2) * logGain d.P d.N1 d.k (d.j + 1))) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  unfold RecoverBPampBoxes.oldMassB
  refine Eq.trans_le (Finset.sum_congr rfl fun k _ ↦ ?_)
      (GrowthPlanting.sum_ite_sigma_sq_le hst haOld)
  split_ifs <;> simp [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]

/-- Under the sub-standing, the floor numerator of `acoef` in the blend is positive. -/
theorem rb_num_pos_core (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (haOld : 0 ≤ 1 + d.cB.carried.aOldTolA) (haPrev : d.cB.carried.aPrevTolA ≤ 1)
    (hv0 : 0 ≤ d.cG.box.vthTopLoR - d.cB.vthTopDriftA)
    (hv1 : d.cG.box.vthTopLoR - d.cB.vthTopDriftA ≤ 1)
    (h_floor_blend : d.epsS * (3 + 2 * d.cB.carried.aOldTolA) <
      (1 - d.cB.carried.aPrevTolA) * (d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * (2 / Real.pi)) :
    0 < (1 - d.cB.carried.aPrevTolA) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt d.pd d.j) -
      |(BoxesGeneric.setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
  have hpre := hst.pre
  have hj := hpre.one_le
  have hεs := hpre.hεs
  have hεh := hpre.hsmall.epss_le_half
  have hsig : BoxesGeneric.sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]; congr 1; omega
  have hA0 : (BoxesGeneric.setupAt d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  rw [hsig, TrackLettersOfStanding.tiltScaleAt_eq, hA0,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hpre.hP.one_le_A0)]
  set σ := d.S.sigma d.j
  set s := d.S.sTilt d.P d.N1 d.k (d.j + 1)
  set L := logGain d.P d.N1 d.k (d.j + 1)
  set v := d.cG.box.vthTopLoR - d.cB.vthTopDriftA
  have hσ : 0 < σ := hpre.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < s := hpre.sched.sTilt_pos
  obtain ⟨hsε, hL1⟩ := GrowthPlanting.sTilt_le_epsS hpre
  have hL : 0 < L := hpre.sched.logGain_pos
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hA := GrowthPlanting.A0_le_sigma_sq_tilt hpre
  have hM := oldMassBlend_le hpre haOld
  have hcoefM : (1 + d.cB.carried.aOldTolA) * (d.epsS / ((1 - d.epsS ^ 2) * L)) ≤
      (1 + d.cB.carried.aOldTolA) * (2 * d.epsS) := by
    apply mul_le_mul_of_nonneg_left _ haOld
    rw [div_le_iff₀ (mul_pos h1ε hL)]
    nlinarith
  have hσs : 0 < σ ^ 2 * s := mul_pos (pow_pos hσ 2) hs0
  have hM' : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      (1 + d.cB.carried.aOldTolA) * (2 * d.epsS) * (σ ^ 2 * s) :=
    le_trans hM (mul_le_mul_of_nonneg_right hcoefM hσs.le)
  have hvs : v * s ≤ Real.pi / 2 := by
    have : v * s ≤ 1 * (1 / 2) := mul_le_mul hv1 (le_trans hsε hεh) hs0.le zero_le_one
    have := Real.pi_gt_three; linarith
  have hsin : 2 / Real.pi * (v * s) ≤ Real.sin (v * s) :=
    Real.mul_le_sin (mul_nonneg hv0 hs0.le) hvs
  have hmain : (1 - d.cB.carried.aPrevTolA) * v * (2 / Real.pi) * (σ ^ 2 * s) ≤
      (1 - d.cB.carried.aPrevTolA) * σ ^ 2 * Real.sin (v * s) := by
    have h1a : 0 ≤ 1 - d.cB.carried.aPrevTolA := by linarith
    calc (1 - d.cB.carried.aPrevTolA) * v * (2 / Real.pi) * (σ ^ 2 * s)
        = (1 - d.cB.carried.aPrevTolA) * σ ^ 2 * (2 / Real.pi * (v * s)) := by ring
      _ ≤ (1 - d.cB.carried.aPrevTolA) * σ ^ 2 * Real.sin (v * s) :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg h1a (sq_nonneg _))
  have hgap : d.epsS * (σ ^ 2 * s) + (1 + d.cB.carried.aOldTolA) * (2 * d.epsS) * (σ ^ 2 * s) <
      (1 - d.cB.carried.aPrevTolA) * v * (2 / Real.pi) * (σ ^ 2 * s) := by
    have := mul_lt_mul_of_pos_right h_floor_blend hσs
    linarith
  linarith

/-- `s_clock_dom_of_standing` with the tolerances of the steer constants as hypotheses. -/
theorem s_clock_dom_core (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (htP : 0 ≤ d.cS.carried.aPrevTolR) (htO : 0 ≤ d.cS.carried.aOldTolR)
    (h_clock_dom : (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
        (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig ≤ d.cS.lenLoR * d.cS.pTopLoR / 2) :
    |(Protocol.Readout.stageSetup d.pd d.j).P.A0| +
        ∑ i ∈ Finset.univ.erase (Fin.last d.j),
          (if i.val + 1 = d.j then
              (1 + d.cS.carried.aPrevTolR) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2
            else (1 + d.cS.carried.aOldTolR) * BoxesGeneric.sigAt d.pd i ^ 2) ≤
      (d.cS.lenLoR * d.cS.pTopLoR / 2) *
        ((Protocol.Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
          (Protocol.Readout.stageSetup d.pd d.j).inp.target) := by
  have hpre := hst.pre
  have hlac := GrowthPlanting.oldLayers_lacunary hpre htP htO
  have hNlay : (Protocol.Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) =
      (Readout.inputs d.pd d.j).Nlay := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hpre.one_le; omega⟩
    have key : ∀ j (_ : j = n + 1),
        (Readout.stageSetup d.pd j).P.Nlay (Fin.last j) = (Readout.inputs d.pd j).Nlay := by
      intro j hj
      subst hj
      rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
      rfl
    exact key d.j hn
  have hN : (Protocol.Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      (Protocol.Readout.stageSetup d.pd d.j).inp.target = N d.P d.N1 (d.j + 1) ^ beta := by
    rw [hNlay]
    change (Readout.inputs d.pd d.j).Nlay * (Readout.inputs d.pd d.j).target = _
    exact GrowthPlanting.nlay_mul_target_eq_of_pre hst.pre
  rw [hN]
  have hNβ : 0 ≤ N d.P d.N1 (d.j + 1) ^ beta :=
    Real.rpow_nonneg
      (zero_le_one.trans (GrowthPlanting.one_lt_N_of_pre hst.pre (d.j + 1) (by omega)).le) _
  refine hlac.trans ?_
  calc (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
        (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta)
      = ((1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
          (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig) * N d.P d.N1 (d.j + 1) ^ beta := by ring
    _ ≤ (d.cS.lenLoR * d.cS.pTopLoR / 2) * N d.P d.N1 (d.j + 1) ^ beta :=
        mul_le_mul_of_nonneg_right h_clock_dom hNβ

/-- The blend old mass `oldMassB` is nonnegative. -/
private theorem oldMassBlend_nonneg (d : Leaves.LeafData) (haOld : 0 ≤ 1 + d.cB.carried.aOldTolA) :
    0 ≤ RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
  unfold RecoverBPampBoxes.oldMassB
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact mul_nonneg haOld (sq_nonneg _)
  · exact le_rfl

/-- Under the sub-standing, the blend ceiling `RecoverBPampBoxes.acoefHiBlend` is nonnegative. -/
theorem rb_aHi_nonneg_core (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (haOld : 0 ≤ 1 + d.cB.carried.aOldTolA) (haPrev : 0 ≤ 1 + d.cB.carried.aPrevTolA)
    (hv : 0 ≤ d.cG.box.vthTopHiR + d.cB.vthTopDriftA) (hchi : 0 < d.cG.box.chiLoR)
    (hangle : (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt d.pd d.j ≤
      Real.pi / 2) :
    0 ≤ RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j := by
  have hpre := hst.pre
  have hs0 : 0 ≤ BoxesGeneric.tiltScaleAt d.pd d.j := by
    rw [TrackLettersOfStanding.tiltScaleAt_eq]; exact hpre.sched.sTilt_pos.le
  have hN : 0 < (BoxesGeneric.setupAt d.pd d.j).inp.Nlay := by
    change 0 < (Readout.inputs d.pd d.j).Nlay
    rw [GrowthPlanting.inputs_Nlay_eq]
    exact lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_pre hst.pre (d.j + 1) (by omega))
  have hsin : 0 ≤ Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) *
      BoxesGeneric.tiltScaleAt d.pd d.j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hv hs0)
      (hangle.trans (by have := Real.pi_gt_three; linarith))
  have hM := oldMassBlend_nonneg d haOld
  unfold RecoverBPampBoxes.acoefHiBlend
  positivity

/-- Under the planting standing, the numerator of `RecoverBPampBoxes.acoefHiBlend` is bounded
through the previous gradient and the small old mass. -/
private theorem acoefHiBlendBox_num_le {d : Leaves.LeafData} (hst : GrowthPlanting.PreStanding d)
    (haOld : 0 ≤ 1 + d.cB.carried.aOldTolA) (haPrev : 0 ≤ 1 + d.cB.carried.aPrevTolA)
    (hv : 0 ≤ d.cG.box.vthTopHiR + d.cB.vthTopDriftA) :
    (1 + d.cB.carried.aPrevTolA) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt d.pd d.j) +
        |(BoxesGeneric.setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1) *
        ((1 + d.cB.carried.aPrevTolA) * (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) +
          d.epsS * (3 + 2 * d.cB.carried.aOldTolA)) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hsig : BoxesGeneric.sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]; congr 1; omega
  have hA0 : (BoxesGeneric.setupAt d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  rw [hsig, TrackLettersOfStanding.tiltScaleAt_eq, hA0,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
  set σ := d.S.sigma d.j
  set s := d.S.sTilt d.P d.N1 d.k (d.j + 1)
  set L := logGain d.P d.N1 d.k (d.j + 1)
  set v := d.cG.box.vthTopHiR + d.cB.vthTopDriftA
  have hs0 : 0 < s := hst.sched.sTilt_pos
  obtain ⟨_, hL1⟩ := GrowthPlanting.sTilt_le_epsS hst
  have hL : 0 < L := hst.sched.logGain_pos
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hA := GrowthPlanting.A0_le_sigma_sq_tilt hst
  have hM := oldMassBlend_le hst haOld
  have hcoefM : (1 + d.cB.carried.aOldTolA) * (d.epsS / ((1 - d.epsS ^ 2) * L)) ≤
      (1 + d.cB.carried.aOldTolA) * (2 * d.epsS) := by
    apply mul_le_mul_of_nonneg_left _ haOld
    rw [div_le_iff₀ (mul_pos h1ε hL)]
    nlinarith
  have hσs : 0 ≤ σ ^ 2 * s := mul_nonneg (sq_nonneg _) hs0.le
  have hM' : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      (1 + d.cB.carried.aOldTolA) * (2 * d.epsS) * (σ ^ 2 * s) :=
    le_trans hM (mul_le_mul_of_nonneg_right hcoefM hσs)
  have hsin : Real.sin (v * s) ≤ v * s := Real.sin_le (mul_nonneg hv hs0.le)
  have hmain : (1 + d.cB.carried.aPrevTolA) * σ ^ 2 * Real.sin (v * s) ≤
      (1 + d.cB.carried.aPrevTolA) * σ ^ 2 * (v * s) :=
    mul_le_mul_of_nonneg_left hsin (mul_nonneg haPrev (sq_nonneg _))
  nlinarith

/-- Under the sub-standing with `Us0Facts`, the growth factor
`e^{a_max (1 + slopeMu) u*₀ blendLen / Γ}` of the top amplitude over the blend is at most the upper
blend edge `pTopHiR`. -/
theorem rb_cap_core (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (hus0 : GrowthAdequate.Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS))
    (hgyr : 0 ≤ d.L.kGyr * d.epsS)
    (haOldB : 0 ≤ 1 + d.cB.carried.aOldTolA) (haPrevB : 0 ≤ 1 + d.cB.carried.aPrevTolA)
    (hv : 0 ≤ d.cG.box.vthTopHiR + d.cB.vthTopDriftA) (hchi : 0 < d.cG.box.chiLoR)
    (hmu : 0 ≤ d.cB.slopeMu) (hpTop : 0 < d.cB.pTopHiR)
    (h_rb_cap : ((1 + d.cB.carried.aPrevTolA) * (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) +
          d.epsS * (3 + 2 * d.cB.carried.aOldTolA)) * (1 + d.cB.slopeMu) *
          (1 + d.L.kGyr * d.epsS) ≤
        (1 - d.epsS) * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) *
          Real.log d.cB.pTopHiR) :
    Real.exp (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j *
        ((1 + d.cB.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) *
        ((BoxesGeneric.setupAt d.pd d.j).inp.blendLen / (BoxesGeneric.setupAt d.pd d.j).inp.Gam)) ≤
      d.cB.pTopHiR := by
  have hpre := hst.pre
  have hj := hpre.one_le
  have hεs := hpre.hεs
  have hεh := hpre.hsmall.epss_le_half
  have hσ : 0 < d.S.sigma d.j := hpre.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < d.S.sTilt d.P d.N1 d.k (d.j + 1) := hpre.sched.sTilt_pos
  have hN : 0 < N d.P d.N1 (d.j + 1) :=
    lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_pre hst.pre (d.j + 1) (by omega))
  have hχ : 0 < d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) := mul_pos hchi (Real.exp_pos _)
  have hNlay : (BoxesGeneric.setupAt d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) := by rfl
  have hbl : (BoxesGeneric.setupAt d.pd d.j).inp.blendLen = 1 := by rfl
  have hGam : (BoxesGeneric.setupAt d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).Gam = _
    unfold Leaves.LeafData.pd Leaves.LeafData.S
    exact (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
  have hsigR : Readout.sigma d.pd (d.j - 1) = d.S.sigma d.j := by
    have h := Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq d (d.j - 1)
    unfold BoxesGeneric.sigAt at h
    rw [h]; congr 1; omega
  have hsσ : d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j =
      logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1) := by
    have h1 : d.S.sTilt d.P d.N1 d.k (d.j + 1) = logGain d.P d.N1 d.k (d.j + 1) *
        d.S.sigma (d.j + 1 - 2) / d.S.sigma (d.j + 1 - 1) := by
      change stageTilt d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j + 1 - 2))
        (d.S.sigma (d.j + 1 - 1)) = _
      unfold stageTilt; rw [ite_eq_right (by omega)]
    have h2 : d.j + 1 - 2 = d.j - 1 := by omega
    have h3 : d.j + 1 - 1 = d.j := rfl
    rw [h1, h2, h3, div_mul_cancel₀ _ hσ.ne']
  set σ := d.S.sigma d.j
  set s := d.S.sTilt d.P d.N1 d.k (d.j + 1)
  set Nn := N d.P d.N1 (d.j + 1)
  set χe := d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) with hχdef
  set g := 1 + d.L.kGyr * d.epsS with hgdef
  set KH := (1 + d.cB.carried.aPrevTolA) * (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) +
      d.epsS * (3 + 2 * d.cB.carried.aOldTolA) with hKdef
  rw [← Real.le_log_iff_exp_le hpTop]
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hΓ : (1 - d.epsS) * (s * σ) ≤ (BoxesGeneric.setupAt d.pd d.j).inp.Gam := by
    rw [hGam]
    have h := GrowthPlanting.rate_window_of_standing hpre
    rw [← hsσ] at h
    linarith
  have hsσ0 : 0 < (1 - d.epsS) * (s * σ) := mul_pos h1ε (mul_pos hs0 hσ)
  have hΓpos : 0 < (BoxesGeneric.setupAt d.pd d.j).inp.Gam := lt_of_lt_of_le hsσ0 hΓ
  have hKH0 : 0 ≤ KH := by
    have h1 : 0 ≤ d.epsS * (3 + 2 * d.cB.carried.aOldTolA) :=
      mul_nonneg hεs.le (by linarith)
    have h2 : 0 ≤ (1 + d.cB.carried.aPrevTolA) * (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) :=
      mul_nonneg haPrevB hv
    simpa only [hKdef] using add_nonneg h2 h1
  have hnum := acoefHiBlendBox_num_le hpre haOldB haPrevB hv
  have hacoef : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j ≤ σ ^ 2 * s * KH / (Nn * χe) := by
    unfold RecoverBPampBoxes.acoefHiBlend
    rw [hNlay]
    exact div_le_div_of_nonneg_right hnum (mul_pos hN hχ).le
  have hu_eq : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 = BoxesGeneric.ustarAt d.pd d.j := rfl
  have hlo := hus0.us0_lo
  have hhi := hus0.us0_hi
  have hpd : Protocol.protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
  rw [hpd, hsigR] at hlo hhi
  have hq : 4 * d.L.kGyr * d.epsS / 4 = d.L.kGyr * d.epsS := by ring
  rw [hq] at hlo hhi
  have hNσ : 0 ≤ Nn / σ := (div_pos hN hσ).le
  have hu0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
    rw [hu_eq]; unfold BoxesGeneric.ustarAt Readings.ustar; exact Real.sqrt_nonneg _
  have hu : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤ g * (Nn / σ) := by linarith
  have hg0 : 0 ≤ g := by rw [hgdef]; linarith
  have hlen : (BoxesGeneric.setupAt d.pd d.j).inp.blendLen /
      (BoxesGeneric.setupAt d.pd d.j).inp.Gam ≤ 1 / ((1 - d.epsS) * (s * σ)) := by
    rw [hbl]; exact one_div_le_one_div_of_le hsσ0 hΓ
  have hlen0 : 0 ≤ (BoxesGeneric.setupAt d.pd d.j).inp.blendLen /
      (BoxesGeneric.setupAt d.pd d.j).inp.Gam := by rw [hbl]; exact (one_div_pos.mpr hΓpos).le
  have hA0 : 0 ≤ σ ^ 2 * s * KH / (Nn * χe) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hs0.le) hKH0) (mul_pos hN hχ).le
  have hB0 : 0 ≤ (1 + d.cB.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 :=
    mul_nonneg (by linarith) hu0
  have hX : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j *
        ((1 + d.cB.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) *
        ((BoxesGeneric.setupAt d.pd d.j).inp.blendLen / (BoxesGeneric.setupAt d.pd d.j).inp.Gam) ≤
      (σ ^ 2 * s * KH / (Nn * χe)) * ((1 + d.cB.slopeMu) * (g * (Nn / σ))) *
        (1 / ((1 - d.epsS) * (s * σ))) := by
    refine mul_le_mul (mul_le_mul hacoef (mul_le_mul_of_nonneg_left hu (by linarith)) hB0 hA0)
      hlen hlen0 (mul_nonneg hA0 (mul_nonneg (by linarith) (mul_nonneg hg0 hNσ)))
  have hY : (σ ^ 2 * s * KH / (Nn * χe)) * ((1 + d.cB.slopeMu) * (g * (Nn / σ))) *
        (1 / ((1 - d.epsS) * (s * σ))) = KH * (1 + d.cB.slopeMu) * g / ((1 - d.epsS) * χe) := by
    field_simp
  have hfin : KH * (1 + d.cB.slopeMu) * g / ((1 - d.epsS) * χe) ≤ Real.log d.cB.pTopHiR := by
    rw [div_le_iff₀ (mul_pos h1ε hχ)]
    calc KH * (1 + d.cB.slopeMu) * g = ((1 + d.cB.carried.aPrevTolA) *
          (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) + d.epsS * (3 + 2 * d.cB.carried.aOldTolA)) *
          (1 + d.cB.slopeMu) * (1 + d.L.kGyr * d.epsS) := by rw [hKdef, hgdef]
      _ ≤ (1 - d.epsS) * χe * Real.log d.cB.pTopHiR := by rw [hχdef]; exact h_rb_cap
      _ = Real.log d.cB.pTopHiR * ((1 - d.epsS) * χe) := by ring
  exact (hX.trans_eq hY).trans hfin

/-- Under the sub-standing, the sign and size facts of the blend, steer and growth constants. -/
theorem plantingSide_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 ≤ 1 + d.cB.carried.aOldTolA ∧ d.cB.carried.aPrevTolA ≤ 1 ∧ 0 ≤ 1 + d.cB.carried.aPrevTolA ∧
      0 ≤ d.cG.box.vthTopLoR - d.cB.vthTopDriftA ∧ d.cG.box.vthTopLoR - d.cB.vthTopDriftA ≤ 1 ∧
      0 ≤ d.cG.box.vthTopHiR + d.cB.vthTopDriftA ∧ 0 < d.cG.box.chiLoR ∧ 0 ≤ d.cB.slopeMu ∧
      0 < d.cB.pTopHiR ∧ 0 ≤ d.cS.carried.aPrevTolR ∧ 0 ≤ d.cS.carried.aOldTolR ∧
      d.C.aTolLand ≤ d.cG.box.aPrevR ∧ 0 < d.C.zeta2Floor ∧ 0 ≤ 1 + d.cG.box.aOldR ∧
      d.cG.box.aPrevR ≤ 1 := by
  have hεs := hst.hεs
  have hε := hst.hε
  have hL := hst.hL
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hst.hW.CS_gt
  have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith
  have hCv : 0 ≤ d.W.Cvth := (lt_trans zero_lt_one hst.hW.Cvth_gt).le
  have hk1 := hL.kClock_pos; have hk2 := hL.kRhoIncr_pos; have hk3 := hL.kARate_pos
  have hk4 := hL.kAmpHold_pos; have hk5 := hL.kGrowthDrift_pos; have hk6 := hL.kBlendDrift_pos
  have hk7 := hL.kE23_pos; have hk8 := hL.kE1_pos; have hk9 := hL.kBlendPrev_pos
  have hbid : 0 ≤ BoxesGeneric.blendInnerDrift d.W d.L :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hL
  have hbid2 : (2 + BoxesGeneric.blendInnerDrift d.W d.L) * d.epsS ≤ 1 / 8 := by
    unfold BoxesGeneric.blendInnerDrift
    unfold StageAnalysis.StageLetters.blendInnerDrift
    exact hst.hsmall.blend_rate_small
  have hbidε0 : 0 ≤ BoxesGeneric.blendInnerDrift d.W d.L * d.epsS := mul_nonneg hbid hεs.le
  have hgd0 : 0 ≤ d.L.kGrowthDrift * d.epsS := by positivity
  have hgd : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have h : d.L.kGrowthDrift * d.epsS ≤ (d.L.kGrowthDrift + d.L.kBlendDrift) * d.epsS :=
      mul_le_mul_of_nonneg_right (by linarith) hεs.le
    linarith [hst.hsmall.blend_chi1]
  have hgA0 : 0 ≤ BoxesGeneric.growthAPrevTol d.L d.epsS := by
    unfold BoxesGeneric.growthAPrevTol; positivity
  have hgA1 : BoxesGeneric.growthAPrevTol d.L d.epsS + d.L.kARate * d.W.CT * d.epsS ≤ 1 / 2 := by
    unfold BoxesGeneric.growthAPrevTol
    linarith [hst.hsmall.ladder_small]
  have hkCTε : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
  have hblendA0 : 0 ≤ BoxesGeneric.blendAPrevTol d.W d.L d.epsS := by
    unfold BoxesGeneric.blendAPrevTol; linarith
  have hblendA1 : 2 * BoxesGeneric.blendAPrevTol d.W d.L d.epsS ≤ 1 := by
    unfold BoxesGeneric.blendAPrevTol; linarith
  have hsteer : 0 ≤ BoxesGeneric.steerAPrevTol d.W d.L d.epsS := by
    unfold BoxesGeneric.steerAPrevTol
    have h1 : 1 ≤ Real.exp (d.L.kARate * d.W.CT * d.epsS) := Real.one_le_exp hkCTε
    have h2 : (1 : ℝ) * 1 ≤ (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
        Real.exp (d.L.kARate * d.W.CT * d.epsS) :=
      mul_le_mul (by linarith) h1 zero_le_one (by linarith)
    linarith
  have v1 : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have v2 : d.cB.carried.aPrevTolA = 2 * BoxesGeneric.blendAPrevTol d.W d.L d.epsS := by
    rw [hst.hcBeq]; rfl
  have v3 : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have v4 : d.cB.vthTopDriftA = 2 * (BoxesGeneric.blendInnerDrift d.W d.L * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have v5 : d.cG.box.vthTopHiR = 1 := by rw [hst.hcGeq]; rfl
  have v6 : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have v7 : d.cB.slopeMu = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have v8 : d.cB.pTopHiR = Real.exp d.W.GallHi := by rw [hst.hcBeq]; rfl
  have v9 : d.cS.carried.aPrevTolR = BoxesGeneric.steerAPrevTol d.W d.L d.epsS := by
    rw [hst.hcSeq]; rfl
  have v10 : d.cS.carried.aOldTolR = d.eps := by rw [hst.hcSeq]; rfl
  have v11 : d.C.aTolLand = d.L.kClock * d.epsS := by rw [hst.hCdef]; rfl
  have v12 : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hst.hcGeq]; rfl
  have v13 : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hst.hcGeq]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hst.cpos.zeta2Floor_pos, ?_, ?_⟩
  · rw [v1]; linarith
  · rw [v2]; exact hblendA1
  · rw [v2]; linarith
  · rw [v3, v4]; linarith
  · rw [v3, v4]; linarith
  · rw [v5, v4]; linarith
  · rw [v6]; linarith
  · rw [v7]; linarith
  · rw [v8]; exact Real.exp_pos _
  · rw [v9]; exact hsteer
  · rw [v10]; exact hε.le
  · rw [v11, v12]; unfold BoxesGeneric.growthAPrevTol
    have h : d.L.kClock * d.epsS ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS :=
      mul_le_mul_of_nonneg_right (by linarith) hεs.le
    exact h
  · rw [v13]; positivity
  · rw [v12]; linarith

/-- Under the sub-standing, the numerical facts of the letters used here: `εs ≤ 1/28`, tolerances at
most `1/2`, `lenLoR ≥ 3/4`, `pTopLoR = e^{-1}` and `cSig ≤ e²`. -/
theorem plantingLetters_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.epsS ≤ 1 / 28 ∧ d.cB.carried.aOldTolA ≤ 1 / 2 ∧ d.cB.carried.aPrevTolA ≤ 1 / 2 ∧
      3 / 4 ≤ d.cG.box.vthTopLoR - d.cB.vthTopDriftA ∧ d.cG.box.aPrevR ≤ 1 / 4 ∧
      0 ≤ 1 - d.cG.box.vthTopLoR ∧ 1 - d.cG.box.vthTopLoR ≤ 1 / 56 ∧ 0 ≤ d.cG.box.aOldR ∧
      d.cG.box.aOldR ≤ 1 / 4 ∧ d.cS.carried.aPrevTolR ≤ 3 ∧ d.cS.carried.aOldTolR ≤ 1 / 4 ∧
      3 / 4 ≤ d.cS.lenLoR ∧ d.cS.pTopLoR = Real.exp (-1) ∧ d.W.cSig ≤ Real.exp 2 := by
  have hεs := hst.hεs
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hL := hst.hL
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hst.hW.CS_gt
  have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith
  have hk1 := hL.kClock_pos; have hk2 := hL.kRhoIncr_pos; have hk3 := hL.kARate_pos
  have hk4 := hL.kAmpHold_pos; have hk5 := hL.kGrowthDrift_pos; have hkF := hL.kF_pos
  have hkChi := hL.kChi_pos; have hkE := hL.kEpsA_pos
  have hCv : 0 ≤ d.W.Cvth := (lt_trans zero_lt_one hst.hW.Cvth_gt).le
  have h28 := hst.hsmall.eps_28th
  have hεs28 : d.epsS ≤ 1 / 28 := by linarith
  have hdom2 := hst.hDom.kEpsA_dom2
  have hhalf := hst.hsmall.aPrevTol_half
  have hkCT : 0 ≤ d.L.kARate * d.W.CT := by positivity
  have hkCTε : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
  have hrung : (d.L.kClock + 4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS ≤ 1 / 4 := by
    nlinarith
  have hCTε8 : d.L.kARate * d.W.CT * d.epsS ≤ 1 / 8 := by nlinarith
  have hgA : BoxesGeneric.growthAPrevTol d.L d.epsS ≤ 1 / 4 := by
    unfold BoxesGeneric.growthAPrevTol; nlinarith
  have hbA : BoxesGeneric.blendAPrevTol d.W d.L d.epsS ≤ 1 / 4 := by
    unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol; nlinarith
  have hsA : BoxesGeneric.steerAPrevTol d.W d.L d.epsS ≤ 3 := by
    unfold BoxesGeneric.steerAPrevTol
    have hex : Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (by linarith)
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hprod : (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
        Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤ (5 / 4) * Real.exp 1 :=
      mul_le_mul (by linarith) hex (Real.exp_pos _).le (by norm_num)
    linarith
  have hgexp := hst.hsmall.gexp_small
  have htilt := hst.hsmall.tiltfloor_small
  have hgd56 : d.L.kGrowthDrift * d.epsS ≤ 1 / 56 := by
    have : 0 ≤ (d.L.kEpsA + 6 * d.L.kRhoIncr + 16 * d.W.Cvth + 4) * d.epsS := by positivity
    nlinarith
  have hfloor : (d.L.kGrowthDrift + 2 * d.L.blendInnerDrift d.W) * d.epsS ≤ 1 / 4 := by
    have : 0 ≤ 3 * d.L.kF * d.epsS := by positivity
    nlinarith
  have hampH := hst.hsmall.ampHold_quarter
  have hchi16 := hst.hsmall.chi_16th
  have hcw := hst.hsmall.clock_window.1
  have hAL : 0 ≤ d.L.kAmpLand * d.epsS := by have := hL.kAmpLand_pos; positivity
  have hcSig : d.W.cSig ≤ Real.exp 2 := by
    have h1 : (1 - d.L.kAmpLand * d.epsS) * Real.exp (1 + I0) ≤ 1 * Real.exp 2 :=
      mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith [I0_le_one]))
        (Real.exp_pos _).le zero_le_one
    linarith
  have v1 : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have v2 : d.cB.carried.aPrevTolA = 2 * BoxesGeneric.blendAPrevTol d.W d.L d.epsS := by
    rw [hst.hcBeq]; rfl
  have v3 : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have v4 : d.cB.vthTopDriftA = 2 * (BoxesGeneric.blendInnerDrift d.W d.L * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have v4' : BoxesGeneric.blendInnerDrift d.W d.L = d.L.blendInnerDrift d.W := rfl
  have v9 : d.cS.carried.aPrevTolR = BoxesGeneric.steerAPrevTol d.W d.L d.epsS := by
    rw [hst.hcSeq]; rfl
  have v10 : d.cS.carried.aOldTolR = d.eps := by rw [hst.hcSeq]; rfl
  have v12 : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hst.hcGeq]; rfl
  have v13 : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hst.hcGeq]; rfl
  have v14 : d.cS.lenLoR = 1 - 3 * (d.L.kChi * d.epsS) := by rw [hst.hcSeq]; rfl
  have v15 : d.cS.pTopLoR = Real.exp (-1) := by rw [hst.hcSeq]; rfl
  refine ⟨hεs28, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v15, hcSig⟩
  · rw [v1]; linarith
  · rw [v2]; linarith
  · rw [v3, v4, v4']; linarith
  · rw [v12]; exact hgA
  · rw [v3]; have : 0 ≤ d.L.kGrowthDrift * d.epsS := by positivity
    linarith
  · rw [v3]; linarith
  · rw [v13]; positivity
  · rw [v13]; exact hampH
  · rw [v9]; exact hsA
  · rw [v10]; exact hε4
  · rw [v14]
    linarith

/-- Under the sub-standing, `εs (3 + 2 aOldTolA) < (1 - aPrevTolA)(vthTopLoR -
vthTopDriftA)(2/π)`. -/
theorem floor_blend_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.epsS * (3 + 2 * d.cB.carried.aOldTolA) <
      (1 - d.cB.carried.aPrevTolA) * (d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * (2 / Real.pi) := by
  obtain ⟨hεs28, hO, hP, hv, -⟩ := plantingLetters_of_standing d hst
  have hεs := hst.hεs
  have hπ : Real.pi < 16 / 5 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hl : d.epsS * (3 + 2 * d.cB.carried.aOldTolA) ≤ 1 / 7 := by nlinarith
  have hr : (1 / 2) * (3 / 4) * (2 / (16 / 5)) ≤
      (1 - d.cB.carried.aPrevTolA) * (d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * (2 / Real.pi) := by
    have h2 : 2 / (16 / 5) ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) hπ0 hπ.le
    exact mul_le_mul (mul_le_mul (by linarith) hv (by norm_num) (by linarith)) h2 (by norm_num)
      (mul_nonneg (by linarith) (by linarith))
  have : (1 : ℝ) / 7 < (1 / 2) * (3 / 4) * (2 / (16 / 5)) := by norm_num
  linarith

end P
end InitBSFactsBOfStanding
end StageAux
end Skeleton
end AffineCore
