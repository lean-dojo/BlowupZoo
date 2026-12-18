/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.ExactLanding
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.Angles
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The landing values

We prove `LandingValuesClosed`: at every stage in standing, given the stage index and family facts,
the gain of Step B, the closure, the root and the steer masses, the landing values hold. The new
layer lands flat with no vorticity, the previous vorticity at landing lies in its band, and the log
gain and landed amplitude lie in their windows.
-/

public section

namespace AffineCore.StageAnalysis

open Set Skeleton.StageAux Skeleton.StageAux.FamilyAtLam

namespace LandingValuesClosed

/-- Combining the log gain `log(P₁/P_A) ∈ [1 - K₂ εs, 1 + K₂ εs]` of the blend with the log gain
`log P_B - log P₁ ∈ [I₀ - K₁ εs, v̄ + K₁ εs]` of the steer: the total `log(P_B/P_A)` lies in
`[1 + I₀ - (K₁ + K₂) εs, 1 + v̄ + (K₁ + K₂) εs]`. -/
private theorem gain_combine {PA P1 PB I0 vbar K1 K2 εs : ℝ} (hA : 0 < PA)
    (h1 : 0 < P1) (hB : 0 < PB)
    (hst : I0 - K1 * εs ≤ Real.log PB - Real.log P1 ∧ Real.log PB - Real.log P1 ≤ vbar + K1 * εs)
    (hbl : 1 - K2 * εs ≤ Real.log (P1 / PA) ∧ Real.log (P1 / PA) ≤ 1 + K2 * εs) :
    1 + I0 - (K1 + K2) * εs ≤ Real.log (PB / PA) ∧
      Real.log (PB / PA) ≤ 1 + vbar + (K1 + K2) * εs := by
  have e : Real.log (PB / PA) = (Real.log PB - Real.log P1) + Real.log (P1 / PA) := by cas
  rw [e]; constructor <;> nlinarith

/-- If `P_A = N^{-7/8}` and `log(P_B / P_A) ∈ [lo, hi]`, then `P_B` lies in
`[e^lo N^{-7/8}, e^hi N^{-7/8}]`. -/
private theorem P_window {PA PB lo hi Nm : ℝ} (hA : 0 < PA) (hB : 0 < PB)
    (hPA : PA = Nm ^ (-(7 : ℝ) / 8))
    (h : lo ≤ Real.log (PB / PA) ∧ Real.log (PB / PA) ≤ hi) :
    Real.exp lo * Nm ^ (-(7 : ℝ) / 8) ≤ PB ∧ PB ≤ Real.exp hi * Nm ^ (-(7 : ℝ) / 8) := by
  have e : PB = Real.exp (Real.log (PB / PA)) * PA := by cas
  rw [← hPA]
  constructor
  · rw [e]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h.1) hA.le
  · rw [e]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h.2) hA.le

/-- If the vorticity of the layer below is at most `(1 + v̄ + (kOmegaLand - kBlendPrev) εs) σ_{m-1}`
at the landing `t_b`, and the read-off steer system satisfies `ModelHyp`, the same bound holds on
the whole steer `[t₁, t_b]`. -/
private theorem W_le_on_steer {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {lam : ℝ}
    (ml : ModelLinks W L P εs) (hW : W.Valid) (hL : L.Valid) (hεs : 0 < εs)
    (hΓ : 0 < S.Gam P N1 k m) (hσ : 0 < S.sigma (m - 1))
    (hMH : (steerSystemOf P N1 k S m lam (S.tB m)).ModelHyp ⟨P.eta, P.eta2⟩ P.cLam
      ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs))
    (htB : S.tB m = S.tOne m + (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) / S.Gam P N1 k m)
    (hLam : 0 < SkeletonReadout.Lam P N1 k m)
    (hlandB : S.Omega (m - 1) (S.tB m) ≤
      (1 + W.vbar + (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (m - 1)) :
    ∀ t ∈ Icc (S.tOne m) (S.tB m),
      S.Omega (m - 1) t ≤ (1 + W.vbar + (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (m - 1) := by
  set δ := (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs with hδdef
  have hD : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hδ : 0 < δ := mul_pos hD hεs
  set M := steerSystemOf P N1 k S m lam (S.tB m)
  have hend : M.tauEnd = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹ := by
    change S.Gam P N1 k m * (S.tB m - S.tOne m) = _
    rw [htB]; field_simp; ring
  intro t ht
  set τ := S.Gam P N1 k m * (t - S.tOne m)
  have hτmem : τ ∈ Icc 0 M.tauEnd := SteerClosedFacts.tau_mem_of hΓ ht
  have hWτ : M.W τ = S.Omega (m - 1) t / S.sigma (m - 1) :=
    SteerClosedFacts.steerSystemOf_W_of P N1 k S m lam (S.tB m) hΓ.ne'
  have hv : 0 ≤ W.vbar := by linarith [hW.vbar_gt]
  rcases le_or_gt τ 1 with hle | hgt
  · obtain ⟨K, δ₀, _, -, hitem, hdom, hδ₀⟩ := ml.C3
    have h := (hitem δ hδ hδ₀ M hMH τ hτmem hle).2
    rw [hWτ, div_le_iff₀ hσ] at h
    have hKε : K * δ ≤ (L.kOmegaLand - L.kBlendPrev) * εs := by
      rw [hδdef]; nlinarith
    nlinarith
  · obtain ⟨δ₀, -, hitem, hδ₀⟩ := ml.C10
    have hmono := (hitem δ hδ hδ₀ M hMH).2
    have hle : M.W τ ≤ M.W M.tauEnd :=
      hmono.monotoneOn ⟨hgt.le, hτmem.2⟩ ⟨by rw [hend]; linarith [inv_pos.2 hLam], le_rfl⟩ hτmem.2
    rw [hWτ, SteerClosedFacts.steerSystemOf_W_tauEnd lam (S.tB m) hΓ.ne',
      div_le_div_iff_of_pos_right hσ] at hle
    exact hle.trans hlandB

/-- A lower bound `(2/3 - K εs) s ≤ ϑ` for the relative tilt from `sin ϑ = κ/χ` and bounds on `κ`
and `χ`. -/
private theorem vartheta_floor {ϑ s εs κ χ Ka Kb K : ℝ}
    (hϑ0 : 0 < ϑ) (hs0 : 0 < s) (hsε : s ≤ εs) (hε : εs ≤ 1 / 2)
    (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (haε : Ka * εs ≤ 2 / 3) (hχ0 : 0 < χ) (hχ : χ ≤ 3 / 2 + Kb * εs)
    (hκ : (1 - Ka * εs) * Real.sin s ≤ κ) (hsin : Real.sin ϑ = κ / χ)
    (hK : 2 / 3 * Ka + 4 / 9 * Kb + 1 / 12 ≤ K) :
    (2 / 3 - K * εs) * s ≤ ϑ := by
  have hs1 : s ≤ 1 / 2 := by linarith
  have hε0 : 0 ≤ εs := hs0.le.trans hsε
  have hsin_s : (1 - εs / 8) * s ≤ Real.sin s := by
    have h1 := Real.sin_gt_sub_cube hs0
    have hs2 : s ^ 3 ≤ (εs / 2) * s := by
      have : s ^ 3 = s * s * s := by ring
      rw [this]; nlinarith
    nlinarith
  have hsinϑ : Real.sin ϑ ≤ ϑ := Real.sin_le hϑ0.le
  have hb0 : 0 ≤ Kb * εs := mul_nonneg hKb hε0
  have ha0 : 0 ≤ Ka * εs := mul_nonneg hKa hε0
  have hsins0 : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs0.le (by linarith [Real.pi_gt_three])
  have hκ0 : 0 ≤ κ := le_trans (mul_nonneg (by linarith) hsins0) hκ
  have hquot : (1 - Ka * εs) * Real.sin s / (3 / 2 + Kb * εs) ≤ κ / χ := by
    rw [div_le_div_iff₀ (by linarith) hχ0]
    calc (1 - Ka * εs) * Real.sin s * χ ≤ κ * χ := mul_le_mul_of_nonneg_right hκ hχ0.le
      _ ≤ κ * (3 / 2 + Kb * εs) := mul_le_mul_of_nonneg_left hχ hκ0
  have hinv : (2 / 3) * (1 - (2 / 3) * (Kb * εs)) ≤ 1 / (3 / 2 + Kb * εs) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hmain : (2 / 3) * (1 - (2 / 3) * (Kb * εs)) * ((1 - Ka * εs) * ((1 - εs / 8) * s)) ≤ ϑ := by
    have h1 : (1 - Ka * εs) * ((1 - εs / 8) * s) ≤ (1 - Ka * εs) * Real.sin s :=
      mul_le_mul_of_nonneg_left hsin_s (by linarith)
    calc (2 / 3) * (1 - (2 / 3) * (Kb * εs)) * ((1 - Ka * εs) * ((1 - εs / 8) * s))
        ≤ (1 / (3 / 2 + Kb * εs)) * ((1 - Ka * εs) * Real.sin s) := by
          apply mul_le_mul hinv h1 ?_ (by positivity)
          exact mul_nonneg (by linarith) (mul_nonneg (by linarith) hs0.le)
      _ = (1 - Ka * εs) * Real.sin s / (3 / 2 + Kb * εs) := by ring
      _ ≤ κ / χ := hquot
      _ = Real.sin ϑ := hsin.symm
      _ ≤ ϑ := hsinϑ
  have hprod : (2 / 3 - K * εs) * s ≤
      (2 / 3) * (1 - (2 / 3) * (Kb * εs)) * ((1 - Ka * εs) * ((1 - εs / 8) * s)) := by
    have hx : 0 ≤ (2 / 3) * (Kb * εs) := by positivity
    have hy : 0 ≤ εs / 8 := by positivity
    have e : (2 / 3) * (1 - (2 / 3) * (Kb * εs)) * ((1 - Ka * εs) * ((1 - εs / 8) * s)) =
        (2 / 3) * ((1 - (2 / 3) * (Kb * εs)) * (1 - Ka * εs) * (1 - εs / 8)) * s := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hs0.le
    have h3 : 1 - ((2 / 3) * (Kb * εs) + Ka * εs + εs / 8) ≤
        (1 - (2 / 3) * (Kb * εs)) * (1 - Ka * εs) * (1 - εs / 8) := by
      nlinarith [mul_nonneg hx ha0, mul_nonneg (mul_nonneg hx ha0) hy, mul_nonneg hx hy,
        mul_nonneg ha0 hy]
    have h4 := mul_le_mul_of_nonneg_right hK hε0
    nlinarith [h3, h4]
  exact hprod.trans hmain

/-- The model links give `kBlendPrev ≤ kOmegaLand`. -/
private theorem kBlendPrev_le_kOmegaLand {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs : ℝ} (hml : ModelLinks W L P εs) (hL : L.Valid) : L.kBlendPrev ≤ L.kOmegaLand := by
  obtain ⟨K, δ₀, hK, -, -, hdom, -⟩ := hml.landingW
  have hD : 0 ≤ 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith only [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hKD : 0 ≤ K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) := mul_nonneg hK hD
  linarith only [hdom, hKD]

/-- At the end `t_a` of the growth the amplitude of the selected family member is the target
`N_m^{-7/8}` of the hit. -/
private theorem Pamp_tA_eq {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} {S R : SkeletonReadout}
    (hSdef : S = Protocol.readout W P N1 k)
    (hRdef : R = Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)))
    (hAt : FamilyAtLam W P N1 k (n + 2)) (hH : hypH W L P ε εs N1 k S (n + 2))
    (hsched : ScheduleFacts W P εs N1 k S.sigma)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hnd' : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (h1b' : Protocol.StageSetup.t1 (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) ≤
      Protocol.StageSetup.tb (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hlam' : S.lam (n + 2) ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax)
    (hidx : ∀ t ∈ Ico (S.tIn (n + 2)) (S.tB (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 2 - 1)
    (hordA : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2))
    (h1lt : S.tOne (n + 2) < S.tB (n + 2)) :
    R.Pamp (n + 2) (S.tA (n + 2)) = N P N1 (n + 2) ^ (-(7 : ℝ) / 8) := by
  subst hRdef hSdef
  set S : SkeletonReadout := Protocol.readout W P N1 k
  have htAI : S.tA (n + 2) ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) :=
    ⟨hordA.1, hordA.2.trans h1lt.le⟩
  rw [atLam_Pamp_eq hAt htAI (by omega) le_rfl]
  have hHH := hH.1
  have hclk : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    ⟨hHH.sigma_zero, fun j hj hjm ↦
      ⟨hHH.sigma_pos j (by omega), (hHH.clock_all j hj (by omega)).1,
        (hHH.clock_all j hj (by omega)).2⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclk
  have hNgt : 1 < N P N1 (n + 2) := sched_S15.one_lt_N hS15 (by omega) le_rfl
  have hlow := Skeleton.StageAux.SelectedSteer.growthAmp_tin_lt_target W P N1 k (n := n + 1)
    (by omega) hNgt
  have hmax :
      0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax :=
    hlam'.1.trans hlam'.2
  have hidx' : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tA (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1 :=
    fun t ht ↦ by
      have := hidx t ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hordA.2 h1lt)⟩
      simpa using this
  have hPa := (Skeleton.StageAux.SelectedSteer.Pamp_hits W P N1 k (n + 1) H hnd' h1b' hmax hlow
    hidx').1
  rw [show (Protocol.readout W P N1 k).Pamp (n + 2) (S.tA (n + 2)) = _ from hPa]
  change (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).target = _
  rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
  change N P N1 (n + 1 + 1) ^ ((1 / 8 : ℝ) - 1) = _
  norm_num

/-- The relative tilt stays in `(0, (1 + kVarthetaHi εs) s_m]` on the stage window: below `s_m`
during the growth, within `kBlendDrift εs s_m` of its value at `t_a` during the blend, and by the
steer prescription after `t₁`. -/
private theorem vartheta_on_window {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {S R : SkeletonReadout} {m : ℕ} (hL : L.Valid)
    (hDom : L.Dominates W P) (hεs : 0 < εs) (hspos : 0 < S.sTilt P N1 k m)
    (hchi : (L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2) (hordA1 : S.tIn m ≤ S.tA m)
    (hdriftG : ∀ t ∈ Icc (S.tIn m) (S.tA m),
      0 ≤ S.sTilt P N1 k m - R.vartheta m t ∧
        S.sTilt P N1 k m - R.vartheta m t ≤ L.kGrowthDrift * εs * S.sTilt P N1 k m ∧
        1 - L.kGrowthDrift * εs ≤ Real.exp (R.rho m t) ∧
        Real.exp (R.rho m t) ≤ 1 + 2 * (L.kGrowthDrift * εs))
    (hϑB : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.vartheta m t - R.vartheta m (S.tA m)| ≤ L.kBlendDrift * εs * S.sTilt P N1 k m)
    (hϑS : ∀ t ∈ Icc (S.tOne m) (S.tB m), 0 < R.vartheta m t ∧
      R.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m) :
    ∀ t ∈ S.Wwin m, 0 < R.vartheta m t ∧
      R.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m := by
  have hKdom : L.kBlendDrift ≤ L.kVarthetaHi := by
    have h1 := hDom.kVarthetaHi_dom; have h2 := hDom.kChi1_dom
    have h3 := hL.kChi_pos; have h4 := hL.kGrowthDrift_pos; have h5 := hL.kBlendDrift_pos
    linarith
  intro t ht
  set s := S.sTilt P N1 k m
  have hB0 : 0 < L.kBlendDrift * εs := mul_pos hL.kBlendDrift_pos hεs
  have hsum : (L.kGrowthDrift * εs + L.kBlendDrift * εs) * s ≤ s / 2 := by
    have h' : (L.kGrowthDrift * εs + L.kBlendDrift * εs) * s ≤ (1 / 2) * s :=
      mul_le_mul_of_nonneg_right (by linarith only [hchi]) hspos.le
    linarith only [h']
  have hKs : L.kBlendDrift * εs * s ≤ L.kVarthetaHi * εs * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKdom hεs.le) hspos.le
  have hBs : 0 ≤ L.kBlendDrift * εs * s := (mul_pos hB0 hspos).le
  rcases le_or_gt t (S.tA m) with hta | hta
  · obtain ⟨h0, h1'⟩ := hdriftG t ⟨ht.1, hta⟩
    exact ⟨by linarith only [h0, h1', hsum, hBs, hspos],
      by linarith only [h0, hKs, hBs]⟩
  rcases le_or_gt t (S.tOne m) with ht1 | ht1
  · have hdv' := hϑB t ⟨hta.le, ht1⟩
    obtain ⟨h0, h1', -, -⟩ := hdriftG (S.tA m) ⟨hordA1, le_rfl⟩
    have hab := abs_le.1 hdv'
    exact ⟨by linarith only [hab.1, h1', hsum, hspos],
      by linarith only [hab.2, h0, hKs]⟩
  · exact hϑS t ⟨ht1.le, ht.2⟩

/-- The vorticity of the layer below stays under `(1 + v̄ + kOmegaLand εs) σ_{m-1}` on the stage
window: it vanishes during the growth, stays within `kBlendPrev εs σ_{m-1}` during the blend and
obeys the steer bound after `t₁`. -/
private theorem omega_prev_le_on_window {W : StageWindows} {L : StageLetters} {εs : ℝ}
    {S R : SkeletonReadout} {m : ℕ} (hW : W.Valid) (hL : L.Valid) (hεs : 0 < εs)
    (hσ : 0 < S.sigma (m - 1)) (hKOL : L.kBlendPrev ≤ L.kOmegaLand)
    (hΩ0 : ∀ t ∈ Icc (S.tIn m) (S.tA m), R.Omega (m - 1) t = 0)
    (hΩB : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.Omega (m - 1) t| ≤ L.kBlendPrev * εs * S.sigma (m - 1))
    (hWsteer : ∀ t ∈ Icc (S.tOne m) (S.tB m),
      R.Omega (m - 1) t ≤ (1 + W.vbar + (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (m - 1)) :
    ∀ t ∈ S.Wwin m, R.Omega (m - 1) t ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma (m - 1) := by
  intro t ht
  have hKb : 0 ≤ L.kBlendPrev * εs * S.sigma (m - 1) :=
    mul_nonneg (mul_pos hL.kBlendPrev_pos hεs).le hσ.le
  have hv : 0 ≤ 1 + W.vbar := by linarith [hW.vbar_gt]
  have hKσ : L.kBlendPrev * εs * S.sigma (m - 1) ≤ L.kOmegaLand * εs * S.sigma (m - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKOL hεs.le) hσ.le
  have hvσ : 0 ≤ (1 + W.vbar) * S.sigma (m - 1) := mul_nonneg hv hσ.le
  rcases le_or_gt t (S.tA m) with hta | hta
  · rw [hΩ0 t ⟨ht.1, hta⟩]; linarith only [hvσ, hKσ, hKb]
  rcases le_or_gt t (S.tOne m) with ht1 | ht1
  · have := (abs_le.1 (hΩB t ⟨hta.le, ht1⟩)).2
    linarith only [this, hvσ, hKσ]
  · have := hWsteer t ⟨ht1.le, ht.2⟩
    linarith only [this, hKb]

/-- The landing floor `(2/3 - kVarthetaLand εs) s ≤ ϑ_m(t_b)` of the relative tilt, from
`sin ϑ = κ/χ`, the floor `(1 - kKappa εs) sin s ≤ κ`, the dip ratio `χ/χ₁ ≤ 3/2 + K δ` of the steer
model and the blend window of `χ₁`. -/
private theorem vartheta_land_floor {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 lam tb s : ℝ} {k : ℕ → ℕ} {R : SkeletonReadout} {m : ℕ}
    (hml : ModelLinks W L P εs) (hW : W.Valid) (hL : L.Valid) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hΓR : 0 < R.Gam P N1 k m)
    (hΛS : 0 < SkeletonReadout.Lam P N1 k m)
    (htBeq : tb = R.tOne m + (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) / R.Gam P N1 k m)
    (h1b : R.tOne m ≤ tb)
    (hMH : (steerSystemOf P N1 k R m lam tb).ModelHyp ⟨P.eta, P.eta2⟩ P.cLam
      ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs))
    (hϑpos : 0 < R.vartheta m tb) (hspos : 0 < s) (hsε : s ≤ εs)
    (hχlo : 1 - L.kZetaLen * εs ≤ ‖R.zeta m tb‖)
    (hχ1 : 1 - L.kChi1 * εs ≤ ‖R.zeta m (R.tOne m)‖ ∧ ‖R.zeta m (R.tOne m)‖ ≤ 1 + L.kChi1 * εs)
    (h13d : (1 - L.kKappa * εs) * Real.sin s ≤ kappa R m tb) :
    (2 / 3 - L.kVarthetaLand * εs) * s ≤ R.vartheta m tb := by
  obtain ⟨K12, δ12, hK12, -, hitem12, -, hdomVL, -, -, -, hδ12⟩ := hml.C12
  have hχ0 : 0 < ‖R.zeta m tb‖ := by
    have h1z := hsmall.zetaLen_window.1; have h2z := hW.zetaLo_pos
    linarith only [h1z, h2z, hχlo]
  have hsin : Real.sin (R.vartheta m tb) = kappa R m tb / ‖R.zeta m tb‖ := by
    change Real.sin (R.vartheta m tb) =
      Real.exp (Real.log ‖R.zeta m tb‖) * Real.sin (R.vartheta m tb) / ‖R.zeta m tb‖
    rw [Real.exp_log hχ0, mul_div_cancel_left₀ _ hχ0.ne']
  set D := 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 with hDdef
  have hD0 : 0 ≤ D := by
    rw [hDdef]; linarith only [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hδ : 0 < D * εs := mul_pos (by rw [hDdef]; linarith only [hL.kRed_pos, hL.kChi1_pos,
    hL.kW0_pos, hL.kV0_pos]) hεs
  have hone : 1 ≤ R.Gam P N1 k m * (tb - R.tOne m) := by
    have e : R.Gam P N1 k m * (tb - R.tOne m) = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹ := by
      have hG : R.Gam P N1 k m ≠ 0 := hΓR.ne'
      rw [htBeq]; field_simp; ring
    rw [e]; linarith only [inv_pos.2 hΛS]
  have hratio := (SteerClosedFacts.chi_dip_window (S := R) hΓR hitem12 hδ hδ12 hMH
    (t := tb) ⟨h1b, le_rfl⟩ hone).2
  have hχ1' : ‖R.zeta m (R.tOne m)‖ ≤ 1 + L.kChi1 * εs := hχ1.2
  have hχ1lo : 1 - L.kChi1 * εs ≤ ‖R.zeta m (R.tOne m)‖ := hχ1.1
  have hχ10 : 0 < ‖R.zeta m (R.tOne m)‖ := by
    have := hsmall.halfChi1; linarith only [this, hχ1lo]
  have hχhi : ‖R.zeta m tb‖ ≤
      3 / 2 + ((3 / 2) * L.kChi1 + K12 * D + K12 * D * (L.kChi1 * εs)) * εs := by
    rw [div_le_iff₀ hχ10] at hratio
    have hKδ : 0 ≤ K12 * (D * εs) := mul_nonneg hK12 hδ.le
    have h2 : (3 / 2 + K12 * (D * εs)) * ‖R.zeta m (R.tOne m)‖ ≤
        (3 / 2 + K12 * (D * εs)) * (1 + L.kChi1 * εs) :=
      mul_le_mul_of_nonneg_left hχ1' (by linarith only [hKδ])
    have e : (3 / 2 + K12 * (D * εs)) * (1 + L.kChi1 * εs) =
        3 / 2 + ((3 / 2) * L.kChi1 + K12 * D + K12 * D * (L.kChi1 * εs)) * εs := by ring
    linarith only [hratio, h2, e.le]
  have hc1 := hsmall.halfChi1
  have hK : 2 / 3 * L.kKappa + 4 / 9 * ((3 / 2) * L.kChi1 + K12 * D + K12 * D * (L.kChi1 * εs)) +
      1 / 12 ≤ L.kVarthetaLand := by
    have hKD : 0 ≤ K12 * D := mul_nonneg hK12 hD0
    have h5 : K12 * D * (L.kChi1 * εs) ≤ K12 * D * (1 / 2) := mul_le_mul_of_nonneg_left hc1 hKD
    linarith only [hdomVL, hKD, h5, hL.kKappa_pos, hL.kChi1_pos]
  have haε : L.kKappa * εs ≤ 2 / 3 := by
    have h1 := hsmall.vthLand_small
    have hKD : 0 ≤ K12 * D := mul_nonneg hK12 hD0
    have h2 : (L.kKappa + L.kChi1 + 1 + K12 * D) * εs ≤ L.kVarthetaLand * εs :=
      mul_le_mul_of_nonneg_right hdomVL hεs.le
    have h3 : 0 ≤ (L.kChi1 + 1 + K12 * D) * εs :=
      mul_nonneg (by linarith only [hL.kChi1_pos, hKD]) hεs.le
    linarith only [h1, h2, h3]
  have hKb : 0 ≤ (3 / 2) * L.kChi1 + K12 * D + K12 * D * (L.kChi1 * εs) := by
    have hKD : 0 ≤ K12 * D := mul_nonneg hK12 hD0
    have h6 : 0 ≤ K12 * D * (L.kChi1 * εs) := mul_nonneg hKD (mul_pos hL.kChi1_pos hεs).le
    linarith only [hKD, h6, hL.kChi1_pos]
  exact vartheta_floor hϑpos hspos hsε hsmall.epss_le_half
    hL.kKappa_pos.le hKb haε hχ0 hχhi h13d hsin hK

/-- The narrow steer band `bootBS_rec` up to `t'` from the steer bounds on `χ` and on the vorticity
of the layer below. -/
private theorem bootBS_rec_of_steer {L : StageLetters} {εs t' : ℝ} {R : SkeletonReadout} {m : ℕ}
    (hL : L.Valid) (hεs : 0 < εs) (hσ : 0 < R.sigma (m - 1))
    (hχ : ∀ t ∈ Icc (R.tOne m) t',
      (1 - L.kChi * εs) * ‖R.zeta m (R.tOne m)‖ ≤ ‖R.zeta m t‖ ∧
        ‖R.zeta m t‖ ≤ (3 / 2 + L.kChi * εs) * ‖R.zeta m (R.tOne m)‖)
    (hΩ : ∀ t ∈ Icc (R.tOne m) t', -(L.kOmegaPrev * εs) * R.sigma (m - 1) ≤ R.Omega (m - 1) t) :
    bootBS_rec L εs R m t' := by
  intro t ht
  obtain ⟨hrlo, hrhi⟩ := hχ t ht
  have hΩlo := hΩ t ht
  have hχ10 : 0 ≤ ‖R.zeta m (R.tOne m)‖ := norm_nonneg _
  have hKχ : 0 ≤ L.kChi * εs * ‖R.zeta m (R.tOne m)‖ :=
    mul_nonneg (mul_pos hL.kChi_pos hεs).le hχ10
  refine ⟨?_, ?_, ?_⟩
  · change (1 - 2 * L.kChi * εs) * ‖R.zeta m (R.tOne m)‖ ≤ ‖R.zeta m t‖
    linarith only [hrlo, hKχ]
  · change ‖R.zeta m t‖ ≤ (3 / 2 + 2 * L.kChi * εs) * ‖R.zeta m (R.tOne m)‖
    linarith only [hrhi, hKχ]
  · change -(2 * L.kOmegaPrev * εs) ≤ R.Omega (m - 1) t / R.sigma (m - 1)
    rw [le_div_iff₀ hσ]
    have hK : 0 ≤ L.kOmegaPrev * εs * R.sigma (m - 1) :=
      mul_nonneg (mul_pos hL.kOmegaPrev_pos hεs).le hσ.le
    linarith only [hΩlo, hK]

/-- On the stage window, a polar angle `|φ_m| ≤ 2 s_m` of the selected family member gives
`0 < |ζ_m|` and `|ζ_m| cos (2 s_m) ≤ ζ_m,₁`, read off the family solution of the stage ODE. -/
private theorem zeta_cos_floor {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} {S R : SkeletonReadout} (hSdef : S = Protocol.readout W P N1 k)
    (hRdef : R = Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)))
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hnd' : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hlam' : S.lam (n + 2) ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax)
    (hshalf : S.sTilt P N1 k (n + 2) ≤ 1 / 2) :
    ∀ t ∈ S.Wwin (n + 2), |R.phi (n + 2) t| ≤ 2 * S.sTilt P N1 k (n + 2) →
      0 < ‖R.zeta (n + 2) t‖ ∧
        ‖R.zeta (n + 2) t‖ * Real.cos (2 * S.sTilt P N1 k (n + 2)) ≤ (R.zeta (n + 2) t) 1 := by
  subst hRdef hSdef
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  intro t ht habsφ
  set s := S.sTilt P N1 k (n + 2)
  have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1) := by
    rw [← Bridge.readout_tIn_succ W P N1 k (n + 1), ← Bridge.readout_tB_succ W P N1 k (n + 1)]
    exact ⟨ht.1, ht.2⟩
  have hz := Bridge.familyReadout_zeta_eq W P N1 k (S.lam (n + 2)) hw (Fin.last (n + 1))
  have hφR := Bridge.familyReadout_phi_eq W P N1 k (S.lam (n + 2)) hw (Fin.last (n + 1))
  simp only [Fin.val_last] at hz hφR
  have hmem := (RunGlue.solvesOn_family H hnd' hlam').mem t (by
    obtain ⟨e0, -, -, e3, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
    rw [← e0, ← e3]; exact hw)
  have hz2pos : 0 < (Readings.zeta
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (S.lam (n + 2)) t) (Fin.last (n + 1))) 1 :=
    lt_of_le_of_lt H.thresholds.z2 ((hmem (Fin.last (n + 1))).2.2 (by simp))
  have hδπ : 2 * s ≤ Real.pi := by linarith only [hshalf, Real.pi_gt_three]
  have hφ' : |Real.arcsin ((Readings.ehat
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (S.lam (n + 2)) t) (Fin.last (n + 1))) 0)| ≤ 2 * s := by
    rw [← hφR]; exact habsφ
  have hineq := Angles.norm_mul_cos_le_zeta_two _ _ (Fin.last (n + 1)) hz2pos hφ' hδπ
  rw [← hz] at hineq hz2pos
  have hnorm0 : 0 < ‖R.zeta (n + 2) t‖ := by
    have : R.zeta (n + 2) t ≠ 0 := fun h0 ↦ by rw [h0] at hz2pos; simp at hz2pos
    exact norm_pos_iff.2 this
  exact ⟨hnorm0, hineq⟩

/-- The floor `1 - kZeta2 εs ≤ ζ_m,₁` on the stage window. On the steer it is given; before `t₁`
it comes from `|ζ_m| cos (2 s_m) ≤ ζ_m,₁` with `|φ_m| ≤ 2 s_m` and the drift of `log |ζ_m|` along
the growth and the blend. -/
private theorem zeta2_floor {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S R : SkeletonReadout} {m : ℕ} (hm : 2 ≤ m)
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hεs : 0 < εs) (hεr : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hsmall : SmallEnough W L P ε εs) (hKOL : L.kBlendPrev ≤ L.kOmegaLand)
    (hspos : 0 < S.sTilt P N1 k m) (hshalf : S.sTilt P N1 k m ≤ 1 / 2)
    (hsε : S.sTilt P N1 k m ≤ εs) (hordA1 : S.tIn m ≤ S.tA m)
    (hsteer : ∀ t ∈ Icc (S.tOne m) (S.tB m), 1 - L.kZeta2 * εs ≤ (R.zeta m t) 1)
    (hcos : ∀ t ∈ S.Wwin m, |R.phi m t| ≤ 2 * S.sTilt P N1 k m →
      0 < ‖R.zeta m t‖ ∧ ‖R.zeta m t‖ * Real.cos (2 * S.sTilt P N1 k m) ≤ (R.zeta m t) 1)
    (hd3 : ∀ t ∈ S.Wwin m, 0 < R.vartheta m t ∧
      R.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m)
    (hφ0 : ∀ t ∈ Icc (S.tIn m) (S.tA m), R.phi (m - 1) t = 0)
    (hφB : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.phi (m - 1) t| ≤ L.kBlendPrev * εs * S.sTilt P N1 k m)
    (hρG : ∀ t ∈ Icc (S.tIn m) (S.tA m), 1 - L.kGrowthDrift * εs ≤ Real.exp (R.rho m t))
    (hρB : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.rho m t - R.rho m (S.tA m)| ≤ L.kBlendDrift * εs) :
    ∀ t ∈ S.Wwin m, 1 - L.kZeta2 * εs ≤ (R.zeta m t) 1 := by
  intro t ht
  rcases le_or_gt (S.tOne m) t with hts | hte
  · exact hsteer t ⟨hts, ht.2⟩
  set s := S.sTilt P N1 k m
  obtain ⟨hϑ0, hϑ1⟩ := hd3 t ht
  have hvφ := ReadoutAlong.readout_vartheta_eq_phi_sub R hm t
  have hKε1 : L.kVarthetaHi * εs ≤ 1 / 4 := by
    have h1 := hsmall.vartheta_eps
    have h5 : L.kVarthetaHi * εs ≤
        max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le
    linarith only [h1, h5, (le_min_iff.1 (le_min_iff.1 hεr).1).1]
  have hKε2 : L.kBlendPrev * εs ≤ 1 / 3 := by
    have h1 := hsmall.omega_window.1
    have h2 := hW.cW_pos
    have h3 : L.kOmegaLand * εs ≤ max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * εs :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hL.kOmegaIncr_pos.le).trans
        (le_max_right _ _)) hεs.le
    have h4 : L.kBlendPrev * εs ≤ L.kOmegaLand * εs := mul_le_mul_of_nonneg_right hKOL hεs.le
    linarith only [h1, h2, h3, h4]
  have hφprev : |R.phi (m - 1) t| ≤ L.kBlendPrev * εs * s := by
    rcases le_or_gt t (S.tA m) with hta | hta
    · rw [hφ0 t ⟨ht.1, hta⟩, abs_zero]
      exact mul_nonneg (mul_pos hL.kBlendPrev_pos hεs).le hspos.le
    · exact hφB t ⟨hta.le, hte.le⟩
  have habsφ : |R.phi m t| ≤ 2 * s := by
    have e : R.phi m t = R.vartheta m t + R.phi (m - 1) t := by linarith
    rw [e]
    have h1 := abs_le.1 hφprev
    have hKs1 : L.kVarthetaHi * εs * s ≤ 1 / 4 * s := mul_le_mul_of_nonneg_right hKε1 hspos.le
    have hKs2 : L.kBlendPrev * εs * s ≤ 1 / 3 * s := mul_le_mul_of_nonneg_right hKε2 hspos.le
    rw [abs_le]
    constructor <;> nlinarith only [hϑ0, hϑ1, h1.1, h1.2, hKs1, hKs2, hspos]
  obtain ⟨hnorm0, hineq⟩ := hcos t ht habsφ
  have hGD0 : 0 ≤ L.kGrowthDrift * εs := (mul_pos hL.kGrowthDrift_pos hεs).le
  have hBD0 : 0 ≤ L.kBlendDrift * εs := (mul_pos hL.kBlendDrift_pos hεs).le
  have hlen : 1 - (L.kGrowthDrift + L.kBlendDrift) * εs ≤ ‖R.zeta m t‖ := by
    have e : ‖R.zeta m t‖ = Real.exp (R.rho m t) := by
      change ‖R.zeta m t‖ = Real.exp (Real.log ‖R.zeta m t‖)
      rw [Real.exp_log hnorm0]
    rw [e]
    rcases le_or_gt t (S.tA m) with hta | hta
    · have hr := hρG t ⟨ht.1, hta⟩
      linarith only [hr, hBD0]
    · have hdr' := hρB t ⟨hta.le, hte.le⟩
      have hrA := hρG (S.tA m) ⟨hordA1, le_rfl⟩
      have esplit : Real.exp (R.rho m t) =
          Real.exp (R.rho m (S.tA m)) * Real.exp (R.rho m t - R.rho m (S.tA m)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : 1 - L.kBlendDrift * εs ≤ Real.exp (R.rho m t - R.rho m (S.tA m)) := by
        have := Real.add_one_le_exp (R.rho m t - R.rho m (S.tA m))
        linarith only [this, (abs_le.1 hdr').1]
      have hBD1 : L.kBlendDrift * εs ≤ 1 := by
        have h5 := mul_le_mul_of_nonneg_right hDom.kChi1_dom hεs.le
        linarith only [hGD0, h5, hsmall.halfChi1]
      have h3 := mul_le_mul hrA h2 (by linarith only [hBD1]) (Real.exp_pos _).le
      rw [esplit]
      nlinarith only [h3, hGD0, hBD0]
  have hcos2 : 1 - (2 * s) ^ 2 / 2 ≤ Real.cos (2 * s) := Real.one_sub_sq_div_two_le_cos
  have hK0 : (L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 4 := by
    have h1 := hDom.kChi1_dom; have h2 := hsmall.halfChi1
    have h3 := mul_le_mul_of_nonneg_right h1 hεs.le
    linarith only [h2, h3]
  have hss : (2 * s) ^ 2 / 2 ≤ εs := by
    have h1 : s * s ≤ εs * (1 / 2) := mul_le_mul hsε hshalf hspos.le (hspos.le.trans hsε)
    nlinarith only [h1]
  have hdomZ : L.kGrowthDrift + L.kBlendDrift + 1 ≤ L.kZeta2 := by
    have h1 := hDom.kChi1_dom; have h2 := hDom.kZeta2_dom
    have h3 := hL.kChi_pos
    have hH2 : 0 ≤ P.H2 := (abs_nonneg _).trans (hP.eta2_bound 0)
    have hx : 0 ≤ P.cLam * P.H2 := mul_nonneg hP.cLam_pos.le hH2
    have h4 : 1 ≤ (1 + P.cLam * P.H2) ^ 2 := by nlinarith only [hx]
    have h5 := hL.kGrowthDrift_pos; have h6 := hL.kBlendDrift_pos
    linarith only [h1, h2, h3, h4, h5, h6]
  have hb0 : 0 ≤ 1 - (2 * s) ^ 2 / 2 := by linarith only [hss, hsmall.epss_le_half]
  have hprod : (1 - (L.kGrowthDrift + L.kBlendDrift) * εs) * (1 - (2 * s) ^ 2 / 2) ≤
      ‖R.zeta m t‖ * Real.cos (2 * s) := mul_le_mul hlen hcos2 hb0 (norm_nonneg _)
  have hlin : 1 - L.kZeta2 * εs ≤
      (1 - (L.kGrowthDrift + L.kBlendDrift) * εs) * (1 - (2 * s) ^ 2 / 2) := by
    have h7 := mul_le_mul_of_nonneg_right hdomZ hεs.le
    have h8 : 0 ≤ (L.kGrowthDrift + L.kBlendDrift) * εs * ((2 * s) ^ 2 / 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith only [h7, h8, hss]
  exact hlin.trans (hprod.trans hineq)

/-- The landing values of the family member at `λ_m` are those of the protocol readout, since the
two agree on stage `m`. -/
private theorem landingValues_of_atLam {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} {S R : SkeletonReadout}
    (hSdef : S = Protocol.readout W P N1 k)
    (hRdef : R = Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)))
    (hAt : FamilyAtLam W P N1 k (n + 2)) (hIA : S.tIn (n + 2) ≤ S.tA (n + 2))
    (hAB : S.tA (n + 2) ≤ S.tB (n + 2)) (hLR : LandingValues W L P εs N1 k R (n + 2)) :
    LandingValues W L P εs N1 k S (n + 2) := by
  subst hRdef hSdef
  have htBI : (Protocol.readout W P N1 k).tB (n + 2) ∈
      Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)) :=
    ⟨hIA.trans hAB, le_rfl⟩
  have htAI : (Protocol.readout W P N1 k).tA (n + 2) ∈
      Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)) :=
    ⟨hIA, hAB⟩
  have hm1 : 1 ≤ n + 2 - 1 := by omega
  have hm1' : n + 2 - 1 ≤ n + 2 := by omega
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3, e4, e5, e6⟩⟩ := hLR
  have hm2 : 1 ≤ n + 2 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun t ht ↦ ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun t ht ↦ ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← atLam_Omega_eq hAt htBI hm2 le_rfl]; exact a1
  · rw [← atLam_zeta_eq hAt htBI hm2 le_rfl]; exact a2
  · rw [← atLam_phi_eq hAt htBI hm2 le_rfl]; exact a3
  · rw [← atLam_Omega_eq hAt htBI hm1 hm1']; exact b1
  · rw [← atLam_Omega_eq hAt htBI hm1 hm1']; exact b2
  · rw [← atLam_Omega_eq hAt ht hm1 hm1']; exact b3 t ht
  · rw [← atLam_rho_eq hAt htBI hm2 le_rfl]; exact c1
  · rw [← atLam_rho_eq hAt htBI hm2 le_rfl]; exact c2
  · rw [← atLam_vartheta_eq hAt htBI le_rfl]; exact d1
  · rw [← atLam_phi_eq hAt htBI hm1 hm1']; exact d2
  · rw [← atLam_vartheta_eq hAt ht le_rfl, ← atLam_zeta_eq hAt ht hm2 le_rfl]; exact d3 t ht
  · rw [← atLam_Pamp_eq hAt htAI hm2 le_rfl]; exact e1
  · rw [← atLam_Pamp_eq hAt htBI hm2 le_rfl]; exact e2
  · rw [← atLam_Pamp_eq hAt htBI hm2 le_rfl, ← atLam_Pamp_eq hAt htAI hm2 le_rfl]; exact e3
  · rw [← atLam_Pamp_eq hAt htBI hm2 le_rfl, ← atLam_Pamp_eq hAt htAI hm2 le_rfl]; exact e4
  · rw [← atLam_Pamp_eq hAt htBI hm2 le_rfl]; exact e5
  · rw [← atLam_Pamp_eq hAt htBI hm2 le_rfl]; exact e6

end LandingValuesClosed

open StageAnalysis.LandingValuesClosed in
/-- Under the standing hypotheses the landing values hold at every stage without default. -/
theorem LandingValuesClosed.proof : LandingValuesClosed := by
  intro W L P ε εs N1 k hW hL hDom hP _ hε hεr hεs hsmall hml _ hsched m hm hnd _ _ hH hidx
    hidxb hGeb hGh hBbox hS h413 h414 h414m h414s hBgain hcl hroot hmass
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S : SkeletonReadout := Protocol.readout W P N1 k
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hland0 : (Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))).Omega (n + 2)
      (S.tB (n + 2)) = 0 := hroot.2.2.2.2.1.2.1
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  obtain ⟨hσ1, hΓS, ⟨hspos, hshalf⟩, _, hΛS, hordK⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  obtain ⟨H, hΓ, h1b', _, -⟩ :=
    ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Lam := by
    exact hΛS
  have h1b : S.tOne (n + 2) ≤ S.tB (n + 2) := by linarith
  have hordA : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) := ⟨hordK.1, hordK.2.1⟩
  have h1 : S.tIn (n + 2) ≤ S.tB (n + 2) := hordA.1.trans (hordA.2.trans h1b)
  have hs0 : 0 ≤ S.sTilt P N1 k (n + 2) := hspos.le
  have hnd' : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    simpa using hnd
  have hlam' : S.lam (n + 2) ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    have e := Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)
    exact e ▸ hlam
  have htBI : S.tB (n + 2) ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) := ⟨h1, le_rfl⟩
  have ha1 : R.Omega (n + 2) (S.tB (n + 2)) = 0 := hland0
  have ha2 : (R.zeta (n + 2) (S.tB (n + 2))) 0 = 0 :=
    ExactLanding.familyReadout_zeta1_tb_eq_zero W hP N1 k (n + 1) H hnd' hΓ hΛ hlam'
  have ha3 : R.phi (n + 2) (S.tB (n + 2)) = 0 :=
    ExactLanding.familyReadout_phi_tb_eq_zero W hP N1 k (n + 1) H hnd' hΓ hΛ hlam'
  obtain ⟨hbootR, hblendR, hsteerR⟩ := hcl (S.lam (n + 2)) hlam
  have htIn_lt : S.tIn (n + 2) < S.tB (n + 2) := by linarith
  have hHR : hypH W L P ε εs N1 k R (n + 2) :=
    HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) (S.lam (n + 2))
      (by have := hidx (S.tIn (n + 2)) ⟨le_rfl, htIn_lt⟩; simpa using this)
      (HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  obtain ⟨-, -, -, -, ⟨hϑpos, -, hϑhi⟩, -, hPpos, hPapos, -, -, -⟩ :=
    hsteerR (S.tB (n + 2)) ⟨h1b, le_rfl⟩
  have hd2 : |R.phi (n + 2 - 1) (S.tB (n + 2))| ≤ 3 * W.Cvth * S.sTilt P N1 k (n + 2) := by
    have hv := ReadoutAlong.readout_vartheta_eq_phi_sub R hm (S.tB (n + 2))
    rw [ha3, zero_sub] at hv
    rw [show R.phi (n + 2 - 1) (S.tB (n + 2)) = -R.vartheta (n + 2) (S.tB (n + 2)) by
      rw [hv, neg_neg], abs_neg, abs_of_pos hϑpos]
    refine hϑhi.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · linarith [hsmall.vth_env3]
    · exact hs0
  have hGex : ∀ t' : ℝ, GrowthExact W L P ε εs N1 k R (n + 2) t' :=
    fun t' ↦ (hGeb (S.lam (n + 2)) hlam t').1
  have hGbox : ∀ t' : ℝ, GrowthBox W L P ε εs N1 k R (n + 2) t' :=
    fun t' ↦ (hGeb (S.lam (n + 2)) hlam t').2
  have hJ : BootBJ W S (n + 2) (S.tB (n + 2)) :=
    ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall hsched hnd' hH hHR hcl hroot
      (hGh (S.lam (n + 2)) hlam)
  have hlen : S.tB (n + 2) - S.tIn (n + 2) ≤ W.CS / S.sigma (n + 2 - 2) := hJ.2.2
  have e21 : n + 2 - 1 = n + 1 := by omega
  have hσ : 0 < S.sigma (n + 2 - 1) := hσ1
  obtain ⟨hSctrl, hGctrl'⟩ := ClosureGlue.controls_of_head_family W L P ε εs N1 k n hW hP hsmall
    hsched hnd' hH hcl hroot
  have hBS' : ∀ t'' : ℝ, BlendBox W L P ε εs N1 k R (n + 2) t'' :=
    fun t'' ↦ hBbox (S.lam (n + 2)) hlam t''
  have hSS : ∀ t'' : ℝ, SteerPrescription W L P ε εs N1 k R (n + 2) (S.lam (n + 2)) t'' :=
    fun t'' ↦ hS (S.lam (n + 2)) t''
  have h13S : ∀ t'' : ℝ, OldStrain W L P ε εs N1 k R (n + 2) t'' :=
    fun t'' ↦ h413 (S.lam (n + 2)) hlam t''
  have hε4 : ε ≤ 1 / 4 := (le_min_iff.1 (le_min_iff.1 hεr).1).1
  have hhyp := ClosureGlue.steerReductionHyp_selected W L P ε εs N1 k (n + 2) (S.tB (n + 2)) hroot
    ⟨hsmall, hε4, hm, hHR, hcl, hBS', hSS, h13S, hJ, (fun t ht ↦ hSctrl t ht),
      ⟨hordA.1, hordA.2, h1b⟩,
      hs0, hσ, ⟨h1b, le_rfl⟩⟩
  have hMH := h414m (S.lam (n + 2)) (S.tB (n + 2)) hhyp
  have htBeq : R.tB (n + 2) = R.tOne (n + 2) +
      (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) / R.Gam P N1 k (n + 2) := by
    change S.tB (n + 2) = S.tOne (n + 2) +
      (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) / S.Gam P N1 k (n + 2)
    have h := Skeleton.ReadoutDict.tb_sub_t1 W P N1 k (n + 1)
    rw [← Skeleton.ReadoutDict.readout_tB_succ_eq, ← Skeleton.ReadoutDict.readout_tOne_succ_eq,
      ← Skeleton.ReadoutDict.readout_Gam_succ, ← Skeleton.ReadoutDict.readout_Lam_succ,
      one_div] at h
    linarith
  have hslope : R.slope (n + 2) (R.tB (n + 2)) = 0 := by
    change R.Omega (n + 2) (S.tB (n + 2)) / R.Theta (n + 2) (S.tB (n + 2)) = 0
    rw [ha1, zero_div]
  have hΓR : 0 < R.Gam P N1 k (n + 2) := hΓS
  have hσR : 0 < R.sigma (n + 2 - 1) := hσ
  have hland :
      ((1 / 3 - (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (n + 2 - 1) ≤
          R.Omega (n + 2 - 1) (S.tB (n + 2)) ∧
        R.Omega (n + 2 - 1) (S.tB (n + 2)) ≤
          (1 + W.vbar + (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (n + 2 - 1)) ∧
      (-(L.kRhoLand * εs) ≤ R.rho (n + 2) (S.tB (n + 2)) ∧
        R.rho (n + 2) (S.tB (n + 2)) ≤ Real.log (3 / 2) + L.kRhoLand * εs) ∧
      (I0 - (L.kGain - L.kBlendGain) * εs ≤
          Real.log (R.Pamp (n + 2) (S.tB (n + 2))) - Real.log (R.Pamp (n + 2) (S.tOne (n + 2))) ∧
        Real.log (R.Pamp (n + 2) (S.tB (n + 2))) - Real.log (R.Pamp (n + 2) (S.tOne (n + 2))) ≤
          W.vbar + (L.kGain - L.kBlendGain) * εs) :=
    SteerClosedFacts.steer_landing_windows_at_lam hml hL hεs hΓR hσR hMH htBeq hΛS hslope
  have hJ1 : BootBJ W R (n + 2) (S.tOne (n + 2)) :=
    ⟨hordA.1.trans hordA.2, h1b, by
      change S.tOne (n + 2) - S.tIn (n + 2) ≤ W.CS / S.sigma (n + 2 - 2); linarith [hlen, h1b]⟩
  have hboot1 : BootB W P ε N1 k R (n + 2) (S.tOne (n + 2)) :=
    ⟨fun t ht ↦ hbootR.1 t ⟨ht.1, ht.2.trans h1b⟩, fun t ht ↦ hbootR.2 t ⟨ht.1, ht.2.trans h1b⟩⟩
  have hsub : ∀ t ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
      |R.phi (n + 2 - 1) t| ≤ blendScale W * S.sTilt P N1 k (n + 2) ∧
        |R.Omega (n + 2 - 1) t| ≤ blendScale W * S.sigma (n + 2 - 1) := by
    intro t ht
    obtain ⟨hφ, hΩ, -⟩ := hblendR t ht
    exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hsmall.blend_strict.le hs0),
      hΩ.trans (mul_le_mul_of_nonneg_right hsmall.blend_strict.le hσ.le)⟩
  have hBsel : BlendBox W L P ε εs N1 k R (n + 2) (S.tOne (n + 2)) :=
    hBbox (S.lam (n + 2)) hlam (S.tOne (n + 2))
  have hbgain := hBgain (S.lam (n + 2)) hlam (S.tOne (n + 2)) hm hJ1 hHR hboot1 hordA.2 le_rfl
    hsub rfl
  have hP1pos : 0 < R.Pamp (n + 2) (S.tOne (n + 2)) := by
    obtain ⟨-, -, -, -, -, -, hP1, -⟩ := hsteerR (S.tOne (n + 2)) ⟨le_rfl, h1b⟩
    exact hP1
  have hgain := gain_combine hPapos hP1pos hPpos hland.2.2 hbgain
  have hK : L.kGain - L.kBlendGain + L.kBlendGain = L.kGain := by ring
  rw [hK] at hgain
  have hPA : R.Pamp (n + 2) (S.tA (n + 2)) = N P N1 (n + 2) ^ (-(7 : ℝ) / 8) :=
    Pamp_tA_eq (S := S) (R := R) rfl rfl hAt hH hsched H hnd' h1b' hlam' hidx hordA (by linarith)
  have hPwin := P_window hPapos hPpos hPA hgain
  have hGctrl : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tA (n + 2)),
      R.psidot t = R.feedback P N1 k (n + 2 - 1) t := by
    rw [e21]; exact hGctrl'
  have hJA : BootBJ W R (n + 2) (S.tA (n + 2)) :=
    ⟨hordA.1, hordA.2.trans h1b, by
      change S.tA (n + 2) - S.tIn (n + 2) ≤ W.CS / S.sigma (n + 2 - 2)
      linarith [hlen, h1b, hordA.2]⟩
  have hbootA : BootB W P ε N1 k R (n + 2) (S.tA (n + 2)) :=
    ⟨fun t ht ↦ hbootR.1 t ⟨ht.1, ht.2.trans (hordA.2.trans h1b)⟩,
      fun t ht ↦ hbootR.2 t ⟨ht.1, ht.2.trans (hordA.2.trans h1b)⟩⟩
  have hGA := ((hGex (S.tA (n + 2))) hm hJA hHR hbootA hGctrl).2
  have hdriftG : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tA (n + 2)),
      0 ≤ S.sTilt P N1 k (n + 2) - R.vartheta (n + 2) t ∧
        S.sTilt P N1 k (n + 2) - R.vartheta (n + 2) t ≤
          L.kGrowthDrift * εs * S.sTilt P N1 k (n + 2) ∧
        1 - L.kGrowthDrift * εs ≤ Real.exp (R.rho (n + 2) t) ∧
        Real.exp (R.rho (n + 2) t) ≤ 1 + 2 * (L.kGrowthDrift * εs) := by
    intro t ht
    have h := ((hGbox (S.tA (n + 2))) hm hJA hHR hbootA hGctrl).1 t ht
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hdriftB := (hBsel.2.1 hm hJ1 hHR hboot1 hordA.2 le_rfl hsub)
  have hd3 : ∀ t ∈ S.Wwin (n + 2), 0 < R.vartheta (n + 2) t ∧
      R.vartheta (n + 2) t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 2) :=
    vartheta_on_window hL hDom hεs hspos hsmall.blend_chi1 hordA.1 hdriftG
      (fun t ht ↦ (hdriftB t ht).2.1) (fun t ht ↦ ⟨(hsteerR t ht).2.2.2.2.1.1,
        (hsteerR t ht).2.2.2.2.1.2.2⟩)
  have hKb : 0 ≤ L.kBlendPrev * εs * S.sigma (n + 2 - 1) :=
    mul_nonneg (mul_pos hL.kBlendPrev_pos hεs).le hσ.le
  have hb1 : (1 / 3 - L.kOmegaLand * εs) * S.sigma (n + 2 - 1) ≤
      R.Omega (n + 2 - 1) (S.tB (n + 2)) := by linarith
  have hb2 : R.Omega (n + 2 - 1) (S.tB (n + 2)) ≤
      (1 + W.vbar + L.kOmegaLand * εs) * S.sigma (n + 2 - 1) := by linarith
  have hKOL := kBlendPrev_le_kOmegaLand hml hL
  have hb3 : ∀ t ∈ S.Wwin (n + 2),
      R.Omega (n + 2 - 1) t ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma (n + 2 - 1) :=
    omega_prev_le_on_window hW hL hεs hσ hKOL (fun t ht ↦ (hGA t ht).2.2.1)
      (fun t ht ↦ (hblendR t ht).2.1)
      (W_le_on_steer (S := R) hml hW hL hεs hΓR hσR hMH htBeq hΛS hland.1.2)
  have hsε : S.sTilt P N1 k (n + 2) ≤ εs :=
    (SteerClosedFacts.facts_sched_of_closed (lam := S.lam (n + 2)) (t' := S.tB (n + 2))
      hW hP hsmall hsched hnd' hm hHR h1b le_rfl hlam.1 hlam.2).sTilt_le_epsS (n + 2) (by omega)
      le_rfl
  have hd1 : (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k (n + 2) ≤
      R.vartheta (n + 2) (S.tB (n + 2)) :=
    vartheta_land_floor (tb := S.tB (n + 2)) hml hW hL hεs hsmall hΓR hΛS htBeq h1b hMH hϑpos
      hspos hsε (hsteerR (S.tB (n + 2)) ⟨h1b, le_rfl⟩).1.1
      (hBsel.2.2.2 hm hJ1 hHR hboot1 hsub).1
      ((h13S (S.tB (n + 2))).2.2.2 hm hJ hHR hbootR (S.tB (n + 2)) htBI).2.2.2.2.2.2.2.1
  have hBSrec : bootBS_rec L εs R (n + 2) (S.tB (n + 2)) :=
    bootBS_rec_of_steer hL hεs hσR (fun t ht ↦ (hsteerR t ht).2.1)
      (fun t ht ↦ (hsteerR t ht).2.2.2.2.2.2.2.2.2.1.1)
  have hR0 := (h414 (S.lam (n + 2)) (S.tB (n + 2))).1 hhyp hBSrec
  have hz2 : ∀ t ∈ S.Wwin (n + 2), 1 - L.kZeta2 * εs ≤ (R.zeta (n + 2) t) 1 :=
    zeta2_floor hm hW hL hDom hP hεs hεr hsmall hKOL hspos hshalf hsε hordA.1
      (fun t ht ↦ (hR0 t ht).2.2.2.2.1)
      (zeta_cos_floor (S := S) (R := R) rfl rfl H hnd' hlam' hshalf) hd3
      (fun t ht ↦ (hGA t ht).2.1) (fun t ht ↦ (hblendR t ht).1)
      (fun t ht ↦ (hdriftG t ht).2.2.1) (fun t ht ↦ (hdriftB t ht).1)
  exact landingValues_of_atLam (S := S) (R := R) rfl rfl hAt hordA.1 (hordA.2.trans h1b)
    ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, hland.2.1,
      ⟨hd1, hd2, fun t ht ↦ ⟨(hd3 t ht).1, (hd3 t ht).2, hz2 t ht⟩⟩,
      ⟨hPapos, hPpos, hgain.1, hgain.2, hPwin.1, hPwin.2⟩⟩

end AffineCore.StageAnalysis
