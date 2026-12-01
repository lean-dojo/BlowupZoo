/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Skeleton.Framework.StageAux.CloseCarry

/-!
# Step H (v), the angles on a stage

We prove `HoldAnglesStatement`. On the window of stage `m ≥ 2` the tilt between layers `i < j ≤ m`
lies in `[(2/3 - kVarthetaFloor εs) s_{i+1}, (1 + kVarthetaHi εs)(1 + ε) s_{i+1}]`, the tilt from
the base lies in `[s_*, (1 + kTheta0 εs) s_*]`, the angle `ψ` stays within a factor `1 ± kPsi εs` of
`s_*` and equals `s_*` in the growth and blend of stage two, and `|ψ̇| ≤ Cψ`.

Each pair tilt is the sum of the relative tilts in between (`thetaPair_sum`), so the
bounds follow from bands on the relative tilts and the small tails `Σ_{l > j} s_l ≤ εs s_j` of the
schedule. The floor for an older relative tilt comes from its slow exponential decrease in Step H
(ii) over the time elapsed since its landing, and the floor for the newest one from Steps G and B
and the steer at the landing root.
-/

public section

noncomputable section

open Set

namespace AffineCore

namespace StageAnalysis

namespace HoldAnglesStatement

open Protocol

/-- The schedule facts used by Step H (v) at a stage `2 ≤ l ≤ m` under (H): `0 ≤ s_l ≤ εs`,
`2 Cϑ s_l ≤ εs s_*`, `(Cφ + 2 Cϑ) ϖ_l ≤ εs s_*` and `ϖ_l = L_l s_l`. -/
private theorem sfacts_aux (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hsf : ScheduleFacts W P εs N1 k S.sigma)
    (m : ℕ) (hH : hypH W L P ε εs N1 k S m) (l : ℕ) (hl : 2 ≤ l) (hlm : l ≤ m) :
    0 ≤ S.sTilt P N1 k l ∧ S.sTilt P N1 k l ≤ εs ∧ 2 * W.Cvth * S.sTilt P N1 k l ≤ εs * P.sStar ∧
      (W.Cphi + 2 * W.Cvth) * S.varpi P N1 k l ≤ εs * P.sStar ∧
      S.varpi P N1 k l = logGain P N1 k l * S.sTilt P N1 k l := by
  have hfacts := hsf m (Skeleton.StageAux.OldStrainErrorsCore.clockLaw W L P ε εs N1 k S m hH)
  obtain ⟨-, -, hS3, -⟩ := hfacts
  obtain ⟨hs_pos, hs_le, hϖ, -, -, h2C, hC⟩ := hS3.1 l hl hlm
  exact ⟨le_of_lt hs_pos, hs_le, h2C, hC, hϖ⟩

/-- The tails of the tilts are small under (H): `Σ_{j < l ≤ n} s_l ≤ εs s_j` for `1 ≤ j ≤ n ≤ m`. -/
private theorem tail_aux (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hsf : ScheduleFacts W P εs N1 k S.sigma)
    (m : ℕ) (hH : hypH W L P ε εs N1 k S m) :
    ∀ j n : ℕ, 1 ≤ j → j ≤ n → n ≤ m →
      ∑ l ∈ Finset.Ioc j n, S.sTilt P N1 k l ≤ εs * S.sTilt P N1 k j := by
  have hfacts := hsf m (Skeleton.StageAux.OldStrainErrorsCore.clockLaw W L P ε εs N1 k S m hH)
  obtain ⟨-, -, -, hS4, -⟩ := hfacts
  exact hS4

/-- Under (H) with separation constant `εs`, the gradient scales grow geometrically:
`σ_i ≤ εs^{j-i} σ_j` for `i ≤ j ≤ m - 1`. -/
private theorem sigma_geom {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hH : HypH C P N1 k S m) {εs : ℝ} (hsep : C.sigmaSep = εs)
    (hεs : 0 ≤ εs) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m - 1) :
    S.sigma i ≤ εs ^ (j - i) * S.sigma j := by
  induction hij with
  | refl => simp
  | step hle ih =>
    rename_i j
    have hle' : i ≤ j := hle
    have h := (hH.clock_sep (j + 1) (by omega) (by omega)).1
    rw [hsep, Nat.add_sub_cancel] at h
    have ih' := ih (by omega)
    have hpow : εs ^ (j + 1 - i) = εs * εs ^ (j - i) := by
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    have hσj : 0 ≤ εs ^ (j - i) := pow_nonneg hεs _
    nlinarith [hH.sigma_pos (j + 1) (by omega), hH.sigma_pos j (by omega)]

/-- Time elapsed between plantings. Under (H) with `εs ≤ 1/2`, for `2 ≤ l` and `l + 1 ≤ n ≤ m`,
`t_in(n) - t_in(l + 1) ≤ CT/σ_{l-1} (1 - εs^{n-1-l})`. -/
private theorem elapsed_le {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : HypH (HypConsts.ofLetters W L P εs) P N1 k S m)
    (hεs : 0 ≤ εs) (hhalf : εs ≤ 1 / 2) (hCS : 0 ≤ W.CS) {l : ℕ} (hl : 2 ≤ l) {n : ℕ}
    (hln : l + 1 ≤ n)
    (hn : n ≤ m) :
    S.tIn n - S.tIn (l + 1) ≤ W.CT / S.sigma (l - 1) * (1 - εs ^ (n - 1 - l)) := by
  induction hln with
  | refl => simp
  | step hle ih =>
    rename_i n
    have hln : l + 1 ≤ n := hle
    have ih' := ih (by omega)
    have hσl : 0 < S.sigma (l - 1) := hH.sigma_pos (l - 1) (by omega)
    have hσn : 0 < S.sigma (n - 2) := hH.sigma_pos (n - 2) (by omega)
    have htimes := hH.times n (by omega) (by omega)
    have hlen : S.tB n - S.tIn n ≤ W.CS / S.sigma (n - 2) := hH.stage_len n (by omega) (by omega)
    have hgeom := sigma_geom hH (εs := εs) rfl hεs (i := l - 1)
        (j := n - 2) (by omega)
      (by omega)
    rw [show n - 2 - (l - 1) = n - 1 - l by omega] at hgeom
    have hstep : W.CS / S.sigma (n - 2) ≤ W.CS * εs ^ (n - 1 - l) / S.sigma (l - 1) := by
      rw [div_le_div_iff₀ hσn hσl]
      nlinarith [hgeom, hCS, pow_nonneg hεs (n - 1 - l)]
    have hpow : εs ^ (n + 1 - 1 - l) = εs * εs ^ (n - 1 - l) := by
      rw [show n + 1 - 1 - l = (n - 1 - l) + 1 by omega, pow_succ, mul_comm]
    rw [← htimes.2.2.2, hpow]
    unfold StageWindows.CT at ih' ⊢
    have hp0 : 0 ≤ εs ^ (n - 1 - l) := pow_nonneg hεs _
    have hCT : 0 ≤ 2 * W.CS / S.sigma (l - 1) := by positivity
    have key : W.CS * εs ^ (n - 1 - l) / S.sigma (l - 1) =
        2 * W.CS / S.sigma (l - 1) * (εs ^ (n - 1 - l) / 2) := by ring
    nlinarith [hstep, ih', hlen, key,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hp0) hCT]

/-- Floor of an older relative tilt. For `2 ≤ l ≤ m - 1`, on the window of stage `m`,
`ϑ_l ≥ (2/3 - kVarthetaFloor εs) s_l`. The landing value of `ϑ_l` decreases at most at the
exponential rate of Step H (ii) over a time of order `CT / σ_{l-1}`. -/
private theorem old_floor (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (hW : W.Valid) (hLv : L.Valid) (hLD : L.Dominates W P)
    (hse : SmallEnough W L P ε εs) (hεs : 0 < εs)
    (hH : hypH W L P ε εs N1 k S m) (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hs : ∀ l : ℕ, 2 ≤ l → l ≤ m → 0 ≤ S.sTilt P N1 k l ∧ S.sTilt P N1 k l ≤ εs)
    (hlenm : S.tB m - S.tIn m ≤ W.CS / S.sigma (m - 2))
    {l : ℕ} (hl2 : 2 ≤ l) (hlm : l ≤ m - 1) {t : ℝ} (ht : t ∈ S.Wwin m) :
    (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k l ≤ S.vartheta l t := by
  have hH1 := hH.1
  have hhalf : εs ≤ 1 / 2 := hse.epss_le_half
  have hCS : 0 < W.CS := zero_lt_one.trans hW.CS_gt
  have hσl : 0 < S.sigma (l - 1) := hH1.sigma_pos (l - 1) (by omega)
  obtain ⟨hs0, hsε⟩ := hs l hl2 (by omega)
  set R : ℝ := L.kVarthetaRate * S.sigma (l - 1) * S.sTilt P N1 k l +
    (if 3 ≤ l then L.kVarthetaRate * S.sTilt P N1 k (l - 1) * S.sigma (l - 2) else 0) with hR
  have hR0 : 0 ≤ R := by
    have := hLv.kVarthetaRate_pos
    rw [hR]
    refine add_nonneg (by positivity) ?_
    split_ifs with h3
    · have := (hs (l - 1) (by omega) (by omega)).1
      have := hH1.sigma_pos (l - 2) (by omega)
      positivity
    · exact le_rfl
  have hRT : R * (W.CT / S.sigma (l - 1)) ≤ 2 * L.kVarthetaRate * W.CT * εs := by
    have hKR := hLv.kVarthetaRate_pos
    have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; positivity
    have h1 : L.kVarthetaRate * S.sigma (l - 1) * S.sTilt P N1 k l * (W.CT / S.sigma (l - 1)) ≤
        L.kVarthetaRate * W.CT * εs := by
      rw [show L.kVarthetaRate * S.sigma (l - 1) * S.sTilt P N1 k l * (W.CT / S.sigma (l - 1)) =
        L.kVarthetaRate * W.CT * S.sTilt P N1 k l by field_simp]
      exact mul_le_mul_of_nonneg_left hsε (by positivity)
    have h2 : (if 3 ≤ l then L.kVarthetaRate * S.sTilt P N1 k (l - 1) * S.sigma (l - 2) else 0) *
        (W.CT / S.sigma (l - 1)) ≤ L.kVarthetaRate * W.CT * εs := by
      split_ifs with h3
      · obtain ⟨hs0', hsε'⟩ := hs (l - 1) (by omega) (by omega)
        have hsep := (hH1.clock_sep (l - 1) (by omega) (by omega)).1
        rw [show l - 1 - 1 = l - 2 by omega] at hsep
        have hσ2 : 0 < S.sigma (l - 2) := hH1.sigma_pos (l - 2) (by omega)
        have hq : S.sTilt P N1 k (l - 1) * S.sigma (l - 2) * (W.CT / S.sigma (l - 1)) ≤
            W.CT * εs := by
          rw [show S.sTilt P N1 k (l - 1) * S.sigma (l - 2) * (W.CT / S.sigma (l - 1)) =
            W.CT * (S.sTilt P N1 k (l - 1) * (S.sigma (l - 2) / S.sigma (l - 1))) by field_simp]
          refine mul_le_mul_of_nonneg_left ?_ hCT
          have hratio : S.sigma (l - 2) / S.sigma (l - 1) ≤ εs := by
            rw [div_le_iff₀ hσl]
            simpa [HypConsts.ofLetters] using hsep
          nlinarith
        nlinarith [hq]
      · simp only [zero_mul]
        positivity
    calc R * (W.CT / S.sigma (l - 1))
        = L.kVarthetaRate * S.sigma (l - 1) * S.sTilt P N1 k l * (W.CT / S.sigma (l - 1)) +
          (if 3 ≤ l then L.kVarthetaRate * S.sTilt P N1 k (l - 1) * S.sigma (l - 2) else 0) *
            (W.CT / S.sigma (l - 1)) := by rw [hR]; ring
      _ ≤ L.kVarthetaRate * W.CT * εs + L.kVarthetaRate * W.CT * εs := add_le_add h1 h2
      _ = 2 * L.kVarthetaRate * W.CT * εs := by ring
  have htimes_l := hH1.times l (by omega) (by omega)
  have hel1 := elapsed_le hH1 hεs.le hhalf hCS.le hl2 (n := m) (by omega) le_rfl
  have hgeom := sigma_geom hH1 (εs := εs) rfl hεs.le (i := l - 1)
      (j := m - 2) (by omega)
    (by omega)
  rw [show m - 2 - (l - 1) = m - 1 - l by omega] at hgeom
  have hσm : 0 < S.sigma (m - 2) := hH1.sigma_pos (m - 2) (by omega)
  have hlenm' : S.tB m - S.tIn m ≤ W.CS * εs ^ (m - 1 - l) / S.sigma (l - 1) := by
    refine hlenm.trans ?_
    rw [div_le_div_iff₀ hσm hσl]
    nlinarith [hgeom, hCS.le, pow_nonneg hεs.le (m - 1 - l)]
  have hΔ : t - S.tB l ≤ W.CT / S.sigma (l - 1) := by
    rw [htimes_l.2.2.2]
    unfold StageWindows.CT at hel1 ⊢
    have key : W.CS * εs ^ (m - 1 - l) / S.sigma (l - 1) =
        2 * W.CS / S.sigma (l - 1) * (εs ^ (m - 1 - l) / 2) := by
      ring
    have hCT : 0 ≤ 2 * W.CS / S.sigma (l - 1) := by positivity
    nlinarith [ht.2, hel1, hlenm', key, hCT]
  have htInm : S.tB l ≤ S.tIn m := by
    rw [htimes_l.2.2.2]
    exact AffineCore.Skeleton.StageAux.CloseCarry.tIn_le_tIn hH1 (l + 1) m (by omega)
        (by omega) le_rfl
  have hA := hH1.vartheta_lograte l hl2 hlm (S.tB l) (S.tIn m) le_rfl htInm le_rfl
  have hB := (hii.2.2.1 l hl2 hlm).2.2 (S.tIn m) t le_rfl ht.1 ht.2
  have hA' : S.vartheta l (S.tB l) ≤
      S.vartheta l (S.tIn m) * Real.exp (R * (S.tIn m - S.tB l)) := by
    simpa [HypConsts.ofLetters, hR] using hA
  have hB' : S.vartheta l (S.tIn m) ≤ S.vartheta l t * Real.exp (R * (t - S.tIn m)) := by linarith
  have hchain : S.vartheta l (S.tB l) ≤ S.vartheta l t * Real.exp (R * (t - S.tB l)) := by
    have hexp0 : 0 ≤ Real.exp (R * (S.tIn m - S.tB l)) := (Real.exp_pos _).le
    calc S.vartheta l (S.tB l) ≤ S.vartheta l (S.tIn m) * Real.exp (R * (S.tIn m - S.tB l)) := hA'
      _ ≤ S.vartheta l t * Real.exp (R * (t - S.tIn m)) * Real.exp (R * (S.tIn m - S.tB l)) :=
          mul_le_mul_of_nonneg_right hB' hexp0
      _ = S.vartheta l t * Real.exp (R * (t - S.tB l)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 1
          congr 1
          ring
  have hanchor : (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l ≤ S.vartheta l (S.tB l) := by
    simpa [HypConsts.ofLetters] using hH1.vartheta_anchor l hl2 hlm
  have hfl0 : 0 ≤ 2 / 3 - L.kVarthetaLand * εs := by
    have h := hse.vartheta_window.1
    have := hW.cvth_pos
    have : L.kVarthetaLand * εs ≤ max L.kVarthetaFloor L.kVarthetaLand * εs :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεs.le
    linarith
  have hx : R * (t - S.tB l) ≤ 2 * L.kVarthetaRate * W.CT * εs :=
    (mul_le_mul_of_nonneg_left hΔ hR0).trans hRT
  have hlow : (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l *
      (1 - 2 * L.kVarthetaRate * W.CT * εs) ≤
      S.vartheta l t := by
    have hE : 0 < Real.exp (R * (t - S.tB l)) := Real.exp_pos _
    have hϑ : S.vartheta l (S.tB l) * Real.exp (-(R * (t - S.tB l))) ≤ S.vartheta l t := by
      rw [Real.exp_neg, mul_inv_le_iff₀ hE]
      exact hchain
    have hexp : 1 - 2 * L.kVarthetaRate * W.CT * εs ≤ Real.exp (-(R * (t - S.tB l))) := by
      have := Real.add_one_le_exp (-(R * (t - S.tB l)))
      linarith
    have hA0 : 0 ≤ (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l := mul_nonneg hfl0 hs0
    calc (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l * (1 - 2 * L.kVarthetaRate * W.CT * εs)
        ≤ (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l * Real.exp (-(R * (t - S.tB l))) :=
          mul_le_mul_of_nonneg_left hexp hA0
      _ ≤ S.vartheta l (S.tB l) * Real.exp (-(R * (t - S.tB l))) :=
          mul_le_mul_of_nonneg_right hanchor (Real.exp_pos _).le
      _ ≤ S.vartheta l t := hϑ
  have hdom := hLD.kVarthetaFloor_dom
  have hKL := hLv.kVarthetaLand_pos
  have hKR := hLv.kVarthetaRate_pos
  have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; positivity
  have h1 : (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k l ≤
      (2 / 3 - (L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT) * εs) * S.sTilt P N1 k l :=
    mul_le_mul_of_nonneg_right (by nlinarith [hdom, hεs.le]) hs0
  have key : (2 / 3 - L.kVarthetaLand * εs) * S.sTilt P N1 k l *
      (1 - 2 * L.kVarthetaRate * W.CT * εs) -
      (2 / 3 - (L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT) * εs) * S.sTilt P N1 k l =
      S.sTilt P N1 k l * (2 * L.kVarthetaRate * W.CT * εs) *
        (1 / 3 + L.kVarthetaLand * εs) := by ring
  have h2 : 0 ≤ S.sTilt P N1 k l * (2 * L.kVarthetaRate * W.CT * εs) *
      (1 / 3 + L.kVarthetaLand * εs) := by
    positivity
  linarith [hlow, h1, h2, key]

/-- The angles of the newest layers in the protocol of record. On the stage window
`ϑ_m ≥ (2/3 - kVarthetaFloor εs) s_m`, in growth and blend of stage two `φ_1 = 0`, and during the
steer `|φ_{m-1}| ≤ (cLam H2 (1 + kPhiSteer εs) + 1 + kPhiSteer εs) ϖ_m`. -/
private theorem new_layer (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hLv : L.Valid) (hP : P.Admissible)
    (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs) (hse : SmallEnough W L P ε εs)
    (hsf : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {m : ℕ} (hm : 2 ≤ m)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      Readout.stageIndex (protocolData W.CS P N1 k) t = m - 1)
    (hG : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t' ∧
        GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hB : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hcl : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m) :
    (∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (2 / 3 - L.kVarthetaFloor * εs) * (Protocol.readout W P N1 k).sTilt P N1 k m ≤
        (Protocol.readout W P N1 k).vartheta m t) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tOne m),
      m = 2 → (Protocol.readout W P N1 k).phi (m - 1) t = 0) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
      |(Protocol.readout W P N1 k).phi (m - 1) t| ≤
        (P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) *
          (Protocol.readout W P N1 k).varpi P N1 k m) := by
  obtain ⟨hΓ, hΛ, _, _, _, hN1, _⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k)
      hse hsf m hm hH
  obtain ⟨htinA, hAOne, hOneB, -, -, -, -, hlenS⟩ := hiv
  obtain ⟨-, -, -, -, hr4, -, hfal⟩ := hroot
  have hclm := hcl _ hr4.1
  obtain ⟨hbootR, hblend, hsteer⟩ := hclm
  have h1tin : 1 ≤ (Protocol.readout W P N1 k).tIn m :=
    Skeleton.StageAux.HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hidx0 := hidx _ ⟨le_rfl, htinA.trans (hAOne.trans hOneB)⟩
  have hHR : hypH W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m :=
    Skeleton.StageAux.HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega)
      _ hidx0 h1tin hH
  have hbootS : BootB W P ε N1 k (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m) :=
    StageAnalysis.HoldTimelineStatement.bootB_of_family W P ε N1 k hm le_rfl hfal hbootR
  have hchart : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m - 1 → 0 < ((Protocol.readout W P N1 k).zeta i t) 1 := by
    intro t ht i hi1 him
    have h := ((hbootS.2 t ht).2.1 i hi1 (by omega)).2.2
    linarith [h]
  have hJR : ∀ t', (Protocol.readout W P N1 k).tIn m ≤ t' → t' ≤ (Protocol.readout W P N1 k).tB m →
      BootBJ W (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m t' := by
    intro t' h1 h2
    rw [StageAnalysis.HoldTimelineStatement.bootB_J_family]
    exact ⟨h1, h2, by linarith⟩
  have hctrlR :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).tIn m)
      ((Protocol.readout W P N1 k).tA m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).psidot t =
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).feedback P N1 k
          (m - 1) t := by
    intro t ht
    have htB : t < (Protocol.readout W P N1 k).tB m := lt_of_le_of_lt ht.2 (hAOne.trans hOneB)
    have hS := StageAnalysis.HoldTimelineStatement.growth_control W P N1 k hP hN1 hm hΓ hΛ.le
      (show (protocolData W.CS P N1 k).H0.tin ≤ t from by
        rw [Skeleton.StageAux.Bridge.protocolData_tin]; exact h1tin.trans ht.1)
      ht.2 (hidx t ⟨ht.1, htB⟩) (hchart t ⟨ht.1, htB.le⟩)
    rw [hfal.1 t ⟨ht.1, htB⟩, StageAnalysis.HoldTimelineStatement.feedback_agree W P N1 k hfal
        (by omega) (by omega) ⟨ht.1, htB.le⟩]
    exact hS
  obtain ⟨hGexact, hGbox⟩ := hG _ hr4.1 ((Protocol.readout W P N1 k).tA m)
  have hJA := hJR _ htinA.le (hAOne.trans hOneB).le
  have hBA := Skeleton.StageAux.HypHTransport.bootB_mono hbootR (hAOne.trans hOneB).le
  have hexact := (hGexact hm hJA hHR hBA hctrlR).2
  have hbox := (hGbox hm hJA hHR hBA hctrlR).1
  have hdrift :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).tIn m)
      ((Protocol.readout W P N1 k).tA m),
      0 ≤ (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k m -
          (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).vartheta m t ∧
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k m -
            (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).vartheta m t ≤
          L.kGrowthDrift * εs * (Protocol.familyReadout W P N1 k m
            ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k m :=
    fun t ht ↦ ⟨(hbox t ht).2.2.2.2.2.1, (hbox t ht).2.2.2.2.2.2.1⟩
  obtain ⟨-, hBdrift, -⟩ := hB _ hr4.1 ((Protocol.readout W P N1 k).tOne m)
  have hJ1 := hJR _ (htinA.trans hAOne).le hOneB.le
  have hB1 := Skeleton.StageAux.HypHTransport.bootB_mono hbootR hOneB.le
  have hscale : L.kBlendPrev * εs ≤ blendScale W := hse.blend_strict.le
  have henv : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
      |(Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).phi (m - 1) t| ≤
          blendScale W * (Protocol.readout W P N1 k).sTilt P N1 k m ∧
        |(Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Omega (m - 1) t| ≤
          blendScale W * (Protocol.readout W P N1 k).sigma (m - 1) := by
    intro t ht
    obtain ⟨hφ, hΩ, -⟩ := hblend t ht
    obtain ⟨hs0, -⟩ :=
      (sfacts_aux W L P ε εs N1 k (Protocol.readout W P N1 k) hsf m hH m hm le_rfl)
    have hσ0 : 0 ≤ (Protocol.readout W P N1 k).sigma (m - 1) :=
      (hH.1.sigma_pos (m - 1) (by omega)).le
    exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hscale hs0),
        hΩ.trans (mul_le_mul_of_nonneg_right hscale hσ0)⟩
  have hBd := hBdrift hm hJ1 hHR hB1 hAOne.le le_rfl henv
  have evth : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).vartheta m t =
        (Protocol.readout W P N1 k).vartheta m t := by
    intro t ht
    obtain ⟨-, hag⟩ := hfal.2 t ht
    obtain ⟨-, -, -, epm, -, -⟩ := hag m (by omega) le_rfl
    obtain ⟨-, -, -, epp, -, -⟩ := hag (m - 1) (by omega) (by omega)
    simp only [SkeletonReadout.vartheta, SkeletonReadout.tilt, show m ≠ 0 by omega,
      show m - 1 ≠ 0 by omega, ite_false, epm, epp]
  have ephi : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).phi (m - 1) t =
        (Protocol.readout W P N1 k).phi (m - 1) t := by
    intro t ht
    obtain ⟨-, hag⟩ := hfal.2 t ht
    exact (hag (m - 1) (by omega) (by omega)).2.2.2.1
  have hdr : (L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 4 := by
    have h := hse.vth_real
    have := hLv.kVarthetaFloor_pos
    have := hLv.kVarthetaHi_pos
    nlinarith
  have hs0m : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m :=
    (sfacts_aux W L P ε εs N1 k (Protocol.readout W P N1 k) hsf m hH m hm le_rfl).1
  have hKF := hLv.kVarthetaFloor_pos
  have hKB := hLv.kBlendDrift_pos
  have hKG := hLv.kGrowthDrift_pos
  have esT : (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k =
      (Protocol.readout W P N1 k).sTilt P N1 k := rfl
  have etA : (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).tA =
      (Protocol.readout W P N1 k).tA := rfl
  have etIn : (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).tIn =
      (Protocol.readout W P N1 k).tIn := rfl
  rw [etA] at hBd
  rw [etIn] at hdrift
  refine ⟨fun t ht ↦ ?_, fun t ht hm2 ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_or_gt t ((Protocol.readout W P N1 k).tA m) with htA | htA
    · have h := (hdrift t ⟨ht.1, htA⟩).2
      rw [evth t ht, esT] at h
      have : L.kGrowthDrift * εs ≤ 1 / 4 := by nlinarith
      nlinarith [h, hs0m, hKF, hεs.le, mul_nonneg (mul_nonneg hKF.le hεs.le) hs0m]
    rcases le_or_gt t ((Protocol.readout W P N1 k).tOne m) with ht1 | ht1
    · have hA := (hdrift _ ⟨htinA.le, le_rfl⟩).2
      have hb := (hBd t ⟨htA.le, ht1⟩).2.1
      rw [evth t ht, evth _ ⟨htinA.le, (hAOne.trans hOneB).le⟩, esT] at hb
      rw [evth _ ⟨htinA.le, (hAOne.trans hOneB).le⟩, esT] at hA
      have hb' := (abs_le.1 hb).1
      nlinarith [hA, hb', hdr, hs0m, hKF, hεs.le, mul_nonneg (mul_nonneg hKF.le hεs.le) hs0m]
    · have h := (hsteer t ⟨ht1.le, ht.2⟩).2.2.2.2.1.2.1
      rwa [evth t ht] at h
  · rcases le_or_gt t ((Protocol.readout W P N1 k).tA m) with htA | htA
    · have h := (hexact t ⟨ht.1, htA⟩).2.1
      rwa [ephi t ⟨ht.1, ht.2.trans hOneB.le⟩] at h
    · have h := ((hblend t ⟨htA.le, ht.2⟩).2.2 hm2).1
      rwa [ephi t ⟨ht.1, ht.2.trans hOneB.le⟩] at h
  · have h := (hsteer t ht).2.2.2.1
    rwa [ephi t ⟨(htinA.trans hAOne).le.trans ht.1, ht.2⟩] at h

/-- The tilt between layers `i ≤ j` is the sum of the relative tilts `ϑ_l` for `i < l ≤ j`. -/
private theorem thetaPair_sum (S : SkeletonReadout) {i j : ℕ} (hij : i ≤ j) (t : ℝ) :
    ∑ l ∈ Finset.Ioc i j, S.vartheta l t = S.thetaPair i j t := by
  induction hij with
  | refl => simp [SkeletonReadout.thetaPair]
  | step hle ih =>
    rename_i j
    have hle' : i ≤ j := hle
    rw [Finset.sum_Ioc_succ_top hle', ih]
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.vartheta, Nat.add_sub_cancel]
    ring

/-- Bounds on a pair tilt from bands on the relative tilts. If `fl s_l ≤ ϑ_l ≤ (1 + Khi εs) s_l` for
`i < l ≤ j` and the tail `Σ_{i+1 < l ≤ j} s_l` is at most `εs s_{i+1}` with `εs ≤ ε`, then the tilt
between `i` and `j` lies in `[fl s_{i+1}, (1 + Khi εs)(1 + ε) s_{i+1}]`. -/
private theorem pair_window (S : SkeletonReadout) {s : ℕ → ℝ} {Khi εs ε fl : ℝ}
    {i j : ℕ} {t : ℝ} (hij : i < j)
    (hs : ∀ l, i < l → l ≤ j → 0 ≤ s l) (hfl : 0 ≤ fl) (hKhi : 0 ≤ 1 + Khi * εs) (hεsε : εs ≤ ε)
    (hup : ∀ l, i < l → l ≤ j → S.vartheta l t ≤ (1 + Khi * εs) * s l)
    (hlo : ∀ l, i < l → l ≤ j → fl * s l ≤ S.vartheta l t)
    (htail : ∑ l ∈ Finset.Ioc (i + 1) j, s l ≤ εs * s (i + 1)) :
    fl * s (i + 1) ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤
      (1 + Khi * εs) * (1 + ε) * s (i + 1) := by
  have hsplit : S.thetaPair i j t =
      S.vartheta (i + 1) t + ∑ l ∈ Finset.Ioc (i + 1) j, S.vartheta l t := by
    rw [← thetaPair_sum S hij.le t,
      ← Finset.sum_Ioc_consecutive _ (Nat.le_succ i) (Nat.succ_le_of_lt hij),
      Nat.Ioc_succ_singleton, Finset.sum_singleton]
  have hrest_nonneg : 0 ≤ ∑ l ∈ Finset.Ioc (i + 1) j, S.vartheta l t :=
    Finset.sum_nonneg fun l hl ↦ by
      obtain ⟨hl1, hl2⟩ := Finset.mem_Ioc.1 hl
      exact (mul_nonneg hfl (hs l (by omega) hl2)).trans (hlo l (by omega) hl2)
  have hrest_le : ∑ l ∈ Finset.Ioc (i + 1) j, S.vartheta l t ≤
      (1 + Khi * εs) * (εs * s (i + 1)) := by
    calc ∑ l ∈ Finset.Ioc (i + 1) j, S.vartheta l t
        ≤ ∑ l ∈ Finset.Ioc (i + 1) j, (1 + Khi * εs) * s l :=
          Finset.sum_le_sum fun l hl ↦ by grind
      _ = (1 + Khi * εs) * ∑ l ∈ Finset.Ioc (i + 1) j, s l := by rw [Finset.mul_sum]
      _ ≤ (1 + Khi * εs) * (εs * s (i + 1)) := mul_le_mul_of_nonneg_left htail hKhi
  have hs1 : 0 ≤ s (i + 1) := hs (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_of_lt hij)
  rw [hsplit]
  constructor
  · linarith [hlo (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_of_lt hij)]
  · have h1 := hup (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_of_lt hij)
    have h2 : (1 + Khi * εs) * (εs * s (i + 1)) ≤ (1 + Khi * εs) * (ε * s (i + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεsε hs1) hKhi
    nlinarith [h1, h2, hrest_le]

/-- Step H (v) for a readout at stage `m` from the bands of the relative tilts, the tails of the
schedule, `ϑ_1 = s_*`, `|φ_1| ≤ kPsi εs s_*`, `φ_1 = 0` in growth and blend of stage two, and
`|ψ̇| ≤ Cψ`, given `1 + kVarthetaHi εs ≤ kTheta0`. -/
private theorem core (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (hεs : 0 ≤ εs) (hεsε : εs ≤ ε) (hsStar : 0 ≤ P.sStar)
    (hKhi : 0 ≤ 1 + L.kVarthetaHi * εs) (hfl : 0 ≤ 2 / 3 - L.kVarthetaFloor * εs)
    (hK0 : 1 + L.kVarthetaHi * εs ≤ L.kTheta0)
    (hs : ∀ l : ℕ, 2 ≤ l → l ≤ m → 0 ≤ S.sTilt P N1 k l)
    (htail : ∀ j n : ℕ, 1 ≤ j → j ≤ n → n ≤ m →
      ∑ l ∈ Finset.Ioc j n, S.sTilt P N1 k l ≤ εs * S.sTilt P N1 k j)
    (hup : ∀ l : ℕ, 2 ≤ l → l ≤ m → ∀ t ∈ S.Wwin m,
      S.vartheta l t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k l)
    (hlo : ∀ l : ℕ, 2 ≤ l → l ≤ m → ∀ t ∈ S.Wwin m,
      (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k l ≤ S.vartheta l t)
    (hone : ∀ t ∈ S.Wwin m, S.vartheta 1 t = P.sStar)
    (hphi : ∀ t ∈ S.Wwin m, |S.phi 1 t| ≤ L.kPsi * εs * P.sStar)
    (hOneB : S.tOne m ≤ S.tB m)
    (hexact : m = 2 → ∀ t ∈ Icc (S.tIn 2) (S.tOne 2), S.phi 1 t = 0)
    (hpsidot : ∀ t ∈ Ico (S.tIn m) (S.tB m), |S.psidot t| ≤ P.Cpsi) :
    HoldAngles L P ε εs N1 k S m := by
  have hs1 : S.sTilt P N1 k 1 = P.sStar := by rfl
  refine ⟨fun i j hi hij hjm t ht ↦ ?_, fun j hj hjm t ht ↦ ?_, fun t ht ↦
      ?_, fun hm2 t ht ↦ ?_, hpsidot⟩
  · exact pair_window S hij (fun l hl hlj ↦ hs l (by omega) (hlj.trans hjm)) hfl hKhi
      hεsε (fun l hl hlj ↦ hup l (by omega) (hlj.trans hjm) t ht)
      (fun l hl hlj ↦ hlo l (by omega) (hlj.trans hjm) t ht)
      (htail (i + 1) j (by omega) (Nat.succ_le_of_lt hij) hjm)
  · have hsplit : S.thetaPair 0 j t = S.vartheta 1 t + ∑ l ∈ Finset.Ioc 1 j, S.vartheta l t := by
      rw [← thetaPair_sum S (Nat.zero_le j) t,
        ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hj, Nat.Ioc_succ_singleton,
          Finset.sum_singleton]
    have hrest_nonneg : 0 ≤ ∑ l ∈ Finset.Ioc 1 j, S.vartheta l t :=
      Finset.sum_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := Finset.mem_Ioc.1 hl
        exact (mul_nonneg hfl (hs l (by omega) (hl2.trans hjm))).trans
            (hlo l (by omega) (hl2.trans hjm) t ht)
    have hrest_le : ∑ l ∈ Finset.Ioc 1 j, S.vartheta l t ≤
        (1 + L.kVarthetaHi * εs) * (εs * P.sStar) := by
      calc ∑ l ∈ Finset.Ioc 1 j, S.vartheta l t
          ≤ ∑ l ∈ Finset.Ioc 1 j, (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k l :=
            Finset.sum_le_sum fun l hl ↦ by grind
        _ = (1 + L.kVarthetaHi * εs) * ∑ l ∈ Finset.Ioc 1 j, S.sTilt P N1 k l := by
          rw [Finset.mul_sum]
        _ ≤ (1 + L.kVarthetaHi * εs) * (εs * P.sStar) := by
            refine mul_le_mul_of_nonneg_left ?_ hKhi
            rw [← hs1]
            exact htail 1 j le_rfl hj hjm
    rw [hsplit, hone t ht]
    constructor
    · linarith
    · have : (1 + L.kVarthetaHi * εs) * (εs * P.sStar) ≤ L.kTheta0 * (εs * P.sStar) :=
        mul_le_mul_of_nonneg_right hK0 (mul_nonneg hεs hsStar)
      nlinarith [hrest_le, this]
  · have h1 := hone t ht
    rw [Skeleton.StageAux.Bridge.vartheta_one] at h1
    have h2 := abs_le.1 (hphi t ht)
    constructor <;> nlinarith [h1, h2.1, h2.2]
  · subst hm2
    have ht' : t ∈ S.Wwin 2 := ⟨ht.1, ht.2.trans hOneB⟩
    have h1 := hone t ht'
    rw [Skeleton.StageAux.Bridge.vartheta_one, hexact rfl t ht] at h1
    linarith

end HoldAnglesStatement

open Protocol in
/-- Step H (v) holds at every later stage under the standing hypotheses, (H), the stage index facts,
the family facts, the landing conclusions, Step H (ii) and the ceiling `|ψ̇| ≤ Cψ`. -/
theorem HoldAnglesStatement.proof : HoldAnglesStatement := by
  intro W L P ε εs N1 k hW hLv hLD hP hPC hε hεle hεs hse _ hsf m hm hND _hHpast _hNDpast hH
      hidx hidxB hG hHit
    hBst hSst h413 h414 h414m h414s hcl hroot hsm hland hwit hclk hii hpc
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhalf : εs ≤ 1 / 2 := hse.epss_le_half
  have hiv := StageAnalysis.HoldTimelineStatement.main W L P ε εs N1 k hW hLv hLD hP hse hsf m hm
      hND hH hidx hHit
    hcl hroot
  obtain ⟨hfloor_m, hexact2, hsteer_phi⟩ :=
    StageAnalysis.HoldAnglesStatement.new_layer W L P ε εs N1 k hLv hP
    hε4 hεs hse hsf hm hH hidx hG hBst hcl hroot hiv
  obtain ⟨htinA, hAOne, hOneB, -, -, -, -, hlenS⟩ := hiv
  obtain ⟨-, -, -, hvth, -⟩ := hland
  have hsf3 := StageAnalysis.HoldAnglesStatement.sfacts_aux W L P ε εs N1 k
      (Protocol.readout W P N1 k) hsf m hH
  have hfl : 0 ≤ 2 / 3 - L.kVarthetaFloor * εs := by
    have h := hse.vartheta_window.1
    have := hW.cvth_pos
    have : L.kVarthetaFloor * εs ≤ max L.kVarthetaFloor L.kVarthetaLand * εs :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le
    linarith
  have hKhi : 0 ≤ 1 + L.kVarthetaHi * εs := by
    have := hLv.kVarthetaHi_pos
    positivity
  have hK0 : 1 + L.kVarthetaHi * εs ≤ L.kTheta0 := by
    have h := hLD.kTheta0_dom2
    have := hLv.kVarthetaHi_pos
    nlinarith
  refine StageAnalysis.HoldAnglesStatement.core L P ε εs N1 k (Protocol.readout W P N1 k) m hεs.le
      hse.epss_le_eps
    hP.sStar_pos.le hKhi hfl hK0 (fun l hl hlm ↦ (hsf3 l hl hlm).1)
    (StageAnalysis.HoldAnglesStatement.tail_aux W L P ε εs N1 k
      (Protocol.readout W P N1 k) hsf m hH)
    (fun l hl hlm t ht ↦ ?_) (fun l hl hlm t ht ↦ ?_) hii.2.2.2.2 (fun t ht ↦ ?_) hOneB.le
      (fun hm2 t ht ↦ ?_) hpc
  · rcases Nat.lt_or_ge l m with hlt | hge
    · exact (hii.2.2.1 l hl (by omega)).1 t ht
    · have hl' : l = m := le_antisymm hlm hge
      subst hl'
      exact (hvth.2.2 t ht).2.1
  · rcases Nat.lt_or_ge l m with hlt | hge
    · exact StageAnalysis.HoldAnglesStatement.old_floor W L P ε εs N1 k (Protocol.readout W P N1 k)
          m hW hLv hLD hse
        hεs hH hii (fun l hl hlm ↦ ⟨(hsf3 l hl hlm).1, (hsf3 l hl hlm).2.1⟩) hlenS hl (by omega) ht
    · have hl' : l = m := le_antisymm hlm hge
      subst hl'
      exact hfloor_m t ht
  · rcases Nat.lt_or_ge 2 m with h3 | h2
    · have hφ := ((hii.1 1 le_rfl (by omega)).1 t ht).2
      obtain ⟨-, -, h2C, -⟩ := hsf3 2 le_rfl (by omega)
      have hKψ := hLD.kPsi_dom
      have hs0 := hP.sStar_pos
      calc |(Protocol.readout W P N1 k).phi 1 t| ≤
            3 * W.Cvth * (Protocol.readout W P N1 k).sTilt P N1 k (1 + 1) := hφ
        _ ≤ 3 / 2 * (εs * P.sStar) := by nlinarith [h2C]
        _ ≤ L.kPsi * εs * P.sStar := by nlinarith [hKψ, mul_nonneg hεs.le hs0.le]
    · have hm2 : m = 2 := by omega
      subst hm2
      have hs0 := hP.sStar_pos
      have hKψ := hLD.kPsi_dom2
      have hH2 : 0 ≤ P.H2 := zero_le_one.trans hP.one_le_H2
      have hKψ0 : 0 ≤ L.kPsi * εs * P.sStar := by
        have h1 := hLv.kBlendPrev_pos; have h2 := hLv.kPhiSteer_pos; have h3 := hP.cLam_pos
        have h4 : 0 ≤ (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2) / 2 := by positivity
        have : 0 ≤ L.kPsi := by linarith
        positivity
      rcases le_or_gt t ((Protocol.readout W P N1 k).tOne 2) with ht1 | ht1
      · rw [show (1 : ℕ) = 2 - 1 from rfl, hexact2 t ⟨ht.1, ht1⟩ rfl, abs_zero]
        exact hKψ0
      · have hφ := hsteer_phi t ⟨ht1.le, ht.2⟩
        obtain ⟨-, -, -, hC, hϖeq⟩ := hsf3 2 le_rfl le_rfl
        have hCphi : 2 ≤ W.Cphi + 2 * W.Cvth := by
          have := hPC.Cphi_gt; have := hW.Cvth_gt; have := hP.cLam_pos; have := hP.one_le_H2
          nlinarith
        have hϖ0 : 0 ≤ (Protocol.readout W P N1 k).varpi P N1 k 2 := by
          obtain ⟨-, -, hL, -⟩ := StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k
            (Protocol.readout W P N1 k) hse hsf 2 le_rfl hH
          rw [hϖeq]
          exact mul_nonneg hL.le (hsf3 2 le_rfl le_rfl).1
        have hϖ : (Protocol.readout W P N1 k).varpi P N1 k 2 ≤ εs * P.sStar / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hC, hϖ0]
        have hfac0 : 0 ≤ P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs := by
          have := hLv.kPhiSteer_pos; have := hP.cLam_pos
          positivity
        have hfac : P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs ≤
            (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2) := by
          have hKPS := hLv.kPhiSteer_pos; have hcL := hP.cLam_pos
          have hprod : 0 ≤ P.cLam * P.H2 * L.kPhiSteer := by positivity
          nlinarith [hhalf, hprod, hKPS]
        rw [show (1 : ℕ) = 2 - 1 from rfl]
        calc |(Protocol.readout W P N1 k).phi (2 - 1) t|
            ≤ (P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) *
                (Protocol.readout W P N1 k).varpi P N1 k 2 := hφ
          _ ≤ (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2) * (εs * P.sStar / 2) :=
              mul_le_mul hfac hϖ hϖ0 (hfac0.trans hfac)
          _ ≤ L.kPsi * εs * P.sStar := by
              have := hLv.kBlendPrev_pos
              nlinarith [hKψ, mul_nonneg hεs.le hs0.le]
  · subst hm2
    rw [show (1 : ℕ) = 2 - 1 from rfl]
    exact hexact2 t ht rfl

end StageAnalysis

end AffineCore
