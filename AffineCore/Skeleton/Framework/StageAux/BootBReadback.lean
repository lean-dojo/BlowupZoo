/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2

public import AffineCore.Skeleton.Framework.StageAux.BootBReadback.SteerBlend

/-!
# The bootstrap boxes of Lemma S read back from the recovered stage boxes

Lemma S states its bootstrap in the readout: `StageAnalysis.BootB` asks that on `[tIn m, t']` the
newest two layers satisfy the wide box `BootBB1` and the older layers the box `BootBB2`. The growth
bands of the older layers (`growth_OmOld`, `growth_aOld`, `growth_vthOld`), the membership of the
specs in `growthList` and `growth_top_of_recovered`, `growth_old_of_recovered` give `growth_boot` on
the growth window. The `ctx_*` lemmas unpack the standing assumptions `GenStanding` into the
schedule facts, `bootB_glue` joins the three phases, and `bootB_of_parts` and `bootB_of_recovered`
give `BootB` for leaf data in standing. The readout identities and the steer and blend boxes are in
`AffineCore.Skeleton.Framework.StageAux.BootBReadback.SteerBlend`.
-/

public section

noncomputable section
open Set
namespace AffineCore.Skeleton.StageAux.BootBReadback
section Growth
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
open AffineCore.Skeleton.StageAux.BoxesGrowth AffineCore.StageAnalysis

/-- Growth, old vorticities: the band `[cW σ, CW σ]` fits in the `BootBB2` band
`[cW σ / 2, 2 CW σ]`. -/
private theorem growth_OmOld {W : StageWindows} (hW : W.Valid) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 / 2 * W.cW * σ ≤ W.cW * σ ∧ W.CW * σ ≤ 2 * W.CW * σ := by
  constructor <;> nlinarith [hW.cW_pos, ScheduleAuxS2.CW_pos hW]

/-- Growth, old gradient ratios: the band `1 ± kAmpHold εs` fits in `1 ± 2 ε`. -/
private theorem growth_aOld {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hε : 0 ≤ ε) (hsmall : SmallEnough W L P ε εs) :
    1 - 2 * ε ≤ 1 - L.kAmpHold * εs ∧ 1 + L.kAmpHold * εs ≤ 1 + 2 * ε := by
  have := hsmall.ampHold_eps
  constructor <;> linarith

/-- Growth, old relative tilts: the band `[cvth s, Cvth s]` fits in `[cvth s / 2, 2 Cvth s]`. -/
private theorem growth_vthOld {W : StageWindows} (hW : W.Valid) {s : ℝ} (hs : 0 ≤ s) :
    1 / 2 * W.cvth * s ≤ W.cvth * s ∧ W.Cvth * s ≤ 2 * W.Cvth * s := by
  constructor <;> nlinarith [hW.cvth_pos, Cvth_pos hW]

/-- Growth, previous gradient ratio: the band `1 ± growthAPrevTol` fits in `1 ± 2 ε`. -/
private theorem growth_aPrev {W : StageWindows} {L : StageLetters} {ε εs : ℝ}
    (hL : L.Valid) (hε : 0 ≤ ε) (hεs : 0 ≤ εs) (hCT : 0 ≤ W.CT)
    (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    1 - 2 * ε ≤ 1 - BoxesGeneric.growthAPrevTol L εs ∧
      1 + BoxesGeneric.growthAPrevTol L εs ≤ 1 + 2 * ε := by
  have h := blendAPrevTol_le hL hεs hCT hEpsA hLad
  unfold BoxesGeneric.blendAPrevTol at h
  have h0 : 0 ≤ L.kARate * W.CT * εs := mul_nonneg (mul_nonneg hL.kARate_pos.le hCT) hεs
  constructor <;> linarith

/-- The previous covector length stays at least `1/2` after a `ρ` increase of at most
`kRhoIncr εs c` with `c ∈ [0, 1]`, starting from `1 - kZetaLen εs`. -/
private theorem prev_len_ge_half {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hε8 : ε ≤ 1 / 8) (hsmall : SmallEnough W L P ε εs)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-(L.kRhoIncr * εs * c)) := by
  have ha := hsmall.zetaLen_eps
  have hb := hsmall.rhoIncr_eps
  have h1 := Real.one_sub_le_exp_neg (L.kRhoIncr * εs * c)
  have hbc : L.kRhoIncr * εs * c ≤ 1 / 8 := by nlinarith
  calc (1 : ℝ) / 2 ≤ (1 - L.kZetaLen * εs) * (1 - L.kRhoIncr * εs * c) := by nlinarith
    _ ≤ (1 - L.kZetaLen * εs) * Real.exp (-(L.kRhoIncr * εs * c)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)

/-- `specPhiPrev` belongs to `growthList`. -/
theorem specPhiPrev_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiPrev c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specPhiTop` belongs to `growthList`. -/
private theorem specPhiTop_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiTop c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specVthTop` belongs to `growthList`. -/
theorem specVthTop_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specVthTop c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specOmPrev` belongs to `growthList`. -/
theorem specOmPrev_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specOmPrev c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specChi` belongs to `growthList`. -/
theorem specChi_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specChi c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specAPrev` belongs to `growthList`. -/
theorem specAPrev_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specAPrev c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specRhoDrift` belongs to `growthList`. -/
private theorem specRhoDrift_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specRhoDrift c pd j ∈ growthList c pd j := by
  rw [growthList_literal]; simp

/-- `specOmOld i` belongs to `growthList` for `i < j - 1`. -/
theorem specOmOld_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) {i : ℕ} (hi : i < j - 1) :
    specOmOld c pd j i ∈ growthList c pd j := by
  rw [growthList_literal]
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl (Or.inl ⟨i, hi, rfl⟩))

/-- `specAOld i` belongs to `growthList` for `i < j - 1`. -/
theorem specAOld_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) {i : ℕ} (hi : i < j - 1) :
    specAOld c pd j i ∈ growthList c pd j := by
  rw [growthList_literal]
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl (Or.inr ⟨i, hi, rfl⟩))

/-- `specVthOld i` belongs to `growthList` for `i < j`. -/
private theorem specVthOld_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    {i : ℕ} (hi : i < j) :
    specVthOld c pd j i ∈ growthList c pd j := by
  rw [growthList_literal]
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- On the growth window, the recovered growth boxes give the recovered bands of the top two layers
along the family trajectory: both tilts, the relative tilt, the previous vorticity, the top covector
length and the previous gradient ratio. -/
private theorem growth_top_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) {j : ℕ} (hj : 1 ≤ j) (l : ℝ)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) j)
          (growthC cG (Protocol.protocolData W.CS P N1 k) j)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (htB : (setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) j) :
    ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (-(cG.box.phiPrevR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi) ≤
          (Protocol.familyReadout W P N1 k (j + 1) l).phi j t ∧
        (Protocol.familyReadout W P N1 k (j + 1) l).phi j t ≤
          cG.box.phiPrevR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi) ∧
      (-(cG.box.phiTopR1 * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
            cG.box.phiTopR2 *
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j)) ≤
          (Protocol.familyReadout W P N1 k (j + 1) l).phi (j + 1) t ∧
        (Protocol.familyReadout W P N1 k (j + 1) l).phi (j + 1) t ≤
          cG.box.phiTopR1 * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
            cG.box.phiTopR2 *
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j)) ∧
      (cG.box.vthTopLoR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
          (Fin.last j) ≤
          (Protocol.familyReadout W P N1 k (j + 1) l).vartheta (j + 1) t ∧
        (Protocol.familyReadout W P N1 k (j + 1) l).vartheta (j + 1) t ≤
          cG.box.vthTopHiR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
              (Fin.last j)) ∧
      (-(cG.box.OmPrevLoR *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
                (BoxesGrowth.prevIdx j)) ≤
          (Protocol.familyReadout W P N1 k (j + 1) l).Omega j t ∧
        (Protocol.familyReadout W P N1 k (j + 1) l).Omega j t ≤
          cG.box.OmPrevHiR *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
                (BoxesGrowth.prevIdx j)) ∧
      (cG.box.chiLoR ≤ ‖(Protocol.familyReadout W P N1 k (j + 1) l).zeta (j + 1) t‖ ∧
        ‖(Protocol.familyReadout W P N1 k (j + 1) l).zeta (j + 1) t‖ ≤ cG.box.chiHiR) ∧
      (1 - cG.box.aPrevR ≤
          ampRatio (setupAt (Protocol.protocolData W.CS P N1 k) j).P
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
            ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (BoxesGrowth.prevIdx j) ∧
        ampRatio (setupAt (Protocol.protocolData W.CS P N1 k) j).P
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
            ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (BoxesGrowth.prevIdx j) ≤ 1 + cG.box.aPrevR) := by
  set pd := Protocol.protocolData W.CS P N1 k
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  intro t ht
  have hw : Readout.tIn pd (j' + 1) ≤ t ∧ t ≤ Readout.tB pd (j' + 1) := ⟨ht.1, ht.2.trans htB⟩
  have hstate : (setupAt pd (j' + 1)).family pd.pr pd.th l t =
      (setupAt pd (j' + 1)).virtualGrowth pd.pr pd.th t := hfam ht
  have hR0 := hrec t ht
  rw [← hstate] at hR0
  have hR := (Boxes.ofList_inRecovered _ _ _).1 hR0
  have h0 := hR.2 _ (specPhiPrev_mem cG pd (j' + 1))
  have h1 := hR.2 _ (specPhiTop_mem cG pd (j' + 1))
  have h2 := hR.2 _ (specVthTop_mem cG pd (j' + 1))
  have h3 := hR.2 _ (specOmPrev_mem cG pd (j' + 1))
  have h4 := hR.2 _ (specChi_mem cG pd (j' + 1))
  have h6 := hR.2 _ (specAPrev_mem cG pd (j' + 1))
  simp only [specPhiPrev, boxPhiPrev, specPhiTop, boxPhiTop, specVthTop, boxVarthetaTop,
    specOmPrev, boxOmegaPrev, specChi, boxZetaLenTop, specAPrev, boxAratioPrev] at h0 h1 h2 h3 h4 h6
  have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last (j' + 1))
  have hφt := Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last (j' + 1))
  have hφp := Bridge.familyReadout_phi_eq W P N1 k l hw (BoxesGrowth.prevIdx (j' + 1))
  have hΩp := Bridge.familyReadout_Omega_eq W P N1 k l hw (BoxesGrowth.prevIdx (j' + 1))
  rw [Fin.val_last] at hz hφt
  have hprev : (BoxesGrowth.prevIdx (j' + 1)).val + 1 = j' + 1 := by rfl
  rw [hprev] at hφp hΩp
  have eφt : (Protocol.familyReadout W P N1 k (j' + 1 + 1) l).phi (j' + 1 + 1) t =
      tiltChart (setupAt pd (j' + 1)).P ((setupAt pd (j' + 1)).family pd.pr pd.th l t)
        (Fin.last (j' + 1)) := hφt
  have eφp : (Protocol.familyReadout W P N1 k (j' + 1 + 1) l).phi (j' + 1) t =
      tiltChart (setupAt pd (j' + 1)).P ((setupAt pd (j' + 1)).family pd.pr pd.th l t)
        (BoxesGrowth.prevIdx (j' + 1)) := hφp
  have eΩp : (Protocol.familyReadout W P N1 k (j' + 1 + 1) l).Omega (j' + 1) t =
      ((setupAt pd (j' + 1)).family pd.pr pd.th l t).Omega (BoxesGrowth.prevIdx (j' + 1)) := hΩp
  have ez : (Protocol.familyReadout W P N1 k (j' + 1 + 1) l).zeta (j' + 1 + 1) t =
      Readings.zeta (setupAt pd (j' + 1)).P ((setupAt pd (j' + 1)).family pd.pr pd.th l t)
        (Fin.last (j' + 1)) := hz
  have evt : (Protocol.familyReadout W P N1 k (j' + 1 + 1) l).vartheta (j' + 1 + 1) t =
      relTilt (setupAt pd (j' + 1)).P ((setupAt pd (j' + 1)).family pd.pr pd.th l t)
        (Fin.last (j' + 1)) := by
    rw [Bridge.vartheta_succ_succ, eφt, eφp]
    unfold relTilt
    rw [dite_eq_right (by rw [Fin.val_last]; omega)]
    congr 2
  rw [eφt, eφp, eΩp, ez, evt]
  exact ⟨h0, h1, h2, h3, h4, h6⟩

/-- On the growth window, the recovered growth boxes give the recovered bands of the older layers
along the family trajectory: vorticities, gradient ratios and relative tilts. -/
private theorem growth_old_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) {j : ℕ} (hj : 1 ≤ j) (l : ℝ)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) j)
          (growthC cG (Protocol.protocolData W.CS P N1 k) j)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (htB : (setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) j) :
    ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (∀ i : ℕ, i < j - 1 →
        cG.box.OmOldLoR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
            (layerIdx j i) ≤
            (Protocol.familyReadout W P N1 k (j + 1) l).Omega (i + 1) t ∧
          (Protocol.familyReadout W P N1 k (j + 1) l).Omega (i + 1) t ≤
            cG.box.OmOldHiR *
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig (layerIdx j i)) ∧
      (∀ i : ℕ, i < j - 1 →
        1 - cG.box.aOldR ≤
            ampRatio (setupAt (Protocol.protocolData W.CS P N1 k) j).P
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
              ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
              (layerIdx j i) ∧
          ampRatio (setupAt (Protocol.protocolData W.CS P N1 k) j).P
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig
              ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
              (layerIdx j i) ≤ 1 + cG.box.aOldR) ∧
      (∀ i : ℕ, i < j →
        cG.box.vthOldLoR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
            (layerIdx j i) ≤
            relTilt (setupAt (Protocol.protocolData W.CS P N1 k) j).P
              ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
              (layerIdx j i) ∧
          relTilt (setupAt (Protocol.protocolData W.CS P N1 k) j).P
              ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
              (layerIdx j i) ≤
            cG.box.vthOldHiR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
                (layerIdx j i)) := by
  set pd := Protocol.protocolData W.CS P N1 k
  intro t ht
  have hw : Readout.tIn pd j ≤ t ∧ t ≤ Readout.tB pd j := ⟨ht.1, ht.2.trans htB⟩
  have hstate : (setupAt pd j).family pd.pr pd.th l t =
      (setupAt pd j).virtualGrowth pd.pr pd.th t :=
    hfam ht
  have hR0 := hrec t ht
  rw [← hstate] at hR0
  have hR := (Boxes.ofList_inRecovered _ _ _).1 hR0
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hR.2 _ (specOmOld_mem cG pd j hi)
    simp only [specOmOld, boxOmegaOld] at h
    have hΩ := Bridge.familyReadout_Omega_eq W P N1 k l hw (layerIdx j i)
    rw [layerIdx_val (show i ≤ j by omega)] at hΩ
    have eΩ : (Protocol.familyReadout W P N1 k (j + 1) l).Omega (i + 1) t =
        ((setupAt pd j).family pd.pr pd.th l t).Omega (layerIdx j i) := hΩ
    rw [eΩ]
    exact h
  · have h := hR.2 _ (specAOld_mem cG pd j hi)
    simp only [specAOld, boxAratioOld] at h
    exact h
  · have h := hR.2 _ (specVthOld_mem cG pd j hi)
    simp only [specVthOld, boxVarthetaAll] at h
    exact h

/-- On the growth window, the recovered growth boxes put every readout covector `ζ_{i+1}` of the
family in `[lenLoC, lenHiC]` with vertical component at least `1/8`. -/
private theorem growth_confine_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (cG : GrowthBoxConsts) {j : ℕ} (l : ℝ)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) j)
          (growthC cG (Protocol.protocolData W.CS P N1 k) j)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (htB : (setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) j) :
    ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ∀ i : Fin (j + 1),
        cG.box.lenLoC ≤ ‖(Protocol.familyReadout W P N1 k (j + 1) l).zeta (i.val + 1) t‖ ∧
          ‖(Protocol.familyReadout W P N1 k (j + 1) l).zeta (i.val + 1) t‖ ≤ cG.box.lenHiC ∧
          (1 / 8 : ℝ) ≤ ((Protocol.familyReadout W P N1 k (j + 1) l).zeta (i.val + 1) t) 1 := by
  set pd := Protocol.protocolData W.CS P N1 k
  intro t ht i
  have hw : Readout.tIn pd j ≤ t ∧ t ≤ Readout.tB pd j := ⟨ht.1, ht.2.trans htB⟩
  have hstate : (setupAt pd j).family pd.pr pd.th l t =
      (setupAt pd j).virtualGrowth pd.pr pd.th t :=
    hfam ht
  have hR0 := hrec t ht
  rw [← hstate] at hR0
  have hC := ((Boxes.ofList_inRecovered _ _ _).1 hR0).1
  obtain ⟨-, hall⟩ := hC
  obtain ⟨hdet, -, hlo, hhi, ⟨hz2, -⟩, -⟩ := hall i
  have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw i
  have ez : (Protocol.familyReadout W P N1 k (j + 1) l).zeta (i.val + 1) t =
      Mat2.cotrans (((setupAt pd j).family pd.pr pd.th l t).M i) ((setupAt pd j).P.p i) := hz
  rw [ez, cotrans_eq_adjT hdet]
  exact ⟨hlo, hhi, hz2⟩

/-- On the growth window, the recovered growth boxes bound the drift of `ρ` of the previous layer
from its planted value by `rhoDrift*R` times its tilt. -/
private theorem growth_rhoDrift_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (cG : GrowthBoxConsts) {j : ℕ} (l : ℝ)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) j)
          (growthC cG (Protocol.protocolData W.CS P N1 k) j)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))) :
    ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      cG.box.rhoDriftLoR *
          (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (BoxesGrowth.prevIdx j) ≤
        Readings.rho (setupAt (Protocol.protocolData W.CS P N1 k) j).P
            ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (BoxesGrowth.prevIdx j) -
          (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).rho0 ∧
      Readings.rho (setupAt (Protocol.protocolData W.CS P N1 k) j).P
            ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (BoxesGrowth.prevIdx j) -
          (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).rho0 ≤
        cG.box.rhoDriftHiR *
          (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
              (BoxesGrowth.prevIdx j) := by
  set pd := Protocol.protocolData W.CS P N1 k
  intro t ht
  have hstate : (setupAt pd j).family pd.pr pd.th l t =
      (setupAt pd j).virtualGrowth pd.pr pd.th t :=
    hfam ht
  have hR0 := hrec t ht
  rw [← hstate] at hR0
  have h := ((Boxes.ofList_inRecovered _ _ _).1 hR0).2 _ (specRhoDrift_mem cG pd j)
  simp only [specRhoDrift, boxRhoDriftPrev] at h
  exact h

/-- The frozen `rho0` of `Frozen.ofStage` is `ρ` of the previous layer at the planted state. -/
theorem frozen_rho0_eq (cap : CapConsts) (pd : ProtocolData) (J : ℕ) :
    (Frozen.ofStage cap pd J).rho0 =
      Readings.rho (setupAt pd J).P (setupAt pd J).x0 (BoxesGrowth.prevIdx J) := by rfl

/-- On the window of protocol stage `J`, the readout relative tilt of layer `i + 1` equals
`BoxesGrowth.relTilt` of layer `i` along the family trajectory. -/
theorem familyReadout_vartheta_eq_relTilt (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (l : ℝ) {J : ℕ} {t : ℝ}
    (hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) J ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) J) (i : Fin (J + 1)) :
    (Protocol.familyReadout W P N1 k (J + 1) l).vartheta (i.val + 1) t =
      relTilt (setupAt (Protocol.protocolData W.CS P N1 k) J).P
        ((setupAt (Protocol.protocolData W.CS P N1 k) J).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  set pd := Protocol.protocolData W.CS P N1 k
  obtain ⟨iv, hi⟩ := i
  unfold relTilt
  rcases iv with _ | i'
  · rw [dite_eq_left rfl, Bridge.vartheta_one, Bridge.familyReadout_psi_eq W P N1 k l hw]
    have hφ := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨0, hi⟩
    rw [hφ]
    rfl
  · rw [dite_eq_right (Nat.succ_ne_zero i'), show i' + 1 + 1 = i' + 2 from rfl,
        Bridge.vartheta_succ_succ]
    have hφ1 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨i' + 1, hi⟩
    have hφ0 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨i', by omega⟩
    rw [show i' + 2 = (i' + 1) + 1 from rfl, hφ1, hφ0]
    rfl

/-- A nonzero covector has length `e^ρ`. -/
theorem norm_zeta_eq_exp_rho {m : ℕ} (Pl : Planting m) (x : StageState m) (i : Fin m)
    (h : 0 < ‖Readings.zeta Pl x i‖) : ‖Readings.zeta Pl x i‖ = Real.exp (Readings.rho Pl x i) := by
  unfold Readings.rho
  rw [Real.exp_log h]

/-- At the hit time `ta`, with the growth edges chosen from the letters, the relative tilt of the
new layer is in `[(1 - kGrowthDrift εs) s, s]` and its covector length in
`[1 - kGrowthDrift εs, 1 + 2 kGrowthDrift εs]`. -/
private theorem growth_at_ta (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (cG : GrowthBoxConsts) (hcG : cG.box = BoxesGrowth.Consts.ofLetters W L P ε εs)
    {J : ℕ} (hJ : 1 ≤ J)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) J).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) J).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) J)
          (growthC cG (Protocol.protocolData W.CS P N1 k) J)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) J).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hta : (setupAt (Protocol.protocolData W.CS P N1 k) J).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) J).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    ((1 - L.kGrowthDrift * εs) * tiltScaleAt (Protocol.protocolData W.CS P N1 k) J ≤
        varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) J).P
          (blendStart (Protocol.protocolData W.CS P N1 k) J) (Fin.last J) ∧
      varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) J).P
          (blendStart (Protocol.protocolData W.CS P N1 k) J) (Fin.last J) ≤
        1 * tiltScaleAt (Protocol.protocolData W.CS P N1 k) J) ∧
    (1 - L.kGrowthDrift * εs ≤
        ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) J).P
          (blendStart (Protocol.protocolData W.CS P N1 k) J) (Fin.last J)‖ ∧
      ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) J).P
          (blendStart (Protocol.protocolData W.CS P N1 k) J) (Fin.last J)‖ ≤
        1 + 2 * (L.kGrowthDrift * εs)) := by
  set pd := Protocol.protocolData W.CS P N1 k
  have hR := (Boxes.ofList_inRecovered _ _ _).1 (hrec _ ⟨hta, le_rfl⟩)
  have h2 := hR.2 _ (specVthTop_mem cG pd J)
  have h4 := hR.2 _ (specChi_mem cG pd J)
  simp only [specVthTop, boxVarthetaTop, specChi, boxZetaLenTop, hcG, BoxesGrowth.Consts.ofLetters,
    frozen_s_eq, Fin.val_last] at h2 h4
  have hne : (Fin.last J).val ≠ 0 := by rw [Fin.val_last]; omega
  have e : relTilt (setupAt pd J).P (blendStart pd J) (Fin.last J) =
      varthetaIdx (setupAt pd J).P (blendStart pd J) (Fin.last J) := by
    unfold relTilt varthetaIdx
    rw [dite_eq_right hne, dite_eq_right hne]
    rfl
  rw [← e]
  exact ⟨h2, h4⟩

/-- On the growth window `[tin, ta]` of stage `j + 1`, the recovered growth boxes with edges chosen
from the letters give `BootBB1` and `BootBB2` for `familyReadout` at stage `j + 2`. -/
private theorem growth_boot (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (l : ℝ) (hW : W.Valid) (hL : L.Valid)
    (hPW : P.Compatible W) (hP : P.Admissible) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA)
    (cG : GrowthBoxConsts) (hcG : cG.box = BoxesGrowth.Consts.ofLetters W L P ε εs)
    (hrec : ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Boxes.ofList (growthList cG (Protocol.protocolData W.CS P N1 k) (j + 1))
          (growthC cG (Protocol.protocolData W.CS P N1 k) (j + 1))).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).virtualGrowth
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (htB : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hσ : ∀ i : ℕ, i ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) i)
    (hsT : ∀ i : ℕ, i ≤ j + 1 → 0 < tiltScaleAt (Protocol.protocolData W.CS P N1 k) i)
    (hϖ : 0 ≤ varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hsprev : tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤ 1)
    (hlen0 : 1 - L.kZetaLen * εs ≤
      ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 (BoxesGrowth.prevIdx (j + 1))‖) :
    ∀ t ∈ Icc (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t ∧
        BootBB2 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set R := Protocol.familyReadout W P N1 k (j + 2) l with hR
  set st := fun t ↦ (setupAt pd (j + 1)).family pd.pr pd.th l t with hst
  have hj : 1 ≤ j + 1 := by omega
  intro t ht
  have hw : Readout.tIn pd (j + 1) ≤ t ∧ t ≤ Readout.tB pd (j + 1) := ⟨ht.1, ht.2.trans htB⟩
  have htop := growth_top_of_recovered W P N1 k cG hj l hrec hfam htB t ht
  have hold := growth_old_of_recovered W P N1 k cG hj l hrec hfam htB t ht
  have hconf := growth_confine_of_recovered W P N1 k cG l hrec hfam htB t
    ht
  have hrho := growth_rhoDrift_of_recovered W P N1 k cG l hrec hfam t ht
  simp only [hcG, BoxesGrowth.Consts.ofLetters, frozen_s_eq, frozen_sig_eq, frozen_varpi_eq,
    frozen_rho0_eq, Fin.val_last] at htop hold hconf hrho
  obtain ⟨hφp, hφt, hvt, hΩp, hχ, haP⟩ := htop
  obtain ⟨hΩold, haOld, hvOld⟩ := hold
  have hprevv : (BoxesGrowth.prevIdx (j + 1)).val = j := rfl
  rw [hprevv] at hΩp hrho
  have hϖeq : R.varpi P N1 k (j + 2) = varpiAt pd (j + 1) :=
    ReadoutDict.readout_varpi_succ W P N1 k (J := j + 1) (by omega)
  have hϖ0 := hϖ
  have hs0 : ∀ i : ℕ, i ≤ j + 1 → 0 ≤ tiltScaleAt pd i := fun i hi ↦ (hsT i hi).le
  have eσ : ∀ i : ℕ, R.sigma (i + 1) = sigAt pd i := familyReadout_sigma_succ W P N1 k (j + 2) l
  have esT : ∀ i : ℕ, R.sTilt P N1 k (i + 1) = tiltScaleAt pd i :=
    familyReadout_sTilt_succ W P N1 k (j + 2) l
  have hAamp : ∀ i : Fin (j + 2), R.Aamp P N1 (i.val + 1) t =
      Readings.Aamp (setupAt pd (j + 1)).P
          (st t) i := fun i ↦ familyReadout_Aamp_eq W P N1 k l hw i
  have hC := Cphi_pos hPW hP
  have hV := hW.Cvth_gt
  have b1 : |R.phi (j + 1) t| ≤ 2 * (W.Cphi + W.Cvth) * R.varpi P N1 k (j + 2) := by
    rw [hϖeq]
    have := growth_phiPrev hW hP hPW hϖ0
    exact abs_le.2 ⟨by linarith [hφp.1], by linarith [hφp.2]⟩
  have b2 : |R.phi (j + 2) t| ≤ 2 * (W.Cphi + W.Cvth) * R.varpi P N1 k (j + 2) +
      2 * W.Cvth * R.sTilt P N1 k (j + 2) := by
    rw [hϖeq, esT (j + 1)]
    have := growth_phiTop hW hP hPW hϖ0 (hs0 (j + 1) le_rfl)
    exact abs_le.2 ⟨by linarith [hφt.1], by linarith [hφt.2]⟩
  have b3 : 0 ≤ R.vartheta (j + 2) t ∧
      R.vartheta (j + 2) t ≤ 2 * W.Cvth * R.sTilt P N1 k (j + 2) := by
    rw [esT (j + 1)]
    have h1 := growth_vthTop_lo hL hεs hsmall (hs0 (j + 1) le_rfl)
    have h2 := growth_vthTop_hi hW (hs0 (j + 1) le_rfl)
    exact ⟨by linarith [hvt.1], by linarith [hvt.2]⟩
  have b4 : -(2 * ε * R.sigma (j + 1)) ≤ R.Omega (j + 1) t ∧
      R.Omega (j + 1) t ≤ 2 * W.CWall * R.sigma (j + 1) := by
    rw [eσ j]
    have := growth_OmPrev hP hPW hε.le (hσ j le_rfl).le
    exact ⟨by linarith [hΩp.1], by linarith [hΩp.2]⟩
  have b5 : 1 / 2 ≤ ‖R.zeta (j + 1) t‖ := by
    have hzb := Bridge.familyReadout_zeta_eq W P N1 k l hw (BoxesGrowth.prevIdx (j + 1))
    rw [hprevv] at hzb
    have ez : R.zeta (j + 1) t = Readings.zeta (setupAt pd (j + 1)).P (st t)
        (BoxesGrowth.prevIdx (j + 1)) := hzb
    have hcp := (hconf (BoxesGrowth.prevIdx (j + 1)))
    rw [hprevv] at hcp
    have hpos : 0 < ‖R.zeta (j + 1) t‖ := lt_of_lt_of_le (by norm_num) hcp.1
    have hza : 0 < 1 - L.kZetaLen * εs := by linarith [hsmall.zetaLen_eps]
    have hpos0 : 0 < ‖Readings.zeta (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
        (BoxesGrowth.prevIdx (j + 1))‖ := lt_of_lt_of_le hza hlen0
    rw [ez] at hpos ⊢
    rw [norm_zeta_eq_exp_rho _ _ _ hpos]
    rw [norm_zeta_eq_exp_rho _ _ _ hpos0] at hlen0
    have hnn : 0 ≤ L.kRhoIncr * εs * tiltScaleAt pd j :=
      mul_nonneg (mul_nonneg hL.kRhoIncr_pos.le hεs.le) (hs0 j (by omega))
    have hdr : Readings.rho (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
          (BoxesGrowth.prevIdx (j + 1)) - L.kRhoIncr * εs * tiltScaleAt pd j ≤
        Readings.rho (setupAt pd (j + 1)).P (st t) (BoxesGrowth.prevIdx (j + 1)) := by
      have := hrho.1
      simp only [hst]
      nlinarith [hnn, hs0 j (by omega), hL.kRhoIncr_pos.le, hεs.le]
    have hhalf := prev_len_ge_half hε8 hsmall (hs0 j (by omega)) hsprev
    calc (1 : ℝ) / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-(L.kRhoIncr * εs * tiltScaleAt pd j)) :=
          hhalf
      _ ≤ Real.exp (Readings.rho (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
            (BoxesGrowth.prevIdx (j + 1))) *
          Real.exp (-(L.kRhoIncr * εs * tiltScaleAt pd j)) :=
          mul_le_mul_of_nonneg_right hlen0 (Real.exp_pos _).le
      _ = Real.exp (Readings.rho (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
            (BoxesGrowth.prevIdx (j + 1)) - L.kRhoIncr * εs * tiltScaleAt pd j) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Readings.rho (setupAt pd (j + 1)).P (st t) (BoxesGrowth.prevIdx (j + 1))) :=
          Real.exp_le_exp.2 hdr
  have b6 : 1 / 2 ≤ ‖R.zeta (j + 2) t‖ ∧ ‖R.zeta (j + 2) t‖ ≤ 2 := by
    have := growth_chi hL hεs hsmall
    exact ⟨by linarith [hχ.1], by linarith [hχ.2]⟩
  have c1 : ∀ i : ℕ, 1 ≤ i → i ≤ j →
      1 / 2 * W.cW * R.sigma i ≤ R.Omega i t ∧ R.Omega i t ≤ 2 * W.CW * R.sigma i ∧
        (Window.relTol (2 * ε)).Mem (R.Aamp P N1 i t / R.sigma i ^ 2) := by
    intro i hi1 hij
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi' : i' < j + 1 - 1 := by omega
    have hli : (layerIdx (j + 1) i').val = i' := layerIdx_val (by omega)
    obtain ⟨hO1, hO2⟩ := hΩold i' hi'
    have hA := haOld i' hi'
    rw [hli] at hO1 hO2
    rw [eσ i']
    have hσ0 := (hσ i' (by omega)).le
    have hOO := growth_OmOld hW hσ0
    refine ⟨by linarith, by linarith, ?_⟩
    have hAe := hAamp (layerIdx (j + 1) i')
    rw [hli] at hAe
    change 1 - 2 * ε ≤ R.Aamp P N1 (i' + 1) t / sigAt pd i' ^ 2 ∧
      R.Aamp P N1 (i' + 1) t / sigAt pd i' ^ 2 ≤ 1 + 2 * ε
    rw [hAe]
    have := growth_aOld hε.le hsmall
    unfold ampRatio at hA
    rw [frozen_sig_eq, hli] at hA
    exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
  have c2 : ∀ i : ℕ, 1 ≤ i → i ≤ j + 1 →
      1 / 2 * W.cvth * R.sTilt P N1 k i ≤ R.vartheta i t ∧
        R.vartheta i t ≤ 2 * W.Cvth * R.sTilt P N1 k i ∧ (1 / 16 : ℝ) < (R.zeta i t) 1 := by
    intro i hi1 hij
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi' : i' < j + 1 := by omega
    have hli : (layerIdx (j + 1) i').val = i' := layerIdx_val (by omega)
    have hlI : layerIdx (j + 1) i' = ⟨i', by omega⟩ := Fin.ext hli
    obtain ⟨hv1, hv2⟩ := hvOld i' hi'
    rw [hlI] at hv1 hv2
    rw [esT i']
    have hvr := familyReadout_vartheta_eq_relTilt W P N1 k l hw ⟨i', by omega⟩
    have evr : R.vartheta (i' + 1) t = relTilt (setupAt pd (j + 1)).P (st t) ⟨i', by omega⟩ := hvr
    have hvv := growth_vthOld hW (hs0 i' (by omega))
    have hcz := (hconf ⟨i', by omega⟩).2.2
    rw [evr]
    exact ⟨by linarith, by linarith, lt_of_lt_of_le (by norm_num) hcz⟩
  have c3 : (Window.relTol (2 * ε)).Mem (R.Aamp P N1 (j + 1) t / R.sigma (j + 1) ^ 2) := by
    have hAe := hAamp (BoxesGrowth.prevIdx (j + 1))
    rw [hprevv] at hAe
    rw [eσ j]
    change 1 - 2 * ε ≤ R.Aamp P N1 (j + 1) t / sigAt pd j ^ 2 ∧
      R.Aamp P N1 (j + 1) t / sigAt pd j ^ 2 ≤ 1 + 2 * ε
    rw [hAe]
    unfold ampRatio at haP
    rw [frozen_sig_eq, hprevv] at haP
    have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
    have hE := growth_aPrev hL hε.le hεs.le hCT hEpsA hLad
    exact ⟨by linarith [haP.1, hE.1], by linarith [haP.2, hE.2]⟩
  have e1 : j + 2 - 1 = j + 1 := rfl
  have e2 : j + 2 - 2 = j := rfl
  refine ⟨?_, ?_⟩
  · change |R.phi (j + 2 - 1) t| ≤ _ ∧ _
    rw [e1]
    exact ⟨b1, b2, b3.1, b3.2, b4.1, b4.2, b5, b6.1, b6.2⟩
  · change (∀ i : ℕ, 1 ≤ i → i ≤ j + 2 - 2 → _) ∧ (∀ i : ℕ, 1 ≤ i → i ≤ j + 2 - 1 → _) ∧ _
    rw [e1, e2]
    exact ⟨c1, c2, c3⟩

end Growth

section Context
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
open AffineCore.Leaves

/-- For leaf data in standing, the clock law of the schedule holds at stage `d.j`. -/
theorem ctx_clockLaw (d : LeafData) (hst : GenStanding d) :
    SchedClockLaw d.W d.P d.N1 d.S.sigma d.j := by
  have hHH := hst.hH
  rw [hst.hCdef] at hHH
  refine ⟨hHH.sigma_zero, fun i hi1 hij ↦ ⟨hHH.sigma_pos i (by omega), ?_, ?_⟩⟩
  · exact (hHH.clock_all i hi1 (by omega)).1
  · exact (hHH.clock_all i hi1 (by omega)).2

/-- For leaf data in standing: the tilt of stage `j + 1` is positive and at most `εs`,
`ϖ = logGain s`, `εs logGain ≥ 1`, and all earlier tilts are positive. -/
private theorem ctx_sched (d : LeafData) (hst : GenStanding d) :
    0 < d.S.sTilt d.P d.N1 d.k (d.j + 1) ∧ d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ d.epsS ∧
    d.S.varpi d.P d.N1 d.k (d.j + 1) =
      logGain d.P d.N1 d.k (d.j + 1) * d.S.sTilt d.P d.N1 d.k (d.j + 1) ∧
    1 ≤ d.epsS * logGain d.P d.N1 d.k (d.j + 1) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ d.j + 1 → 0 < d.S.sTilt d.P d.N1 d.k i := by
  have hclk : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact ctx_clockLaw d hst
  have hS3 := ScheduleFacts.S3 hst.hschedF hclk
  have hS5 := ScheduleFacts.S5 hst.hschedF hclk
  have h2 : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  refine ⟨SchedS3.s_pos hS3 h2 le_rfl, SchedS3.s_le hS3 h2 le_rfl,
    SchedS3.varpi_eq hS3 h2 le_rfl,
    SchedS5.one_le_eps_L hS5 (by omega) le_rfl, fun i hi1 hij ↦ ?_⟩
  rcases Nat.lt_or_ge i 2 with hi | hi
  · have : i = 1 := by omega
    subst this
    change 0 < stageTilt d.P 1 (logGain d.P d.N1 d.k 1) (d.S.sigma (1 - 2)) (d.S.sigma (1 - 1))
    unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos
  · exact SchedS3.s_pos hS3 hi hij

/-- For leaf data in standing, the previous covector length at planting is at least
`1 - kZetaLen εs`. -/
private theorem ctx_len0 (d : LeafData) (hst : GenStanding d) :
    1 - d.L.kZetaLen * d.epsS ≤
      ‖Readings.zeta (setupAt d.pd d.j).P (setupAt d.pd d.j).x0 (prevIdx d.j)‖ := by
  have hHH := hst.hH
  rw [hst.hCdef] at hHH
  have h := (hHH.zeta_len d.j hst.one_le (Nat.lt_succ_self _)).1
  obtain ⟨j, hj⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hidx := (hst.idx d.j (Nat.lt_succ_self _)).2
  have hz := Bridge.readout_zeta_eq d.W d.P d.N1 d.k hidx (prevIdx d.j)
  have hprev : (prevIdx d.j).val + 1 = d.j := by change d.j - 1 + 1 = d.j; omega
  rw [hprev] at hz
  have htin : d.S.tIn (d.j + 1) = Readout.tIn d.pd d.j := by rfl
  rw [htin] at h
  obtain ⟨_, -, -, -, -, e5, e6⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
  have h' : (StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS).lenLo ≤
      ‖(Protocol.readout d.W d.P d.N1 d.k).zeta d.j
        (Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j)‖ := h
  have hz' : (Protocol.readout d.W d.P d.N1 d.k).zeta d.j
      (Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) = _ := hz
  rw [hz', e5, e6] at h'
  have key : traj (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
      (Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) (Readout.tIn d.pd d.j)
      = (Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).x0 :=
    traj_tin _ _ _
  rw [key] at h'
  exact h'

/-- For leaf data in standing, `ta ≤ t1 ≤ tb` and the readout times `tIn`, `tB` of stage `j` are
those of its setup. -/
private theorem ctx_times0 (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ∧
    Readout.tIn d.pd d.j = (Readout.stageSetup d.pd d.j).tin ∧
    Readout.tB d.pd d.j = (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
  obtain ⟨j, hj⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hsch := hst.sched
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hsch.Gam_pos
    rw [hj] at h ⊢
    rw [ReadoutDict.readout_Gam_succ] at h; exact h
  have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hsch.Lam_pos
    rw [hj] at h ⊢
    rw [ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k] at h; exact h
  have hhor : 0 ≤ (Readout.inputs d.pd d.j).horizon := by
    unfold LeafData.pd
    rw [ReadoutDict.inputs_eq_scheduleOf]
    unfold Protocol.scheduleOf
    dsimp only
    rw [ite_eq_right (by have := hst.one_le; omega)]
    exact div_nonneg (by linarith [hst.hW.CS_gt]) (hst.hH.sigma_pos (d.j - 1) (by omega)).le
  have hbl : 0 ≤ (Readout.inputs d.pd d.j).blendLen / (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd at hΓ ⊢; rw [ReadoutDict.inputs_blendLen]; positivity
  have hsl : 0 ≤ (Readout.inputs d.pd d.j).steerLen / (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd at hΓ hΛ ⊢
    rw [ReadoutDict.inputs_steerLen]
    have : 0 < 1 / (Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).Lam := by
      positivity
    positivity
  obtain ⟨-, h2, h3⟩ := Bridge.tIn_le_tB d.pd d.j hhor hbl hsl
  obtain ⟨e0, e1, e2, e3, -, -, -⟩ := Bridge.stage_times_eq d.pd d.j
  rw [e1, e2] at h2; rw [e2, e3] at h3
  exact ⟨h2, h3, e0, e3⟩

/-- From the stage conclusions: the ordering of the stage times up to `tb ≤ thor` and the readout
times `tIn`, `tB` of stage `j`. -/
theorem ctx_times (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    (Readout.stageSetup d.pd d.j).tin < (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ≤ (Readout.stageSetup d.pd d.j).thor ∧
    Readout.tIn d.pd d.j = (Readout.stageSetup d.pd d.j).tin ∧
    Readout.tB d.pd d.j = (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
  obtain ⟨h2, h3, e0, e3⟩ := ctx_times0 d hst
  exact ⟨hC.ta_mem.1, h2, h3, hC.tb_le_thor, e0, e3⟩

/-- For leaf data in standing: positive clock sizes and tilt scales, `s_j ≤ εs`, `s_j ≤ εs ϖ_j` and
`ϖ_j ≥ 0`. -/
private theorem ctx_scales (d : LeafData) (hst : GenStanding d) :
    (∀ i : ℕ, i + 1 ≤ d.j → 0 < sigAt d.pd i) ∧
    (∀ i : ℕ, i ≤ d.j → 0 < tiltScaleAt d.pd i) ∧
    tiltScaleAt d.pd d.j ≤ d.epsS ∧
    tiltScaleAt d.pd d.j ≤ d.epsS * varpiAt d.pd d.j ∧ 0 ≤ varpiAt d.pd d.j := by
  obtain ⟨hs0, hsε, -, hL, hsall⟩ := ctx_sched d hst
  have hsT : ∀ i : ℕ, tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) := fun i ↦
    (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i).symm
  have hσ : ∀ i : ℕ, sigAt d.pd i = d.S.sigma (i + 1) := fun i ↦
    (Bridge.readout_sigma_succ d.W d.P d.N1 d.k i).symm
  have hΛ : (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).Lam = _
    unfold LeafData.pd
    rw [← ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k]
    exact ScheduleAux.steerRate_eq d.P (d.j + 1) (by have := hst.one_le; omega) _
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [hσ]; exact hst.sigma_pos (i := i + 1) hi
  · rw [hsT]; exact hsall (i + 1) (by omega) (by omega)
  · rw [hsT]; exact hsε
  · change tiltScaleAt d.pd d.j ≤
      d.epsS * ((Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j)
    rw [hΛ, hsT]
    nlinarith
  · change 0 ≤ (Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j
    rw [hΛ, hsT]
    have : 0 ≤ logGain d.P d.N1 d.k (d.j + 1) := by nlinarith
    exact mul_nonneg this hs0.le

/-- For leaf data in standing, every tilt scale up to stage `j` is at most one. -/
private theorem ctx_tilt_le_one (d : LeafData) (hst : GenStanding d) :
    ∀ i : ℕ, i ≤ d.j → tiltScaleAt d.pd i ≤ 1 := by
  have hclk : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact ctx_clockLaw d hst
  have hS3 := ScheduleFacts.S3 hst.hschedF hclk
  intro i hi
  rw [show tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) from
    (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i).symm]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    change stageTilt d.P 1 (logGain d.P d.N1 d.k 1) (d.S.sigma (1 - 2)) (d.S.sigma (1 - 1)) ≤ 1
    unfold stageTilt; rw [ite_eq_left le_rfl]
    linarith [hst.hPW.sStar_le, hst.hP.sStar_pos]
  · exact (SchedS3.s_le hS3 (by omega) (by omega)).trans
      (hst.hsmall.epss_le_half.trans (by norm_num))

open AffineCore.StageAnalysis

/-- If `BootBB1` and `BootBB2` hold on the growth, blend and steer windows that cover `[tin, tb]`,
then `BootB` holds up to every `t' ≤ tb`. -/
private theorem bootB_glue {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {R : SkeletonReadout} {m : ℕ} {tin ta t1 tb t' : ℝ}
    (hG : ∀ t ∈ Icc tin ta, BootBB1 W P ε N1 k R m t ∧ BootBB2 W P ε N1 k R m t)
    (hB : ∀ t ∈ Icc ta t1, BootBB1 W P ε N1 k R m t ∧ BootBB2 W P ε N1 k R m t)
    (hS : ∀ t ∈ Icc t1 tb, BootBB1 W P ε N1 k R m t ∧ BootBB2 W P ε N1 k R m t)
    (htin : R.tIn m = tin) (ht' : t' ≤ tb) : BootB W P ε N1 k R m t' := by
  have key : ∀ t ∈ Icc (R.tIn m) t', BootBB1 W P ε N1 k R m t ∧ BootBB2 W P ε N1 k R m t := by
    grind
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-- For leaf data in standing, a kick `lam ∈ [0, lamMax]`, the growth, blend and steer boxes
recovered along the family and the family agreeing with the growth and pre-steer flows,
`StageAnalysis.BootB` holds for `familyReadout` at stage `j + 1` up to every `t' ≤ tB`. -/
theorem bootB_of_parts (d : LeafData) (hst : GenStanding d)
    (hEpsA : d.L.kEpsA * d.epsS ≤ d.eps ∧ 4 * d.L.kARate * d.W.CT * d.epsS ≤ d.eps)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA)
    {lam : ℝ} (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hrecG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      (Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hfamG : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hrecB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hfamB : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hrecS : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      (steerBoxes d.cS d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t))
    (hta : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∧
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
        (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
    {t' : ℝ} (ht' : t' ≤ (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1)) :
    StageAnalysis.BootB d.W d.P d.eps d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
      (d.j + 1) t' := by
  have hε8 : d.eps ≤ 1 / 8 :=
    (hst.hεle.trans ((min_le_left _ _).trans (min_le_right _ _))).trans hst.hPW.sStar_le
  have hscales := ctx_scales d hst
  have hlen0 := ctx_len0 d hst
  have htimes := ctx_times0 d hst
  have htilt1 := ctx_tilt_le_one d hst
  have hW := hst.hW; have hL := hst.hL; have hDom := hst.hDom; have hPW := hst.hPW
  have hP := hst.hP; have hε := hst.hε; have hεs := hst.hεs; have hsmall := hst.hsmall
  have hcGeq := hst.hcGeq; have hcBeq := hst.hcBeq; have hcSeq := hst.hcSeq
  have hone := hst.one_le
  clear hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  dsimp only [LeafData.pd, LeafData.S] at *
  obtain ⟨j, rfl⟩ : ∃ j', jj = j' + 1 := ⟨jj - 1, by omega⟩
  obtain ⟨hσpos, hspos, hsε, hsϖ, hϖ0⟩ := hscales
  obtain ⟨ht1, htb', etin, etb⟩ := htimes
  have hcG : cG.box = BoxesGrowth.Consts.ofLetters W L P eps epsS :=
    (congrArg BoxesGrowth.GrowthBoxConsts.box hcGeq).trans rfl
  rw [hcBeq] at hrecB; rw [hcSeq] at hrecS
  have hσ' : ∀ i : ℕ, i ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) i :=
    fun i hi ↦ hσpos i (by omega)
  have hsprev : tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤ 1 := htilt1 j (by omega)
  have htaB : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) (j + 1) := by rw [etb]; exact ht1.trans htb'
  have ht1B : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) (j + 1) := by rw [etb]; exact htb'
  have hAt := growth_at_ta W L P eps epsS N1 k cG hcG (J := j + 1) (by omega) hrecG hta.1
  have hG := growth_boot W L P eps epsS N1 k lam hW hL hPW hP hε hε8 hεs hsmall hEpsA hLad
    cG hcG hrecG hfamG htaB hσ' hspos hϖ0 hsprev hlen0
  have hB := blend_boot W L P eps epsS N1 k lam hW hL hDom hPW hP hε hε8 hεs hsmall hEpsA hLad
    hrecB hfamB hta.1 ht1B hσ' hspos hϖ0 hsϖ hlen0 hAt.1 hAt.2
  have hS := steer_boot W L P eps epsS N1 k lam hW hL hDom hPW hP hε hε8 hεs hsmall hEpsA hLad
    hrecS (hta.1.trans ht1) hσ' hspos hϖ0 hlen0
  refine bootB_glue hG hB hS ?_ ?_
  · exact familyReadout_tIn_succ_eq W P N1 k (j + 2) lam (j + 1)
  · rw [familyReadout_tB_succ_eq] at ht'; exact ht'

/-- `bootB_of_parts` with the recovered boxes taken from the stage conclusions of the box record
`recordOf d`. -/
theorem bootB_of_recovered (d : LeafData) (hst : GenStanding d)
    (hEpsA : d.L.kEpsA * d.epsS ≤ d.eps ∧ 4 * d.L.kARate * d.W.CT * d.epsS ≤ d.eps)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA)
    {lam : ℝ} (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    {t' : ℝ} (ht' : t' ≤ (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1)) :
    StageAnalysis.BootB d.W d.P d.eps d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
      (d.j + 1) t' := by
  obtain ⟨hta, ht1, htb, hthor, -, -⟩ := ctx_times d hst hC
  have htaor := ht1.trans (htb.trans hthor)
  have hG := fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hC.growth_recovered t ht)
  have hB := fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hC.pre_recovered t ht)
  have hS := fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hC.family_recovered lam hl t ht)
  have hfG := hC.family_eq_growth lam hl
  have hfP := hC.family_eq_pre lam hl
  clear hC
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j', jj = j' + 1 := ⟨jj - 1, by have := hst.one_le; dsimp only at this; omega⟩
  exact bootB_of_parts _ hst hEpsA hLad hl (fun t ht ↦ hG t ⟨ht.1, ht.2.trans htaor⟩) hfG hB hfP hS
    ⟨hta.le, ht1⟩ ht'

end Context

end AffineCore.Skeleton.StageAux.BootBReadback
