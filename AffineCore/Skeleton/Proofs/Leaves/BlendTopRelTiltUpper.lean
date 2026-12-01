/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.BlendTiltPrevRate

/-!
# Upper recovery of blend box 2: the relative tilt `ϑ` of the top layer

We prove `BlendTopRelTiltUpperStatement`, the stage-schema leaf for the upper edge of blend box 2 at
every generic stage. The box is the relative tilt `ϑ` of the top layer, recovered in
`ϑ(t_a) ± vthTopDriftR s`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendTopRelTiltUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The smooth step of an admissible design satisfies `|η(y)| ≤ 1`. -/
private theorem abs_eta_le_one {P : DesignParams} (hP : P.Admissible)
    (y : ℝ) : |P.eta y| ≤ 1 := by
  have h0 : 0 ≤ P.eta y := by
    rcases le_or_gt y 0 with hy | hy
    · rw [hP.eta_zero y hy]
    · have := hP.eta_mono hy.le; rwa [hP.eta_zero 0 le_rfl] at this
  have h1 : P.eta y ≤ 1 := by
    rcases le_or_gt 1 y with hy | hy
    · rw [hP.eta_one y hy]
    · have := hP.eta_mono hy.le; rwa [hP.eta_one 1 le_rfl] at this
  rw [abs_of_nonneg h0]; exact h1

/-- The difference of the strain sums `SigmaIdx` felt by the previous and the top layer is at most
`Φ ∑ B_k (2 Θ_k + Φ) + W_p Φ^2`, given bounds `B_k` on the older vorticities, `Θ_k` on their angles
to the previous layer, `W_p` on the previous vorticity and `Φ` on the relative tilt of the top
layer. -/
theorem rate_le {j : ℕ} (hj : 1 ≤ j) (eta : ℝ → ℝ)
    (P : Planting (j + 1)) (t : ℝ)
    (x : StageState (j + 1)) {B Θ : Fin (j + 1) → ℝ} {Wp Φ : ℝ}
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin (j + 1), |Readings.ramp eta P t k| ≤ 1)
    (hΩ : ∀ k : Fin (j + 1), k < prevIdx j → |x.Omega k| ≤ B k)
    (hΘ : ∀ k : Fin (j + 1), k < prevIdx j → |OldStrainState.thetaIdx P x k (prevIdx j)| ≤ Θ k)
    (hWp : |x.Omega (prevIdx j)| ≤ Wp) (hΦ : |varthetaIdx P x (Fin.last j)| ≤ Φ) :
    |Readings.SigmaIdx eta P t x (prevIdx j) - Readings.SigmaIdx eta P t x (Fin.last j)| ≤
      Φ * (∑ k : Fin (j + 1), if k < prevIdx j then B k * (2 * Θ k + Φ) else 0) + Wp * Φ ^ 2 := by
  have hlt : prevIdx j < Fin.last j := by
    rw [Fin.lt_def]; simp only [prevIdx, Fin.val_last]; omega
  have hsucc : (Fin.last j).val = (prevIdx j).val + 1 := by simp only [prevIdx, Fin.val_last]; omega
  have hθ : OldStrainState.thetaIdx P x (prevIdx j) (Fin.last j) =
      varthetaIdx P x (Fin.last j) := by
    have h : ¬ ((Fin.last j).val = 0) := by simp only [Fin.val_last]; omega
    have hidx : (⟨(Fin.last j).val - 1, by simp only [Fin.val_last]; omega⟩ : Fin (j + 1)) =
        prevIdx j :=
      Fin.ext (by simp only [Fin.val_last]; rfl)
    unfold varthetaIdx OldStrainState.thetaIdx; rw [dite_eq_right h, hidx]; rfl
  rw [abs_sub_comm, OldStrainBlend.SigmaIdx_sub_eq_strainE1 eta P t x hlt,
    OldStrainBlend.SigmaBetween_succ eta P t x hsucc,
    OldStrainState.inner_perp_ehat_ehat P x (prevIdx j) (Fin.last j) (hchart _) (hchart _), hθ]
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans hΦ
  have hE := OldStrainBlend.abs_strainE1_le eta P t x (p := prevIdx j) (i := Fin.last j)
    (Wb := fun _ ↦ 1) (B := B) (Θi := fun k ↦ Θ k + Φ) (Θp := Θ) (hchart _) (hchart _)
    (fun k _ ↦ hchart k) (fun k _ ↦ hw k) hΩ
    (fun k hk ↦ by
      have hadd := OldStrainState.thetaIdx_add P x k (prevIdx j) (Fin.last j)
      rw [← hadd, hθ]
      exact (abs_add_le _ _).trans (add_le_add (hΘ k hk) hΦ))
    hΘ
  rw [hθ] at hE
  have hS0 : 0 ≤ ∑ k : Fin (j + 1), if k < prevIdx j then B k * (2 * Θ k + Φ) else 0 :=
    Finset.sum_nonneg fun k _ ↦ by
      split_ifs with hk
      · have hB : 0 ≤ B k := (abs_nonneg _).trans (hΩ k hk)
        have hT : 0 ≤ Θ k := (abs_nonneg _).trans (hΘ k hk)
        positivity
      · exact le_rfl
  have hE' : |OldStrainBlend.strainE1 eta P t x (prevIdx j) (Fin.last j)| ≤
      Φ * ∑ k : Fin (j + 1), if k < prevIdx j then B k * (2 * Θ k + Φ) else 0 := by
    refine hE.trans ?_
    have hsum : (∑ k : Fin (j + 1), if k < prevIdx j then (1 : ℝ) * B k * (Θ k + Φ + Θ k) else 0) =
        ∑ k : Fin (j + 1), if k < prevIdx j then B k * (2 * Θ k + Φ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hΦ hS0
  have hsin : (-Real.sin (varthetaIdx P x (Fin.last j))) ^ 2 ≤ Φ ^ 2 := by
    rw [neg_sq]
    exact Real.sin_sq_le_sq.trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΦ 2)
  have hB : |Readings.ramp eta P t (prevIdx j) * x.Omega (prevIdx j) *
      (-Real.sin (varthetaIdx P x (Fin.last j))) ^ 2| ≤ Wp * Φ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (-Real.sin (varthetaIdx P x (Fin.last j))))]
    calc |Readings.ramp eta P t (prevIdx j)| * |x.Omega (prevIdx j)| *
          (-Real.sin (varthetaIdx P x (Fin.last j))) ^ 2
        ≤ 1 * Wp * Φ ^ 2 := mul_le_mul (mul_le_mul (hw _) hWp (abs_nonneg _) zero_le_one) hsin
            (sq_nonneg _) (by rw [one_mul]; exact (abs_nonneg _).trans hWp)
      _ = Wp * Φ ^ 2 := by ring
  exact (abs_add_le _ _).trans (add_le_add hE' hB)

/-- A state in the recovered growth bands has every vertical covector component positive. -/
theorem zeta2_pos_of_growthRecovered
    {cG : BoxesGrowth.GrowthBoxConsts}
    {pd : ProtocolData} {j : ℕ} {x : StageState (j + 1)}
    (h : (Boxes.ofList (BoxesGrowth.growthList cG pd j) (BoxesGrowth.growthC cG pd j)).InRecovered
      x) : ∀ kk : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P x kk 1 := by
  intro kk
  have hrec := (BoxesGrowth.inRecovered_iff cG.box (setupAt pd j).P
    (BoxesGrowth.Frozen.ofStage cG.cap pd j) x).1 h
  exact Skeleton.StageAux.HitsFromBoxes.zeta2_pos_of_confining hrec.1 kk

/-- In the assumed blend bands the difference of the strain sums of the previous and the top layer
is at most the blend rate `BlendCaps.vthTopRate`, the bound on `ϑ'` used for blend box 2. -/
private theorem rate_le_D {P : DesignParams} (hP : P.Admissible)
    (W : StageWindows) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ) (t : ℝ)
    {x : StageState (j + 1 + 1)}
    (hA : (blendBoxes cB (Protocol.protocolData W.CS P N1 k) (j + 1)).InAssumed x)
    (hchart : ∀ kk : Fin (j + 1 + 1),
      0 < Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P x kk 1)
    (hΦ : |varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P x
      (Fin.last (j + 1))| ≤
      BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hWp : |x.Omega (prevIdx (j + 1))| ≤ cB.omPrevR * sigAt (Protocol.protocolData W.CS P N1 k) j)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j + 1 → 0 ≤ tiltScaleAt (Protocol.protocolData W.CS P N1 k) l)
    (hsig : ∀ n, n ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) n) :
    |Readings.SigmaIdx (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P t x (prevIdx (j + 1)) -
      Readings.SigmaIdx (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P t x (Fin.last (j + 1))| ≤
      BlendCaps.vthTopRate cG cB (Protocol.protocolData W.CS P N1 k) (j + 1) := by
  set pd := Protocol.protocolData W.CS P N1 k
  have hη : ∀ i, |Readings.ramp pd.pr.eta (setupAt pd (j + 1)).P t i| ≤ 1 := fun i ↦ by
    unfold Readings.ramp; exact abs_eta_le_one hP _
  have hΩold : ∀ kk : Fin (j + 1 + 1), kk < prevIdx (j + 1) →
      |x.Omega kk| ≤ BlendRates.omOldAbsB cB * sigAt pd kk := by
    intro kk hk
    have hk' : kk.val < j := by
      rw [Fin.lt_def] at hk; simp only [prevIdx, Nat.add_sub_cancel] at hk; exact hk
    have hb :=
      bound_of_inAssumed_blend hA (spec_OmegaOld_mem_blend cB pd (j + 1) ⟨kk.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hkk : (⟨kk.val, by omega⟩ : Fin (j + 1 + 1)) = kk := Fin.ext rfl
    rw [hkk] at hb
    have hσ := (hsig kk.val hk'.le).le
    rw [abs_le]
    constructor
    · have : -(BlendRates.omOldAbsB cB) ≤ cB.carried.omOldLoA := by
        unfold BlendRates.omOldAbsB
        have := neg_abs_le cB.carried.omOldLoA
        have := le_max_left |cB.carried.omOldLoA| |cB.carried.omOldHiA|
        linarith
      nlinarith [hb.1]
    · have : cB.carried.omOldHiA ≤
          BlendRates.omOldAbsB cB := (le_abs_self _).trans (le_max_right _ _)
      nlinarith [hb.2]
  have hΘ : ∀ kk : Fin (j + 1 + 1), kk < prevIdx (j + 1) →
      |OldStrainState.thetaIdx (setupAt pd (j + 1)).P x kk (prevIdx (j + 1))| ≤
        BlendRates.oldTiltSumB cB pd (j + 1) kk := fun kk hk ↦
    (BlendTiltPrevRate.thetaIdx_prev_le hlo hsc hA kk hk.le).2
  have hr := rate_le (show 1 ≤ j + 1 by omega) pd.pr.eta
      (setupAt pd (j + 1)).P t x
    hchart hη hΩold hΘ hWp hΦ
  unfold BlendCaps.vthTopRate
  rw [Nat.add_sub_cancel]
  exact hr

/-- On a pre-field curve inside the assumed blend boxes, the top-layer angle stays between its two
  blend bounds. -/
theorem varthetaTopB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (h3u : BlendPrevVorticityUpperStatement) (h3l : BlendPrevVorticityLowerStatement)
    (hcb : SteerCharts.BlendChartBudgetA cB (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hbud : BlendCaps.vthTopRate cG cB (Protocol.protocolData W.CS P N1 k) (j + 1) /
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam ≤
      cB.vthTopDriftR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 2 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        ((blendList cB pd (j + 1)).get ⟨2, hn⟩).lo' ≤
            ((blendList cB pd (j + 1)).get ⟨2, hn⟩).f (x t) ∧
          ((blendList cB pd (j + 1)).get ⟨2, hn⟩).f (x t) ≤
            ((blendList cB pd (j + 1)).get ⟨2, hn⟩).hi' := by
  intro pd Sset _ hG hGsol hhit cc hcc x hx hx0 hA t ht
  have h3u' := h3u _ hst
  have h3l' := h3l _ hst
  have hsig := hst.boxFacts.scales.sig
  dsimp only [LeafData.pd] at hsig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  dsimp only [LeafData.S] at hGam
  have hP : P.Admissible := hst.hP
  set ta : ℝ := Sset.ta pd.pr pd.th
  have hth : 0 ≤ pd.th.z2Lo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.z2Lo; norm_num [Protocol.thresholdsOfRecord]
  have hthl : 0 ≤ pd.th.lenLo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.lenLo; norm_num [Protocol.thresholdsOfRecord]
  have hthd : 0 ≤ pd.th.detLo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.detLo; norm_num [Protocol.thresholdsOfRecord]
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hstart := BlendCaps.vthTop_window_of_growthRecovered (cG := cG) (show 1 ≤ j + 1 by omega)
      (hG ta hta_mem)
  have hs0 : 0 ≤ tiltScaleAt pd (j + 1) := hcb.scale_nonneg (j + 1) le_rfl
  have hΦ : ∀ s ∈ Icc ta cc, |varthetaIdx (setupAt pd (j + 1)).P (x s) (Fin.last (j + 1))| ≤
      BlendCaps.vthTopCap cG cB pd (j + 1) := fun s hs ↦
    BlendCaps.abs_vthTop_le_vthTopCap (hA s hs) hs0 hstart
  have hn3 : 3 < (blendList cB pd (j + 1)).length := by
    unfold blendList; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hWp : ∀ s ∈ Icc ta cc, |(x s).Omega (prevIdx (j + 1))| ≤ cB.omPrevR * sigAt pd j := by
    intro s hs
    have hu : (x s).Omega (prevIdx (j + 1)) ≤ cB.omPrevR * sigAt pd (j + 1 - 1) :=
      h3u' hn3 hG hGsol hhit cc hcc x hx hx0 hA s hs
    have hl : -(cB.omPrevR * sigAt pd (j + 1 - 1)) ≤ (x s).Omega (prevIdx (j + 1)) :=
      h3l' hn3 hG hGsol hhit cc hcc x hx hx0 hA s hs
    rw [Nat.add_sub_cancel] at hu hl
    exact abs_le.2 ⟨hl, hu⟩
  have hxF : ODE.SolvesOn ((setupAt pd (j + 1)).preField pd.pr pd.th) ((setupAt pd (j + 1)).U pd.th)
      ta cc x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0' : ∀ kk : Fin (j + 1 + 1), 0 < Readings.zeta (setupAt pd (j + 1)).P (x ta) kk 1 := by
    intro kk; rw [hx0]; exact zeta2_pos_of_growthRecovered
        (hG ta hta_mem) kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd
    hxF hA hch0'
  have hrate : ∀ s ∈ Ioo ta cc,
      |Readings.SigmaIdx pd.pr.eta Sset.P s (x s) (prevIdx (j + 1)) -
        Readings.SigmaIdx pd.pr.eta Sset.P s (x s) (Fin.last (j + 1))| ≤
      BlendCaps.vthTopRate cG cB pd (j + 1) :=
    fun s hs ↦ rate_le_D hP W N1 k cG cB j s
          (hA s (Ioo_subset_Icc_self hs))
      (hcharts s (Ioo_subset_Icc_self hs)) (hΦ s (Ioo_subset_Icc_self hs))
      (hWp s (Ioo_subset_Icc_self hs)) hcb.vthOldLo_nonneg hcb.scale_nonneg
          (fun n hn ↦ hsig n (by omega))
  have hD0 : 0 ≤ BlendCaps.vthTopRate cG cB pd (j + 1) := by
    rcases lt_or_ge ta cc with hlt | _
    · obtain ⟨s, hs⟩ : ∃ s, s ∈ Ioo ta cc := ⟨(ta + cc) / 2, by constructor <;> linarith⟩
      exact (abs_nonneg _).trans (hrate s hs)
    · have hA0 := hA ta ⟨le_rfl, hcc.1⟩
      have hΦ0 : 0 ≤ BlendCaps.vthTopCap cG cB pd (j + 1) :=
        (abs_nonneg _).trans (hΦ ta ⟨le_rfl, hcc.1⟩)
      have hW0 : 0 ≤ cB.omPrevR * sigAt pd j := (abs_nonneg _).trans (hWp ta ⟨le_rfl, hcc.1⟩)
      have hO0 : 0 ≤ BlendRates.omOldAbsB cB := by
        unfold BlendRates.omOldAbsB; exact le_trans (abs_nonneg _) (le_max_left _ _)
      unfold BlendCaps.vthTopRate
      rw [Nat.add_sub_cancel]
      refine add_nonneg (mul_nonneg hΦ0 (Finset.sum_nonneg fun kk _ ↦ ?_))
          (mul_nonneg hW0 (sq_nonneg _))
      split_ifs with hk
      · have hT0 : 0 ≤ BlendRates.oldTiltSumB cB pd (j + 1) kk :=
          (abs_nonneg _).trans (BlendTiltPrevRate.thetaIdx_prev_le hcb.vthOldLo_nonneg
            hcb.scale_nonneg hA0 kk hk.le).2
        have hk' : kk.val < j := by
          rw [Fin.lt_def] at hk; simp only [prevIdx, Nat.add_sub_cancel] at hk; exact hk
        exact mul_nonneg (mul_nonneg hO0 (hsig kk.val (by omega)).le) (by nlinarith)
      · exact le_rfl
  have hlen : cc - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith
  have hbud' : BlendCaps.vthTopRate cG cB pd (j + 1) * (cc - ta) ≤
      cB.vthTopDriftR * tiltScaleAt pd (j + 1) := by
    have : BlendCaps.vthTopRate cG cB pd (j + 1) * (cc - ta) ≤
        BlendCaps.vthTopRate cG cB pd (j + 1) * (1 / Sset.inp.Gam) :=
          mul_le_mul_of_nonneg_left hlen hD0
    rw [mul_one_div] at this
    exact this.trans hbud
  have hres := RecoverBLeaves.varthetaTop_recover cB pd (j + 1) (by omega) hth hthl hx hx0
      hrate hbud' t ht
  exact hres

end BlendTopRelTiltUpperStatement

open Leaves.BlendTopRelTiltUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the relative tilt `ϑ` of the top layer stays at or below the upper edge of its recovered band
`ϑ(t_a) ± vthTopDriftR s`. It is derived from `BlendPrevVorticityUpperStatement` and
`BlendPrevVorticityLowerStatement`. -/
theorem BlendTopRelTiltUpperStatement.proof (h3u : BlendPrevVorticityUpperStatement)
    (h3l : BlendPrevVorticityLowerStatement) : BlendTopRelTiltUpperStatement := by
  intro d hst
  have hcb := Skeleton.StageAux.ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  simp only [LeafData.pd] at hcb
  have hbud := hst.initBS.b1_vthTop_drift_blend
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (varthetaTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst h3u h3l
    hcb hbud hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves
