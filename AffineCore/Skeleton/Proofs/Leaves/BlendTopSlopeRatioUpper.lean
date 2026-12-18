/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevTiltLower

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.HitsFromBoxes
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.BlendReadings
import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Leaves.TrackLetters
public import AffineCore.Skeleton.Leaves.SlotsRec
import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevVorticityUpper
import AffineCore.Skeleton.Proofs.Leaves.TrackLettersRec
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Upper recovery of blend box 8: the slope ratio `Ω / (u*₀ Θ)` of the top layer

We prove `BlendTopSlopeRatioUpperStatement`, the stage-schema leaf for the upper edge of blend box 8
at every generic stage. The box is the slope ratio `Ω / (u*₀ Θ)` of the top layer, recovered in
`[rLoR, rHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendTopSlopeRatioUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
    AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- The blend track letters of the top layer, assembled from the standing hypotheses and the
  track letters of the stage. -/
private theorem blendTrackLetters_of_standing (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hTL : TrackLetters P cG cB L epsS (Protocol.protocolData W.CS P N1 k) (j + 1)) :
    BlendReadings.TrackLetters cG cB (Protocol.protocolData W.CS P N1 k) (j + 1) := by
  let pd := Protocol.protocolData W.CS P N1 k
  let Sset := Readout.stageSetup pd (j + 1)
  obtain ⟨-, hL_phiLo, hL_phiHi, -⟩ := hTL
  have hNP : Sset.P.Nlay (Fin.last (j + 1)) = Sset.inp.Nlay := by
    rw [← (StageAux.Bridge.stage_times_eq pd (j + 1)).2.2.2.2.2.2, show (Fin.last (j + 1)) =
        ⟨j + 1, by omega⟩ from rfl,
      ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (j + 1) (j + 1) (by omega)]
    exact (ReadoutDict.inputs_Nlay W P N1 k (j + 1)).symm
  have hNinp : 0 < Sset.inp.Nlay := by rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hnum : 0 < (1 - cB.carried.aPrevTolA) * sigAt pd (j + 1 - 1) ^ 2 *
      Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd (j + 1)) -
      |(setupAt pd (j + 1)).P.A0| - RecoverBPampBoxes.oldMassB cB pd (j + 1) :=
        hst.initBS.rb_num_pos
  exact
    { aPrev_le_one := hst.initBS.rb_aPrevTolA_le_one
      chiHi_pos := hst.hitsGap.chiHiR_pos
      chiLo_pos := hst.initBS.s_chiLo_pos
      ang_lo := hst.initBS.rb_angle_nonneg
      ang_hi := hst.initBS.rb_angle_le
      num_nonneg := hnum.le
      aLo_pos := by
        unfold RecoverBPampBoxes.acoefLoBlend
        exact div_pos hnum (mul_pos hNinp (mul_pos hst.hitsGap.chiHiR_pos (Real.exp_pos _)))
      phiLo_nonneg := hL_phiLo.le
      phiHi_le := hL_phiHi.le
      Nlay_pos := hNinp
      Nlay_eq := hNP
      scale_nonneg := (hst.boxFacts.scales.tilt (j + 1) le_rfl).le }

/-- On a pre-field curve inside the assumed blend boxes, the slope ratio stays between its two blend
  bounds. -/
theorem slopeRatioB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hTL : TrackLetters P cG cB L epsS (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hSB : SlopeBandTaRec) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 8 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨8, hn⟩).lo' ≤
        ((blendList cB pd (j + 1)).get ⟨8, hn⟩).f (x t) ∧
        ((blendList cB pd (j + 1)).get ⟨8, hn⟩).f (x t) ≤
          ((blendList cB pd (j + 1)).get ⟨8, hn⟩).hi' := by
  intro pd Sset hn hG hGsol hhit cc hcc x hx hx0 hA t ht
  rw [blendList_get_eight]
  have hband : Readings.slope (blendStart pd (j + 1)) (Fin.last (j + 1)) /
      Readings.ustar pd.pr.eta (setupAt pd (j + 1)).P ((setupAt pd (j + 1)).ta pd.pr pd.th)
        (blendStart pd (j + 1)) (Fin.last (j + 1)) ∈
          Icc (1 - L.kLogCoef * epsS) (1 + L.kLogCoef * epsS) :=
    hSB ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩ hst hG hGsol
  have hL := blendTrackLetters_of_standing W L P eps epsS dev N1 k C cG cB cS K k1 j hst hTL
  obtain ⟨hL_aOld, hL_phiLo, hL_phiHi, hL_bLo, hL_seed, hL_wlo, hL_whi, hL_budget⟩ := hTL
  set mu : ℝ := L.kLogCoef * epsS
  have hmu0 : 0 < mu := hst.hitsGap.mu_pos
  have hmu1 : mu < 1 := hst.hitsGap.mu_lt_one
  have hrLoG : 0 < cG.box.rLoR := hst.hitsGap.rLoR_pos
  have h0u' := BlendPrevTiltUpperStatement.proof _ hst
  have h0l' := BlendPrevTiltLowerStatement.proof _ hst
  have h3u' := BlendPrevVorticityUpperStatement.proof _ hst
  have h3l' := BlendPrevVorticityLowerStatement.proof _ hst
  have hP : P.Admissible := hst.hP
  have hsig : ∀ kk : Fin (j + 1 + 1), kk.val + 1 ≤ j + 1 → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthd : 0 ≤ pd.th.detLo := hst.thNonneg.det
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have hs0' : 0 ≤ tiltScaleAt pd (j + 1) := (hst.boxFacts.scales.tilt (j + 1) le_rfl).le
  set ta : ℝ := Sset.ta pd.pr pd.th
  have hta0 : ta ∈ Icc ta cc := ⟨le_rfl, hcc.1⟩
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hbs : blendStart pd (j + 1) = x ta := by rw [hx0]; rfl
  have hGs : (BoxesGrowth.growthBoxes cG.box (setupAt pd (j + 1)).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1))).InRecovered (blendStart pd
        (j + 1)) := hG ta hta_mem
  have hUta : blendStart pd (j + 1) ∈ StageField.Uopen pd.th (setupAt pd (j + 1)).P := by
    rw [hbs]; exact hx.mem ta hta0
  have hcb : SteerCharts.BlendChartBudgetA cB pd (j + 1) :=
    ChartBudgetsOfStanding.blendChartBudgetA_of_standing _ hst
  have hn3 : 3 < (blendList cB pd (j + 1)).length := lt_trans (by norm_num) hn
  have hn0 : 0 < (blendList cB pd (j + 1)).length := lt_trans (by norm_num) hn
  have hWp : ∀ s ∈ Icc ta cc, |(x s).Omega (prevIdx (j + 1))| ≤
      cB.omPrevR * sigAt pd (j + 1 - 1) := by
    intro s hs
    exact abs_le.2 ⟨h3l' hn3 hG hGsol hhit cc hcc x hx hx0 hA s hs,
        h3u' hn3 hG hGsol hhit cc hcc x hx hx0 hA s hs⟩
  have hΦP : ∀ s ∈ Icc ta cc, |tiltIdx Sset.P (x s) (prevIdx (j + 1))| ≤
      cB.phiPrevR * tiltScaleAt pd (j + 1) := by
    intro s hs
    exact abs_le.2 ⟨h0l' hn0 hG hGsol hhit cc hcc x hx hx0 hA s hs,
        h0u' hn0 hG hGsol hhit cc hcc x hx hx0 hA s hs⟩
  have hw : ∀ s ∈ Icc ta cc, Readings.ramp pd.pr.eta Sset.P s (prevIdx (j + 1)) = 1 :=
    fun _ hs ↦ RecoverGTop.growth_ramp_prev_one _ hst (hta_mem.1.trans hs.1)
  have hxF : ODE.SolvesOn ((setupAt pd (j + 1)).preField pd.pr pd.th)
      ((setupAt pd (j + 1)).U pd.th) ta cc x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0 : ∀ kk : Fin (j + 1 + 1), 0 < Readings.zeta (setupAt pd (j + 1)).P (x ta) kk 1 := by
    intro kk
    rw [← hbs]
    exact HitsFromBoxes.zeta2_pos_of_confining ((BoxesGrowth.inRecovered_iff cG.box Sset.P
      (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 hGs).1 kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd hxF hA hch0
  have hNall : ∀ kk : Fin (j + 1 + 1), 0 < Sset.P.Nlay kk := by
    intro kk
    rw [show Sset.P.Nlay kk =
        N P N1 (kk.val + 1) from ReadoutAlong.stageSetup_P_Nlay W P N1 k (j + 1) kk]
    exact AffineCore.Construction.Cascade.OrderChoice.N_pos P
        (zero_lt_one.trans hst.hN1) _ (by omega)
  set aHi := RecoverBPampBoxes.acoefHiBlend cG cB pd (j + 1)
  have hacHi : ∀ s ∈ Icc ta cc, Readings.acoef pd.pr.eta Sset.P s (x s) (Fin.last (j + 1)) ≤
      aHi := fun s hs ↦
    Skeleton.StageAux.RecoverBPampBoxes.acoef_top_le_blend cG cB pd (j + 1) (by omega) s (x s) hthz
      hthl (hx.mem s hs) hη
      hL.Nlay_pos hL.Nlay_eq hL.chiLo_pos hL.ang_lo hL.ang_hi hsig hGs (hA s hs)
  have hWin := BlendReadings.blendWindows_of_assumed hP W N1 k cG cB (j + 1) (by omega) hL
      hx hbs.symm hGs
      hA hw hsig hΦP hacHi
  have haLo : 0 < RecoverBPampBoxes.acoefLoBlend cG cB pd (j + 1) := hL.aLo_pos
  have haHi0 : 0 < aHi := haLo.trans_le ((hWin.acoef_lo ta hta0).trans (hWin.acoef_hi ta hta0))
  have husLo : 0 < BlendReadings.usLoBlend cG cB pd (j + 1) aHi := by
    unfold BlendReadings.usLoBlend; exact Real.sqrt_pos.2 (div_pos hL_bLo haHi0)
  set s0 := Real.sin (BlendReadings.phiTopLoBlend cG cB pd (j + 1)) with hs0def
  have hphiHi2 : BlendReadings.phiTopHiBlend cG cB pd (j + 1) ≤ Real.pi / 2 := hL_phiHi.le
  have hwin0 := BlendReadings.tiltTop_window_blend cG cB pd (j + 1) (by omega) (x ta) hGs
      (hA ta hta0) (hΦP ta hta0)
  have hphiLo_lt : BlendReadings.phiTopLoBlend cG cB pd (j + 1) < Real.pi := by linarith
  have hs0 : 0 < s0 := by rw [hs0def]; exact Real.sin_pos_of_pos_of_lt_pi hL_phiLo hphiLo_lt
  have hsin : ∀ s ∈ Ioo ta cc, s0 ≤
      Real.sin (BoxesGrowth.tiltChart Sset.P (x s) (Fin.last (j + 1))) := by
    intro s hs
    obtain ⟨hlo, hhi⟩ := BlendReadings.tiltTop_window_blend cG cB pd (j + 1) (by omega) (x s) hGs
        (hA s (Ioo_subset_Icc_self hs)) (hΦP s (Ioo_subset_Icc_self hs))
    rw [hs0def]
    change Real.sin (BlendReadings.phiTopLoBlend cG cB pd (j + 1)) ≤
        Real.sin (tiltIdx Sset.P (x s) (Fin.last (j + 1)))
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hL_phiLo])
        (hhi.trans hphiHi2) hlo
  have hcT : 0 < Real.cos (BlendReadings.phiTopHiBlend cG cB pd (j + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hL_phiHi⟩
  have hΦPlt : cB.phiPrevA * tiltScaleAt pd (j + 1) < Real.pi / 2 := by
    have h := hcb.tilt_lt (prevIdx (j + 1)) le_rfl
    have h0 : BlendRates.oldTiltSumB cB pd (j + 1) (prevIdx (j + 1)) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h; exact h
  have hΦR0 : 0 ≤ cB.phiPrevR * tiltScaleAt pd (j + 1) := (abs_nonneg _).trans (hΦP ta hta0)
  have hΦRlt : cB.phiPrevR * tiltScaleAt pd (j + 1) < Real.pi / 2 := by
    have hRA : cB.phiPrevR < cB.phiPrevA := hst.boxFacts.strictB.phiPrev
    have := mul_le_mul_of_nonneg_right hRA.le hs0'
    linarith
  have hcP : 0 < Real.cos (cB.phiPrevR * tiltScaleAt pd (j + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΦRlt⟩
  have hΔ : ∀ s ∈ Ioo ta cc,
      |Readings.feedbackIdx pd.pr.eta Sset.P s (x s) (Fin.last (j + 1)) -
        Readings.feedbackIdx pd.pr.eta Sset.P s (x s) (prevIdx (j + 1))| ≤
        BlendReadings.feedbackDiffCap cG cB pd (j + 1) := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    refine BlendReadings.abs_feedbackDiff_le_cap cG cB pd (j + 1) (by omega) s (x s) (hcharts s hsI)
      (fun kk ↦ by unfold Readings.ramp; exact RecoverGParentCore.eta_mem_unit hP _) (hA s hsI) hGs
      hcb.vthOldLo_nonneg hcb.scale_nonneg hsig ?_ (hΦP s hsI) hcT hL.phiLo_nonneg hphiHi2 hcP
      (by linarith [hΦRlt, Real.pi_pos])
    have := hWp s hsI; rwa [Nat.add_sub_cancel] at this
  have hNtop : 0 < Sset.P.Nlay (Fin.last (j + 1)) := hNall _
  have hbud := hL_budget
  rw [Nat.add_sub_cancel] at hbud
  have hWp' : ∀ s ∈ Icc ta cc, |(x s).Omega (prevIdx (j + 1))| ≤ cB.omPrevR * sigAt pd j := by grind
  have hra' := BlendAcoefRate.acoef_logRate_blend_sharp hP cG cB (j + 1) (by omega)
      hthl hthz hthd hL
    hst.initBS.b1_aPrevTolA_lt_one hL_aOld hsig hcb.vthOldLo_nonneg hcb.scale_nonneg hxF hA hcharts
      (fun s hs ↦ hw s (Ioo_subset_Icc_self hs))
    hUta hGs hNall hWp'
  have G := BlendReadings.blendReadings_of_windows hP W N1 k cG cB (j + 1) (by omega) hWin hx
      haLo hL_bLo hNtop
    hra' hs0 hsin hΔ hmu0.le hbud
  have htarget : 0 < Sset.inp.target := hst.initBS.b_target_pos
  have hPta : Readings.Pamp (blendStart pd (j + 1)) (Fin.last (j + 1)) = Sset.inp.target := hhit
  have hbc : ∀ s ∈ Ioo ta cc, 0 ≤ Readings.bcoef Sset.P (x s) (Fin.last (j + 1)) := fun s hs ↦
    RecoverBPampBoxes.bcoef_top_nonneg_blend cG cB pd (j + 1) (by omega) (x s) hNtop.le
      (hcb.scale_nonneg (j + 1) le_rfl)
      hst.initBS.rb_phi_le hGs (hA s (Ioo_subset_Icc_self hs))
  have hPfloor : ∀ s ∈ Icc ta cc, seedAmpAt pd (j + 1) ≤
      Readings.Pamp (x s) (Fin.last (j + 1)) := by
    intro s hs
    have hb := bound_of_inAssumed_blend (hA s hs) (spec_PampTopB_mem cB pd (j + 1))
    simp only [specPampTopB] at hb
    have h1 : cB.pTopLoA * Sset.inp.target ≤ Readings.Pamp (x s) (Fin.last (j + 1)) :=
      (le_div_iff₀ htarget).1 hb.1
    exact hL_seed.trans h1
  have hS0 : 0 < seedAmpAt pd (j + 1) := hst.boxFacts.scales.seedAmp_pos
  have hus0 : 0 < ustarAt pd (j + 1) := hst.boxFacts.scales.ustar_pos
  have hΘ0 : (x ta).Theta (Fin.last (j + 1)) < 0 := by
    have : 0 < Readings.Pamp (x ta) (Fin.last (j + 1)) := by rw [← hbs, hPta]; exact htarget
    unfold Readings.Pamp at this; linarith
  have hslope0 : 0 < Readings.slope (x ta) (Fin.last (j + 1)) := by
    rw [← hbs]
    exact RecoverBPampBoxes.slope_blendStart_pos cG pd (j + 1) hrLoG hus0 hS0 hPta
      ((hPfloor ta hta0).trans_eq (by rw [← hbs, hPta]; rfl)) hGs
  have hΩ0 : (x ta).Omega (Fin.last (j + 1)) < 0 := by
    unfold Readings.slope at hslope0
    by_contra hΩ
    push Not at hΩ
    have : (x ta).Omega (Fin.last (j + 1)) / (x ta).Theta (Fin.last (j + 1)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hΩ hΘ0.le
    linarith
  have h0 : Readings.slope (x ta) (Fin.last (j + 1)) /
      Readings.ustar pd.pr.eta Sset.P ta (x ta) (Fin.last (j + 1)) ∈ Icc (1 - mu) (1 + mu) := by
    rw [← hbs]; exact hband
  have hres := SlopeSurrogate.slopeRatio_window hxF (Fin.last (j + 1)) hmu0 hmu1 husLo
      hus0 hS0 G haLo
    hbc hΘ0 hΩ0 h0 hPfloor t ht
  change cB.rLoR ≤ SlopeRatio.slopeRatio (ustarAt pd (j + 1)) (seedAmpAt pd (j + 1))
      (Fin.last (j + 1)) (x t) ∧
    SlopeRatio.slopeRatio (ustarAt pd (j + 1)) (seedAmpAt pd (j + 1)) (Fin.last (j + 1))
      (x t) ≤ cB.rHiR
  exact ⟨hL_wlo.trans hres.1, hres.2.trans hL_whi⟩

end BlendTopSlopeRatioUpperStatement

open Leaves.BlendTopSlopeRatioUpperStatement AffineCore.Skeleton.StageAux in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the slope ratio `Ω / (u*₀ Θ)` of the top layer stays at or below the upper edge of its
recovered band `[rLoR, rHiR]`. It is derived from `BlendPrevTiltUpperStatement.proof`,
`BlendPrevTiltLowerStatement.proof`, `BlendPrevVorticityUpperStatement.proof`,
`BlendPrevVorticityLowerStatement.proof`, `TrackLettersRec.proof` and `SlopeBandTaRec`. -/
theorem BlendTopSlopeRatioUpperStatement.proof (hSB : SlopeBandTaRec) :
    BlendTopSlopeRatioUpperStatement := by
  intro d hst
  have hLet := TrackLettersRec.proof d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (slopeRatioB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst
    hLet hSB hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves

end
