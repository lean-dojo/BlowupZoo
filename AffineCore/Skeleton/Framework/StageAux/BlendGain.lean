/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

public import AffineCore.Skeleton.Framework.StageAux.BlendTrackReadback
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The gain of the newest layer over the blend

Over the blend `[ta, t1]` the amplitude of the newest layer grows by one more e-fold, up to a
relative error. `gain_of_recovered` shows that `log(Pamp(t1) / Pamp(ta))` lies in
`[1 - kBlendGain εs, 1 + kBlendGain εs]` when the pre-steer stays in the recovered blend boxes and
the growth ended on target with the slope near `ustar`. The arithmetic `gain_arith` merges two
relative tolerances into one.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace AffineCore.Skeleton.StageAux.BlendGain

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.BlendRates AffineCore.Skeleton.StageAux.BlendTrackReadback

/-- `sqrt(a b) = a sqrt(b / a)` for `a > 0`. -/
private theorem sqrt_mul_eq_mul_sqrt_div {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a * b) = a * Real.sqrt (b / a) := by
  have h : a * b = a ^ 2 * (b / a) := by field_simp
  rw [h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-- If `y` lies between `(1 - kL εs)(1 - kG εs)` and `(1 + kL εs)(1 + kG εs)` with `kL ≤ kT`,
`kG εs ≤ 1` and `kG + kT + kG kT ≤ kBG`, then `|y - 1| ≤ kBG εs`. -/
private theorem gain_arith {kG kT kL kBG εs y : ℝ} (hεs : 0 ≤ εs) (hε1 : εs ≤ 1)
    (hkG : 0 ≤ kG) (hkT : 0 ≤ kT)
    (hLT : kL ≤ kT) (hG1 : kG * εs ≤ 1) (hdom : kG + kT + kG * kT ≤ kBG)
    (hlo : (1 - kL * εs) * (1 - kG * εs) ≤ y) (hhi : y ≤ (1 + kL * εs) * (1 + kG * εs)) :
    1 - kBG * εs ≤ y ∧ y ≤ 1 + kBG * εs := by
  have hLT' : kL * εs ≤ kT * εs := mul_le_mul_of_nonneg_right hLT hεs
  have hG0 : 0 ≤ kG * εs := mul_nonneg hkG hεs
  have hT0 : 0 ≤ kT * εs := mul_nonneg hkT hεs
  have hprod : kG * εs * (kT * εs) ≤ kG * kT * εs := by
    have : kG * kT * εs * εs ≤ kG * kT * εs * 1 :=
      mul_le_mul_of_nonneg_left hε1 (mul_nonneg (mul_nonneg hkG hkT) hεs)
    nlinarith
  have hdom' : (kG + kT + kG * kT) * εs ≤ kBG * εs := mul_le_mul_of_nonneg_right hdom hεs
  constructor
  · have h1 : (1 - kT * εs) * (1 - kG * εs) ≤ (1 - kL * εs) * (1 - kG * εs) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · have h1 : (1 + kL * εs) * (1 + kG * εs) ≤ (1 + kT * εs) * (1 + kG * εs) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-- In standing, the track letters of the leaf give the track letters of the blend readings at
stage `j`. -/
private theorem trackLetters_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) :
    BlendReadings.TrackLetters d.cG d.cB d.pd d.j := by
  have hj : 1 ≤ d.j := hst.one_le
  obtain ⟨-, hL_phiLo, hL_phiHi, -, -, -, -, -⟩ := hTL
  have hNP : (setupAt d.pd d.j).P.Nlay (Fin.last d.j) = (setupAt d.pd d.j).inp.Nlay := by
    have h1 := ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega)
    rw [(Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).2.2.2.2.2.2,
      ← ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j] at h1
    exact h1
  have hNinp : 0 < (setupAt d.pd d.j).inp.Nlay := by rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hs0' : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hnum : 0 < (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
      Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) -
      |(setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j := hst.initBS.rb_num_pos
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
      scale_nonneg := hs0' }

/-- The rate `a sl` of `log Pamp` along a slope window: if `a ∈ [aLo, aHi]`, `b ∈ [bLo, bHi]` with
`aLo, bLo > 0`, `(1 - k) G ≤ √(aLo bLo)`, `√(aHi bHi) ≤ (1 + k) G` and `sl` lies within relative
error `mu < 1` of `√(b / a)`, then `a sl ∈ [(1 - mu)(1 - k) G, (1 + mu)(1 + k) G]`. -/
private theorem mul_slope_window {a b aLo aHi bLo bHi sl mu k G : ℝ} (haLo : 0 < aLo)
    (hbLo : 0 < bLo) (ha : aLo ≤ a) (ha' : a ≤ aHi) (hb : bLo ≤ b) (hb' : b ≤ bHi)
    (hglo : (1 - k) * G ≤ Real.sqrt (aLo * bLo)) (hghi : Real.sqrt (aHi * bHi) ≤ (1 + k) * G)
    (hlo : (1 - mu) * Real.sqrt (b / a) ≤ sl) (hhi : sl ≤ (1 + mu) * Real.sqrt (b / a))
    (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) :
    (1 - mu) * (1 - k) * G ≤ a * sl ∧ a * sl ≤ (1 + mu) * (1 + k) * G := by
  have ha0 : 0 < a := haLo.trans_le ha
  have hb0 : 0 < b := hbLo.trans_le hb
  have hγ : Real.sqrt (a * b) = a * Real.sqrt (b / a) := sqrt_mul_eq_mul_sqrt_div ha0
  have hglo' : (1 - k) * G ≤ a * Real.sqrt (b / a) := by
    rw [← hγ]; exact hglo.trans (Real.sqrt_le_sqrt (mul_le_mul ha hb hbLo.le ha0.le))
  have hghi' : a * Real.sqrt (b / a) ≤ (1 + k) * G := by
    rw [← hγ]; exact (Real.sqrt_le_sqrt (mul_le_mul ha' hb' hb0.le (ha0.le.trans ha'))).trans hghi
  constructor
  · calc (1 - mu) * (1 - k) * G = (1 - mu) * ((1 - k) * G) := by ring
      _ ≤ (1 - mu) * (a * Real.sqrt (b / a)) := mul_le_mul_of_nonneg_left hglo' (by linarith)
      _ = a * ((1 - mu) * Real.sqrt (b / a)) := by ring
      _ ≤ a * sl := mul_le_mul_of_nonneg_left hlo ha0.le
  · calc a * sl ≤ a * ((1 + mu) * Real.sqrt (b / a)) := mul_le_mul_of_nonneg_left hhi ha0.le
      _ = (1 + mu) * (a * Real.sqrt (b / a)) := by ring
      _ ≤ (1 + mu) * ((1 + k) * G) := mul_le_mul_of_nonneg_left hghi' (by linarith)
      _ = (1 + mu) * (1 + k) * G := by ring

/-- Mean value step over a window of length `1 / G`: if `f' ∈ [lo G, hi G]` on `(ta, ta + 1 / G)`
and `f` is continuous on the closed window, then `f(ta + 1 / G) - f(ta) ∈ [lo, hi]`. -/
private theorem sub_mem_of_deriv_window {f f' : ℝ → ℝ} {ta t1 G lo hi : ℝ} (hG : 0 < G)
    (ht1 : t1 = ta + 1 / G) (hfc : ContinuousOn f (Icc ta t1))
    (hder : ∀ s ∈ Ioo ta t1, HasDerivAt f (f' s) s)
    (hw : ∀ s ∈ Ioo ta t1, lo * G ≤ f' s ∧ f' s ≤ hi * G) :
    lo ≤ f t1 - f ta ∧ f t1 - f ta ≤ hi := by
  have hlt : ta < t1 := by rw [ht1]; linarith [one_div_pos.2 hG]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hder
  have hlen : t1 - ta = 1 / G := by rw [ht1]; ring
  have hgain : f t1 - f ta = f' c / G := by
    rw [hslope, hlen]; field_simp
  rw [hgain]
  obtain ⟨hlo, hhi⟩ := hw c hc
  exact ⟨by rw [le_div_iff₀ hG]; linarith, by rw [div_le_iff₀ hG]; linarith⟩

/-- In standing, the tilt allowance `phiPrevR s` of the layer below the newest is below `π / 2`. -/
private theorem phiPrevR_mul_lt_pi_div_two (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    d.cB.phiPrevR * tiltScaleAt d.pd d.j < Real.pi / 2 := by
  have hcb : SteerCharts.BlendChartBudgetA d.cB d.pd d.j :=
    ChartBudgetsOfStanding.blendChartBudgetA_of_standing _ hst
  have hs0' : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hΦPlt : d.cB.phiPrevA * tiltScaleAt d.pd d.j < Real.pi / 2 := by
    have h := hcb.tilt_lt (prevIdx d.j) le_rfl
    have h0 : BlendRates.oldTiltSumB d.cB d.pd d.j (prevIdx d.j) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h; exact h
  have hRA : d.cB.phiPrevR < d.cB.phiPrevA := hst.boxFacts.strictB.phiPrev
  have := mul_le_mul_of_nonneg_right hRA.le hs0'
  linarith

/-- On the blend, `sin` of the newest tilt chart stays above `sin phiTopLo`, from the window of the
newest tilt at a state in the assumed blend boxes with the tilt of the layer below in its box. -/
private theorem sin_phiTopLo_le_sin_tiltChart (d : Leaves.LeafData) (hj : 1 ≤ d.j)
    (hL_phiLo : 0 < BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j)
    (hphiHi2 : BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j ≤ Real.pi / 2)
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    {y : StageState (d.j + 1)} (hA : (blendBoxes d.cB d.pd d.j).InAssumed y)
    (hΦP : |tiltIdx (setupAt d.pd d.j).P y (prevIdx d.j)| ≤ d.cB.phiPrevR * tiltScaleAt d.pd d.j) :
    Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
      Real.sin (BoxesGrowth.tiltChart (setupAt d.pd d.j).P y (Fin.last d.j)) := by
  obtain ⟨hlo, hhi⟩ := BlendReadings.tiltTop_window_blend d.cG d.cB d.pd d.j hj y hGs hA hΦP
  change Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
    Real.sin (tiltIdx (setupAt d.pd d.j).P y (Fin.last d.j))
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hL_phiLo])
      (hhi.trans hphiHi2) hlo

/-- The blend gain in standing: if the pre-steer solves the pre-steer field on `[ta, t1]` from the
blend start and stays in the recovered blend boxes, the blend start lies in the recovered growth
boxes with the amplitude on target and the slope within its window around `ustar`, and the track
letters hold, then `log(Pamp(t1) / Pamp(ta)) ∈ [1 - kBlendGain εs, 1 + kBlendGain εs]` for the
newest layer. -/
theorem gain_of_recovered (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hsol : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).U d.pd.th)
      ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hpre0 : (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
      blendStart d.pd d.j)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    (hhit : Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) = (setupAt d.pd d.j).inp.target)
    (hSB : Readings.slope (blendStart d.pd d.j) (Fin.last d.j) /
        Readings.ustar d.pd.pr.eta (setupAt d.pd d.j).P ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
          (blendStart d.pd d.j) (Fin.last d.j) ∈
      Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j)
    (hXL : Letters d) :
    Real.log (Readings.Pamp ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th
          ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) /
        Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j)) ∈
      Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS) := by
  have hj : 1 ≤ d.j := hst.one_le
  have hεs : 0 < d.epsS := hst.hεs
  have hP : d.P.Admissible := hst.hP
  set pd := d.pd
  set ta : ℝ := (setupAt pd d.j).ta pd.pr pd.th with hta_def
  set t1 : ℝ := (setupAt pd d.j).t1 pd.pr pd.th with ht1_def
  set x : ℝ → StageState (d.j + 1) := (setupAt pd d.j).preSteer pd.pr pd.th
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthd : 0 ≤ pd.th.detLo := hst.thNonneg.det
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have hsig : ∀ kk : Fin (d.j + 1), kk.val + 1 ≤ d.j → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  set mu : ℝ := d.L.kLogCoef * d.epsS
  have hmu0 : 0 < mu := hst.hitsGap.mu_pos
  have hmu1 : mu < 1 := hst.hitsGap.mu_lt_one
  have hrLoG : 0 < d.cG.box.rLoR := hst.hitsGap.rLoR_pos
  have hL := trackLetters_of_standing d hst hTL
  obtain ⟨hL_aOld, hL_phiLo, hL_phiHi, hL_bLo, hL_seed, hL_wlo, _, hL_budget⟩ := hTL
  have hGam : 0 < (setupAt pd d.j).inp.Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have ht1_eq : t1 = ta + 1 / (setupAt pd d.j).inp.Gam := by rfl
  have hta_lt : ta < t1 := by rw [ht1_eq]; linarith [one_div_pos.2 hGam]
  have hta01 : ta ∈ Icc ta t1 := ⟨le_rfl, hta_lt.le⟩
  have hx : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th) ((setupAt pd d.j).U pd.th)
      ta t1 x := hsol
  have hbs : blendStart pd d.j = x ta := hpre0.symm
  have hwf := BoxesGenericWF.blendBoxes_wellFormed d.cB pd d.j hj hst.thNonneg hst.boxFacts.insideB
    hst.boxFacts.strictB hst.boxFacts.scales
  have hA : ∀ s ∈ Icc ta t1, (blendBoxes d.cB pd d.j).InAssumed (x s) := by
    intro s hs i
    have hR := hpre s hs
    exact ⟨(hwf.lo_strict i).le.trans (hR.2 i).1, (hR.2 i).2.trans (hwf.hi_strict i).le⟩
  have hUta : blendStart pd d.j ∈ StageField.Uopen pd.th (setupAt pd d.j).P := by
    rw [hbs]; exact hx.mem ta hta01
  have hcb : SteerCharts.BlendChartBudgetA d.cB pd d.j :=
    ChartBudgetsOfStanding.blendChartBudgetA_of_standing _ hst
  have hWp : ∀ s ∈ Icc ta t1, |(x s).Omega (prevIdx d.j)| ≤ d.cB.omPrevR * sigAt pd (d.j - 1) := by
    intro s hs
    have h3 := SteerCharts.bound_of_inRecovered_blend (hpre s hs) (spec_OmegaPrevB_mem d.cB pd d.j)
    simp only [specOmegaPrevB] at h3
    exact abs_le.2 ⟨by linarith [h3.1], h3.2⟩
  have hΦP : ∀ s ∈ Icc ta t1, |tiltIdx (setupAt pd d.j).P (x s) (prevIdx d.j)| ≤
      d.cB.phiPrevR * tiltScaleAt pd d.j := fun s hs ↦
    abs_le.2 (SteerCharts.bound_of_inRecovered_blend (hpre s hs) (spec_phiPrevB_mem d.cB pd d.j))
  have hta_mem : (setupAt pd d.j).tin ≤ ta := (ODE.hitTime_mem hst.initBS.b_tin_le_thor).1
  have hw : ∀ s ∈ Icc ta t1, Readings.ramp pd.pr.eta (setupAt pd d.j).P s (prevIdx d.j) = 1 :=
    fun s hs ↦ RecoverGParent.ramp_prev_eq_one_of d hst (hta_mem.trans hs.1)
  have hxF : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th)
      ((setupAt pd d.j).U pd.th) ta t1 x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0 : ∀ kk : Fin (d.j + 1), 0 < Readings.zeta (setupAt pd d.j).P (x ta) kk 1 := by
    intro kk
    rw [← hbs]
    exact HitsFromBoxes.zeta2_pos_of_confining
        ((BoxesGrowth.inRecovered_iff d.cG.box (setupAt pd d.j).P
      (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j) _).1 hGs).1 kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd hxF hA hch0
  have hNall : ∀ kk : Fin (d.j + 1), 0 < (setupAt pd d.j).P.Nlay kk := by
    intro kk
    rw [show (setupAt pd d.j).P.Nlay kk = N d.P d.N1 (kk.val + 1) from
      ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j kk]
    exact AffineCore.Construction.Cascade.OrderChoice.N_pos d.P
        (zero_lt_one.trans hst.hN1) _ (by omega)
  set aHi := RecoverBPampBoxes.acoefHiBlend d.cG d.cB pd d.j
  have hacHi : ∀ s ∈ Icc ta t1,
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) ≤ aHi :=
    fun s hs ↦ RecoverBPampBoxes.acoef_top_le_blend d.cG d.cB pd d.j hj s (x s) hthz
      hthl (hx.mem s hs)
      hη hL.Nlay_pos hL.Nlay_eq hL.chiLo_pos hL.ang_lo hL.ang_hi hsig hGs (hA s hs)
  have hWin := BlendReadings.blendWindows_of_assumed hP d.W d.N1 d.k d.cG d.cB d.j hj hL hx
      hbs.symm hGs hA hw hsig
    hΦP hacHi
  have haLo : 0 < RecoverBPampBoxes.acoefLoBlend d.cG d.cB pd d.j := hL.aLo_pos
  have haHi0 : 0 < aHi := haLo.trans_le ((hWin.acoef_lo ta hta01).trans (hWin.acoef_hi ta hta01))
  have husLo : 0 < BlendReadings.usLoBlend d.cG d.cB pd d.j aHi := by
    unfold BlendReadings.usLoBlend; exact Real.sqrt_pos.2 (div_pos hL_bLo haHi0)
  have hra := BlendAcoefRate.acoef_logRate_blend_sharp hP d.cG d.cB d.j hj hthl hthz hthd hL
    hst.initBS.b1_aPrevTolA_lt_one hL_aOld hsig hcb.vthOldLo_nonneg hcb.scale_nonneg hxF hA hcharts
    (fun s hs ↦ hw s (Ioo_subset_Icc_self hs)) hUta hGs hNall hWp
  set s0 := Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB pd d.j) with hs0def
  have hphiHi2 : BlendReadings.phiTopHiBlend d.cG d.cB pd d.j ≤ Real.pi / 2 := hL_phiHi.le
  have hwin0 := BlendReadings.tiltTop_window_blend d.cG d.cB pd d.j hj (x ta) hGs
      (hA ta hta01) (hΦP ta hta01)
  have hphiLo_lt : BlendReadings.phiTopLoBlend d.cG d.cB pd d.j < Real.pi := by linarith
  have hs0 : 0 < s0 := by rw [hs0def]; exact Real.sin_pos_of_pos_of_lt_pi hL_phiLo hphiLo_lt
  have hsin : ∀ s ∈ Ioo ta t1, s0 ≤
      Real.sin (BoxesGrowth.tiltChart (setupAt pd d.j).P (x s) (Fin.last d.j)) := fun s hs ↦
    sin_phiTopLo_le_sin_tiltChart d hj hL_phiLo hphiHi2 hGs (hA s (Ioo_subset_Icc_self hs))
      (hΦP s (Ioo_subset_Icc_self hs))
  have hcT : 0 < Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hL.phiLo_nonneg, hwin0.1, hwin0.2], hL_phiHi⟩
  have hΦRlt : d.cB.phiPrevR * tiltScaleAt pd d.j < Real.pi / 2 :=
    phiPrevR_mul_lt_pi_div_two d hst
  have hΦR0 : 0 ≤ d.cB.phiPrevR * tiltScaleAt pd d.j := (abs_nonneg _).trans (hΦP ta hta01)
  have hcP : 0 < Real.cos (d.cB.phiPrevR * tiltScaleAt pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΦRlt⟩
  have hΔ : ∀ s ∈ Ioo ta t1,
      |Readings.feedbackIdx pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) -
        Readings.feedbackIdx pd.pr.eta (setupAt pd d.j).P s (x s) (prevIdx d.j)| ≤
        BlendReadings.feedbackDiffCap d.cG d.cB pd d.j := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    exact BlendReadings.abs_feedbackDiff_le_cap d.cG d.cB pd d.j hj s (x s) (hcharts s hsI)
      (fun kk ↦ by unfold Readings.ramp; exact RecoverGParentCore.eta_mem_unit hP _) (hA s hsI) hGs
      hcb.vthOldLo_nonneg hcb.scale_nonneg hsig (hWp s hsI) (hΦP s hsI) hcT
        hL.phiLo_nonneg hphiHi2 hcP
      (by linarith [hΦRlt, Real.pi_pos])
  have hNtop : 0 < (setupAt pd d.j).P.Nlay (Fin.last d.j) := hNall _
  have G := BlendReadings.blendReadings_of_windows hP d.W d.N1 d.k d.cG d.cB d.j hj hWin hx
      haLo hL_bLo hNtop
    hra hs0 hsin hΔ hmu0.le hL_budget
  have htarget : 0 < (setupAt pd d.j).inp.target := hst.initBS.b_target_pos
  have hbc : ∀ s ∈ Ioo ta t1, 0 ≤ Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j) :=
    fun s hs ↦ (hL_bLo.le).trans (hWin.bcoef_lo s (Ioo_subset_Icc_self hs))
  have hPfloor : ∀ s ∈ Icc ta t1, seedAmpAt pd d.j ≤ Readings.Pamp (x s) (Fin.last d.j) := by
    intro s hs
    have hb := bound_of_inAssumed_blend (hA s hs) (spec_PampTopB_mem d.cB pd d.j)
    simp only [specPampTopB] at hb
    exact hL_seed.trans ((le_div_iff₀ htarget).1 hb.1)
  have hS0 : 0 < seedAmpAt pd d.j := hst.boxFacts.scales.seedAmp_pos
  have hus0 : 0 < ustarAt pd d.j := hst.boxFacts.scales.ustar_pos
  have hΘ0 : (x ta).Theta (Fin.last d.j) < 0 := by
    have : 0 < Readings.Pamp (x ta) (Fin.last d.j) := by rw [← hbs, hhit]; exact htarget
    unfold Readings.Pamp at this; linarith
  have hslope0 : 0 < Readings.slope (x ta) (Fin.last d.j) := by
    rw [← hbs]
    exact RecoverBPampBoxes.slope_blendStart_pos d.cG pd d.j hrLoG hus0 hS0 hhit
      ((hPfloor ta hta01).trans_eq (by rw [← hbs, hhit])) hGs
  have hΩ0 : (x ta).Omega (Fin.last d.j) < 0 := by
    unfold Readings.slope at hslope0
    exact ((div_pos_iff.1 hslope0).resolve_left fun h ↦ lt_asymm hΘ0 h.2).1
  have h0 : Readings.slope (x ta) (Fin.last d.j) /
      Readings.ustar pd.pr.eta (setupAt pd d.j).P ta (x ta) (Fin.last d.j) ∈
        Icc (1 - mu) (1 + mu) := by
    grind
  have hac : ∀ s ∈ Ioo ta t1, 0 <
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) :=
    fun s hs ↦ haLo.trans_le (G.acoef_lo s hs)
  have hsg := TopPairSign.pair_neg_of_solvesOn hxF (Fin.last d.j) hac hbc hΘ0 hΩ0
  have hΘne : ∀ s ∈ Icc ta t1, (x s).Theta (Fin.last d.j) ≠ 0 := fun s hs ↦ (hsg s hs).1.ne
  have hband := SlopeSurrogate.band_of_stepG hxF (Fin.last d.j) hmu0 hmu1 husLo G haLo hΘne hbc h0
  set f : ℝ → ℝ := fun s ↦ Real.log (Readings.Pamp (x s) (Fin.last d.j))
  set f' : ℝ → ℝ := fun s ↦ Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) *
      (x s).Omega (Fin.last d.j) / (x s).Theta (Fin.last d.j) with hf'
  have hder : ∀ s ∈ Ioo ta t1, HasDerivAt f (f' s) s := fun s hs ↦
    Along.hasDerivAt_logP hxF hs (Fin.last d.j) (hsg s (Ioo_subset_Icc_self hs)).1
  have hfc : ContinuousOn f (Icc ta t1) := by
    have hP : ContinuousOn (fun s ↦ Readings.Pamp (x s) (Fin.last d.j)) (Icc ta t1) := by
      unfold Readings.Pamp
      exact ((StageState.continuous_Theta _).comp_continuousOn hx.cont).neg
    exact hP.log (fun s hs ↦ (hsg s hs).2.2.1.ne')
  have hf'win : ∀ s ∈ Ioo ta t1,
      (1 - mu) * (1 - d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam ≤ f' s ∧
        f' s ≤ (1 + mu) * (1 + d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hf's : f' s = Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) *
        Readings.slope (x s) (Fin.last d.j) := by
      rw [hf']; unfold Readings.slope; ring
    rw [hf's]
    exact mul_slope_window haLo hL_bLo (hWin.acoef_lo s hsI) (hWin.acoef_hi s hsI)
      (hWin.bcoef_lo s hsI) (hWin.bcoef_hi s hsI) hXL.gam_lo hXL.gam_hi (hband s hsI).1
      (hband s hsI).2 hmu0.le hmu1
  have hP1 : 0 < Readings.Pamp (x t1) (Fin.last d.j) := (hsg t1 ⟨hta_lt.le, le_rfl⟩).2.2.1
  have hP0 : 0 < Readings.Pamp (x ta) (Fin.last d.j) := (hsg ta hta01).2.2.1
  rw [hbs, Real.log_div hP1.ne' hP0.ne']
  change f t1 - f ta ∈ Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS)
  have hG1 : d.L.kGamma * d.epsS ≤ 1 := by
    linarith [hst.hsmall.gamma_eps, hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))]
  obtain ⟨hlo', hhi'⟩ := sub_mem_of_deriv_window hGam ht1_eq hfc hder hf'win
  exact gain_arith hεs.le hXL.epsS_le_one hst.hL.kGamma_pos.le hst.hL.kTrack_pos.le
    hst.hDom.kLogCoef_le_kTrack hG1 hst.hDom.kBlendGain_dom hlo' hhi'

end AffineCore.Skeleton.StageAux.BlendGain

end
