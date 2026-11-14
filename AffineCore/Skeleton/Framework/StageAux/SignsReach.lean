/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The growth hit comes within `taMax`

In standing, along a virtual growth run in the recovered growth boxes, the growth amplitude reaches
its target by `tin + taMaxG` (`ta_le_core`, `ta_le_of_standing`), and the whole stage then ends
before its horizon (`tb_le_thor_of_standing`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SignsReach

open Protocol Leaves HitsGrowth SlopeRatio SlopeSurrogate TopPairSign

/-- In standing, with `aPrevR ≤ 1` and the recovered growth run, `ta ≤ tin + taMaxG`. -/
private theorem ta_le_core (d : LeafData) (hst : GenStanding d)
    (haPrev : d.cG.box.aPrevR ≤ 1)
    (hrLo : 0 < d.cG.box.rLoR)
    (hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))
    (hlo0 : 0 ≤ d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last
      d.j))
    (hhi : d.cG.box.vthTopHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      Real.pi / 2)
    (hsig : ∀ k : Fin (d.j + 1), k.val + 1 ≤ d.j →
      0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).sig k)
    (hnum : 0 < (1 - d.cG.box.aPrevR) *
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).sig (BoxesGrowth.prevIdx d.j) ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last
        d.j)) -
      |(Readout.stageSetup d.pd d.j).P.A0| -
      HitsFromBoxes.oldMass d.cG.box (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j))
    (hchiHi : 0 < d.cG.box.chiHiR)
    (hus0 : 0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0)
    (hw : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (BoxesGrowth.prevIdx d.j) = 1)
    (hΘx0 : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) = (Readout.stageSetup d.pd
      d.j).inp.seed)
    (hΩx0 : (Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j) =
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * (Readout.stageSetup d.pd
        d.j).inp.seed)
    (seed_neg : (Readout.stageSetup d.pd d.j).inp.seed < 0)
    (seed_lt_target : -(Readout.stageSetup d.pd d.j).inp.seed < (Readout.stageSetup d.pd
      d.j).inp.target)
    (tilt_letters : d.cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
    (taMax_nonneg : 0 ≤ BoxesGrowth.taMaxG d.cG d.pd d.j)
    (taMax_fit : (Readout.stageSetup d.pd d.j).tin + BoxesGrowth.taMaxG d.cG d.pd d.j ≤
      (Readout.stageSetup d.pd d.j).thor)
    (gap : Real.log ((Readout.stageSetup d.pd d.j).inp.target / -(Readout.stageSetup d.pd
      d.j).inp.seed) ≤
      HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * BoxesGrowth.taMaxG
        d.cG d.pd d.j)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).virtualGrowth
        d.pd.pr d.pd.th t))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr
        d.pd.th)) :
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tin + BoxesGrowth.taMaxG d.cG d.pd d.j := by
  set pd := d.pd
  set Sset := Readout.stageSetup pd d.j
  set F := BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j with hF
  by_contra hcon
  push Not at hcon
  have htin : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htin
  set c := Sset.ta pd.pr pd.th with hc
  have hx : ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin c
      (Sset.virtualGrowth pd.pr pd.th) := hgsol.mono le_rfl hta.2
  have hrec : ∀ t ∈ Icc Sset.tin c, (BoxesGrowth.growthBoxes d.cG.box Sset.P F).InRecovered
      (Sset.virtualGrowth pd.pr pd.th t) := by
    intro t ht
    have h := hG t ht
    rw [HitsStanding.recordOf_gBoxes_of_one_le d pd hst.one_le] at h
    exact h
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hst.hP τ
  have haLo : 0 < HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F := by
    unfold HitsFromBoxes.acoefLoPoint
    exact div_pos hnum (mul_pos hN hchiHi)
  have hb : ∀ t ∈ Ioo Sset.tin c, 0 ≤ Readings.bcoef Sset.P (Sset.virtualGrowth pd.pr pd.th t)
      (Fin.last d.j) :=
    fun t ht ↦ bcoef_top_nonneg_of_inRecovered d.cG.box Sset.P F _ hst.one_le hN.le tilt_letters
      (hrec t (Ioo_subset_Icc_self ht))
  have ha : ∀ t ∈ Ioo Sset.tin c, HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F ≤
      Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) :=
    fun t ht ↦ HitsFromBoxes.acoef_top_ge_of_inRecovered d.cG.box Sset.P F pd.pr.eta t _
    hst.one_le hη
      (hw t ⟨ht.1.le, ht.2.le.trans hta.2⟩) hN haPrev hlo0 hhi hsig hnum.le (hrec t
        (Ioo_subset_Icc_self ht))
  have hr : ∀ t ∈ Icc Sset.tin c, d.cG.box.rLoR ≤
      slopeRatio F.ustar0 F.seedAmp (Fin.last d.j) (Sset.virtualGrowth pd.pr pd.th t) :=
    fun t ht ↦ (((BoxesGrowth.inRecovered_iff d.cG.box Sset.P F _).1 (hrec t
    ht)).2.2.2.2.2.2.2.2.1).1
  have hvG : Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 :=
    Protocol.StageSetup.StageLeaves.virtualGrowth_self
  have hS0 : F.seedAmp = -Sset.inp.seed := by
    change Readings.Pamp Sset.x0 (Fin.last d.j) = _
    unfold Readings.Pamp; rw [hΘx0]
  have hΘ0 : (Sset.virtualGrowth pd.pr pd.th Sset.tin).Theta (Fin.last d.j) = -F.seedAmp := by
    rw [hvG, hS0, neg_neg, hΘx0]
  have hΩ0 : (Sset.virtualGrowth pd.pr pd.th Sset.tin).Omega (Fin.last d.j) < 0 := by
    rw [hvG, hΩx0]; exact mul_neg_of_pos_of_neg hus0 seed_neg
  have hP0 : Sset.growthAmp pd.pr pd.th Sset.tin = -Sset.inp.seed := by
    rw [growthAmp_tin, Readings.Pamp, hΘx0]
  have hstart : Sset.growthAmp pd.pr pd.th Sset.tin < Sset.inp.target := by
    rw [hP0]; exact seed_lt_target
  have hS0pos : 0 < F.seedAmp := by rw [hS0]; linarith
  have hΘneg : (Sset.virtualGrowth pd.pr pd.th Sset.tin).Theta (Fin.last d.j) < 0 := by
    rw [hΘ0]; linarith
  have hac : ∀ t ∈ Ioo Sset.tin c,
      0 < Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) :=
    fun t ht ↦ haLo.trans_le (ha t ht)
  have hsg := pair_neg_of_solvesOn hx (Fin.last d.j) hac hb hΘneg hΩ0
  have hmono := Pamp_monotoneOn hx (Fin.last d.j) hac hb hΘneg hΩ0
  have htinI : Sset.tin ∈ Icc Sset.tin c := ⟨le_rfl, hta.1⟩
  have hPt0 : Readings.Pamp (Sset.virtualGrowth pd.pr pd.th Sset.tin) (Fin.last d.j) = F.seedAmp
      := by
    unfold Readings.Pamp; rw [hΘ0, neg_neg]
  have hPfloor : ∀ t ∈ Icc Sset.tin c, F.seedAmp ≤ Readings.Pamp (Sset.virtualGrowth pd.pr pd.th
      t) (Fin.last d.j) :=
    fun t ht ↦ hPt0 ▸ hmono htinI ht ht.1
  have hP : ∀ t ∈ Icc Sset.tin c, 0 < Sset.growthAmp pd.pr pd.th t := fun t ht ↦ (hsg t ht).2.2.1
  have hrate : ∀ t ∈ Ioo Sset.tin c,
      HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F * d.cG.box.rLoR * F.ustar0 ≤
        Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) *
          Readings.slope (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hΘ : (Sset.virtualGrowth pd.pr pd.th t).Theta (Fin.last d.j) ≤ -(F.seedAmp / 2) := by
      have := hPfloor t ht'
      unfold Readings.Pamp at this
      linarith
    have hu : d.cG.box.rLoR * F.ustar0 ≤ Readings.slope (Sset.virtualGrowth pd.pr pd.th t)
        (Fin.last d.j) := by
      have h := hr t ht'
      rw [slopeRatio_eq_of_le (Fin.last d.j) hΘ, le_div_iff₀ hus0] at h
      exact h
    calc HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F * d.cG.box.rLoR * F.ustar0
        = HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F * (d.cG.box.rLoR * F.ustar0) := by ring
      _ ≤ Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) *
          Readings.slope (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) :=
        mul_le_mul (ha t ht) hu (by positivity) (hac t ht).le
  have htarget : 0 < Sset.inp.target := (hP Sset.tin htinI).trans hstart
  rw [← hP0] at gap
  have hfit' := target_le_start_mul_exp (hP Sset.tin htinI) htarget gap
  have hreach := target_le_growthAmp pd.pr pd.th Sset hx hP hrate taMax_nonneg hcon.le hfit'
  have hle : Sset.ta pd.pr pd.th ≤ Sset.tin + BoxesGrowth.taMaxG d.cG pd d.j :=
    ODE.hitTime_le_of_le ⟨by linarith, taMax_fit⟩ hreach
  linarith

/-- In standing, with the recovered growth run, `ta ≤ tin + taMax` of the record. -/
private theorem ta_le_of_standing (d : LeafData) (hst : GenStanding d)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).virtualGrowth
        d.pd.pr d.pd.th t))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr
        d.pd.th)) :
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tin + (recordOf d).taMax d.pd d.j := by
  rw [HitsStanding.recordOf_taMax_of_one_le d d.pd hst.one_le]
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    have hf := hst.hitsGap
    have hGF := hst.growthFacts
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hidx := (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hPF := InitGeneric.planting_facts_of_hypH hst.hH hidx
    have hnum := hf.floor_num_pos
    have hgap := hf.gap
    exact ta_le_core _ hst hf.aPrevR_le_one hf.rLoR_pos hGF.nlay_pos
      hf.vthTopLo_nonneg hf.vthTopHi_le hf.sig_pos hnum hf.chiHiR_pos hf.ustar0_pos
      (fun t ht ↦ PlantingSlopeAt.ramp_parent_eq_one_of_le hst.hH hst.hP ht.1)
      hPF.top_Theta hPF.top_Omega hGF.seed_neg hGF.seed_lt_target hGF.tilt_letters hGF.taMax_nonneg
      hGF.taMax_fit hgap hG hgsol

/-- In standing, with the recovered growth run, the stage ends before its horizon. -/
theorem tb_le_thor_of_standing (d : LeafData) (hst : GenStanding d)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).virtualGrowth
        d.pd.pr d.pd.th t))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr
        d.pd.th)) :
    (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ≤ (Readout.stageSetup d.pd d.j).thor := by
  have hj := hst.one_le
  have hta := ta_le_of_standing d hst hG hgsol
  rw [HitsStanding.recordOf_taMax_of_one_le d d.pd hj] at hta
  obtain ⟨ε', hε', hrate, hcoef⟩ := hst.growthFacts.fit
  have hfitAll : 0 < BoxesGrowth.taMaxG d.cG d.pd d.j ∧
      BoxesGrowth.taMaxG d.cG d.pd d.j + (Readout.stageSetup d.pd d.j).inp.blendLen /
        (Readout.stageSetup d.pd d.j).inp.Gam + (Readout.stageSetup d.pd d.j).inp.steerLen /
        (Readout.stageSetup d.pd d.j).inp.Gam ≤ (Readout.stageSetup d.pd d.j).inp.horizon :=
    BoxesGrowth.fit_taMaxG hj d.cG hst.hcG.taMaxCoef_pos hε' hst.sched.logGain_pos
      hst.sched.Gam_pos (hst.hH.sigma_pos _ (by omega)) hrate hcoef
  change (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th +
      (Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam +
      (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam ≤
    (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon
  linarith [hfitAll.2]

end SignsReach
end StageAux
end Skeleton
end AffineCore
