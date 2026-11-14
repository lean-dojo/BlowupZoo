/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.HitsRatio
import AffineCore.Skeleton.Framework.StageAux.HitsSigns

import AffineCore.Skeleton.Framework.StageAux.HitsGrowth
public import AffineCore.Skeleton.Leaves.R05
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
# The hit of the target for leaf data in standing

`hits_of_standing_boxes`: for leaf data in standing, if the growth boxes are recovered along the
growth flow and the rate floor `HitsFromBoxes.acoefLoPoint rLoR u*₀` times `taMaxG` covers the log
gap, the growth amplitude reaches the target within `taMaxG` and is strictly increasing. The first
lemmas identify the growth boxes and `taMax` of `recordOf`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsStanding

open Protocol Leaves HitsGrowth SlopeRatio

/-- For `j ≥ 1` the growth boxes of `recordOf` are `BoxesGrowth.growthBoxes` with the leaf
constants. -/
theorem recordOf_gBoxes_of_one_le (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).gBoxes pd j =
      BoxesGrowth.growthBoxes d.cG.box (Readout.stageSetup pd j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap pd j) := by
  obtain ⟨ i, rfl ⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [recordOf_gBoxes_succ, BoxesGrowth.growthBoxes_ofStage]

/-- For `j ≥ 1` the growth time bound of `recordOf` is `taMaxG`. -/
theorem recordOf_taMax_of_one_le (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).taMax pd j = BoxesGrowth.taMaxG d.cG pd j := by
  obtain ⟨ i, rfl ⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

/-- For leaf data in standing with the growth boxes recovered and the rate floor covering the log
gap in `taMaxG`, the growth amplitude hits the target by `tin + taMaxG` and is strictly
increasing. -/
theorem hits_of_standing_boxes (d : LeafData) (hst : GenStanding d)
    (haPrev : d.cG.box.aPrevR ≤ 1) (hrLo : 0 < d.cG.box.rLoR)
    (hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))
    (hlo0 : 0 ≤ d.cG.box.vthTopLoR *
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
    (hhi : d.cG.box.vthTopHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s
      (Fin.last d.j) ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (d.j + 1), k.val + 1 ≤ d.j →
      0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).sig k)
    (hnum : 0 < (1 - d.cG.box.aPrevR) * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).sig
      (BoxesGrowth.prevIdx d.j) ^ 2 *
        Real.sin (d.cG.box.vthTopLoR *
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) -
      |(Readout.stageSetup d.pd d.j).P.A0| -
          HitsFromBoxes.oldMass d.cG.box (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j))
    (hchiHi : 0 < d.cG.box.chiHiR)
    (hus0 : 0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0)
    (hw : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (BoxesGrowth.prevIdx d.j) = 1)
    (hΘx0 : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) =
          (Readout.stageSetup d.pd d.j).inp.seed)
    (hΩx0 : (Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j) =
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          (Readout.stageSetup d.pd d.j).inp.seed)
    (seed_neg : (Readout.stageSetup d.pd d.j).inp.seed < 0)
    (seed_lt_target : -(Readout.stageSetup d.pd d.j).inp.seed <
          (Readout.stageSetup d.pd d.j).inp.target)
    (tilt_letters : d.cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
    (taMax_nonneg : 0 ≤ BoxesGrowth.taMaxG d.cG d.pd d.j)
    (taMax_fit : (Readout.stageSetup d.pd d.j).tin + BoxesGrowth.taMaxG d.cG d.pd d.j ≤
      (Readout.stageSetup d.pd d.j).thor)
    (gap : Real.log ((Readout.stageSetup d.pd d.j).inp.target /
          -(Readout.stageSetup d.pd d.j).inp.seed) ≤
      HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          BoxesGrowth.taMaxG d.cG d.pd d.j) :
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    (∀ t ∈ Icc Sset.tin Sset.thor,
        ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
      ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
        (Sset.virtualGrowth pd.pr pd.th) →
      Sset.growthAmp pd.pr pd.th Sset.tin < Sset.inp.target ∧
        Sset.inp.target ≤ Sset.growthAmp pd.pr pd.th (Sset.tin + (recordOf d).taMax pd d.j) ∧
        StrictMonoOn (Sset.growthAmp pd.pr pd.th) (Icc Sset.tin Sset.thor) := by
  intro pd Sset hrec hx
  rw [recordOf_gBoxes_of_one_le d pd hst.one_le] at hrec
  rw [recordOf_taMax_of_one_le d pd hst.one_le]
  set F := BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j with hF
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hst.hP τ
  have haLo : 0 < HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F := by
    unfold HitsFromBoxes.acoefLoPoint
    exact div_pos hnum (mul_pos hN hchiHi)
  have hb : ∀ t ∈ Ioo Sset.tin Sset.thor, 0 ≤
      Readings.bcoef Sset.P (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) :=
    fun t ht ↦ bcoef_top_nonneg_of_inRecovered d.cG.box Sset.P F _ hst.one_le hN.le tilt_letters
      (hrec t (Ioo_subset_Icc_self ht))
  have ha : ∀ t ∈ Ioo Sset.tin Sset.thor, HitsFromBoxes.acoefLoPoint d.cG.box Sset.P F ≤
      Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t) (Fin.last d.j) :=
    fun t ht ↦ HitsFromBoxes.acoef_top_ge_of_inRecovered d.cG.box Sset.P F pd.pr.eta t
      _ hst.one_le hη
      (hw t (Ioo_subset_Icc_self ht)) hN haPrev hlo0 hhi hsig hnum.le
        (hrec t (Ioo_subset_Icc_self ht))
  have hr : ∀ t ∈ Icc Sset.tin Sset.thor, d.cG.box.rLoR ≤
      slopeRatio F.ustar0 F.seedAmp (Fin.last d.j) (Sset.virtualGrowth pd.pr pd.th t) :=
    fun t ht ↦
      (((BoxesGrowth.inRecovered_iff d.cG.box Sset.P F _).1 (hrec t ht)).2.2.2.2.2.2.2.2.1).1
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
  rw [← hP0] at gap
  exact HitsRatio.hits_of_ratio_window pd.pr pd.th Sset hus0 (by rw [hS0]; linarith) hrLo haLo hx
      hr ha hb hΘ0 hΩ0
    hstart taMax_nonneg taMax_fit gap

end HitsStanding
end StageAux
end Skeleton
end AffineCore
