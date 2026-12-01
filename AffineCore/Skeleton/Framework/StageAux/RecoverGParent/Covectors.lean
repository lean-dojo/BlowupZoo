/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Comparison

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.AcoefFloorAbs
public import AffineCore.Skeleton.Framework.StageAux.GrowthAcoefCeiling
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
public import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.IndexFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import CAS.CEGA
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Recovering the covector and flow map boxes of a later stage

Recovery leaves of the growth phase of a later stage `d.j ≥ 1` that concern the geometry of the
layers. Along a growth run `GenGrowthRun`, the amplitude ratio of the layer below the newest stays
in `[1 - aPrevR, 1 + aPrevR]` (`ampRatioPrev_window_of`), the newest covector length stays in
`[chiLoR, chiHiR]` (`zetaLenTop_window_of`), the older covectors keep their lengths and vertical
components (`zeta_items_below_of`), and every flow map stays below its frozen cap
(`normM_item_of`).

Each recovery is stated under a budget (`AratioPrevBudget`, `ChartBudget`, `ChiBudget`,
`ZetaBudget`, `NormBudget`), and the tilt bounds of the chart (`abs_tiltChart_lt_of`) keep the
older covectors upward. The sign facts `GrowthConstFacts` on the box constants, the sign condition
`TopSigns` and the budget `TopBudget` for the newest amplitudes are also set up, with
`top_signs_of`.
-/

public section

noncomputable section

open Set


namespace AffineCore.Skeleton.StageAux.RecoverGParent

open BoxesGrowth GrowthRates RecoverGParentCore Protocol Protocol.StageSetup
  Protocol.StageSetup.Boxes Leaves

/-- The budget for the amplitude ratio of the layer below the newest: the landing tolerance fits in
the recovered band and the drift over the horizon keeps the ratio within `1 ± aPrevR`. -/
structure AratioPrevBudget (d : LeafData) : Prop where
  /-- The landing tolerance is at most `1`. -/
  aTol_le : d.C.aTolLand ≤ 1

  /-- The landing tolerance is at most the recovered band `aPrevR`. -/
  aTol_le_aPrevR : d.C.aTolLand ≤ d.cG.box.aPrevR
  /-- The recovered band is nonnegative. -/
  aPrevR_nonneg : 0 ≤ d.cG.box.aPrevR
  /-- For `d.j ≥ 2`, the upper drift fits below `1 + aPrevR`. -/
  hi : 2 ≤ d.j →
    Real.exp (d.cG.box.rhoDriftHiA * Readout.tiltS d.pd (d.j - 1)) ≤ 1 + d.cG.box.aPrevR
  /-- For `d.j ≥ 2`, the lower drift fits above `1 - aPrevR`. -/
  lo : 2 ≤ d.j → 1 - d.cG.box.aPrevR ≤
    (1 - d.C.aTolLand) * Real.exp (d.cG.box.rhoDriftLoA * Readout.tiltS d.pd (d.j - 1))

/-- In standing, the stage index at the planting time of stage `d.j` is `d.j`. -/
theorem idx_at_tIn (d : LeafData) (hst : GenStanding d) :
    Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j := by
  have hchain : ∀ i, i < d.j → Readout.tIn d.pd i < Readout.tIn d.pd (i + 1) := by
    intro i hi
    have h := CloseCarry.tIn_lt_succ hst.hH (i + 1) (by omega) (by omega)
    rw [show d.S.tIn (i + 1) = Readout.tIn d.pd i from Bridge.readout_tIn_succ d.W d.P d.N1 d.k i,
      show d.S.tIn (i + 1 + 1) = Readout.tIn d.pd (i + 1) from
        Bridge.readout_tIn_succ d.W d.P d.N1 d.k (i + 1)] at h
    exact h
  have hΓ : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    have h := hst.sched.Gam_pos
    rw [show d.S.Gam d.P d.N1 d.k (d.j + 1) = (Readout.inputs d.pd d.j).Gam from
      ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j] at h
    exact h
  have hb : 0 < (Readout.stageSetup d.pd d.j).inp.blendLen := by
    have e : (Readout.stageSetup d.pd d.j).inp.blendLen = 1 :=
      ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
    rw [e]; exact one_pos
  have hs : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen := by
    have e : (Readout.stageSetup d.pd d.j).inp.steerLen = 1 + 1 / (Readout.inputs d.pd d.j).Lam :=
      ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
    rw [e]
    have hL : 0 < (Readout.inputs d.pd d.j).Lam := by
      have h := hst.sched.Lam_pos
      rw [show SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) = (Readout.inputs d.pd d.j).Lam from
        ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j] at h
      exact h
    positivity
  have hh : 0 ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have h1 := hst.growthFacts.taMax_fit
    have h2 := hst.growthFacts.taMax_nonneg
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    unfold LeafData.pd at *
    linarith
  exact (Protocol.stageIndex_on_window d.pd hchain
    (Protocol.tIn_lt_tIn_succ d.pd d.j hΓ hb hs hh)).2

/-- In standing, with `d.j = n + 1`, the planting facts of stage `d.j` hold. -/
theorem plantingFacts_of_standing (d : LeafData) (hst : GenStanding d) {n : ℕ}
    (hn : d.j = n + 1) : InitGeneric.PlantingFacts d.C d.W d.P d.N1 d.k n := by
  have hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j := idx_at_tIn d hst
  have hH : StageAnalysis.HypH d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (n + 2) := by
    have h := hst.hH; rw [hn] at h; exact h
  have hidx' : Readout.stageIndex (protocolData d.W.CS d.P d.N1 d.k)
      (Readout.tIn (protocolData d.W.CS d.P d.N1 d.k) (n + 1)) = n + 1 := by
    have h := hidx; rw [hn] at h; exact h
  exact InitGeneric.planting_facts_of_hypH hH hidx'

/-- For a later stage, the growth list of the record is `growthList`. -/
theorem recordOf_growth_eq (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).growth pd j = growthList d.cG pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Recovery of the amplitude ratio box of the layer below the newest: along a growth run it stays
in `[1 - aPrevR, 1 + aPrevR]`. -/
theorem ampRatioPrev_window_of (d : LeafData) (hst : GenStanding d) (hbud : AratioPrevBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    1 - d.cG.box.aPrevR ≤
        ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
          (prevIdx d.j) ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
          (prevIdx d.j) ≤ 1 + d.cG.box.aPrevR := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have key : ∀ j : ℕ, j = n + 1 → Readings.zeta (Readout.stageSetup d.pd j).P
        (Readout.stageSetup d.pd j).x0 (prevIdx j) 0 = 0 := by
      intro j h; subst h; exact pf.land_zeta1
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (prevIdx d.j) = 0 := by
    have key : ∀ j : ℕ, j = n + 1 → (Readout.stageSetup d.pd j).x0.Omega (prevIdx j) = 0 := by
      intro j h; subst h; exact pf.land_Omega
    exact key d.j hn
  have hanch : 1 - d.C.aTolLand ≤ ampRatio (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j).sig (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
        (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) ≤ 1 := by
    have key : ∀ j : ℕ, j = n + 1 → (1 - d.C.aTolLand ≤ ampRatio (Readout.stageSetup d.pd j).P
        (Frozen.ofStage d.cG.cap d.pd j).sig (Readout.stageSetup d.pd j).x0 (prevIdx j) ∧
      ampRatio (Readout.stageSetup d.pd j).P (Frozen.ofStage d.cG.cap d.pd j).sig
        (Readout.stageSetup d.pd j).x0 (prevIdx j) ≤ 1) := by
      intro j h; subst h
      have hσ : (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) = Readout.sigma d.pd n :=
        Bridge.readout_sigma_succ d.W d.P d.N1 d.k n
      have h := pf.land_Aratio
      rw [hσ] at h
      exact h
    exact key d.j hn
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
  have hζne : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hζ2 : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
    intro s hs
    have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
    exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
  have hP := GrowthExact.Pamp_prev_const hx hj hdet hζ2 (by rw [hx0]; exact hz0)
    (by rw [hx0]; exact hΩ0) t ht
  rw [hx0] at hP
  have h0 : (0 : ℝ) ≤ 1 - d.C.aTolLand := by linarith [hbud.aTol_le]
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hρc : ContinuousOn (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s)
        (prevIdx d.j)) (Icc (Readout.stageSetup d.pd d.j).tin t) :=
      (Along.continuousOn_rho hx (prevIdx d.j) hζne).mono (Icc_subset_Icc le_rfl ht.2)
    have hρd : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
        HasDerivAt (fun τ ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x τ) (prevIdx d.j))
          _ s :=
      fun s hs ↦ Along.hasDerivAt_rho_ehat hx ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (prevIdx d.j)
        (hζne s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hrate : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t, |-(∑ k : Fin (d.j + 1),
        if k < prevIdx d.j then
          Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k * (x s).Omega k *
            (inner ℝ (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k)
                (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)) *
              inner ℝ (Mat2.perp (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k))
                (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)))
        else 0)| ≤ 0 := by
      intro s _
      rw [Finset.sum_eq_zero (fun k _ ↦ ite_eq_right (fun hk ↦ ?_)), neg_zero, abs_zero]
      have := Fin.lt_def.1 hk
      simp [prevIdx] at this
      omega
    have hint := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hρc hρd hrate t ⟨ht.1, le_rfl⟩
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero, hx0] at hint
    have hw := ampRatio_window (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j).sig
      (Readout.stageSetup d.pd d.j).x0 (x t) (prevIdx d.j)
      (by rw [← hx0]; exact hζne _ ⟨le_rfl, ht.1.trans ht.2⟩)
      (hζne t ht) hP hanch h0 (dlo := 0) (dhi := 0) (by rw [hint, sub_self]; exact ⟨le_rfl, le_rfl⟩)
    rw [Real.exp_zero, mul_one, mul_one] at hw
    have ha := hbud.aTol_le_aPrevR
    constructor <;> linarith [hw.1, hw.2]
  · have hA := hass t ht
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hA
    obtain ⟨-, -, -, -, -, hdrift, -, -, -⟩ := hA
    have hw := ampRatio_window (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j).sig
      (Readout.stageSetup d.pd d.j).x0 (x t) (prevIdx d.j)
      (by rw [← hx0]; exact hζne _ ⟨le_rfl, ht.1.trans ht.2⟩)
      (hζne t ht) hP hanch h0 hdrift
    constructor
    · exact (hbud.lo hj2).trans hw.1
    · exact hw.2.trans (by rw [one_mul]; exact hbud.hi hj2)

/-- The chart budget: nonnegative older tilt bands, and the tilt bound of every layer up to the one
under the newest below `π/2`. -/
structure ChartBudget (d : LeafData) : Prop where
  /-- The lower older tilt band is nonnegative. -/
  vthOldLo_nonneg : 0 ≤ d.cG.box.vthOldLoA
  /-- The upper older tilt band is nonnegative. -/
  vthOldHi_nonneg : 0 ≤ d.cG.box.vthOldHiA
  /-- The tilt bound of every layer up to the one under the newest is below `π/2`. -/
  tilt_lt : ∀ k : Fin (d.j + 1), k ≤ prevIdx d.j →
    d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi + oldTiltSum d.cG d.pd d.j k <
      Real.pi / 2

/-- In the assumed growth boxes, the angle from each older layer to the layer under the newest lies
in `[0, oldTiltSum]`. -/
theorem thetaIdx_prev_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) (k : Fin (d.j + 1)) (hk : k ≤ prevIdx d.j) :
    0 ≤ OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x k (prevIdx d.j) ∧
      |OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x k (prevIdx d.j)| ≤
        oldTiltSum d.cG d.pd d.j k := by
  have hj := hst.one_le
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvth⟩ := hass
  have hpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos
  have h := OldStrainState.abs_thetaIdx_le (Readout.stageSetup d.pd d.j).P x k (prevIdx d.j) hk
    (hi := fun l ↦ d.cG.box.vthOldHiA * Readout.tiltS d.pd l.val) (fun l _ hlp ↦ ?_)
  · exact ⟨h.1, h.2⟩
  · have hl : l.val + 1 ≤ d.j := by
      simp [Fin.le_def, prevIdx] at hlp; omega
    obtain ⟨hlo, hhi⟩ := hvth l hl
    have hs : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s l := hpos l
    refine ⟨le_trans (mul_nonneg hcb.vthOldLo_nonneg hs.le) hlo, ?_⟩
    exact hhi

/-- In the assumed growth boxes, the tilt of each layer up to the one under the newest is at most
`phiPrevA varpi + oldTiltSum`. -/
private theorem abs_tiltChart_le_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) (k : Fin (d.j + 1)) (hk : k ≤ prevIdx d.j) :
    |tiltChart (Readout.stageSetup d.pd d.j).P x k| ≤
      d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        oldTiltSum d.cG d.pd d.j k := by
  have hj := hst.one_le
  have hθ := thetaIdx_prev_window_of d hst hcb hass k hk
  have hass' := hass
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass'
  obtain ⟨hprev, -⟩ := hass'
  have habs : |tiltChart (Readout.stageSetup d.pd d.j).P x (prevIdx d.j)| ≤
      d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := abs_le.2 hprev
  have hdecomp : tiltChart (Readout.stageSetup d.pd d.j).P x k =
      tiltChart (Readout.stageSetup d.pd d.j).P x (prevIdx d.j) -
        OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x k (prevIdx d.j) := by
    unfold OldStrainState.thetaIdx; ring
  rw [hdecomp]
  exact (abs_sub _ _).trans (add_le_add habs hθ.2)

/-- In the assumed growth boxes with the chart budget, those tilts are below `π/2`. -/
private theorem abs_tiltChart_lt_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) (k : Fin (d.j + 1)) (hk : k ≤ prevIdx d.j) :
    |tiltChart (Readout.stageSetup d.pd d.j).P x k| < Real.pi / 2 :=
  (abs_tiltChart_le_of d hst hcb hass k hk).trans_lt (hcb.tilt_lt k hk)

/-- Along a growth run with the chart budget, the covectors up to the one under the newest stay
upward. -/
theorem zeta2_pos_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (k : Fin (d.j + 1)) (hk : k ≤ prevIdx d.j) :
    ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1 := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hfloor : d.C.zeta2Floor ≤
      Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 k 1 := by
    have key : ∀ j : ℕ, ∀ _ : j = n + 1, ∀ k' : Fin (j + 1), k'.val ≤ n →
        d.C.zeta2Floor ≤ Readings.zeta (Readout.stageSetup d.pd j).P
          (Readout.stageSetup d.pd j).x0 k' 1 := by
      intro j h k' hk'; subst h; exact pf.zeta2_floor k' hk'
    exact key d.j hn k (by have := hk; simp [Fin.le_def, prevIdx] at this; omega)
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, Mat2.det ((x s).M k) ≠ 0 :=
    fun s hs ↦ ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs k).1)
  have hz : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs k).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hcont : ContinuousOn (fun s ↦ Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1)
      (Icc (Readout.stageSetup d.pd d.j).tin c) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      (Along.continuousOn_zeta hx k hdet)
  refine OldStrainState.zeta2_pos_persist (Readout.stageSetup d.pd d.j).P k hcont hz
    (fun s hs ↦ abs_tiltChart_lt_of d hst hcb (hass s hs) k hk) ?_
  rw [hx0]
  exact lt_of_lt_of_le hst.cpos.zeta2Floor_pos hfloor

/-- The budget for the newest covector length: `e^{± chiRate · horizon}` lies in
`[chiLoR, chiHiR]`. -/
structure ChiBudget (d : LeafData) : Prop where
  /-- The upper drift factor is at most `chiHiR`. -/
  hi : Real.exp (chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
    d.cG.box.chiHiR
  /-- The lower drift factor is at least `chiLoR`. -/
  lo : d.cG.box.chiLoR ≤
    Real.exp (-(chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon))

/-- Along a growth run, `|rho|` of the newest layer is at most `chiRate` times the horizon. -/
theorem abs_rho_top_le_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)| ≤
      chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have htop : ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (Fin.last d.j)‖ = 1 := by
    have key : ∀ j' : ℕ, j' = n + 1 → ‖Readings.zeta (Readout.stageSetup d.pd j').P
        (Readout.stageSetup d.pd j').x0 (Fin.last j')‖ = 1 := by
      intro j' h; subst h; exact pf.top_zeta_norm
    exact key d.j hn
  have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → Readings.zeta (Readout.stageSetup d.pd j').P
        (Readout.stageSetup d.pd j').x0 (prevIdx j') 0 = 0 := by
      intro j' h; subst h; exact pf.land_zeta1
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (prevIdx d.j) = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → (Readout.stageSetup d.pd j').x0.Omega (prevIdx j') = 0 := by
      intro j' h; subst h; exact pf.land_Omega
    exact key d.j hn
  have hζtop : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (Fin.last d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hζtop2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 1 := by
    intro s hs
    have h := (hx.mem s hs (Fin.last d.j)).2.2 (by simp)
    exact lt_of_le_of_lt hth0.z2 h
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
  have hζ2prev : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
    intro s hs
    have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
    exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
  have hΩprev : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, (x s).Omega (prevIdx d.j) = 0 := by
    have h := GrowthExact.Omega_prev_eq_zero hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
      (by rw [hx0]; exact hΩ0)
    exact h
  have hrate : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      |-(∑ k : Fin (d.j + 1), if k < Fin.last d.j then
        Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k * (x s).Omega k *
          (inner ℝ (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k)
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)) *
            inner ℝ (Mat2.perp (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k))
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)))
        else 0)| ≤ chiRate d.cG d.pd d.j := by
    intro s hs
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [abs_neg]
    have hassS := hass s hsI
    have hassS' := hassS
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
    obtain ⟨-, -, hvtop, -, -, -, -, -, -, hold, -⟩ := hassS'
    have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
    have hspos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos
    refine OldStrainState.abs_rhoSum_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
      (Fin.last d.j) (Wb := fun _ ↦ 1)
      (B := fun k ↦ if k < prevIdx d.j then omOldAbs d.cG * Readout.sigma d.pd k.val else 0)
      (Θ := fun k ↦ oldTiltSum d.cG d.pd d.j k + vthTopAbs d.cG * Readout.tiltS d.pd d.j)
      (hζtop2 s hsI)
      (fun k hk ↦ zeta2_pos_of d hst hcb hrun k
        (by have := hk; simp [Fin.lt_def, Fin.le_def, prevIdx] at this ⊢; omega) s hsI)
      (fun k _ ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · unfold Readings.ramp
      obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
        ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
      have h0' : 0 ≤ d.pd.pr.eta
          ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
      have h1' : d.pd.pr.eta
          ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 :=
        h1
      exact abs_le.2 ⟨by linarith, h1'⟩
    · by_cases hkp : k < prevIdx d.j
      · rw [ite_eq_left hkp]
        have hk2 : k.val + 2 ≤ d.j := by
          have := hkp; simp [Fin.lt_def, prevIdx] at this; omega
        have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
        exact abs_Omega_old_le hkσ (hold k hk2).1
      · rw [ite_eq_right hkp]
        have hkeq : k = prevIdx d.j := by
          apply Fin.ext
          have h1 := hk; have h2 := hkp
          simp [Fin.lt_def, prevIdx] at h1 h2 ⊢; omega
        rw [hkeq, hΩprev s hsI, abs_zero]
    · have hkle : k ≤ prevIdx d.j := by
        have := hk; simp [Fin.lt_def, Fin.le_def, prevIdx] at this ⊢; omega
      have hθ := thetaIdx_prev_window_of d hst hcb hassS k hkle
      have hsplit : OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) k (Fin.last d.j) =
          OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) k (prevIdx d.j) +
            relTilt (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) := by
        rw [OldStrainState.relTilt_eq_thetaIdx _ _ (Fin.last d.j)
          (by simp only [Fin.val_last]; omega)]
        have hp : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = prevIdx d.j := by rfl
        rw [hp, OldStrainState.thetaIdx_add]
      rw [hsplit]
      have hϑ : |relTilt (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)| ≤
          vthTopAbs d.cG * Readout.tiltS d.pd d.j := by
        have e : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := by
          rfl
        have := abs_relTilt_top_le (hspos (Fin.last d.j)) hvtop
        rw [e] at this
        exact this
      exact (abs_add_le _ _).trans (add_le_add hθ.2 hϑ)
  have hρc : ContinuousOn
      (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j))
      (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    (Along.continuousOn_rho hx (Fin.last d.j) hζtop).mono (Icc_subset_Icc le_rfl ht.2)
  have hρd : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t, HasDerivAt
      (fun τ ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x τ) (Fin.last d.j)) _ s :=
    fun s hs ↦ Along.hasDerivAt_rho_ehat hx ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (Fin.last d.j)
      (hζtop s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hint := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hρc hρd hrate t ⟨ht.1, le_rfl⟩
  rw [hx0] at hint
  have hρ0 : Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (Fin.last d.j) = 0 := by
    unfold Readings.rho; rw [htop, Real.log_one]
  rw [hρ0, sub_zero] at hint
  have hR : 0 ≤ chiRate d.cG d.pd d.j := by
    by_cases hlt : (Readout.stageSetup d.pd d.j).tin < t
    · obtain ⟨s, hs⟩ := nonempty_Ioo.2 hlt
      exact (abs_nonneg _).trans (hrate s hs)
    · unfold chiRate
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hk hkp
      · have hσ := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k
          (by have := hkp; simp [Fin.lt_def, prevIdx] at this; omega)
        have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
        have hT := oldTiltSum_nonneg d.cG d.pd d.j k hcb.vthOldHi_nonneg
          (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
        have hV : 0 ≤ vthTopAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
        have hs' : 0 ≤ Readout.tiltS d.pd d.j := (hst.growthFacts.tiltS_pos d.j le_rfl).le
        have : 0 < Readout.sigma d.pd (k : ℕ) := hσ
        positivity
      · simp
      · exact le_rfl
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2, hc.2]
  exact hint.trans (mul_le_mul_of_nonneg_left helapsed hR)

/-- Recovery of the newest covector length box: along a growth run it stays in
`[chiLoR, chiHiR]`. -/
theorem zetaLenTop_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hchi : ChiBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    d.cG.box.chiLoR ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤ d.cG.box.chiHiR := by
  have ⟨hx, _, _⟩ := hrun
  have hbound := abs_le.1 (abs_rho_top_le_of d hst hcb hc hrun ht)
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≠ 0 := by
    intro h0
    have h := (hx.mem t ht (Fin.last d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hst.thNonneg.len)
  rw [RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ hζ]
  exact ⟨hchi.lo.trans (Real.exp_le_exp.2 hbound.1), (Real.exp_le_exp.2 hbound.2).trans hchi.hi⟩

/-- In the assumed growth boxes, the angle between two layers up to the one under the newest lies in
`[0, tiltSumBetween]`. -/
theorem thetaIdx_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) (k i : Fin (d.j + 1)) (hki : k ≤ i)
    (hi : i ≤ prevIdx d.j) :
    0 ≤ OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x k i ∧
      |OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x k i| ≤
        tiltSumBetween d.cG d.pd d.j k i := by
  have hj := hst.one_le
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvth⟩ := hass
  have hpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos
  have h := OldStrainState.abs_thetaIdx_le (Readout.stageSetup d.pd d.j).P x k i hki
    (hi := fun l ↦ d.cG.box.vthOldHiA * Readout.tiltS d.pd l.val) (fun l _ hli ↦ ?_)
  · exact ⟨h.1, h.2⟩
  · have hl : l.val + 1 ≤ d.j := by
      have := hli.trans hi; simp [Fin.le_def, prevIdx] at this; omega
    obtain ⟨hlo, hhi⟩ := hvth l hl
    exact ⟨le_trans (mul_nonneg hcb.vthOldLo_nonneg (hpos l).le) hlo, hhi⟩

/-- Along a growth run, the rate of `rho` of a layer up to the one under the newest is at most
`rhoRateAt`. -/
theorem rhoDot_abs_le_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j)
    {s : ℝ} (hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |-(∑ k : Fin (d.j + 1), if k < i then
        Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k * (x s).Omega k *
          (inner ℝ (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k)
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) i) *
            inner ℝ (Mat2.perp (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k))
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) i))
        else 0)| ≤ rhoRateAt d.cG d.pd d.j i := by
  have ⟨_, _, hass⟩ := hrun
  have hj := hst.one_le
  rw [abs_neg]
  have hassS := hass s hsI
  have hassS' := hassS
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
  obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS'
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  refine OldStrainState.abs_rhoSum_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i
    (Wb := fun _ ↦ 1) (B := fun k ↦ omOldAbs d.cG * Readout.sigma d.pd k.val)
    (Θ := fun k ↦ tiltSumBetween d.cG d.pd d.j k i)
    (zeta2_pos_of d hst hcb hrun i hi s hsI)
    (fun k hk ↦ zeta2_pos_of d hst hcb hrun k (hk.le.trans hi) s hsI)
    (fun k _ ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · unfold Readings.ramp
    obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
      ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
    have h0' : 0 ≤ d.pd.pr.eta
        ((Readout.stageSetup d.pd d.j).P.Gam k *
          (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
    have h1' : d.pd.pr.eta
        ((Readout.stageSetup d.pd d.j).P.Gam k *
          (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 := h1
    exact abs_le.2 ⟨by linarith, h1'⟩
  · have hk2 : k.val + 2 ≤ d.j := by
      have h2 : i.val ≤ d.j - 1 := by
        have := hi; simp only [prevIdx, Fin.le_def] at this; exact this
      omega
    have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
    exact abs_Omega_old_le hkσ (hold k hk2).1
  · exact (thetaIdx_window_of d hst hcb hassS k i hk.le hi).2

/-- Along a growth run, `rho` of such a layer drifts from its planted value by at most
`rhoRateAt (t - tin)`. -/
theorem rhoDriftAt_abs_le_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) i -
        Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i| ≤
      rhoRateAt d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin) := by
  have ⟨hx, hx0, _⟩ := hrun
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs i).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hrate := fun s (hs : s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t) ↦
    rhoDot_abs_le_of d hst hcb hrun i hi ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hρc : ContinuousOn (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s) i)
      (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    (Along.continuousOn_rho hx i hζ).mono (Icc_subset_Icc le_rfl ht.2)
  have hρd : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t, HasDerivAt
      (fun τ ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x τ) i) _ s :=
    fun s hs ↦ Along.hasDerivAt_rho_ehat hx ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ i
      (hζ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hint := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hρc hρd hrate t ⟨ht.1, le_rfl⟩
  rw [hx0] at hint
  exact hint

/-- The budget for the older covectors and the newest one: drifted length bounds inside
`[lenLoC, lenHiC]`, vertical components above `z2C`, and the newest covector band inside them. -/
structure ZetaBudget (d : LeafData) : Prop where
  /-- The drifted lower length bound of each older layer is at least `lenLoC`. -/
  lo : ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
    d.cG.box.lenLoC ≤ d.C.lenLo *
      Real.exp (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon))
  /-- The drifted upper length bound of each older layer is at most `lenHiC`. -/
  hi : ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
    d.C.lenHi * Real.exp (rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      d.cG.box.lenHiC
  /-- The vertical component floor of each older layer is at least `z2C`. -/
  z2 : ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
    d.cG.box.z2C ≤ d.C.lenLo *
      Real.exp (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon)) *
      Real.cos (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        oldTiltSum d.cG d.pd d.j i)
  /-- The newest covector band starts above `lenLoC`. -/
  topLo : d.cG.box.lenLoC ≤ d.cG.box.chiLoA
  /-- The newest covector band ends below `lenHiC`. -/
  topHi : d.cG.box.chiHiA ≤ d.cG.box.lenHiC
  /-- The tilt bound of the newest layer is below `π/2`. -/
  topTilt : d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      d.cG.box.phiTopA2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) < Real.pi / 2
  /-- The vertical component of the newest covector stays above `z2C`. -/
  topZ2 : d.cG.box.z2C ≤ d.cG.box.chiLoA *
    Real.cos (d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      d.cG.box.phiTopA2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
  /-- The lower length constant is positive. -/
  lenLo_pos : 0 < d.C.lenLo

  /-- `z2C ≥ 1/8`. -/
  eighth_le_z2C : (1 / 8 : ℝ) ≤ d.cG.box.z2C

/-- An upward covector with tilt at most `Φ < π/2` has vertical component at least `‖ζ‖ cos Φ`. -/
theorem zeta2_ge_norm_mul_cos {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) {Φ : ℝ}
    (h2 : 0 < Readings.zeta P x i 1) (hφ : |tiltChart P x i| ≤ Φ) (hΦ : Φ < Real.pi / 2) :
    ‖Readings.zeta P x i‖ * Real.cos Φ ≤ Readings.zeta P x i 1 := by
  have hchart := OldStrainState.ehat_eq_unitAt_tiltChart P x i h2
  have hdecomp : Readings.zeta P x i = ‖Readings.zeta P x i‖ • Readings.ehat P x i := by
    unfold Readings.ehat; exact (ReadoutDict.norm_smul_unitVec _).symm
  have hcoord : Readings.zeta P x i 1 = ‖Readings.zeta P x i‖ * Real.cos (tiltChart P x i) := by
    conv_lhs => rw [hdecomp, hchart]
    rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).2]
  rw [hcoord]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.cos_abs (tiltChart P x i)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])  hφ

/-- Along the growth flow each old layer keeps the planting length bounds, widened by the
exponential of its rho drift over the horizon. -/
theorem norm_zeta_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    d.C.lenLo * Real.exp
        (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon))
        ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤ d.C.lenHi * Real.exp
        (rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) := by
  have ⟨hx, hx0, _⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hlen0 :
      d.C.lenLo ≤
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i‖ ≤
        d.C.lenHi := by
    have key : ∀ j' : ℕ, ∀ _ : j' = n + 1, ∀ i' : Fin (j' + 1), i'.val ≤ n →
        d.C.lenLo ≤
          ‖Readings.zeta (Readout.stageSetup d.pd j').P (Readout.stageSetup d.pd j').x0 i'‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd j').P (Readout.stageSetup d.pd j').x0 i'‖ ≤
          d.C.lenHi := by
      intro j' h i' hi'; subst h; exact pf.zeta_len i' hi'
    exact key d.j hn i (by have := hi; simp [Fin.le_def, prevIdx] at this; omega)
  have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs i).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hdrift := rhoDriftAt_abs_le_of d hst hcb hrun i hi ht
  have hR : 0 ≤ rhoRateAt d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin) :=
    (abs_nonneg _).trans hdrift
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2, hc.2]
  have hRate : 0 ≤ rhoRateAt d.cG d.pd d.j i := by
    by_cases hlt : (Readout.stageSetup d.pd d.j).tin < t
    · have hΔ : 0 < t - (Readout.stageSetup d.pd d.j).tin := by linarith
      by_contra hneg
      push Not at hneg
      have : rhoRateAt d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin) < 0 :=
        mul_neg_of_neg_of_pos hneg hΔ
      linarith
    · have : t = (Readout.stageSetup d.pd d.j).tin := le_antisymm (not_lt.1 hlt) ht.1
      unfold rhoRateAt
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hk
      · have hσ := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k
          (by omega)
        have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
        have hT : 0 ≤ tiltSumBetween d.cG d.pd d.j k i := by
          unfold tiltSumBetween
          refine Finset.sum_nonneg fun l _ ↦ ?_
          split_ifs with hl
          · have : l.val + 1 ≤ d.j := by
              have h2 : i.val ≤ d.j - 1 := by
                have := hi; simp only [prevIdx, Fin.le_def] at this; exact this
              omega
            exact mul_nonneg hcb.vthOldHi_nonneg (hst.growthFacts.tiltS_pos l.val (by omega)).le
          · exact le_rfl
        have : 0 < Readout.sigma d.pd (k : ℕ) := hσ
        positivity
      · exact le_rfl
  have hbound : |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) i -
      Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i| ≤
      rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon :=
    hdrift.trans (mul_le_mul_of_nonneg_left helapsed hRate)
  rw [abs_le] at hbound
  have hz0ne :
      Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i ≠ 0 := by
    rw [← hx0]; exact hζ _ ⟨le_rfl, hc.1⟩
  have hnorm : ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ =
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i‖ *
        Real.exp (Readings.rho (Readout.stageSetup d.pd d.j).P (x t) i -
          Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i) := by
    rw [RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ (hζ t ht),
        RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ hz0ne, ← Real.exp_add]
    ring_nf
  have hlo : d.C.lenLo *
      Real.exp (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon)) ≤
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ := by
    rw [hnorm]
    exact mul_le_mul hlen0.1 (Real.exp_le_exp.2 hbound.1) (Real.exp_pos _).le (norm_nonneg _)
  have hhi : ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤
      d.C.lenHi *
        Real.exp (rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) := by
    rw [hnorm]
    exact mul_le_mul hlen0.2 (Real.exp_le_exp.2 hbound.2) (Real.exp_pos _).le
      ((norm_nonneg _).trans hlen0.2)
  exact ⟨hlo, hhi⟩

/-- Recovery of the older covector boxes: along a growth run each length stays in `[lenLoC, lenHiC]`
and each vertical component above `z2C`. -/
theorem zeta_items_below_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hzb : ZetaBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    d.cG.box.lenLoC ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤ d.cG.box.lenHiC ∧
      d.cG.box.z2C ≤ Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i 1 := by
  have ⟨_, _, hass⟩ := hrun
  have hj := hst.one_le
  obtain ⟨hlo, hhi⟩ := norm_zeta_window_of d hst hcb hc hrun i hi ht
  refine ⟨(hzb.lo i hi).trans hlo, hhi.trans (hzb.hi i hi), ?_⟩
  have h2 := zeta2_pos_of d hst hcb hrun i hi t ht
  have htilt : |tiltChart (Readout.stageSetup d.pd d.j).P (x t) i| ≤
      d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        oldTiltSum d.cG d.pd d.j i := by
    have hassT := hass t ht
    have hθ := thetaIdx_prev_window_of d hst hcb hassT i hi
    have hassT' := hassT
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassT'
    obtain ⟨hprev, -⟩ := hassT'
    have habs : |tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j)| ≤
        d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := abs_le.2 hprev
    have hdecomp : tiltChart (Readout.stageSetup d.pd d.j).P (x t) i =
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) -
          OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x t) i (prevIdx d.j) := by
      unfold OldStrainState.thetaIdx; ring
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add habs hθ.2)
  have hcos := zeta2_ge_norm_mul_cos (Readout.stageSetup d.pd d.j).P (x t) i h2 htilt
    (hcb.tilt_lt i hi)
  refine (hzb.z2 i hi).trans (le_trans ?_ hcos)
  exact mul_le_mul_of_nonneg_right hlo (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hcb.tilt_lt i hi, (abs_nonneg _).trans htilt],
      (hcb.tilt_lt i hi).le⟩)

/-- The sign facts on the older amplitude band and the base amplitude. -/
structure OldAmpConsts (d : LeafData) : Prop where
  /-- The older amplitude band is nonnegative. -/
  aOldA_nonneg : 0 ≤ d.cG.box.aOldA
  /-- The older amplitude band is below `1`. -/
  aOldA_lt_one : d.cG.box.aOldA < 1
  /-- The base amplitude is nonnegative. -/
  A0_nonneg : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0

/-- In standing, the growth box constants are `Consts.ofLetters`. -/
theorem box_eq_ofLetters (d : LeafData) (hst : GenStanding d) :
    d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS :=
  congrArg GrowthBoxConsts.box hst.hcGeq

/-- Sign and size facts on the growth box constants used throughout the growth recovery. -/
structure GrowthConstFacts (d : LeafData) : Prop where
  /-- The older amplitude band is nonnegative. -/
  aOldA_nonneg : 0 ≤ d.cG.box.aOldA
  /-- The older amplitude band is below `1`. -/
  aOldA_lt_one : d.cG.box.aOldA < 1
  /-- The previous amplitude band is nonnegative. -/
  aPrevA_nonneg : 0 ≤ d.cG.box.aPrevA
  /-- The slope tolerance is below `1`. -/
  slopeMu_lt_one : d.cG.box.slopeMu < 1
  /-- The lower older vorticity band is nonnegative. -/
  OmOldLoA_nonneg : 0 ≤ d.cG.box.OmOldLoA
  /-- The lower older tilt band is nonnegative. -/
  vthOldLoA_nonneg : 0 ≤ d.cG.box.vthOldLoA
  /-- The upper older tilt band is nonnegative. -/
  vthOldHiA_nonneg : 0 ≤ d.cG.box.vthOldHiA
  /-- The vertical component threshold is positive. -/
  z2Lo_pos : 0 < d.pd.th.z2Lo
  /-- The base amplitude is nonnegative. -/
  A0_nonneg : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0

/-- In standing, the growth box constants satisfy `GrowthConstFacts`. -/
private theorem growthConstFacts_of (d : LeafData) (hst : GenStanding d) : GrowthConstFacts d := by
  have hb := box_eq_ofLetters d hst
  have hεs := hst.hεs
  have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb]; change (0 : ℝ) ≤ 2 * (d.L.kAmpHold * d.epsS)
    exact mul_nonneg zero_le_two (mul_pos hst.hL.kAmpHold_pos hεs).le
  · rw [hb]; change 2 * (d.L.kAmpHold * d.epsS) < (1 : ℝ)
    have h := hst.hsmall.ampHold_env
    linarith
  · rw [hb]; dsimp only [Consts.ofLetters, BoxesGeneric.growthAPrevTol]
    have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos
    positivity
  · rw [hb]; change 2 * d.eps < (1 : ℝ)
    linarith
  · rw [hb]; change (0 : ℝ) ≤ d.W.cW / 2
    linarith [hst.hW.cW_pos]
  · rw [hb]; change (0 : ℝ) ≤ d.W.cvth / 2
    linarith [hst.hW.cvth_pos]
  · rw [hb]; change (0 : ℝ) ≤ 2 * d.W.Cvth
    linarith [hst.hW.Cvth_gt]
  · change 0 < (protocolData d.W.CS d.P d.N1 d.k).th.z2Lo
    rw [Protocol.protocolData_th]
    change (0 : ℝ) < 1 / 8
    norm_num
  · have e : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    rw [e]
    exact zero_le_one.trans hst.hP.one_le_A0

/-- In standing, `OldAmpConsts` holds. -/
theorem oldAmpConsts_of (d : LeafData) (hst : GenStanding d) : OldAmpConsts d :=
  ⟨(growthConstFacts_of d hst).aOldA_nonneg, (growthConstFacts_of d hst).aOldA_lt_one,
    (growthConstFacts_of d hst).A0_nonneg⟩

/-- Along a growth run, the growth control is at most `psiRateFine`. -/
theorem growthControl_abs_le_fine_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hzb : ZetaBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {s : ℝ} (hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P s (x s)| ≤
      psiRateFine d.cG d.pd d.j := by
  have ⟨hx, _, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hz2Lo : 0 < d.pd.th.z2Lo := (growthConstFacts_of d hst).z2Lo_pos
  have hfb : StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P s (x s) =
      Readings.feedbackIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (prevIdx d.j) := by
    unfold StageField.growthControl Readings.feedback
    rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 1
  rw [hfb]
  have h2U := (hx.mem s hsI (prevIdx d.j)).2.2 (by simp [prevIdx]; omega)
  have h2 : 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) 1 :=
    lt_of_le_of_lt hth0.z2 h2U
  have hassS := hass s hsI
  have hassS' := hassS
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
  obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS'
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hw1 : ∀ k : Fin (d.j + 1), k < prevIdx d.j →
      |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| ≤ (fun _ ↦ (1 : ℝ)) k := by
    intro k _
    obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
      ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
    unfold Readings.ramp
    have h0' : 0 ≤ d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
        (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
    have h1' : d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
        (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 := h1
    exact abs_le.2 ⟨by linarith, h1'⟩
  have hfb2 := abs_feedbackIdx_le_angles d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
    (prevIdx d.j) h2 (fun k hk ↦ zeta2_pos_of d hst hcb hrun k hk.le s hsI)
    (Wb := fun _ ↦ 1) (B := fun k ↦ omOldAbs d.cG * Readout.sigma d.pd k.val)
    (Φ := fun k ↦ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      oldTiltSum d.cG d.pd d.j k)
    (Θ := fun k ↦ oldTiltSum d.cG d.pd d.j k) hw1
    (fun k hk ↦ by
      have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega
      exact abs_Omega_old_le (hσpos k (by omega)) (hold k hk2).1)
    (fun k hk ↦ abs_tiltChart_le_of d hst hcb hassS k hk.le)
    (fun k hk ↦ (thetaIdx_prev_window_of d hst hcb hassS k hk.le).2)
  have hζhi := (zeta_items_below_of d hst hcb hzb hc hrun (prevIdx d.j) le_rfl hsI).2.1
  refine hfb2.trans ?_
  unfold psiRateFine
  have hSnn : 0 ≤ ∑ k : Fin (d.j + 1), if k < prevIdx d.j then
      (1 : ℝ) * (omOldAbs d.cG * Readout.sigma d.pd k.val) *
        (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
          oldTiltSum d.cG d.pd d.j k) *
        oldTiltSum d.cG d.pd d.j k else 0 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · have hσ : 0 ≤ Readout.sigma d.pd k.val :=
        (hσpos k (by have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega)).le
      have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
      have hT : 0 ≤ oldTiltSum d.cG d.pd d.j k := oldTiltSum_nonneg d.cG d.pd d.j k
        hcb.vthOldHi_nonneg (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
      have hΦ : 0 ≤ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
          oldTiltSum d.cG d.pd d.j k :=
        ((abs_nonneg _).trans (abs_tiltChart_le_of d hst hcb hassS k
          (by have := Fin.lt_def.1 hk; exact Fin.le_def.2 this.le)))
      positivity
    · exact le_rfl
  rw [div_le_div_iff₀ h2 hz2Lo]
  have hlenHi : 0 ≤ d.cG.box.lenHiC := (norm_nonneg _).trans hζhi
  exact mul_le_mul (mul_le_mul_of_nonneg_left hζhi hSnn) h2U.le hz2Lo.le
    (mul_nonneg hSnn hlenHi)

/-- The flow map norm budget: the norm growth over the horizon stays below the frozen caps for the
older layers and the newest one. -/
structure NormBudget (d : LeafData) : Prop where
  /-- The norm caps of the layers up to the one under the newest. -/
  below : ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
    (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i.val) *
        Real.exp (normRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).normCap i
  /-- The norm cap of the newest layer. -/
  top : Real.exp (normRateAt d.cG d.pd d.j (Fin.last d.j) *
      (Readout.stageSetup d.pd d.j).inp.horizon) ≤
    (Frozen.ofStage d.cG.cap d.pd d.j).normCap (Fin.last d.j)
  /-- `CK` is nonnegative. -/
  CK_nonneg : 0 ≤ d.C.CK

/-- Recovery of the flow map norm boxes: along a growth run every flow map stays below its frozen
cap. -/
theorem normM_item_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hzb : ZetaBudget d) (hnb : NormBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    ‖(x t).M i‖ ≤ (Frozen.ofStage d.cG.cap d.pd d.j).normCap i := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → Readings.zeta (Readout.stageSetup d.pd j').P
        (Readout.stageSetup d.pd j').x0 (prevIdx j') 0 = 0 := by
      intro j' h; subst h; exact pf.land_zeta1
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (prevIdx d.j) = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → (Readout.stageSetup d.pd j').x0.Omega (prevIdx j') = 0 := by
      intro j' h; subst h; exact pf.land_Omega
    exact key d.j hn
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
  have hζ2prev : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
    intro s hs
    have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
    exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
  have hΩprev := GrowthExact.Omega_prev_eq_zero hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
    (by rw [hx0]; exact hΩ0)
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hK : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      ‖(StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P s (x s)).M i‖ ≤
        normRateAt d.cG d.pd d.j i * ‖(x s).M i‖ := by
    intro s hs
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have h := (RecoverG.Along.norm_deriv_M_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P) _ _ _ _ hx s
      ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ i).2
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold normRateAt
    refine add_le_add (growthControl_abs_le_fine_of d hst hcb hzb hc hrun hsI) ?_
    have hassS := hass s hsI
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS
    obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hki : k.val + 1 < i.val + 1
    · rw [ite_eq_left hki]
      by_cases hkp : k < prevIdx d.j
      · have hki' : k < i := Fin.lt_def.2 (by omega)
        rw [ite_eq_left ⟨hki', hkp⟩, abs_mul]
        have hk2 : k.val + 2 ≤ d.j := by
          have := hkp; simp [Fin.lt_def, prevIdx] at this; omega
        have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
        obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
          ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
        have hw : |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| ≤ 1 := by
          unfold Readings.ramp
          have h0' : 0 ≤ d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
              (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
          have h1' : d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
              (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 := h1
          exact abs_le.2 ⟨by linarith, h1'⟩
        exact mul_le_mul hw (abs_Omega_old_le hkσ (hold k hk2).1) (abs_nonneg _) zero_le_one
      · have hkeq : k = prevIdx d.j := by
          apply Fin.ext
          have h3 : ¬ k.val < d.j - 1 := by simpa [Fin.lt_def, prevIdx] using hkp
          simp [prevIdx]; omega
        rw [ite_eq_right (fun h ↦ hkp h.2), hkeq]
        have : (x s).Omega (prevIdx d.j) = 0 := hΩprev s hsI
        rw [this, mul_zero, abs_zero]
    · have hnk : ¬ (k < i ∧ k < prevIdx d.j) := fun h ↦ hki (by have := Fin.lt_def.1 h.1; omega)
      rw [ite_eq_right hki, ite_eq_right hnk]
  have hMc : ContinuousOn (fun s ↦ (x s).M i) (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    ((StageState.continuous_M i).comp_continuousOn hx.cont).mono (Icc_subset_Icc le_rfl ht.2)
  have hMd : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t, HasDerivAt (fun τ ↦ (x τ).M i)
      ((StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P s (x s)).M i) s :=
    fun s hs ↦ StageState.hasDerivAt_M (hx.derivAt s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) i
  have hG := RecoverG.Scalar.norm_le_mul_exp_of_norm_deriv_le hMc hMd hK t ⟨ht.1, le_rfl⟩
  rw [hx0] at hG
  have hKnn : 0 ≤ normRateAt d.cG d.pd d.j i := by
    unfold normRateAt
    refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
    · have := growthControl_abs_le_fine_of d hst hcb hzb hc hrun ⟨le_rfl, ht.1.trans ht.2⟩
      exact (abs_nonneg _).trans this
    · split_ifs with hk
      · have hσ := hσpos k (by have := hk.2; simp [Fin.lt_def, prevIdx] at this; omega)
        have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
        have : 0 < Readout.sigma d.pd (k : ℕ) := hσ
        positivity
      · exact le_rfl
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2, hc.2]
  have hexp : Real.exp (normRateAt d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin)) ≤
      Real.exp (normRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left helapsed hKnn)
  by_cases hi : i ≤ prevIdx d.j
  · have hM0 : ‖(Readout.stageSetup d.pd d.j).x0.M i‖ ≤
        (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i.val) := by
      have key : ∀ j' : ℕ, ∀ _ : j' = n + 1, ∀ i' : Fin (j' + 1), i'.val ≤ n →
          ‖(Readout.stageSetup d.pd j').x0.M i'‖ ≤
            (if i'.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i'.val) := by
        intro j' h i' hi'; subst h
        have h := (pf.norm_frame i' hi').1
        rw [ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i'.val] at h
        exact h
      exact key d.j hn i (by have := hi; simp [Fin.le_def, prevIdx] at this; omega)
    have h0 : 0 ≤ (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i.val) := by
      split_ifs
      · exact zero_le_one
      · exact div_nonneg hnb.CK_nonneg (hst.growthFacts.tiltS_pos i.val
          (by have := hi; simp [Fin.le_def, prevIdx] at this; omega)).le
    refine (hG.trans ?_).trans (hnb.below i hi)
    exact mul_le_mul hM0 hexp (Real.exp_pos _).le h0
  · have hieq : i = Fin.last d.j := by
      apply Fin.ext; have := hi; simp [Fin.le_def, prevIdx] at this ⊢; omega
    subst hieq
    have hM0 : ‖(Readout.stageSetup d.pd d.j).x0.M (Fin.last d.j)‖ ≤ 1 := by
      have key : ∀ j' : ℕ, j' = n + 1 → ‖(Readout.stageSetup d.pd j').x0.M (Fin.last j')‖ ≤ 1 := by
        intro j' h; subst h
        unfold LeafData.pd
        rw [pf.top_M]
        exact ContinuousLinearMap.norm_id_le
      exact key d.j hn
    refine (hG.trans ?_).trans hnb.top
    calc ‖(Readout.stageSetup d.pd d.j).x0.M (Fin.last d.j)‖ *
          Real.exp (normRateAt d.cG d.pd d.j (Fin.last d.j) *
            (t - (Readout.stageSetup d.pd d.j).tin))
        ≤ 1 * Real.exp (normRateAt d.cG d.pd d.j (Fin.last d.j) *
            (Readout.stageSetup d.pd d.j).inp.horizon) :=
          mul_le_mul hM0 hexp (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _

/-- In standing, every layer frequency is at least `1`. -/
theorem one_le_Nlay_of (d : LeafData) (hst : GenStanding d) (k : Fin (d.j + 1)) :
    1 ≤ (Readout.stageSetup d.pd d.j).P.Nlay k := by
  rw [show (Readout.stageSetup d.pd d.j).P.Nlay k = N d.P d.N1 (k.val + 1) from
    ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j k]
  exact ScheduleAux.one_le_N d.P d.N1 (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le _

/-- In the assumed growth boxes, each older gradient amplitude lies within `1 ± aOldA` of
`sigma k ^ 2` and its `Pamp` is positive. -/
theorem Aamp_old_window_of (d : LeafData) (hst : GenStanding d) (htb : OldAmpConsts d)
    {y : StageState (d.j + 1)} (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed y)
    (k : Fin (d.j + 1)) (hk : k.val + 2 ≤ d.j) :
    (1 - d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2 ≤
        Readings.Aamp (Readout.stageSetup d.pd d.j).P y k ∧
      Readings.Aamp (Readout.stageSetup d.pd d.j).P y k ≤
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2 ∧
      0 < Readings.Pamp y k := by
  have hj := hst.one_le
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass
  obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hass
  obtain ⟨-, hA⟩ := hold k hk
  have hσ : 0 < Readout.sigma d.pd k.val :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k (by omega)
  have hσ2 : 0 < Readout.sigma d.pd k.val ^ 2 := by positivity
  unfold ampRatio at hA
  have e : (Frozen.ofStage d.cG.cap d.pd d.j).sig k = Readout.sigma d.pd k.val := rfl
  rw [e] at hA
  obtain ⟨hlo, hhi⟩ := hA
  rw [le_div_iff₀ hσ2] at hlo
  rw [div_le_iff₀ hσ2] at hhi
  refine ⟨hlo, hhi, ?_⟩
  have h1a : 0 < 1 - d.cG.box.aOldA := by linarith [htb.aOldA_lt_one]
  have hApos : 0 < Readings.Aamp (Readout.stageSetup d.pd d.j).P y k :=
    lt_of_lt_of_le (mul_pos h1a hσ2) hlo
  unfold Readings.Aamp at hApos
  have hN : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay k := zero_le_one.trans (one_le_Nlay_of d hst k)
  by_contra hP
  push Not at hP
  have : (Readout.stageSetup d.pd d.j).P.Nlay k *
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P y k‖ * Readings.Pamp y k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN (norm_nonneg _)) hP
  linarith

/-- Along a run up to `c`, the coefficient `acoef` of the newest layer is positive and `bcoef` is
nonnegative. -/
@[expose] def TopSigns (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop :=
  ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
    0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (Fin.last d.j) ∧
      0 ≤ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)

/-- The sharp top growth rate is at most the box top rate `topRateBox`. -/
theorem sharp_le_topRateBox (d : LeafData) (hA0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0)
    (haPrev : 0 ≤ 1 + d.cG.box.aPrevA)
    (hNc : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiLoA)
    (hmu : 0 ≤ (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) :
    HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j) *
      ((1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) ≤
    GrowthAdequate.topRateBox d.cG d.pd d.j := by
  unfold GrowthAdequate.topRateBox HitsFromBoxes.acoefHiAssumed
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hNc) hmu
  have hold : HitsFromBoxes.oldMassA d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) =
      ∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) else 0 := by
    unfold HitsFromBoxes.oldMassA
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : k.val + 2 ≤ d.j ↔ k < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
    by_cases hk : k.val + 2 ≤ d.j
    · rw [ite_eq_left hk, ite_eq_left (hiff.1 hk), one_mul]; rfl
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (hiff.2 h))]
  have e1 : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = Readout.sigma d.pd (d.j - 1) :=
    rfl
  have e2 : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := rfl
  rw [hold, abs_of_nonneg hA0, e1, e2]
  have h1 : 0 ≤ 1 - Real.sin (d.cG.box.vthTopHiA * Readout.tiltS d.pd d.j) := by cas
  have h2 : 0 ≤ (1 + d.cG.box.aPrevA) * Readout.sigma d.pd (d.j - 1) ^ 2 := by positivity
  nlinarith [mul_nonneg h1 h2]

/-- The budget for the amplitudes of the newest layer: sign facts on the bands, the top tilt below
`π/2`, and the `Theta` and `Omega` caps over the horizon. -/
structure TopBudget (d : LeafData) : Prop where
  /-- The lower newest covector band is positive. -/
  chiLoA_pos : 0 < d.cG.box.chiLoA
  /-- The previous amplitude band is nonnegative. -/
  aPrevA_nonneg : 0 ≤ d.cG.box.aPrevA
  /-- The slope tolerance is below `1`. -/
  slopeMu_lt_one : d.cG.box.slopeMu < 1

  /-- The top tilt band times the planting angle is at most `π/2`. -/
  quarter : d.cG.box.vthTopHiA * Readout.tiltS d.pd d.j ≤ Real.pi / 2
  /-- The growth of `Theta` of the newest layer over the horizon stays below its cap. -/
  theta : Real.exp (GrowthAdequate.topRateBox d.cG d.pd d.j *
      (Readout.stageSetup d.pd d.j).inp.horizon) ≤
    Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam * (Readout.inputs d.pd
        d.j).horizon)
  /-- The planted vorticity slope stays below its cap. -/
  omega : (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
    d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / Readout.sigma d.pd (d.j - 1)

/-- Along a growth run with `TopSigns`, `Theta` and `Omega` of the newest layer stay negative. -/
theorem top_signs_of (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hts : TopSigns d c x) :
    ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (x s).Theta (Fin.last d.j) < 0 ∧ (x s).Omega (Fin.last d.j) < 0 := by
  have hj := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hΘ0 : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.seed := by
    have key : ∀ j' : ℕ, j' = n + 1 →
        (Readout.stageSetup d.pd j').x0.Theta (Fin.last j') = (Readout.stageSetup d.pd
            j').inp.seed := by
      intro j' h; subst h; exact pf.top_Theta
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j) =
      (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * (Readout.stageSetup d.pd d.j).inp.seed := by
    have key : ∀ j' : ℕ, j' = n + 1 →
        (Readout.stageSetup d.pd j').x0.Omega (Fin.last j') =
          (Frozen.ofStage d.cG.cap d.pd j').ustar0 * (Readout.stageSetup d.pd j').inp.seed := by
      intro j' h; subst h; exact pf.top_Omega
    exact key d.j hn
  have hseed : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
  have hus : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).ustar0_pos
  have hΘc := Along.continuousOn_Theta hx (Fin.last d.j)
  have hΩc := Along.continuousOn_Omega hx (Fin.last d.j)
  have h := ODE.quadrant_invariant_neg hΘc hΩc
    (fun s hs ↦ Along.hasDerivAt_Theta hx hs (Fin.last d.j))
    (fun s hs ↦ Along.hasDerivAt_Omega hx hs (Fin.last d.j))
    (fun s hs ↦ (hts s hs).1) (fun s hs ↦ (hts s hs).2)
    (by rw [hx0, hΘ0]; exact hseed) (by rw [hx0, hΩ0]; exact mul_neg_of_pos_of_neg hus hseed)
  exact h

end AffineCore.Skeleton.StageAux.RecoverGParent
