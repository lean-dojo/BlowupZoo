/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Design.Statement.Rates
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import CAS.CEGA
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Windows of the top layer

We prove the windows of the angle, tilt and phase of the top layer along a growth run of the generic
leaf (`thetaIdx_top_window_of`, `vthTop_window_of`, `phiTop_window_of`), under the sign facts
`VthTopSigns` and the budget `VthTopBudget`. We define the caps of the growth boxes (`OmCapG`,
`ThTopG`, `AcapG`, `ScapG`, `eCapG`, `DcapG`) and the scale `frakSG = tilt d.j · sigma (d.j - 1)`
that measures the old terms. In standing we bound the floor of the growth numerator (`gFloor_ge`)
and the caps `eCapG` and `ScapG` (`eCapG_le`, `ScapG_le`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGTop

open BoxesGrowth Protocol Protocol.StageSetup Protocol.StageSetup.Boxes Leaves GrowthRates
  RecoverGParent RecoverGParentCore OldStrainState

/-- Sign facts on the top tilt and vorticity bands of the growth boxes, with the chart condition
that the angle from each older layer to the newest stays below `π/2`. -/
structure VthTopSigns (d : LeafData) : Prop where
  /-- The lower assumed top tilt band is nonnegative. -/
  loA_nonneg : 0 ≤ d.cG.box.vthTopLoA
  /-- The upper recovered top tilt band is at least `1`. -/
  hiR_one_le : 1 ≤ d.cG.box.vthTopHiR
  /-- The lower recovered top tilt band is at most `1`. -/
  loR_le_one : d.cG.box.vthTopLoR ≤ 1
  /-- The lower older vorticity band is nonnegative. -/
  OmOldLoA_nonneg : 0 ≤ d.cG.box.OmOldLoA
  /-- The first recovered top tilt coefficient is nonnegative. -/
  phiTopR1_nonneg : 0 ≤ d.cG.box.phiTopR1
  /-- The second recovered top tilt coefficient is at least `1`. -/
  phiTopR2_one_le : 1 ≤ d.cG.box.phiTopR2

  /-- The angle bound from each older layer to the newest is below `π/2`. -/
  chart_top : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
    oldTiltSum d.cG d.pd d.j kk +
      d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ Real.pi / 2

  /-- The upper top tilt band times the planting angle is at most `π/2`. -/
  top_small : d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ Real.pi / 2

/-- The budget for the top relative tilt: the sign facts and a drift over the horizon that fits in
the recovered band. -/
structure VthTopBudget (d : LeafData) : Prop extends VthTopSigns d where
  /-- The decrease of the top relative tilt over the horizon fits in `(1 - vthTopLoR) s`. -/
  drift : ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) *
      (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
          (2 * oldTiltSum d.cG d.pd d.j kk +
            d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
          (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
        else 0) ≤
      (1 - d.cG.box.vthTopLoR) * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)

/-- For a later stage, a state in the assumed growth boxes lies in the assumed band of every entry
of the growth list. -/
theorem assumed_of_mem (d : LeafData) (hj : 1 ≤ d.j) {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) {b : BoxSpec d.j}
    (hb : b ∈ growthList d.cG d.pd d.j) : b.lo ≤ b.f x ∧ b.f x ≤ b.hi := by
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, growthBoxes_ofStage] at hass
  exact (Boxes.ofList_inAssumed _ _ x).1 hass b hb

/-- Under the schedule fact `SchedS4`, the older tilt sum from layer `k` is at most
`vthOldHiA (1 + εs) s (k + 2)`. -/
private theorem oldTiltSum_le_of_S4 (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (k : Fin (j + 1))
    (hk : k.val + 2 ≤ j) {εs : ℝ} {m : ℕ} (hjm : j ≤ m) (hv : 0 ≤ c.box.vthOldHiA) {s : ℕ → ℝ}
    (hs : ∀ l : ℕ, l < j → Readout.tiltS pd l = s (l + 1)) (hS4 : SchedS4 εs s m) :
    oldTiltSum c pd j k ≤ c.box.vthOldHiA * ((1 + εs) * s (k.val + 2)) :=
  sum_ite_tiltS_le_of_S4 k hk hjm hv hs hS4

/-- A sum over `l < j - 1` in `Fin (j + 1)` is a sum over `range (j - 1)`. -/
theorem sum_fin_lt_eq (j : ℕ) (f : ℕ → ℝ) :
    (∑ l : Fin (j + 1), if l.val < j - 1 then f l.val else 0) = ∑ l ∈ Finset.range (j - 1), f l
      := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < j - 1 then f n else 0) (j + 1),
    ← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Under the schedule fact `SchedS1`, `(1 - εs)` times the sum of the scales `sig (p + 1)` for
`p < j - 1` is at most `sig (j - 1)`. -/
theorem clock_sum_le {εs : ℝ} {sig : ℕ → ℝ} {m j : ℕ} (hS1 : SchedS1 εs sig m) (hj : 1 ≤ j)
    (hjm : j ≤ m) (hεs : εs < 1) :
    (1 - εs) * (∑ p ∈ Finset.range (j - 1), sig (p + 1)) ≤ sig (j - 1) := by
  have h5 := (hS1.2.2.2.2.1 (j - 1) (by omega)).1
  have hle : (∑ p ∈ Finset.range (j - 1), sig (p + 1)) ≤ ∑ p ∈ Finset.range (j - 1 + 1), sig p := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ sig 0 := le_trans zero_le_one (hS1.2.1 0 (by omega))
    linarith
  have h1e : 0 ≤ 1 - εs := by linarith
  exact le_trans (mul_le_mul_of_nonneg_left hle h1e) h5

/-- Under the schedule fact `SchedS9`, `(1 - εs)` times the sum of `sig (p + 1) tilt (p + 2)` over
the older layers is at most `(1 + εs) tilt j · sig (j - 1)`. -/
theorem mixed_sum_le {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ} {m j : ℕ}
    (hS9 : SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
      (steerRateAlong P N1 k)
      (tiltAmpAlong P N1 k sig) m)
    (hS10 : sched_S10 εs sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
      (steerRateAlong P N1 k) m)
    (hj : 2 ≤ j) (hjm : j ≤ m) (hεs : 0 ≤ εs) :
    (1 - εs) * (∑ p ∈ Finset.range (j - 1), sig (p + 1) * tiltAlong P N1 k sig (p + 2)) ≤
      (1 + εs) * (tiltAlong P N1 k sig j * sig (j - 1)) := by
  have h10 := (hS10.2 j (by omega) hjm).2.2.2
  have h9 := (hS9.1 j hj hjm).2.2.2.1
  have hre : (∑ p ∈ Finset.range (j - 1), sig (p + 1) * tiltAlong P N1 k sig (p + 2)) =
      ∑ i ∈ Finset.Icc 2 j, tiltAlong P N1 k sig i * sig (i - 1) := by
    have : Finset.Icc 2 j = (Finset.range (j - 1)).map ⟨(· + 2), add_left_injective 2⟩
      := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨q - 2, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, Finset.sum_map]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    have hp : p + 2 - 1 = p + 1 := by omega
    simp only [Function.Embedding.coeFn_mk, hp]
    ring
  rw [hre]
  have h1e : 0 ≤ 1 + εs := by linarith
  exact h10.trans (mul_le_mul_of_nonneg_left h9 h1e)

/-- In standing, at the planting of stage `d.j` the layer below the newest is flat with zero
vorticity and zero tilt. -/
theorem planting_of (d : LeafData) (hst : GenStanding d) :
    Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
        ⟨d.j - 1, by have := hst.one_le; omega⟩ 0 = 0 ∧
      (Readout.stageSetup d.pd d.j).x0.Omega ⟨d.j - 1, by have := hst.one_le; omega⟩ = 0 ∧
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
        ⟨d.j - 1, by have := hst.one_le; omega⟩ 0) = 0 ∧
      Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
        (Fin.last d.j) =
        Mat2.unitAt (Readout.stageSetup d.pd d.j).inp.sAngle := by
  have hj := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have key : ∀ j : ℕ, ∀ h : j = n + 1, ∀ _ : 1 ≤ j,
      Readings.zeta (Readout.stageSetup d.pd j).P (Readout.stageSetup d.pd j).x0 ⟨j - 1,
        by omega⟩ 0 = 0 ∧
      (Readout.stageSetup d.pd j).x0.Omega ⟨j - 1, by omega⟩ = 0 ∧
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd j).P (Readout.stageSetup d.pd j).x0
        ⟨j - 1, by omega⟩ 0) = 0 ∧
      Readings.zeta (Readout.stageSetup d.pd j).P (Readout.stageSetup d.pd j).x0 (Fin.last j) =
        Mat2.unitAt (Readout.stageSetup d.pd j).inp.sAngle := by
    intro j h hj1; subst h
    have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1 + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp)
    rw [hidx]
    exact ⟨pf.land_zeta1, pf.land_Omega, pf.land_phi, pf.top_zeta⟩
  exact key d.j hn hj

/-- In standing, the frozen planting angle of the newest layer lies in `(0, π/2)`. -/
theorem s_top_window (d : LeafData) (hst : GenStanding d) :
    0 < (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ∧
      (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) < Real.pi / 2 := by
  have h1 := hst.sched.sTilt_pos
  have h2 := hst.sched.sTilt_lt
  dsimp only [LeafData.S] at h1 h2
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have key : ∀ j : ℕ, ∀ _ : j = n + 1,
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (j + 1) =
        (Frozen.ofStage d.cG.cap d.pd j).s (Fin.last j) := by
    intro j _; exact Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k j
  rw [key d.j hn] at h1 h2
  exact ⟨h1, h2⟩

/-- In standing, the frozen tilt amplitude is positive. -/
theorem varpi_pos (d : LeafData) (hst : GenStanding d) :
    0 < (Frozen.ofStage d.cG.cap d.pd d.j).varpi := by
  have hL := hst.sched.Lam_pos
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have key : ∀ j : ℕ, ∀ _ : j = n + 1,
      SkeletonReadout.Lam d.P d.N1 d.k (j + 1) = (Readout.inputs d.pd j).Lam := by
    intro j _; exact Skeleton.ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k j
  rw [key d.j hn] at hL
  exact mul_pos hL (s_top_window d hst).1

/-- In standing with the hypothesis constants from the letters, the clock law holds at stage
`d.j`. -/
theorem clockLaw_of (d : LeafData) (hst : GenStanding d)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) :
    SchedClockLaw d.W d.P d.N1 (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1 - 1) := by
  have hH := hst.hH
  rw [hC] at hH
  rw [Nat.add_sub_cancel]
  refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
  exact hH.clock_all n hn (by omega)

/-- For a later stage, the growth horizon is `CS / sigma (j - 1)`. -/
theorem horizon_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (Readout.stageSetup (protocolData W.CS P N1 k) j).thor -
        (Readout.stageSetup (protocolData W.CS P N1 k) j).tin =
      W.CS / (Protocol.readout W P N1 k).sigma (j - 1) := by
  change (Readout.stageSetup (protocolData W.CS P N1 k) j).tin +
      (Readout.inputs (protocolData W.CS P N1 k) j).horizon - _ = _
  rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
  change _ + (if j + 1 ≤ 1 then _ else W.CS / (Protocol.readout W P N1 k).sigma (j - 1)) - _ = _
  rw [ite_eq_right (by omega)]
  ring

/-- In standing with the tilt bands from the letters, the drift condition of `VthTopBudget`
holds. -/
theorem drift_ofLetters (d : LeafData) (hst : GenStanding d)
    (hvHiA : d.cG.box.vthTopHiA = 2 * d.W.Cvth) (hvA : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (hOA : d.cG.box.OmOldHiA = 2 * d.W.CW) (h3 : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS)
    (hK : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift) :
    ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) *
      (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
          (2 * oldTiltSum d.cG d.pd d.j kk +
            d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
          (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
        else 0) ≤
      (1 - d.cG.box.vthTopLoR) * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, hS4, _, _, _, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ
  have hsEq : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = s (d.j + 1) := by
    change Readout.tiltS d.pd (Fin.last d.j).val = _
    rw [Fin.val_last]; exact tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  have hεs4 : d.epsS ≤ 1 / 4 := by
    have hh1 := hst.hsmall.epss_le_eps
    have hh2 := hst.hεle
    have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
      (min_le_left _ _)
    linarith
  have hsjpos : 0 < s (d.j + 1) := by rw [← hsEq]; exact (s_top_window d hst).1
  have hK0 : 0 < d.L.kGrowthDrift := hst.hL.kGrowthDrift_pos
  have hhor : (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin =
      d.W.CS / σ (d.j - 1) := horizon_eq d.W d.P d.N1 d.k hj
  rw [h3, hsEq, hvHiA, hOA, hhor]
  simp only [hsigEq]
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s
          (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun kk _ ↦ ?_)
      rw [ite_eq_right (by omega)]
    rw [hzero, mul_zero]
    have : 0 ≤ (1 - (1 - d.L.kGrowthDrift * d.epsS)) * s (d.j + 1) := by cas
    exact this
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦
    lt_of_lt_of_le zero_lt_one (hS1.2.1 q hq)
  have hsj : 0 < s d.j ∧ s d.j ≤ d.epsS := ⟨(hS3.1 d.j hj2 (by omega)).1, (hS3.1 d.j hj2
    (by omega)).2.1⟩
  have hsj1 : s (d.j + 1) ≤ d.epsS := (hS3.1 (d.j + 1) (by omega) le_rfl).2.1
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) ≤
        (4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
          (4 * d.W.Cvth * (1 + d.epsS) * (σ (kk.val + 1) * s (kk.val + 2)) +
            2 * d.W.Cvth * s (d.j + 1) * σ (kk.val + 1)) := by
    intro kk hkk
    have hb := oldTiltSum_le_of_S4 d.cG d.pd d.j kk (by omega) (m := d.j + 1) (by omega)
      (by rw [hvA]; linarith [hW.Cvth_gt]) (s := s)
        (fun l _ ↦ tiltS_eq_tiltAlong d.W d.P d.N1 d.k l) hS4
    rw [hvA] at hb
    have hσk := hσpos (kk.val + 1) (by omega)
    have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have hCv := lt_trans zero_lt_one hW.Cvth_gt
    nlinarith [hb, hσk, hsjpos, hCW, hCv, mul_pos hCW hσk, mul_pos (mul_pos hCW hσk) hsjpos,
      mul_pos (mul_pos (mul_pos hCW hσk) hsjpos) hCv]
  have hA : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s
          (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) else 0) ≤
      (4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
        (4 * d.W.Cvth * (1 + d.epsS) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) +
          2 * d.W.Cvth * s (d.j + 1) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1))) := by
    have h1 : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s
          (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) else 0) ≤
        ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
          (4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
            (4 * d.W.Cvth * (1 + d.epsS) * (σ (kk.val + 1) * s (kk.val + 2)) +
              2 * d.W.Cvth * s (d.j + 1) * σ (kk.val + 1)) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
        (4 * d.W.Cvth * (1 + d.epsS) * (σ (p + 1) * s (p + 2)) + 2 * d.W.Cvth * s (d.j + 1) * σ
          (p + 1))),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hεs1 : d.epsS < 1 := by linarith
  have hM := mixed_sum_le hS9 hS10 hj2 (le_refl (d.j + 1) |>.trans' (Nat.le_succ d.j)) hεs.le
  have hCsum := clock_sum_le hS1 hj (Nat.le_succ d.j) hεs1
  have hσj : 0 < σ (d.j - 1) := hσpos (d.j - 1) (by omega)
  set M := ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)
  set Cs := ∑ p ∈ Finset.range (d.j - 1), σ (p + 1)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun p hp ↦ by
    have hp' := Finset.mem_range.1 hp
    exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg (fun p hp ↦ by grind)
  rw [div_mul_eq_mul_div, div_le_iff₀ hσj]
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hW.CS_gt
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hB0 : 0 ≤ 4 * d.W.CW * d.W.Cvth * s (d.j + 1) := by positivity
  have h2 : d.W.CS * (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s
          (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) else 0) ≤
      d.W.CS * ((4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
        (4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs)) :=
    mul_le_mul_of_nonneg_left hA hCS.le
  have h3 : (1 - d.epsS) * (4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs) ≤
      d.W.Cvth * σ (d.j - 1) * (4 * (1 + d.epsS) ^ 2 * s d.j + 2 * s (d.j + 1)) := by
    have e1 : (1 - d.epsS) * M ≤ (1 + d.epsS) * (s d.j * σ (d.j - 1)) := hM
    have e2 : (1 - d.epsS) * Cs ≤ σ (d.j - 1) := hCsum
    have a1 : 4 * d.W.Cvth * (1 + d.epsS) * ((1 - d.epsS) * M) ≤
        4 * d.W.Cvth * (1 + d.epsS) * ((1 + d.epsS) * (s d.j * σ (d.j - 1))) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have a2 : 2 * d.W.Cvth * s (d.j + 1) * ((1 - d.epsS) * Cs) ≤ 2 * d.W.Cvth * s (d.j + 1) * σ
      (d.j - 1) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    have eqL : (1 - d.epsS) * (4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs) =
        4 * d.W.Cvth * (1 + d.epsS) * ((1 - d.epsS) * M) +
          2 * d.W.Cvth * s (d.j + 1) * ((1 - d.epsS) * Cs) := by ring
    have eqR : d.W.Cvth * σ (d.j - 1) * (4 * (1 + d.epsS) ^ 2 * s d.j + 2 * s (d.j + 1)) =
        4 * d.W.Cvth * (1 + d.epsS) * ((1 + d.epsS) * (s d.j * σ (d.j - 1))) +
          2 * d.W.Cvth * s (d.j + 1) * σ (d.j - 1) := by ring
    rw [eqL, eqR]
    exact add_le_add a1 a2
  have h4 : d.W.Cvth * σ (d.j - 1) * (4 * (1 + d.epsS) ^ 2 * s d.j + 2 * s (d.j + 1)) ≤
      d.W.Cvth * σ (d.j - 1) * (33 / 4 * d.epsS) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb : (1 + d.epsS) ^ 2 ≤ 25 / 16 := by nlinarith
    have c1 : (1 + d.epsS) ^ 2 * s d.j ≤ 25 / 16 * d.epsS := mul_le_mul hb hsj.2 hsj.1.le
      (by positivity)
    linarith
  have h5 : (1 - d.epsS) * (4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs) ≤
      d.W.Cvth * σ (d.j - 1) * (33 / 4 * d.epsS) := h3.trans h4
  have h6 : 4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs ≤
      d.W.Cvth * σ (d.j - 1) * (11 * d.epsS) := by
    have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith
    have hL0 : 0 ≤ 4 * d.W.Cvth * (1 + d.epsS) * M + 2 * d.W.Cvth * s (d.j + 1) * Cs
      := by positivity
    have h7 := mul_le_mul_of_nonneg_right h34 hL0
    linarith [h5, h7]
  calc d.W.CS * (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * σ (kk.val + 1) * (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s
          (d.j + 1)) *
          (2 * d.W.Cvth * s (d.j + 1)) else 0)
      ≤ d.W.CS * ((4 * d.W.CW * d.W.Cvth * s (d.j + 1)) *
          (d.W.Cvth * σ (d.j - 1) * (11 * d.epsS))) :=
        h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hB0) hCS.le)
    _ = (44 * d.W.CS * d.W.CW * d.W.Cvth ^ 2) * (d.epsS * s (d.j + 1) * σ (d.j - 1)) := by ring
    _ ≤ d.L.kGrowthDrift * (d.epsS * s (d.j + 1) * σ (d.j - 1)) := by
        have h44 : 44 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift := by linarith
        have hp : 0 ≤ d.epsS * s (d.j + 1) * σ (d.j - 1) := by positivity
        exact mul_le_mul_of_nonneg_right h44 hp
    _ = (1 - (1 - d.L.kGrowthDrift * d.epsS)) * s (d.j + 1) * σ (d.j - 1) := by ring

/-- The scale `sigma j` of the layer below the newest. -/
@[expose] def sigJ (d : LeafData) : ℝ := (Protocol.readout d.W d.P d.N1 d.k).sigma d.j

/-- The planting angle of the newest layer, the schedule tilt of layer `d.j + 1`. -/
@[expose]
def sAngG (d : LeafData) : ℝ := tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
  (d.j + 1)

/-- The amplitude tolerance of the layer below the newest during growth. -/
@[expose] def aPrevTolG (d : LeafData) : ℝ := BoxesGeneric.growthAPrevTol d.L d.epsS

/-- In standing, `aPrevTolG ≥ 0`. -/
theorem aPrevTolG_nonneg (d : LeafData) (hst : GenStanding d) : 0 ≤ aPrevTolG d := by
  unfold aPrevTolG BoxesGeneric.growthAPrevTol
  have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; have := hst.hεs
  positivity

/-- In standing, `aPrevTolG ≤ 1/2`. -/
theorem aPrevTolG_le_half (d : LeafData) (hst : GenStanding d) : aPrevTolG d ≤ 1 / 2 := by
  unfold aPrevTolG BoxesGeneric.growthAPrevTol
  have h1 := hst.hDom.kAmpHold_dom
  have h2 := hst.hsmall.ampHold_eps
  have h3 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have h4 := hst.hL.kClock_pos
  have h5 := hst.hL.kLogPHold_pos
  have hεs := hst.hεs
  nlinarith only [h1, h2, h3, h4, h5, hεs]

/-- The gradient numerator of the growth floor:
`(1 - aPrevTolG) sigJ^2 sin ((1 - kGrowthDrift εs) sAngG)`. -/
@[expose] def gNumG (d : LeafData) : ℝ :=
  (1 - aPrevTolG d) * sigJ d ^ 2 * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d)

/-- The frozen angle of the newest layer is `sAngG`. -/
theorem sAngG_eq (d : LeafData) :
    (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = sAngG d := by
  change Readout.tiltS d.pd (Fin.last d.j).val = _
  rw [Fin.val_last]; exact tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j

/-- The frozen scale of the layer below the newest is `sigJ`. -/
theorem sigJ_eq (d : LeafData) (hj : 1 ≤ d.j) :
    (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = sigJ d := by
  change Readout.sigma d.pd (d.j - 1) = _
  unfold sigJ
  have : d.j = d.j - 1 + 1 := by omega
  conv_rhs => rw [this, Bridge.readout_sigma_succ]
  rfl

/-- In the assumed growth boxes, the angle from each older layer to the newest lies in
`[0, π/2]`. -/
theorem thetaIdx_top_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) {y : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed y) (k : Fin (d.j + 1))
      (hk : k < Fin.last d.j) :
    0 ≤ thetaIdx (Readout.stageSetup d.pd d.j).P y k (Fin.last d.j) ∧
      thetaIdx (Readout.stageSetup d.pd d.j).P y k (Fin.last d.j) ≤ Real.pi / 2 := by
  have hj := hst.one_le
  have hkv := Fin.lt_def.1 hk
  simp only [Fin.val_last] at hkv
  have hrel : relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) =
      thetaIdx (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ (Fin.last d.j) := by
    rw [relTilt_eq_thetaIdx _ y (Fin.last d.j) (by simp; omega)]
    congr 1
  have hwin : d.cG.box.vthTopLoA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ∧
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ≤
      d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) :=
    assumed_of_mem d hj hass (BootBReadback.specVthTop_mem d.cG d.pd d.j)
  have hs0 := (s_top_window d hst).1.le
  have hϑ0 : 0 ≤ relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) :=
    le_trans (mul_nonneg hb.loA_nonneg hs0) hwin.1
  have hadd := thetaIdx_add (Readout.stageSetup d.pd d.j).P y k ⟨d.j - 1, by omega⟩ (Fin.last d.j)
  rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
  · have hθ := thetaIdx_prev_window_of d hst hcb hass k (by change k.val ≤ d.j - 1; omega)
    have hΘ := hb.chart_top k hlt
    have hprev : thetaIdx (Readout.stageSetup d.pd d.j).P y k (prevIdx d.j) =
        thetaIdx (Readout.stageSetup d.pd d.j).P y k ⟨d.j - 1, by omega⟩ := rfl
    rw [hprev] at hθ
    constructor
    · rw [← hadd, ← hrel]; linarith [hθ.1]
    · rw [← hadd, ← hrel]
      have := abs_le.1 hθ.2
      linarith [hwin.2, this.2]
  · have hkeq : k = ⟨d.j - 1, by omega⟩ := Fin.ext (by change k.val = d.j - 1; omega)
    have hk' : thetaIdx (Readout.stageSetup d.pd d.j).P y k (Fin.last d.j) =
        thetaIdx (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ (Fin.last d.j) :=
      congrArg (fun kk ↦ thetaIdx (Readout.stageSetup d.pd d.j).P y kk (Fin.last d.j)) hkeq
    rw [hk', ← hrel]
    exact ⟨hϑ0, hwin.2.trans hb.top_small⟩

/-- The values of the growth box constants as functions of the letters, as `Consts.ofLetters` sets
them. -/
structure GrowthValues (d : LeafData) : Prop where
  /-- The recovered previous-layer gradient-ratio tolerance is the derived growth tolerance
  `aPrevTolG`. -/
  aPrevR : d.cG.box.aPrevR = aPrevTolG d
  /-- The recovered older-layer gradient-ratio tolerance is `kAmpHold*epsS`. -/
  aOldR : d.cG.box.aOldR = d.L.kAmpHold * d.epsS
  /-- The recovered lower top relative-tilt coefficient is `1-kGrowthDrift*epsS`. -/
  vthTopLoR : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS
  /-- The recovered upper top relative-tilt coefficient is exactly one. -/
  vthTopHiR : d.cG.box.vthTopHiR = 1
  /-- The recovered previous-layer tilt tolerance is zero. -/
  phiPrevR : d.cG.box.phiPrevR = 0
  /-- The recovered lower covector-length ratio is `1-kGrowthDrift*epsS`. -/
  chiLoR : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS
  /-- The recovered upper covector-length ratio is `1+2*kGrowthDrift*epsS`. -/
  chiHiR : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS)
  /-- The assumed lower older-layer relative-tilt coefficient is half `cvth`. -/
  vthOldLoA : d.cG.box.vthOldLoA = d.W.cvth / 2
  /-- The assumed upper older-layer relative-tilt coefficient is twice `Cvth`. -/
  vthOldHiA : d.cG.box.vthOldHiA = 2 * d.W.Cvth
  /-- The assumed previous-layer tilt tolerance is `2*(Cphi+Cvth)`. -/
  phiPrevA : d.cG.box.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth)
  /-- The assumed lower top relative-tilt coefficient is zero. -/
  vthTopLoA : d.cG.box.vthTopLoA = 0
  /-- The assumed lower older-vorticity coefficient is half `cW`. -/
  OmOldLoA : d.cG.box.OmOldLoA = d.W.cW / 2
  /-- The steering-scale coefficient in the recovered top tilt bound is zero. -/
  phiTopR1 : d.cG.box.phiTopR1 = 0
  /-- The tilt-scale coefficient in the recovered top tilt bound is one. -/
  phiTopR2 : d.cG.box.phiTopR2 = 1
  /-- The assumed upper top relative-tilt coefficient is twice `Cvth`. -/
  vthTopHiA : d.cG.box.vthTopHiA = 2 * d.W.Cvth
  /-- The recovered lower previous-vorticity coefficient is zero. -/
  OmPrevLoR : d.cG.box.OmPrevLoR = 0
  /-- The recovered upper previous-vorticity coefficient is zero. -/
  OmPrevHiR : d.cG.box.OmPrevHiR = 0
  /-- The assumed upper older-vorticity coefficient is twice `CW`. -/
  OmOldHiA : d.cG.box.OmOldHiA = 2 * d.W.CW
  /-- The assumed older-layer gradient-ratio tolerance is `2*kAmpHold*epsS`. -/
  aOldA : d.cG.box.aOldA = 2 * (d.L.kAmpHold * d.epsS)

/-- The vorticity cap of an older layer: `OmOldHiA` times its frozen scale, and `0` for the layer
below the newest. -/
@[expose] def OmCapG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val < d.j - 1 then d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k else 0

/-- The angle cap from layer `k` to the newest: its older tilt sum plus `sAngG`. -/
@[expose] def ThTopG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val < d.j - 1 then oldTiltSum d.cG d.pd d.j k + sAngG d else sAngG d

/-- The gradient amplitude cap of layer `k`. -/
@[expose] def AcapG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  (1 + (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d)) * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2

/-- The cap on the strain sum on the newest layer: vorticity caps times squared angle caps. -/
@[expose] def ScapG (d : LeafData) : ℝ :=
  ∑ k : Fin (d.j + 1), if k < Fin.last d.j then 1 * OmCapG d k * ThTopG d k ^ 2 else 0

/-- A crude cap on the strain sum on layer `k`, with angles up to `π`. -/
@[expose] def SkCapG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  ∑ l : Fin (d.j + 1), if l < k then 1 * OmCapG d l * Real.pi ^ 2 else 0

/-- The cap on the error term of the newest strain. -/
@[expose] def eCapG (d : LeafData) : ℝ :=
  ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
    d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k *
      (2 * oldTiltSum d.cG d.pd d.j k + sAngG d) * sAngG d else 0

/-- The cap on the rate of the angle to the newest layer. -/
@[expose] def DcapG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val < d.j - 1 then SkCapG d k + ScapG d else eCapG d

/-- The slope ratio box is an entry of the growth list. -/
theorem specSlopeRatio_mem (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specSlopeRatio c pd j ∈ growthList c pd j := by
  unfold growthList specs
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))

/-- Along a growth run, the top relative tilt decreases from the planting angle at a rate at most
the older strain caps, so it lies between `s` minus that drift and `s`. -/
private theorem vthTop_core_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) -
          (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
            d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
              (2 * oldTiltSum d.cG d.pd d.j kk +
                d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
              (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
            else 0) * (t - (Readout.stageSetup d.pd d.j).tin) ≤
          relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
        relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤
          (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  obtain ⟨hz1, hΩ0, hφp, hzt⟩ := planting_of d hst
  have hs_eq : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.sAngle := rfl
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hspos := s_top_window d hst
  have hT2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs (Fin.last d.j)).2.2 (by simp))
  have hP2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs ⟨d.j - 1, by omega⟩).2.2 (by simp; omega))
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs ⟨d.j - 1, by omega⟩).1)
  have hζT : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) ≠ 0 := fun s hs h ↦
    absurd (hT2 s hs) (by rw [h]; exact lt_irrefl _)
  have hζP : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ ≠ 0 := fun s hs h ↦
    absurd (hP2 s hs) (by rw [h]; exact lt_irrefl _)
  have h1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x (Readout.stageSetup d.pd d.j).tin)
      ⟨d.j - 1, by omega⟩ 0 = 0 := by rw [hx0]; exact hz1
  have hΩ : (x (Readout.stageSetup d.pd d.j).tin).Omega ⟨d.j - 1, by omega⟩ = 0
    := by rw [hx0]; exact hΩ0
  have hϑ0 : Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x
    (Readout.stageSetup d.pd d.j).tin)
        (Fin.last d.j) 0) -
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x
        (Readout.stageSetup d.pd d.j).tin)
        ⟨d.j - 1, by omega⟩ 0) = (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
    rw [hx0, hφp, sub_zero, hs_eq]
    unfold Readings.ehat
    rw [hzt, Skeleton.ReadoutDict.unitVec_apply, Stage1Basics.norm_unitAt, div_one,
      (Mat2.unitAt_coord _).1]
    exact Real.arcsin_sin (by linarith [hspos.1]) hspos.2.le
  have hE : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      0 ≤ GrowthExact.ErelTilt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) ∧
      GrowthExact.ErelTilt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) ≤
        ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
          d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
            (2 * oldTiltSum d.cG d.pd d.j kk +
              d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
            (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
          else 0 := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hassT := hass t htI
    have hwin := assumed_of_mem d hj hassT (BootBReadback.specVthTop_mem d.cG d.pd d.j)
    refine GrowthExact.ErelTilt_window d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) hj
      (Θ := fun kk ↦ oldTiltSum d.cG d.pd d.j kk)
      (Ωhi := fun kk ↦ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk)
      (ϑhi := d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
      (fun kk hkk ↦ zeta2_pos_of d hst hcb hrun kk
        (by change kk.val ≤ d.j - 1; omega) t htI)
      (hT2 t htI) (hP2 t htI)
      (fun kk hkk ↦ ?_) ?_ hb.chart_top (fun kk _ ↦ ?_) (fun kk hkk ↦ ?_)
    · have h := thetaIdx_prev_window_of d hst hcb hassT kk (by change kk.val ≤ d.j - 1; omega)
      exact ⟨h.1, (le_abs_self _).trans h.2⟩
    · have hs0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := hspos.1.le
      exact ⟨(mul_nonneg hb.loA_nonneg hs0).trans hwin.1, hwin.2⟩
    · change 0 ≤ d.P.eta _ ∧ d.P.eta _ ≤ 1
      exact eta_mem_unit hst.hP _
    · have hkk' : kk.val < d.j - 1 := hkk
      have hmem := BootBReadback.specOmOld_mem d.cG d.pd d.j (i := kk.val) hkk'
      have hw := assumed_of_mem d hj hassT hmem
      have hidx : layerIdx d.j kk.val = kk := Fin.ext (layerIdx_val (by omega))
      have hw' : d.cG.box.OmOldLoA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk ≤ (x t).Omega kk ∧
          (x t).Omega kk ≤ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
        have := hw; simp only [specOmOld, boxOmegaOld, hidx] at this; exact this
      have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
        change 0 < Readout.sigma d.pd kk.val
        have h := hst.hH.sigma_pos (kk.val + 1) (by omega)
        dsimp only [LeafData.S] at h
        rw [Bridge.readout_sigma_succ] at h
        exact h
      exact ⟨(mul_nonneg hb.OmOldLoA_nonneg hσ.le).trans hw'.1, hw'.2⟩
  intro t ht
  have hwin := GrowthExact.relTilt_top_window_growth hx hj hdet hζT hζP
    (fun s hs ↦ hT2 s (Ioo_subset_Icc_self hs)) (fun s hs ↦ hP2 s
      (Ioo_subset_Icc_self hs)) h1 hΩ hE t ht
  rw [hϑ0] at hwin
  have hrel : relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ 0)
          := by
    unfold relTilt tiltChart
    rw [dite_eq_right (by simp; omega)]
    congr 2
  rw [hrel]
  exact hwin

/-- Recovery of the top relative tilt box along a growth run, under `VthTopBudget`. -/
theorem vthTop_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopBudget d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (specVthTop d.cG d.pd d.j).lo' ≤ (specVthTop d.cG d.pd d.j).f (x t) ∧
        (specVthTop d.cG d.pd d.j).f (x t) ≤ (specVthTop d.cG d.pd d.j).hi' := by
  have ⟨_, _, hass⟩ := hrun
  intro t ht
  obtain ⟨hlo, hhi⟩ := vthTop_core_of d hst hcb hb.toVthTopSigns hrun t ht
  have hs0 := (s_top_window d hst).1.le
  change d.cG.box.vthTopLoR * _ ≤ relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
    relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤ d.cG.box.vthTopHiR * _
  refine ⟨?_, hhi.trans (by nlinarith [hb.hiR_one_le, hs0])⟩
  rcases eq_or_lt_of_le ht.1 with heq | _
  · rw [← heq] at hlo ⊢
    rw [sub_self, mul_zero, sub_zero] at hlo
    exact le_trans (by nlinarith [hb.loR_le_one, hs0]) hlo
  · have hj := hst.one_le
    have hlen : t - (Readout.stageSetup d.pd d.j).tin ≤
        (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin
          := by linarith [ht.2, hc.2]
    have he0 : 0 ≤ ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
          (2 * oldTiltSum d.cG d.pd d.j kk +
            d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
          (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) else 0 := by
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hlen he0
    linarith [hb.drift, hmono, hlo]

/-- The upper edge of the top relative tilt box along a growth run, which needs only the sign
facts. -/
theorem vthTop_upper_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (specVthTop d.cG d.pd d.j).f (x t) ≤ (specVthTop d.cG d.pd d.j).hi' := by
  intro t ht
  have hhi := (vthTop_core_of d hst hcb hb hrun t ht).2
  have hs0 := (s_top_window d hst).1.le
  change relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤ d.cG.box.vthTopHiR * _
  exact hhi.trans (by nlinarith [hb.hiR_one_le, hs0])

/-- Recovery of the tilt box of the newest layer along a growth run. -/
theorem phiTop_window_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (specPhiTop d.cG d.pd d.j).lo' ≤ (specPhiTop d.cG d.pd d.j).f (x t) ∧
        (specPhiTop d.cG d.pd d.j).f (x t) ≤ (specPhiTop d.cG d.pd d.j).hi' := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  obtain ⟨hz1, _, _, _⟩ := planting_of d hst
  have hP2 : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := fun s hs ↦
    (lt_of_le_of_lt hth.z2 ((hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2
      (by simp; omega))).ne'
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs ⟨d.j - 1, by omega⟩).1)
  have h1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x (Readout.stageSetup d.pd d.j).tin)
      ⟨d.j - 1, by omega⟩ 0 = 0 := by rw [hx0]; exact hz1
  intro t ht
  obtain ⟨_, hhi⟩ := vthTop_core_of d hst hcb hb hrun t ht
  have hs0 := (s_top_window d hst).1.le
  have hϖ0 := (varpi_pos d hst).le
  have hprev := GrowthExact.tiltChart_prev_eq_zero hx hj hdet hP2 h1 t ht
  have htop : tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    unfold relTilt
    rw [dite_eq_right (by simp; omega)]
    have hidx : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx]
    have hprev' : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := hprev
    rw [hprev', sub_zero]
  change -(d.cG.box.phiTopR1 * _ + d.cG.box.phiTopR2 * _) ≤
      tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
    tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤
      d.cG.box.phiTopR1 * _ + d.cG.box.phiTopR2 * _
  rw [htop]
  have hR1 : 0 ≤ d.cG.box.phiTopR1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi :=
    mul_nonneg hb.phiTopR1_nonneg hϖ0
  have hR2 : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      d.cG.box.phiTopR2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
    nlinarith [hb.phiTopR2_one_le, hs0]
  have hwinA := assumed_of_mem d hj (hass t ht) (BootBReadback.specVthTop_mem d.cG d.pd d.j)
  have hlo0 : 0 ≤ relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) :=
    le_trans (mul_nonneg hb.loA_nonneg hs0) hwinA.1
  constructor <;> linarith

/-- The scale `tilt d.j · sigma (d.j - 1)` that measures the old terms. -/
@[expose] def frakSG (d : LeafData) : ℝ :=
  tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma d.j *
    (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)

/-- In standing, `0 < sAngG ≤ εs ≤ 1/4`. -/
theorem sAngG_window (d : LeafData) (hst : GenStanding d) :
    0 < sAngG d ∧ sAngG d ≤ d.epsS ∧ d.epsS ≤ 1 / 4 := by
  have hj := hst.one_le
  obtain ⟨_, _, hS3, _, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS3
  have htop := s_top_window d hst
  rw [sAngG_eq] at htop
  have hεs4 : d.epsS ≤ 1 / 4 := by
    have hh1 := hst.hsmall.epss_le_eps
    have hh2 := hst.hεle
    have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
      (min_le_left _ _)
    linarith
  exact ⟨htop.1, (hS3.1 (d.j + 1) (by omega) le_rfl).2.1, hεs4⟩

/-- In standing, `cos sAngG ≥ 24/25`. -/
theorem cos_sAngG_ge (d : LeafData) (hst : GenStanding d) : 24 / 25 ≤ Real.cos (sAngG d) := by
  obtain ⟨h0, h1, h2⟩ := sAngG_window d hst
  have := Real.one_sub_sq_div_two_le_cos (x := sAngG d)
  nlinarith only [this, h0, h1, h2]

/-- In standing, each older tilt sum is nonnegative and at most `5/2 Cvth` times the tilt of layer
`kk + 2`. -/
theorem oldTiltSum_le_lin (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) (kk : Fin
    (d.j + 1))
    (hkk : kk.val < d.j - 1) :
    0 ≤ oldTiltSum d.cG d.pd d.j kk ∧ oldTiltSum d.cG d.pd d.j kk ≤ 5 / 2 * d.W.Cvth *
      tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (kk.val + 2) := by
  have hj := hst.one_le
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  obtain ⟨_, _, hS3, hS4, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS3 hS4
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv.vthOldHiA]; linarith only [hCv]
  have hb := oldTiltSum_le_of_S4 d.cG d.pd d.j kk (by omega) (m := d.j + 1) (by omega) hv0
    (s := tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma)
    (fun l _ ↦ tiltS_eq_tiltAlong d.W d.P d.N1 d.k l) hS4
  rw [hv.vthOldHiA] at hb
  have hsk : 0 < tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (kk.val + 2) :=
    (hS3.1 (kk.val + 2) (by omega) (by omega)).1
  refine ⟨oldTiltSum_nonneg d.cG d.pd d.j kk hv0 (fun l hl ↦ hst.growthFacts.tiltS_pos l.val
    (by omega)), ?_⟩
  have hcs : 0 ≤ d.W.Cvth * tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
    (kk.val + 2) :=
    (mul_pos (lt_trans zero_lt_one hCv) hsk).le
  have h2 : 2 * d.W.Cvth * ((1 + d.epsS) *
      tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (kk.val + 2)) ≤
      5 / 2 * d.W.Cvth * tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
        (kk.val + 2) := by nlinarith
  exact hb.trans h2

/-- From stage two on, the old mixed sum weighted by `a` plus the old clock sum weighted by
`c * sAngG d` is at most `(5 / 3 * a + 4 / 3 * c * d.epsS) * frakSG d`. -/
private theorem mixed_add_clock_sum_le_frakSG (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * (∑ p ∈ Finset.range (d.j - 1), (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) *
        tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 2)) +
      c * sAngG d * (∑ p ∈ Finset.range (d.j - 1),
        (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1))
      ≤ (5 / 3 * a + 4 / 3 * c * d.epsS) * frakSG d := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, hS4, _, _, _, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ with hs
  obtain ⟨hsA0, -, hεs4⟩ := sAngG_window d hst
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  have hM := mixed_sum_le hS9 hS10 hj2 (Nat.le_succ d.j) hεs.le
  have hCs := clock_sum_le hS1 hj (Nat.le_succ d.j) (by linarith only [hεs4])
  have hM0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) :=
    Finset.sum_nonneg (fun p hp ↦ by
      have hp' := Finset.mem_range.1 hp
      exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
  have hCs0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) :=
    Finset.sum_nonneg (fun p hp ↦ by grind)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have hsj : 0 < s d.j := (hS3.1 d.j hj2 (by omega)).1
  have hσj := hσpos (d.j - 1) (by omega)
  have hss0 : 0 ≤ s d.j * σ (d.j - 1) := (mul_pos hsj hσj).le
  have hM2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) ≤ 5 / 3 * (s d.j * σ (d.j - 1))
    := by nlinarith
  have hCs2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1)) ≤ 4 / 3 * σ (d.j - 1) := by nlinarith
  have hS4j := hS4 d.j (d.j + 1) hj (Nat.le_succ d.j) le_rfl
  have hsucc : sAngG d ≤ d.epsS * s d.j := by
    have : (∑ l ∈ Finset.Ioc d.j (d.j + 1), s l) = sAngG d := by cas
    rw [← this]; exact hS4j
  rw [hfr]
  have e1 := mul_le_mul_of_nonneg_left hM2 ha
  have e2 := mul_le_mul_of_nonneg_left hCs2 (mul_nonneg hc hsA0.le)
  have e3 : sAngG d * σ (d.j - 1) ≤ d.epsS * (s d.j * σ (d.j - 1)) := by nlinarith only [hsucc, hσj]
  have e4 := mul_le_mul_of_nonneg_left e3 hc
  linarith only [e1, e2, e4]

/-- A sum over the layers below the previous one of `m σ (a Θ + sAngG)` is at most
`(4 a + 1) m Cvth frakSG` when `0 ≤ a ≤ 4`. -/
theorem sum_oldTiltSum_add_sAngG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (ha4 : a ≤ 4) :
    (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        m * (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) *
          (a * oldTiltSum d.cG d.pd d.j k + sAngG d) else 0) ≤
      (4 * a + 1) * m * d.W.Cvth * frakSG d := by
  have hj := hst.one_le
  obtain ⟨hS1, _, hS3, _, _, _, _, _, _, _, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma
  set s := tiltAlong d.P d.N1 d.k σ with hs
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  have hk0 : 0 ≤ (4 * a + 1) * m * d.W.Cvth := by positivity
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · rw [Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)]), hfr]
    have hj1' : d.j = 1 := by omega
    have hsj : 0 < s d.j := by
      rw [hs, hj1']; change 0 < stageTilt d.P 1 _ _ _
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos
    exact mul_nonneg hk0 (mul_pos hsj (hσpos (d.j - 1) (by omega))).le
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      m * σ (kk.val + 1) * (a * oldTiltSum d.cG d.pd d.j kk + sAngG d) ≤
        (5 / 2 * a * m * d.W.Cvth) * (σ (kk.val + 1) * s (kk.val + 2)) +
          m * sAngG d * σ (kk.val + 1) := by
    intro kk hkk
    obtain ⟨_, hΘ⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have h0 : 0 ≤ a * (m * σ (kk.val + 1)) :=
      mul_nonneg ha (mul_nonneg hm (hσpos (kk.val + 1) (by omega)).le)
    have := mul_le_mul_of_nonneg_left hΘ h0
    linarith only [this]
  have hsum : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        m * σ (k.val + 1) * (a * oldTiltSum d.cG d.pd d.j k + sAngG d) else 0) ≤
      (5 / 2 * a * m * d.W.Cvth) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) +
        m * sAngG d * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1)) := by
    have h1 : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        m * σ (k.val + 1) * (a * oldTiltSum d.cG d.pd d.j k + sAngG d) else 0) ≤
        ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
          (5 / 2 * a * m * d.W.Cvth) * (σ (k.val + 1) * s (k.val + 2)) +
            m * sAngG d * σ (k.val + 1) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (5 / 2 * a * m * d.W.Cvth) * (σ (p + 1) * s (p + 2)) +
      m * sAngG d * σ (p + 1)), Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hfr0 : 0 ≤ frakSG d := by
    rw [hfr]; exact (mul_pos (hS3.1 d.j hj2 (by omega)).1 (hσpos (d.j - 1) (by omega))).le
  refine hsum.trans ((mixed_add_clock_sum_le_frakSG d hst hj2 (a := 5 / 2 * a * m * d.W.Cvth)
    (c := m) (by positivity) hm).trans ?_)
  have h0 : 0 ≤ m * frakSG d := mul_nonneg hm hfr0
  have h1 := mul_le_mul_of_nonneg_left
    (show d.epsS ≤ 1 / 4 * d.W.Cvth by linarith only [hεs4, hCv]) h0
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4 (by linarith only [hCv]))
    (mul_nonneg h0 (by norm_num : (0 : ℝ) ≤ 1 / 6))
  linarith only [h1, h2]

/-- The frozen amplitude of layer `kk` is the readout amplitude at index `kk + 1`. -/
theorem ofStage_sig_eq_readout_sigma (d : LeafData) (kk : Fin (d.j + 1)) :
    (Frozen.ofStage d.cG.cap d.pd d.j).sig kk =
      (Protocol.readout d.W d.P d.N1 d.k).sigma (kk.val + 1) := by
  rfl

/-- In standing, `eCapG ≤ 18 CW Cvth sAngG frakSG`. -/
theorem eCapG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    eCapG d ≤ 18 * d.W.CW * d.W.Cvth * sAngG d * frakSG d := by
  have hCW : 0 < d.W.CW := by linarith only [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hsA0 := (sAngG_window d hst).1
  have hre : eCapG d = ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
      2 * d.W.CW * sAngG d * (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) *
        (2 * oldTiltSum d.cG d.pd d.j k + sAngG d) else 0 := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    split_ifs
    · rw [hv.OmOldHiA, ofStage_sig_eq_readout_sigma]; ring
    · rfl
  rw [hre]
  exact (sum_oldTiltSum_add_sAngG_le d hst hv (by positivity) zero_le_two (by norm_num)).trans_eq
      (by ring)

/-- The rate of the newest layer along the readout scales. -/
@[expose]
def GamTopG (d : LeafData) : ℝ := rateAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
  (d.j + 1)

/-- The log gain of the newest layer. -/
@[expose] def LTopG (d : LeafData) : ℝ := logGain d.P d.N1 d.k (d.j + 1)

/-- In standing, `ScapG ≤ 25 CW Cvth^2 εs GamTopG / LTopG + 6 CW εs sAngG frakSG`. -/
theorem ScapG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    ScapG d ≤ 25 * d.W.CW * d.W.Cvth ^ 2 * (d.epsS * GamTopG d / LTopG d) +
      6 * d.W.CW * d.epsS * sAngG d * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, hS4, hS5, _, _, _, hS9, hS10, _, _, _, hS14, _⟩ :=
    hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS5 hS9 hS10 hS14
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ with hs
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, _, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  have hL : 0 < LTopG d := (hS5.1 (d.j + 1) (by omega) le_rfl).1
  have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by omega) le_rfl).1
  have hvi := hS14.2.2.2.2.2 d.j hj (Nat.le_succ d.j)
  unfold ScapG
  have hre : (∑ k : Fin (d.j + 1),
    if k < Fin.last d.j then 1 * OmCapG d k * ThTopG d k ^ 2 else 0) =
      ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0 := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    unfold OmCapG ThTopG
    by_cases hk : k.val < d.j - 1
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
          ite_eq_left (Fin.lt_def.2 (by simp; omega)), hv.OmOldHiA,
        hsigEq]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]; split_ifs <;> simp
  rw [hre]
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by positivity
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
    rw [hzero, hfr]
    have hj1' : d.j = 1 := by omega
    have hsj : 0 < s d.j := by
      rw [hs, hj1']; change 0 < stageTilt d.P 1 _ _ _
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos
    have t1 : 0 ≤ 25 * d.W.CW * d.W.Cvth ^ 2 * (d.epsS * GamTopG d / LTopG d) :=
      mul_nonneg (mul_pos (mul_pos (by norm_num) hCW) (pow_pos (lt_trans zero_lt_one hCv) 2)).le hE0
    have t2 : 0 ≤ 6 * d.W.CW * d.epsS * sAngG d * (s d.j * σ (d.j - 1)) :=
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hCW) hεs) hsA0) (mul_pos hsj (hσpos
        (d.j - 1) (by omega)))).le
    linarith only [t1, t2]
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      2 * d.W.CW * σ (kk.val + 1) * (oldTiltSum d.cG d.pd d.j kk + sAngG d) ^ 2 ≤
        (25 * d.W.CW * d.W.Cvth ^ 2) * (σ (kk.val + 1) * s (kk.val + 2) ^ 2) +
          (4 * d.W.CW * sAngG d ^ 2) * σ (kk.val + 1) := by
    intro kk hkk
    obtain ⟨hΘ0, hΘ⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have hσk := hσpos (kk.val + 1) (by omega)
    have hsq : (oldTiltSum d.cG d.pd d.j kk + sAngG d) ^ 2 ≤
        2 * (5 / 2 * d.W.Cvth * s (kk.val + 2)) ^ 2 + 2 * sAngG d ^ 2 := by
      have h1 : (oldTiltSum d.cG d.pd d.j kk) ^ 2 ≤ (5 / 2 * d.W.Cvth * s (kk.val + 2)) ^ 2 :=
        pow_le_pow_left₀ hΘ0 hΘ 2
      nlinarith only [h1, sq_nonneg (oldTiltSum d.cG d.pd d.j kk - sAngG d)]
    have h0 : 0 ≤ 2 * d.W.CW * σ (kk.val + 1) := (mul_pos (mul_pos two_pos hCW) hσk).le
    have := mul_le_mul_of_nonneg_left hsq h0
    nlinarith only [this, h0]
  have hsum : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) ≤
      (25 * d.W.CW * d.W.Cvth ^ 2) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) ^ 2) +
        (4 * d.W.CW * sAngG d ^ 2) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1)) := by
    have h1 : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) ≤
        ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
          (25 * d.W.CW * d.W.Cvth ^ 2) * (σ (k.val + 1) * s (k.val + 2) ^ 2) +
            (4 * d.W.CW * sAngG d ^ 2) * σ (k.val + 1) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (25 * d.W.CW * d.W.Cvth ^ 2) * (σ (p + 1) * s (p + 2) ^ 2) +
      (4 * d.W.CW * sAngG d ^ 2) * σ (p + 1)), Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum]
  refine hsum.trans ?_
  have hsub : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) ^ 2) ≤
      ∑ i ∈ Finset.Ico 1 d.j, σ i * s (i + 1) ^ 2 := by
    have : Finset.Ico 1 d.j = (Finset.range (d.j - 1)).map ⟨(· + 1),
      add_left_injective 1⟩ := by
      ext q
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨q - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, Finset.sum_map]
    refine le_of_eq (Finset.sum_congr rfl (fun p _ ↦ ?_))
    simp only [Function.Embedding.coeFn_mk]
  have hOldStrain : (∑ i ∈ Finset.Ico 1 d.j, σ i * s (i + 1) ^ 2) ≤ d.epsS * GamTopG d / LTopG d
    := by
    rw [le_div_iff₀ hL]
    have : LTopG d * (∑ i ∈ Finset.Ico 1 d.j, σ i * s (i + 1) ^ 2) ≤ d.epsS * GamTopG d := hvi
    linarith only [this]
  have hCs := clock_sum_le hS1 hj (Nat.le_succ d.j) (by linarith only [hεs4])
  have hCs0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) :=
    Finset.sum_nonneg (fun p hp ↦ by grind)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have hσj := hσpos (d.j - 1) (by omega)
  have hsj : 0 < s d.j := (hS3.1 d.j hj2 (by omega)).1
  have hCs2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1)) ≤ 4 / 3 * σ (d.j - 1) := by
    have h7 := mul_le_mul_of_nonneg_right h34 hCs0
    nlinarith only [hCs, h7, hσj]
  have hS4j := hS4 d.j (d.j + 1) hj (Nat.le_succ d.j) le_rfl
  have hsucc : sAngG d ≤ d.epsS * s d.j := by
    have : (∑ l ∈ Finset.Ioc d.j (d.j + 1), s l) = sAngG d := by cas
    rw [← this]; exact hS4j
  rw [hfr]
  have c1 : 0 ≤ 25 * d.W.CW * d.W.Cvth ^ 2 := (mul_pos (mul_pos (by norm_num) hCW) (pow_pos
    (lt_trans zero_lt_one hCv) 2)).le
  have c2 : 0 ≤ 4 * d.W.CW * sAngG d ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left (hsub.trans hOldStrain) c1
  have e2 := mul_le_mul_of_nonneg_left hCs2 c2
  have e3 : sAngG d * σ (d.j - 1) ≤ d.epsS * (s d.j * σ (d.j - 1)) := by nlinarith only [hsucc, hσj]
  have e4 : 4 * d.W.CW * sAngG d ^ 2 * (4 / 3 * σ (d.j - 1)) ≤ 6 * d.W.CW * d.epsS * sAngG d *
    (s d.j * σ (d.j - 1)) := by
    have h0 : 0 ≤ d.W.CW * sAngG d := (mul_pos hCW hsA0).le
    have h5 := mul_le_mul_of_nonneg_left e3 h0
    have h6 : 0 ≤ d.W.CW * sAngG d * (d.epsS * (s d.j * σ (d.j - 1))) :=
      mul_nonneg h0 (mul_nonneg hεs.le (mul_pos hsj hσj).le)
    have f1 : 4 * d.W.CW * sAngG d ^ 2 * (4 / 3 * σ (d.j - 1)) = 16 / 3 * (d.W.CW * sAngG d *
      (sAngG d * σ (d.j - 1))) := by linarith
    have f2 : 6 * d.W.CW * d.epsS * sAngG d * (s d.j * σ (d.j - 1)) = 6 * (d.W.CW * sAngG d *
      (d.epsS * (s d.j * σ (d.j - 1)))) := by linarith
    rw [f1, f2]
    linarith only [h5, h6]
  linarith only [e1, e2, e4]

/-- In standing, the log gain of the newest layer is at least `1`. -/
theorem one_le_LTopG (d : LeafData) (hst : GenStanding d) : 1 ≤ LTopG d := by
  have hj := hst.one_le
  obtain ⟨_, _, _, _, hS5, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  obtain ⟨hL0, hL1, _⟩ := hS5.1 (d.j + 1) (by omega) le_rfl
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hεs := hst.hεs
  unfold LTopG
  nlinarith only [hL0, hL1, hεs4, hεs]

/-- In standing, the growth floor numerator minus the base amplitude is at least
`7/100 sigJ^2 sAngG`. -/
theorem gFloor_ge (d : LeafData) (hst : GenStanding d) :
    7 / 100 * (sigJ d ^ 2 * sAngG d) ≤ gNumG d - |d.P.A0| := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hS14, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS14
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith only [this, hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hAεs : aPrevTolG d ≤ 1 / 2 := aPrevTolG_le_half d hst
  have hA0 : d.P.A0 ≤ d.epsS * (sigJ d ^ 2 * sAngG d) := by
    have h := hS14.2.2.2.1 (d.j + 1) (by omega) le_rfl
    unfold sigJ sAngG
    simpa using h
  have hA0pos : 0 < d.P.A0 := lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 - d.L.kGrowthDrift * d.epsS) * sAngG d := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact mul_pos (by linarith only [hKεs]) hsA0
  have hy1 : y ≤ 1 / 4 := by nlinarith
  have hsin : 49 / 100 * sAngG d ≤ Real.sin y := by
    have h1 := Real.sin_gt_sub_cube hy0
    have h2 : y ^ 3 / 6 ≤ y / 96 := by
      have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith only [hy0, hy1]
      have hm := mul_le_mul_of_nonneg_left hy2 hy0.le
      have e3 : y ^ 3 = y * y ^ 2 := by ring
      rw [e3]; linarith only [hm]
    have h3 : (1 / 2) * sAngG d ≤ y := by rw [hy]; nlinarith only [hKεs, hsA0]
    linarith only [h1, h2, h3, hsA0]
  have hg : 49 / 200 * (sigJ d ^ 2 * sAngG d) ≤ gNumG d := by
    unfold gNumG
    rw [← hy]
    have h0 : 0 ≤ sigJ d ^ 2 := sq_nonneg _
    have : (1 / 2) * (49 / 100 * sAngG d) ≤ (1 - aPrevTolG d) * Real.sin y :=
      mul_le_mul (by linarith only [hAεs]) hsin (by nlinarith only [hsA0]) (by linarith only [hAεs])
    nlinarith only [this, h0]
  rw [abs_of_pos hA0pos]
  have hεs6 : d.epsS ≤ 1 / 6 := by
    have h1 := hst.hsmall.theta0_eps
    have h2 := hst.hDom.kTheta0_dom
    have h3 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith only [h1, h2, h3, hεs]
  have hX0 : 0 ≤ sigJ d ^ 2 * sAngG d := by positivity
  have : d.epsS * (sigJ d ^ 2 * sAngG d) ≤ 1 / 6 * (sigJ d ^ 2 * sAngG d)
    := mul_le_mul_of_nonneg_right hεs6 hX0
  linarith only [hg, hA0, this, hX0]

/-- With the growth values, `omOldAbs = 2 CW`. -/
theorem omOldAbs_eq (d : LeafData) (hst : GenStanding d)
    (hv : GrowthValues d) : omOldAbs d.cG = 2 * d.W.CW := by
  have hW := hst.hW
  unfold omOldAbs
  rw [hv.OmOldLoA, hv.OmOldHiA, abs_of_pos (by linarith only [hW.cW_pos]),
    abs_of_pos (by linarith only [hW.CW_gt, hW.vbar_gt])]
  exact max_eq_right (by linarith only [hW.cW_lt, hW.CW_gt, hW.vbar_gt])

/-- In standing, the older vorticity caps times the older tilt sums sum to at most
`25/3 CW Cvth frakSG`. -/
theorem rhoEnv_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    (∑ l : Fin (d.j + 1), if l < prevIdx d.j then
        (omOldAbs d.cG * Readout.sigma d.pd l.val) * oldTiltSum d.cG d.pd d.j l else 0) ≤
      25 / 3 * d.W.CW * d.W.Cvth * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, hS4, _, _, _, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ with hs
  have hsigEq : ∀ kk : Fin (d.j + 1), Readout.sigma d.pd kk.val = σ (kk.val + 1) := by
    intro kk; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  rw [omOldAbs_eq d hst hv]
  have hre : (∑ l : Fin (d.j + 1), if l < prevIdx d.j then
        (2 * d.W.CW * Readout.sigma d.pd l.val) * oldTiltSum d.cG d.pd d.j l else 0) =
      ∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
        (2 * d.W.CW * σ (l.val + 1)) * oldTiltSum d.cG d.pd d.j l else 0 := by rfl
  rw [hre]
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
        (2 * d.W.CW * σ (l.val + 1)) * oldTiltSum d.cG d.pd d.j l else 0) = 0 :=
      Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
    rw [hzero, hfr]
    have hj1' : d.j = 1 := by omega
    have hsj : 0 < s d.j := by
      rw [hs, hj1']; change 0 < stageTilt d.P 1 _ _ _
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos
    exact (mul_pos (mul_pos (mul_pos (by norm_num) hCW) (lt_trans zero_lt_one hCv))
      (mul_pos hsj (hσpos (d.j - 1) (by omega)))).le
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      (2 * d.W.CW * σ (kk.val + 1)) * oldTiltSum d.cG d.pd d.j kk ≤
        (5 * d.W.CW * d.W.Cvth) * (σ (kk.val + 1) * s (kk.val + 2)) := by
    intro kk hkk
    obtain ⟨_, hΘ⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have hσk := hσpos (kk.val + 1) (by omega)
    have h0 : 0 ≤ 2 * d.W.CW * σ (kk.val + 1) := (mul_pos (mul_pos two_pos hCW) hσk).le
    have := mul_le_mul_of_nonneg_left hΘ h0
    nlinarith only [this]
  have hsum : (∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
        (2 * d.W.CW * σ (l.val + 1)) * oldTiltSum d.cG d.pd d.j l else 0) ≤
      (5 * d.W.CW * d.W.Cvth) * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) := by
    have h1 : (∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
        (2 * d.W.CW * σ (l.val + 1)) * oldTiltSum d.cG d.pd d.j l else 0) ≤
        ∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
          (5 * d.W.CW * d.W.Cvth) * (σ (l.val + 1) * s (l.val + 2)) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (5 * d.W.CW * d.W.Cvth) * (σ (p + 1) * s (p + 2))),
      Finset.mul_sum]
  refine hsum.trans ?_
  have hM := mixed_sum_le hS9 hS10 hj2 (Nat.le_succ d.j) hεs.le
  have hM0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) :=
    Finset.sum_nonneg (fun p hp ↦ by
      have hp' := Finset.mem_range.1 hp
      exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have hsj : 0 < s d.j := (hS3.1 d.j hj2 (by omega)).1
  have hσj := hσpos (d.j - 1) (by omega)
  have hss0 : 0 ≤ s d.j * σ (d.j - 1) := (mul_pos hsj hσj).le
  have hM2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) ≤ 5 / 3 * (s d.j * σ (d.j - 1))
    := by nlinarith
  rw [hfr]
  have c0 : 0 ≤ 5 * d.W.CW * d.W.Cvth := by nlinarith only [hCW, hCv]
  have := mul_le_mul_of_nonneg_left hM2 c0
  nlinarith only [this]

/-- In standing, `sigJ^2 sAngG = LTopG sigJ sigma (d.j - 1)`. -/
theorem sigJsq_sAng_eq (d : LeafData) (hst : GenStanding d) :
    sigJ d ^ 2 * sAngG d = LTopG d * sigJ d * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)
      := by
  have hj := hst.one_le
  obtain ⟨_, _, _, _, _, _, _, _, hS9, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS9
  have h := (hS9.1 (d.j + 1) (by omega) le_rfl).1
  unfold sigJ sAngG LTopG
  simp only [Nat.add_sub_cancel] at h
  have : d.j + 1 - 2 = d.j - 1 := by omega
  rw [this] at h
  linear_combination ((Protocol.readout d.W d.P d.N1 d.k).sigma d.j) * h

/-- In standing, the scales increase up to stage `d.j`. -/
theorem sigmaClock_mono (d : LeafData) (hst : GenStanding d) {p q : ℕ} (hpq : p ≤ q)
    (hq : q + 1 ≤ d.j + 1) :
    (Protocol.readout d.W d.P d.N1 d.k).sigma p ≤ (Protocol.readout d.W d.P d.N1 d.k).sigma q := by
  obtain ⟨hS1, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  induction q with
  | zero => simp only [nonpos_iff_eq_zero] at hpq; subst hpq; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge p (n + 1) with hlt | hge
    · have h1 := ih (by omega) (by omega)
      have h2 := (hS1.1 (n + 1) (by omega) hq).2
      have h3 := hS1.2.1 (n + 1) hq
      simp only [Nat.add_sub_cancel] at h2
      nlinarith only [h1, h2, h3, hεs4]
    · have : p = n + 1 := by omega
      subst this; exact le_rfl

/-- In standing, the squared older scales sum to at most `16/15 sigma (d.j - 1)^2`. -/
theorem oldSqSum_le (d : LeafData) (hst : GenStanding d) :
    (∑ p ∈ Finset.range (d.j - 1), (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2) ≤
      16 / 15 * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) ^ 2 := by
  have hj := hst.one_le
  obtain ⟨hS1, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hεs := hst.hεs
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma
  have h5 := (hS1.2.2.2.2.1 (d.j - 1) (by omega)).2
  have hsub : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2) ≤ ∑ q ∈ Finset.range (d.j - 1 + 1),
    σ q ^ 2 := by
    rw [Finset.sum_range_succ']
    have : 0 ≤ σ 0 ^ 2 := sq_nonneg _
    linarith only [this]
  have hS0 : 0 ≤ ∑ q ∈ Finset.range (d.j - 1 + 1), σ q ^ 2 := Finset.sum_nonneg
    (fun q _ ↦ sq_nonneg _)
  have h1516 : (15 : ℝ) / 16 ≤ 1 - d.epsS ^ 2 := by nlinarith only [hεs4, hεs]
  have := mul_le_mul_of_nonneg_right h1516 hS0
  nlinarith only [this, h5, hsub]

/-- In standing at `d.j ≥ 2`, `sigma (d.j - 2) ≤ frakSG`. -/
theorem sigma_pp_le_frakSG (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) ≤ frakSG d := by
  obtain ⟨hS1, _, _, _, hS5, _, _, _, hS9, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS5 hS9
  obtain ⟨_, _, hεs4⟩ := sAngG_window d hst
  have hεs := hst.hεs
  have h := (hS9.1 d.j hj2 (Nat.le_succ d.j)).1
  obtain ⟨hL0, hL1, _⟩ := hS5.1 d.j (by omega) (Nat.le_succ d.j)
  have hL : 1 ≤ logGain d.P d.N1 d.k d.j := by nlinarith only [hL0, hL1, hεs4, hεs]
  have hσ0 : 0 ≤ (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) :=
    (lt_of_lt_of_le zero_lt_one (hS1.2.1 (d.j - 2) (by omega))).le
  unfold frakSG
  rw [h]
  nlinarith only [hL, hσ0]

/-- In standing, `frakSG > 0`. -/
theorem frakSG_pos (d : LeafData) (hst : GenStanding d) : 0 < frakSG d := by
  have hj := hst.one_le
  obtain ⟨hS1, _, hS3, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3
  have hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) :=
    lt_of_lt_of_le zero_lt_one (hS1.2.1 (d.j - 1) (by omega))
  have hs : 0 < tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma d.j := by
    rcases Nat.lt_or_ge d.j 2 with h | h
    · have hj1 : d.j = 1 := by omega
      rw [hj1]; change 0 < stageTilt d.P 1 _ _ _
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos
    · exact (hS3.1 d.j h (by omega)).1
  unfold frakSG
  exact mul_pos hs hσ

/-- In standing, the frozen scales are nonnegative. -/
theorem sigFrozen_nonneg (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hkk : kk.val + 1 ≤ d.j) :
    0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
  change 0 ≤ Readout.sigma d.pd kk.val
  have h := hst.hH.sigma_pos (kk.val + 1) (by omega)
  dsimp only [LeafData.S] at h
  rw [Bridge.readout_sigma_succ] at h
  exact h.le

/-- In standing, `eCapG ≥ 0`. -/
theorem eCapG_nonneg (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) : 0 ≤ eCapG d := by
  obtain ⟨hsA0, _, _⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hst.hW.CW_gt, hst.hW.vbar_gt]
  unfold eCapG
  refine Finset.sum_nonneg (fun kk _ ↦ ?_)
  split_ifs with hkk
  · obtain ⟨hΘ0, _⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have hσk := sigFrozen_nonneg d hst kk (by omega)
    rw [hv.OmOldHiA]
    have : 0 ≤ 2 * oldTiltSum d.cG d.pd d.j kk + sAngG d := by linarith only [hΘ0, hsA0]
    positivity
  · exact le_rfl

end RecoverGTop
end StageAux
end Skeleton
end AffineCore
