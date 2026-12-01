/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.LandingSigns

public import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactBudgetOfLetters
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.SteerCoreBudgets
import AffineCore.Skeleton.Framework.StageAux.TrackLettersEigen
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The older covector lengths and amplitude caps of the steer from the letters

In standing, proves the two scale-dependent parts of the steer compact budget.
`oldLenBudget_of_standing` gives `OldLenBudget`: the total `rho` drift `oldDriftTot` of each older
layer over growth, blend and steer is at most `36 CW Cvth CS εs` (`oldDriftTot_le`), since each
phase rate is at most `4 CW Cvth (1 + εs)` times a tilt-weighted sum of scales that is at most about
`εs sigma (j - 1)`. `scaleItems_of_standing` gives `ScaleItems`: the amplitude caps of the layer
below the newest and of the older layers fit below `thetaMax`, using `sigma (m - 1)^2 ≲ N^{1/8}`
from `HypH` (`sigma_sq_le_of_hypH`). The first lemmas read the schedule facts at the stage of the
datum.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverSCompactOldLenOfLetters

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Leaves AffineCore.StageAnalysis
open AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.RecoverSCompactGlue
open AffineCore.Skeleton.StageAux.GrowthRates

/-- In standing, the schedule fact `SchedS9` holds at stage `d.j + 1`. -/
private theorem sched_S9_rec (d : LeafData) (hst : GenStanding d) :
    SchedS9 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
      (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k)
      (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) :=
  ScheduleFacts.S9 hst.hschedF hst.clockLaw

/-- In standing, the schedule fact `sched_S10` holds at stage `d.j + 1`. -/
private theorem sched_S10_rec (d : LeafData) (hst : GenStanding d) :
    sched_S10 d.epsS d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma) (rateAlong d.P d.N1 d.k d.S.sigma)
      (steerRateAlong d.P d.N1 d.k) (d.j + 1) :=
  ScheduleFacts.S10 hst.hschedF hst.clockLaw

/-- In standing, every scale up to stage `d.j` is at least `1`. -/
theorem one_le_sigma (d : LeafData) (hst : GenStanding d) {q : ℕ} (hq : q + 1 ≤ d.j + 1) :
    1 ≤ d.S.sigma q :=
  (SteerCoreBudgets.sched_S1_rec d hst).2.1 q hq

/-- In standing, `(1 - εs)` times the sum of the scales up to `q` is at most `sigma q`. -/
theorem sum_sigma_le (d : LeafData) (hst : GenStanding d) {q : ℕ} (hq : q + 1 ≤ d.j + 1) :
    (1 - d.epsS) * (∑ p ∈ Finset.range (q + 1), d.S.sigma p) ≤ d.S.sigma q :=
  ((SteerCoreBudgets.sched_S1_rec d hst).2.2.2.2.1 q hq).1

/-- In standing, `Gam m ≤ sTilt m · sigma (m - 1)` for `2 ≤ m ≤ d.j + 1`. -/
private theorem Gam_le_sTilt_sigma (d : LeafData) (hst : GenStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) :
    d.S.Gam d.P d.N1 d.k m ≤ d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) :=
  ((sched_S9_rec d hst).1 m h2 hm).2.2.2.1

/-- In standing, `(1 - εs) logGain sigma (j - 1) ≤ Gam` at layer `d.j + 1`. -/
private theorem rate_window (d : LeafData) (hst : GenStanding d) :
    (1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)) ≤
      d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  have h := ((sched_S9_rec d hst).1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.2.1
  rwa [show d.j + 1 - 2 = d.j - 1 by omega] at h

/-- In standing, `(1 - εs)` times the sum of `sTilt i sigma (i - 1)` for `2 ≤ i ≤ m` is at most
`(1 + εs) Gam m`. -/
private theorem sum_sTilt_sigma_le (d : LeafData) (hst : GenStanding d) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m ≤ d.j + 1) :
    (1 - d.epsS) * (∑ i ∈ Finset.Icc 2 m, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) ≤
      (1 + d.epsS) * d.S.Gam d.P d.N1 d.k m :=
  ((sched_S10_rec d hst).2 m h1 hm).2.2.2

/-- In standing, the horizon of the stage is `CS / sigma (j - 1)`. -/
private theorem inputs_horizon_eq (d : LeafData) (hst : GenStanding d) :
    (Readout.inputs d.pd d.j).horizon = d.W.CS / d.S.sigma (d.j - 1) := by
  have hj := hst.one_le
  unfold LeafData.pd
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change (if d.j + 1 ≤ 1 then
      _ else d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
  rw [ite_eq_right (by omega)]
  rfl

/-- The planting angle of a stage is its tilt scale. -/
theorem tiltS_eq_tiltScaleAt (pd : ProtocolData) (l : ℕ) : Readout.tiltS pd l =
    tiltScaleAt pd l := by rfl

/-- In standing, the older vorticity bound of the steer is `2 CW`. -/
theorem omOldMaxS_eq (d : LeafData) (hst : GenStanding d) :
    OldStrainSteer.omOldMax d.cS.carried = 2 * d.W.CW := by
  have hW := hst.hW
  rw [hst.hcSeq]
  change max |d.W.cW / 2| |2 * d.W.CW| = 2 * d.W.CW
  have h1 := hW.cW_pos; have h2 := hW.cW_lt; have h3 := hW.CW_gt; have h4 := hW.vbar_gt
  rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]
  exact max_eq_right (by linarith)

/-- In standing, the recovered older vorticity band of the blend is at most `2 CW`. -/
private theorem omOldMaxB_le (d : LeafData) (hst : GenStanding d) :
    max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| ≤ 2 * d.W.CW := by
  have hW := hst.hW
  rw [hst.hcBeq]
  change max |d.W.cW| |d.W.CW| ≤ 2 * d.W.CW
  have h1 := hW.cW_pos; have h2 := hW.cW_lt; have h3 := hW.CW_gt; have h4 := hW.vbar_gt
  rw [abs_of_pos h1, abs_of_pos (by linarith)]
  exact max_le (by linarith) (by linarith)

/-- In standing, the recovered upper older tilt band of the blend is `Cvth`. -/
private theorem vthOldHiRB_eq (d : LeafData) (hst : GenStanding d) :
    d.cB.carried.vthOldHiR = d.W.Cvth := by rw [hst.hcBeq]; rfl

/-- In standing, `phiPrevA = 2 (Cphi + Cvth)` in the steer boxes. -/
private theorem phiPrevAS_eq (d : LeafData) (hst : GenStanding d) :
    d.cS.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hst.hcSeq]; rfl

/-- In standing, the steer tilt bound between layers `k < i` is at most
`vthOldHiA (1 + εs) sTilt (k + 2)`. -/
theorem tiltBetweenS_le (d : LeafData) (hst : GenStanding d) (k i : Fin (d.j + 1)) (hki : k < i) :
    tiltBetweenS d.cS d.pd d.j k i ≤
      d.cS.carried.vthOldHiA * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
  have hv : 0 ≤ d.cS.carried.vthOldHiA := by
    rw [SteerRateBounds.vthOldHiA_ofLetters d hst]; linarith [hst.hW.Cvth_gt]
  exact GrowthFactsBRatesOfLetters.sum_ite_tilt_le (GrowthPlanting.PreStanding.of hst) hv
    (fun l ↦ (Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d l).symm) k i hki

/-- In standing, the blend tilt bound between layers `k < i` is at most
`vthOldHiR (1 + εs) sTilt (k + 2)`. -/
theorem tiltBetweenBR_le (d : LeafData) (hst : GenStanding d) (k i : Fin (d.j + 1)) (hki : k < i) :
    tiltBetweenBR d.cB d.pd d.j k i ≤
      d.cB.carried.vthOldHiR * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
  have hv : 0 ≤ d.cB.carried.vthOldHiR := by
    rw [vthOldHiRB_eq d hst]; linarith [hst.hW.Cvth_gt]
  exact GrowthFactsBRatesOfLetters.sum_ite_tilt_le (GrowthPlanting.PreStanding.of hst) hv
    (fun l ↦ (Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d l).symm) k i hki

/-- In standing, the growth tilt sum between layers `k < i` is at most
`vthOldHiA (1 + εs) sTilt (k + 2)`. -/
theorem tiltSumBetweenG_le (d : LeafData) (hst : GenStanding d) (k i : Fin (d.j + 1))
    (hki : k < i) :
    tiltSumBetween d.cG d.pd d.j k i ≤
      d.cG.box.vthOldHiA * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
  have hv : 0 ≤ d.cG.box.vthOldHiA := by
    rw [Leaves.GrowthOlderLayersUpperStatement.v9t_vthOldHiA_eq d hst]; linarith [hst.hW.Cvth_gt]
  exact GrowthFactsBRatesOfLetters.tiltSumBetween_le (GrowthPlanting.PreStanding.of hst) hv k i hki

/-- In standing, the scales below stage `d.j` are nonnegative. -/
theorem sigAt_nonneg (d : LeafData) (hst : GenStanding d) (l : Fin (d.j + 1))
    (hl : l.val + 1 ≤ d.j) :
    0 ≤ sigAt d.pd l := by
  change 0 ≤ Readout.sigma d.pd l.val
  rw [GrowthFactsBRatesOfLetters.sigma_eq]
  exact zero_le_one.trans (one_le_sigma d hst (by omega))

/-- In standing, a rate of the form `Σ B |sigAt k| Θ k i` with `Θ k i ≤ v (1 + εs) sTilt (k + 2)` is
at most `B v (1 + εs)` times the sum of `sTilt m sigma (m - 1)` up to `i + 1`. -/
theorem rate_le_sum (d : LeafData) (hst : GenStanding d) {B v : ℝ} (hB : 0 ≤ B)
    (Θ : Fin (d.j + 1) → Fin (d.j + 1) → ℝ) (i : Fin (d.j + 1))
    (hΘ : ∀ k : Fin (d.j + 1), k < i →
      Θ k i ≤ v * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2))) :
    (∑ k : Fin (d.j + 1), if k < i then B * |sigAt d.pd k| * Θ k i else 0) ≤
      B * v * (1 + d.epsS) *
        ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) := by
  have hij : i.val ≤ d.j := Nat.lt_succ_iff.1 i.isLt
  set A := B * v * (1 + d.epsS) with hA
  have e : Finset.Icc 2 (i.val + 1) = (Finset.range i.val).image (· + 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro h; exact ⟨m - 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  have hR : A * ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) =
      ∑ kk : Fin (d.j + 1), if kk.val < i.val then
        (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1))) kk.val else 0 := by
    rw [Finset.mul_sum, e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
    exact (ReadoutDict.sum_fin_ite_lt_eq_sum_range (M := ℝ) (N := d.j + 1) (by omega)
      (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1)))).symm
  rw [hR]
  refine Finset.sum_le_sum fun kk _ ↦ ?_
  by_cases hk : kk.val < i.val
  · have hlt : kk < i := Fin.lt_def.2 hk
    rw [ite_eq_left hlt, ite_eq_left hk]
    change B * |sigAt d.pd kk| * Θ kk i ≤
      A * (d.S.sTilt d.P d.N1 d.k (kk.val + 2) * d.S.sigma (kk.val + 2 - 1))
    have hσ := sigAt_nonneg d hst kk (by omega)
    rw [abs_of_nonneg hσ]
    have hσeq : sigAt d.pd kk = d.S.sigma (kk.val + 1) :=
      GrowthFactsBRatesOfLetters.sigma_eq d kk.val
    rw [hσeq, show kk.val + 2 - 1 = kk.val + 1 by omega, hA]
    have hσk : 0 ≤ d.S.sigma (kk.val + 1) := by rw [← hσeq]; exact hσ
    have := mul_le_mul_of_nonneg_left (hΘ kk hlt) (mul_nonneg hB hσk)
    refine this.trans (le_of_eq ?_)
    ring
  · have hlt : ¬ kk < i := fun h ↦ hk (Fin.lt_def.1 h)
    rw [ite_eq_right hlt, ite_eq_right hk]

/-- In standing, the `rho` rates of layer `i` in growth, blend and steer are each at most
`4 CW Cvth (1 + εs)` times the sum of `sTilt m sigma (m - 1)` up to `i + 1`. -/
theorem rates_le_sum (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) :
    rhoRateAt d.cG d.pd d.j i ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
        ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) ∧
    rhoRateBR d.cB d.pd d.j i ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
        ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) ∧
    rhoRateS d.cS d.pd d.j i ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
        ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) := by
  have hεs := hst.hεs
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hW.Cvth_gt
  have hom : omOldAbs d.cG = 2 * d.W.CW :=
    Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq d hst
  have hvG : d.cG.box.vthOldHiA = 2 * d.W.Cvth :=
    Leaves.GrowthOlderLayersUpperStatement.v9t_vthOldHiA_eq d hst
  have hS0 : 0 ≤ ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) :=
    Finset.sum_nonneg (fun m hm ↦ by
      have hm' := Finset.mem_Icc.1 hm
      exact mul_nonneg (TrackLettersEigen.sTilt_le d hst hm'.1 (by have := i.isLt; omega)).1.le
        (zero_le_one.trans (one_le_sigma d hst (by have := i.isLt; omega))))
  refine ⟨?_, ?_, ?_⟩
  · have h := rate_le_sum d hst (B := omOldAbs d.cG) (v := d.cG.box.vthOldHiA)
      (by rw [hom]; positivity)
      (fun k i ↦ tiltSumBetween d.cG d.pd d.j k i) i
      (fun k hk ↦ tiltSumBetweenG_le d hst k i hk)
    have e : rhoRateAt d.cG d.pd d.j i =
        ∑ k : Fin (d.j + 1), if k < i then
          omOldAbs d.cG * |sigAt d.pd k| * tiltSumBetween d.cG d.pd d.j k i else 0 := by
      unfold rhoRateAt
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have hσ := sigAt_nonneg d hst k (by have := Fin.lt_def.1 hk; have := i.isLt; omega)
        rw [abs_of_nonneg hσ]
        change 1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) * tiltSumBetween d.cG d.pd d.j k i =
          omOldAbs d.cG * Readout.sigma d.pd k.val * tiltSumBetween d.cG d.pd d.j k i
        ring
      · rfl
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [hom, hvG]; ring
  · have hvB := vthOldHiRB_eq d hst
    have hB0 : 0 ≤ max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    have h := rate_le_sum d hst hB0
      (fun k i ↦ tiltBetweenBR d.cB d.pd d.j k i) i
      (fun k hk ↦ tiltBetweenBR_le d hst k i hk)
    have e : rhoRateBR d.cB d.pd d.j i =
        ∑ k : Fin (d.j + 1), if k < i then
          max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| * |sigAt d.pd k| *
            tiltBetweenBR d.cB d.pd d.j k i else 0 := rfl
    rw [e]
    refine h.trans ?_
    rw [hvB]
    have hB2 := omOldMaxB_le d hst
    have hc : 0 ≤ d.W.Cvth * (1 + d.epsS) := by positivity
    have : max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| * d.W.Cvth * (1 + d.epsS) ≤
        4 * d.W.CW * d.W.Cvth * (1 + d.epsS) :=
      calc max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| * d.W.Cvth * (1 + d.epsS)
          = max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| *
            (d.W.Cvth * (1 + d.epsS)) := by ring
        _ ≤ (2 * d.W.CW) * (d.W.Cvth * (1 + d.epsS)) := mul_le_mul_of_nonneg_right hB2 hc
        _ ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hS0
  · have hvS := SteerRateBounds.vthOldHiA_ofLetters d hst
    have hoS := omOldMaxS_eq d hst
    have h := rate_le_sum d hst (OldStrainSteer.omOldMax_nonneg d.cS.carried)
      (fun k i ↦ tiltBetweenS d.cS d.pd d.j k i) i
      (fun k hk ↦ tiltBetweenS_le d hst k i hk)
    have e : rhoRateS d.cS d.pd d.j i =
        ∑ k : Fin (d.j + 1), if k < i then
          OldStrainSteer.omOldMax d.cS.carried * |sigAt d.pd k| * tiltBetweenS d.cS d.pd d.j k i
          else 0 := rfl
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [hvS, hoS]; ring

/-- In standing, for `i < d.j`, `(1 - εs)^2` times that sum is at most
`(1 + εs) εs sigma (j - 1)`. -/
theorem sum_le_sigma (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) (hi : i.val < d.j) :
    (1 - d.epsS) ^ 2 * ∑ m ∈ Finset.Icc 2 (i.val + 1),
      d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) ≤
      (1 + d.epsS) * d.epsS * d.S.sigma (d.j - 1) := by
  have hεs := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have h1ε : 0 < 1 - d.epsS := by linarith
  set Sg := ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) with hSg
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hempty : Sg = 0 := by rw [hSg, hi0]; simp
    rw [hempty, mul_zero]
    have : 0 ≤ d.S.sigma (d.j - 1) := zero_le_one.trans (one_le_sigma d hst (by omega))
    positivity
  · have h10 := sum_sTilt_sigma_le d hst (m := i.val + 1) (by omega) (by omega)
    have h9 := Gam_le_sTilt_sigma d hst (m := i.val + 1) (by omega) (by omega)
    rw [show i.val + 1 - 1 = i.val by omega] at h9
    have hs := (TrackLettersEigen.sTilt_le d hst (m := i.val + 1) (by omega) (by omega)).2
    have hσi0 : 0 ≤ d.S.sigma i.val := zero_le_one.trans (one_le_sigma d hst (by omega))
    have hsumσ := sum_sigma_le d hst (q := d.j - 1) (by omega)
    have hmem : d.S.sigma i.val ≤ ∑ p ∈ Finset.range (d.j - 1 + 1), d.S.sigma p :=
      Finset.single_le_sum (f := fun p ↦ d.S.sigma p) (fun p hp ↦ zero_le_one.trans
        (one_le_sigma d hst (q := p) (by have := Finset.mem_range.1 hp; omega)))
        (Finset.mem_range.2 (by omega))
    have hσi : (1 - d.epsS) * d.S.sigma i.val ≤ d.S.sigma (d.j - 1) :=
      (mul_le_mul_of_nonneg_left hmem h1ε.le).trans hsumσ
    have hSg2 : (1 - d.epsS) * Sg ≤ (1 + d.epsS) * (d.epsS * d.S.sigma i.val) := by
      refine h10.trans (mul_le_mul_of_nonneg_left (h9.trans ?_) (by linarith))
      exact mul_le_mul_of_nonneg_right hs hσi0
    calc (1 - d.epsS) ^ 2 * Sg = (1 - d.epsS) * ((1 - d.epsS) * Sg) := by ring
      _ ≤ (1 - d.epsS) * ((1 + d.epsS) * (d.epsS * d.S.sigma i.val)) :=
          mul_le_mul_of_nonneg_left hSg2 h1ε.le
      _ = (1 + d.epsS) * d.epsS * ((1 - d.epsS) * d.S.sigma i.val) := by ring
      _ ≤ (1 + d.epsS) * d.epsS * d.S.sigma (d.j - 1) :=
          mul_le_mul_of_nonneg_left hσi (by positivity)

/-- In standing, `Gam > 0`, `(1 - εs) sigma (j - 1) ≤ εs Gam`, the steer length lies in `[0, 2]` and
the horizon is `CS / sigma (j - 1)`. -/
theorem windows_le (d : LeafData) (hst : GenStanding d) :
    0 < (Readout.stageSetup d.pd d.j).inp.Gam ∧
    (1 - d.epsS) * d.S.sigma (d.j - 1) ≤ d.epsS * (Readout.stageSetup d.pd d.j).inp.Gam ∧
    0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen ∧
    (Readout.stageSetup d.pd d.j).inp.steerLen ≤ 2 ∧
    (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / d.S.sigma (d.j - 1) := by
  have hεs := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hΓeq : (Readout.stageSetup d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) := by
    rw [GrowthFactsBRatesOfLetters.setup_inp_eq]; exact GrowthFactsBRatesOfLetters.inputs_Gam_eq d
  have hΓ0 : 0 < d.S.Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have hrate := rate_window d hst
  have hL1 : 1 ≤ d.epsS * logGain d.P d.N1 d.k (d.j + 1) := hst.steerData.epsS_L
  have hL0 : 0 < logGain d.P d.N1 d.k (d.j + 1) := hst.sched.logGain_pos
  have hσ0 : 0 ≤ d.S.sigma (d.j - 1) := zero_le_one.trans (one_le_sigma d hst (by omega))
  have hLam : (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) :=
    RecoverSAngles.inputs_Lam_eq d.W d.P d.N1 d.k hst.one_le
  have hsl : (Readout.stageSetup d.pd d.j).inp.steerLen =
      1 + 1 / (Readout.stageSetup d.pd d.j).inp.Lam :=
    ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
  refine ⟨by rw [hΓeq]; exact hΓ0, ?_, ?_, ?_,
      by rw [GrowthFactsBRatesOfLetters.setup_inp_eq]; exact inputs_horizon_eq d hst⟩
  · rw [hΓeq]
    have h1 : (1 - d.epsS) * d.S.sigma (d.j - 1) ≤
        (1 - d.epsS) * (d.epsS * logGain d.P d.N1 d.k (d.j + 1)) * d.S.sigma (d.j - 1) := by
      have : 0 ≤ (1 - d.epsS) * d.S.sigma (d.j - 1) := by nlinarith
      nlinarith
    calc (1 - d.epsS) * d.S.sigma (d.j - 1)
        ≤ (1 - d.epsS) * (d.epsS * logGain d.P d.N1 d.k (d.j + 1)) * d.S.sigma (d.j - 1) := h1
      _ = d.epsS * ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1))) := by
        ring
      _ ≤ d.epsS * d.S.Gam d.P d.N1 d.k (d.j + 1) := mul_le_mul_of_nonneg_left hrate hεs.le
  · rw [hsl, hLam]
    have : 0 ≤ 1 / logGain d.P d.N1 d.k (d.j + 1) := div_nonneg zero_le_one hL0.le
    linarith
  · rw [hsl, hLam]
    have hL1' : 1 ≤ logGain d.P d.N1 d.k (d.j + 1) := by nlinarith
    have : 1 / logGain d.P d.N1 d.k (d.j + 1) ≤ 1 := by
      rw [div_le_one hL0]; exact hL1'
    linarith

/-- In standing, the three `rho` rates of each layer are nonnegative. -/
private theorem rates_nonneg (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) :
    0 ≤ rhoRateAt d.cG d.pd d.j i ∧ 0 ≤ rhoRateBR d.cB d.pd d.j i ∧
    0 ≤ rhoRateS d.cS d.pd d.j i := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hW.Cvth_gt
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ rhoRateAt d.cG d.pd d.j i
    unfold rhoRateAt
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · have hom : omOldAbs d.cG =
          2 * d.W.CW := Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq d hst
      have hvG : d.cG.box.vthOldHiA = 2 * d.W.Cvth :=
        Leaves.GrowthOlderLayersUpperStatement.v9t_vthOldHiA_eq d hst
      have hσ : 0 ≤ Readout.sigma d.pd k.val :=
        sigAt_nonneg d hst k (by have := Fin.lt_def.1 hk; have := i.isLt; omega)
      have hfac : 0 ≤ 1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) := by nlinarith
      refine mul_nonneg hfac ?_
      unfold tiltSumBetween
      refine Finset.sum_nonneg fun l _ ↦ ?_
      split_ifs
      · rw [hvG, tiltS_eq_tiltScaleAt]
        exact mul_nonneg (by positivity)
            (hst.boxFacts.scales.tilt l.val (by have := l.isLt; omega)).le
      · exact le_rfl
    · exact le_rfl
  · show 0 ≤ rhoRateBR d.cB d.pd d.j i
    unfold rhoRateBR
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · refine mul_nonneg (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (abs_nonneg _)) ?_
      unfold tiltBetweenBR
      refine Finset.sum_nonneg fun l _ ↦ ?_
      split_ifs
      · rw [vthOldHiRB_eq d hst]
        exact mul_nonneg hCv.le (hst.boxFacts.scales.tilt l.val (by have := l.isLt; omega)).le
      · exact le_rfl
    · exact le_rfl
  · show 0 ≤ rhoRateS d.cS d.pd d.j i
    unfold rhoRateS
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · refine mul_nonneg (mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _)) ?_
      unfold tiltBetweenS
      refine Finset.sum_nonneg fun l _ ↦ ?_
      split_ifs
      · rw [SteerRateBounds.vthOldHiA_ofLetters d hst]
        exact mul_nonneg (by positivity)
            (hst.boxFacts.scales.tilt l.val (by have := l.isLt; omega)).le
      · exact le_rfl
    · exact le_rfl

/-- Arithmetic: the drifts over the three phases sum to at most `2 K ε (CS + 6 ε)`. -/
private theorem arith_total {K ε σ CS RG RB RS Sg Γ sl : ℝ} (hK0 : 0 ≤ K) (hε : 0 < ε) (hσ : 0 < σ)
    (hΓ : 0 < Γ) (hsl0 : 0 ≤ sl) (hsl : sl ≤ 2) (hRG : RG ≤ K * Sg) (hRB : RB ≤ K * Sg)
    (hRS : RS ≤ K * Sg) (hSg : Sg ≤ 2 * ε * σ) (hinvΓ : 1 / Γ ≤ 2 * ε / σ) (hCS : 0 ≤ CS) :
    RG * (CS / σ) + RB * (1 / Γ) + RS * (sl / Γ) ≤ 2 * K * ε * (CS + 6 * ε) := by
  have hKS : K * Sg ≤ K * (2 * ε * σ) := mul_le_mul_of_nonneg_left hSg hK0
  have hM : 0 ≤ K * (2 * ε * σ) := by positivity
  have e1 : RG * (CS / σ) ≤ (K * (2 * ε * σ)) * (CS / σ) :=
    mul_le_mul_of_nonneg_right (hRG.trans hKS) (by positivity)
  have e2 : RB * (1 / Γ) ≤ (K * (2 * ε * σ)) * (2 * ε / σ) :=
    (mul_le_mul_of_nonneg_right (hRB.trans hKS) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hinvΓ hM)
  have hslΓ : sl / Γ ≤ 4 * ε / σ :=
    calc sl / Γ ≤ 2 / Γ := div_le_div_of_nonneg_right hsl hΓ.le
      _ = 2 * (1 / Γ) := by ring
      _ ≤ 2 * (2 * ε / σ) := by linarith
      _ = 4 * ε / σ := by ring
  have e3 : RS * (sl / Γ) ≤ (K * (2 * ε * σ)) * (4 * ε / σ) :=
    (mul_le_mul_of_nonneg_right (hRS.trans hKS) (div_nonneg hsl0 hΓ.le)).trans
      (mul_le_mul_of_nonneg_left hslΓ hM)
  have etot : (K * (2 * ε * σ)) * (CS / σ) + (K * (2 * ε * σ)) * (2 * ε / σ) +
      (K * (2 * ε * σ)) * (4 * ε / σ) = 2 * K * ε * (CS + 6 * ε) := by grind
  linarith

/-- Arithmetic: `2 (4 CW Cv (1 + ε)) ε (CS + 6 ε) ≤ 36 CW Cv CS ε` for `28 ε ≤ 1`. -/
private theorem arith_room {CW Cv CS ε : ℝ} (hCW : 0 < CW) (hCv : 0 < Cv) (hCS : 1 < CS)
    (hε : 0 < ε) (h28 : 28 * ε ≤ 1) :
    2 * (4 * CW * Cv * (1 + ε)) * ε * (CS + 6 * ε) ≤ 36 * CW * Cv * CS * ε := by
  have h2 : ε * CS ≤ CS := by nlinarith
  have h3 : 6 * ε ^ 2 ≤ CS := by nlinarith
  have hA : (1 + ε) * (CS + 6 * ε) ≤ 4 * CS := by nlinarith
  have h0 : 0 ≤ CW * Cv * ε := by positivity
  calc 2 * (4 * CW * Cv * (1 + ε)) * ε * (CS + 6 * ε) =
        8 * (CW * Cv * ε) * ((1 + ε) * (CS + 6 * ε)) := by
        linarith
    _ ≤ 8 * (CW * Cv * ε) * (4 * CS) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ 36 * CW * Cv * CS * ε := by nlinarith

/-- In standing, the total drift allowance of each older layer lies in `[0, 36 CW Cvth CS εs]`. -/
private theorem oldDriftTot_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 1 < d.j) :
    0 ≤ oldDriftTot d i ∧ oldDriftTot d i ≤ 36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by
  have hεs := hst.hεs
  have h28 : 28 * d.epsS ≤ 1 := hst.hsmall.eps_28th
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hW.Cvth_gt
  have hCS : 1 < d.W.CS := hW.CS_gt
  have hσ : 1 ≤ d.S.sigma (d.j - 1) := one_le_sigma d hst (by omega)
  obtain ⟨hRG, hRB, hRS⟩ := rates_le_sum d hst i
  have hSg := sum_le_sigma d hst i (by omega)
  obtain ⟨hΓ0, hΓ, hsl0, hsl2, hhor⟩ := windows_le d hst
  set Sg := ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1)
  set Γ := (Readout.stageSetup d.pd d.j).inp.Gam
  set sl := (Readout.stageSetup d.pd d.j).inp.steerLen
  set σ := d.S.sigma (d.j - 1)
  set K := 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨hRG0, hRB0, hRS0⟩ := rates_nonneg d hst i
  have hT0 : 0 ≤ oldDriftTot d i := by
    unfold oldDriftTot
    rw [hhor]
    have hCS0 : 0 ≤ d.W.CS := by linarith
    have ha : 0 ≤ d.W.CS / σ := div_nonneg hCS0 (zero_le_one.trans hσ)
    have hb : 0 ≤ 1 / Γ := by positivity
    have hc : 0 ≤ sl / Γ := div_nonneg hsl0 hΓ0.le
    exact add_nonneg (add_nonneg (mul_nonneg hRG0 ha) (mul_nonneg hRB0 hb)) (mul_nonneg hRS0 hc)
  refine ⟨hT0, ?_⟩
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hσpos : 0 < σ := lt_of_lt_of_le one_pos hσ
  have hSg1 : Sg ≤ 2 * d.epsS * σ := by
    have hc : (1 + d.epsS) ≤ 2 * (1 - d.epsS) ^ 2 := by nlinarith
    have hεσ : 0 ≤ d.epsS * σ := by positivity
    have h2 : (1 - d.epsS) ^ 2 * Sg ≤ (1 - d.epsS) ^ 2 * (2 * d.epsS * σ) :=
      hSg.trans (by nlinarith)
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hinvΓ : 1 / Γ ≤ 2 * d.epsS / σ := by
    rw [div_le_div_iff₀ hΓ0 hσpos]
    have : (1 - d.epsS) * σ ≤ d.epsS * Γ := hΓ
    have : 0 ≤ d.epsS * Γ := by positivity
    nlinarith
  unfold oldDriftTot
  rw [hhor]
  refine (arith_total hK0 hεs hσpos hΓ0 hsl0 hsl2 hRG hRB hRS hSg1 hinvΓ (by linarith)).trans ?_
  rw [hK]
  exact arith_room hCW hCv hCS hεs h28

/-- In standing, the tilt bound of an older layer in the steer is at most `(2 Cphi + 5 Cvth) εs`. -/
theorem angle_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) (hi : i.val + 1 < d.j) :
    0 ≤ d.cS.phiPrevA * varpiAt d.pd d.j + tiltBetweenS d.cS d.pd d.j i (BoxesGeneric.prevIdx d.j) ∧
    d.cS.phiPrevA * varpiAt d.pd d.j + tiltBetweenS d.cS d.pd d.j i (BoxesGeneric.prevIdx d.j) ≤
      (2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS := by
  have hεs := hst.hεs
  have h28 : 28 * d.epsS ≤ 1 := hst.hsmall.eps_28th
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hCphi : 0 ≤ d.W.Cphi := by
    have h := hst.hPW.Cphi_gt
    have : 0 ≤ d.P.cLam * d.P.H2 := mul_nonneg hst.hP.cLam_pos.le (by linarith [hst.hP.one_le_H2])
    linarith
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hϖ := RecoverPsiGlue.cone_varpi d hst
  have hϖ0 : 0 ≤ varpiAt d.pd d.j := by
    change 0 ≤ varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
    rw [RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hst.one_le]
    exact mul_nonneg hst.sched.logGain_pos.le (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hvS := SteerRateBounds.vthOldHiA_ofLetters d hst
  have hlt : i < BoxesGeneric.prevIdx d.j := Fin.lt_def.2 (by simp [BoxesGeneric.prevIdx]; omega)
  have hT := tiltBetweenS_le d hst i (BoxesGeneric.prevIdx d.j) hlt
  rw [hvS] at hT
  have hs := (TrackLettersEigen.sTilt_le d hst (m := i.val + 2) (by omega) (by omega)).2
  have hT0 : 0 ≤ tiltBetweenS d.cS d.pd d.j i (BoxesGeneric.prevIdx d.j) := by
    unfold tiltBetweenS
    refine Finset.sum_nonneg fun l _ ↦ ?_
    split_ifs
    · rw [hvS]
      exact mul_nonneg (by positivity)
          (hst.boxFacts.scales.tilt l.val (by have := l.isLt; omega)).le
    · exact le_rfl
  rw [phiPrevAS_eq d hst]
  have hCv0 : 0 ≤ d.W.Cvth := zero_le_one.trans hCv.le
  have hfirst : 0 ≤ 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j :=
    mul_nonneg (mul_nonneg zero_le_two (add_nonneg hCphi hCv0)) hϖ0
  refine ⟨add_nonneg hfirst hT0, ?_⟩
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j ≤ 2 * (d.epsS * d.P.sStar) := by nlinarith
  have h2 : 2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (i.val + 2)) ≤
      2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) := by
    have : 0 ≤ 2 * d.W.Cvth * (1 + d.epsS) := by positivity
    nlinarith
  have h3 : 2 * (d.epsS * d.P.sStar) ≤ d.epsS * d.W.Cvth := by nlinarith
  have h4 : 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) ≤ 3 * d.W.Cvth * d.epsS := by nlinarith
  have h5 : 0 ≤ 2 * d.W.Cphi * d.epsS := by positivity
  nlinarith

/-- Arithmetic step for the amplitude caps. -/
private theorem arith_theta {a c s M E X N el : ℝ} (hc : 1 / 2 ≤ c) (hs : c * s ≤ M)
    (hM : M ≤ N * (2 * (E * X))) (hX : 25 * X ≤ 1) (hel : 1 / 4 ≤ el) (ha1 : a ≤ 3 / 2)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hs0 : 0 ≤ s) : a * s ≤ 2 * E * (N * el) := by
  have hNE : 0 ≤ N * E := mul_nonneg hN hE
  have h1 : s ≤ 4 * (N * E) * X := by nlinarith
  have h2 : a * s ≤ 3 / 2 * (4 * (N * E) * X) := by nlinarith
  have h3 : 3 / 2 * (4 * (N * E) * X) ≤ (N * E) * (1 / 2) := by nlinarith
  have h4 : (N * E) * (1 / 2) ≤ 2 * E * (N * el) := by nlinarith
  linarith

/-- `x^{-7/8} (1 + 7/8 log x) ≤ 1` for `x > 0`. -/
private theorem rpow_neg78_small {x : ℝ} (hx : 0 < x) :
    x ^ (-(7 : ℝ) / 8) * (1 + 7 / 8 * Real.log x) ≤ 1 := by
  rw [Real.rpow_def_of_pos hx]
  have h := Real.add_one_le_exp (7 / 8 * Real.log x)
  have e : Real.exp (Real.log x * (-(7 : ℝ) / 8)) = (Real.exp (7 / 8 * Real.log x))⁻¹ := by cas
  rw [e]
  have hpos := Real.exp_pos (7 / 8 * Real.log x)
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- In standing, the amplitude cap of the layer below the newest fits below `thetaMax`. -/
private theorem thetaPrev_of_standing (d : LeafData) (hst : GenStanding d) :
    (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 /
      ((Readout.stageSetup d.pd d.j).P.Nlay (BoxesGeneric.prevIdx d.j) * (d.C.lenLo *
        Real.exp (-d.cS.carried.rhoDriftPrevA))) ≤ d.cS.conf.thetaMax := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hW := hst.hW
  have hL := hst.hL
  have hsm := hst.hsmall
  have H := hst.hH
  rw [hst.hCdef] at H
  have hσeq : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    rw [show sigAt d.pd (d.j - 1) = Readout.sigma d.pd (d.j - 1) from rfl,
        GrowthFactsBRatesOfLetters.sigma_eq,
      show d.j - 1 + 1 = d.j by omega]
  have hNeq : (Readout.stageSetup d.pd d.j).P.Nlay (BoxesGeneric.prevIdx d.j) = N d.P d.N1 d.j := by
    rw [← (StageAux.Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2]
    change (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P.Nlay ⟨d.j - 1, by omega⟩ = _
    rw [ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j (d.j - 1) (by omega),
      show d.j - 1 + 1 = d.j by omega]
  have hcap : d.cS.conf.thetaMax = 2 * Real.exp d.W.Ghi := by rw [hst.hcSeq]; rfl
  have hClo : d.C.lenLo = 1 - d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
  have ha : d.cS.carried.aPrevTolA = 2 * steerAPrevTol d.W d.L d.epsS := by rw [hst.hcSeq]; rfl
  have hρ : d.cS.carried.rhoDriftPrevA =
      2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) := by
    rw [hst.hcSeq]; rfl
  rw [hσeq, hNeq, hcap, hClo, ha, hρ]
  set N := N d.P d.N1 d.j
  set σ := d.S.sigma d.j
  set ζ := ‖d.S.zeta d.j (d.S.tIn (d.j + 1))‖
  set Pm := d.S.Pamp d.j (d.S.tIn (d.j + 1))
  have hN : 0 < N := LandingSigns.signs_N_pos hst.hP hst.hN1.le d.j
  have hσ0 : 0 < σ := H.sigma_pos d.j (by omega)
  have hAr := (H.land_Aratio).1
  have hgain := H.land_gain
  have hζhi := (H.zeta_len d.j hj (by omega)).2
  rw [show d.j + 1 - 1 = d.j by omega] at hAr hgain
  have hAamp : d.S.Aamp d.P d.N1 d.j (d.S.tIn (d.j + 1)) = N * ζ * Pm := by
    unfold SkeletonReadout.Aamp; rw [ite_eq_right (by omega)]
  rw [hAamp] at hAr
  change 1 - d.L.kClock * d.epsS ≤ N * ζ * Pm / σ ^ 2 at hAr
  change Real.exp (1 + I0 - d.L.kGain * d.epsS) * N ^ (-(7 : ℝ) / 8) ≤ Pm ∧
    Pm ≤ Real.exp (1 + d.W.vbar + d.L.kGain * d.epsS) * N ^ (-(7 : ℝ) / 8) at hgain
  change ζ ≤ 3 / 2 + d.L.kZetaLen * d.epsS at hζhi
  set X := N ^ (-(7 : ℝ) / 8)
  have hX0 : 0 < X := Real.rpow_pos_of_pos hN _
  have hP0 : 0 ≤ Pm := le_trans (mul_pos (Real.exp_pos _) hX0).le hgain.1
  have hq := hsm.epsA_quarter
  have haP : steerAPrevTol d.W d.L d.epsS ≤ d.L.kEpsA * d.epsS :=
    steerAPrevTol_le (P := d.P) (ε := d.eps) hW hL hst.hDom hεs hsm
  have hlad := hsm.ladder_small
  have hζh := hsm.zetaLen_half
  have hρs := hsm.rhoSteer_small
  have hGain := hsm.gain_window.2
  have hlog : 1 ≤ d.epsS * Real.log N :=
    (hst.sched_S15_succ d.j hj (by omega)).2.1
  have h28 := hsm.eps_28th
  have hkr : 0 < d.L.kRhoIncr := hL.kRhoIncr_pos
  have hka : 0 < d.L.kARate := hL.kARate_pos
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have h1c : 1 / 2 ≤ 1 - d.L.kClock * d.epsS := by
    have h0 : 0 ≤ (4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS := by positivity
    have : 2 * (d.L.kClock + 4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS =
        2 * (d.L.kClock * d.epsS) +
          2 * ((4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS) := by ring
    linarith
  have hσ2 : (1 - d.L.kClock * d.epsS) * σ ^ 2 ≤ N * ζ * Pm := by
    have := mul_le_mul_of_nonneg_right hAr (sq_nonneg σ)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hσ0.ne')] at this
  have hgainG : Real.exp (1 + d.W.vbar + d.L.kGain * d.epsS) ≤ Real.exp d.W.Ghi :=
    Real.exp_le_exp.2 hGain
  have hPm : Pm ≤ Real.exp d.W.Ghi * X :=
    hgain.2.trans (mul_le_mul_of_nonneg_right hgainG hX0.le)
  have hζ2 : ζ ≤ 2 := by linarith
  have hNζP : N * ζ * Pm ≤ N * (2 * (Real.exp d.W.Ghi * X)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hζ2 hPm hP0 zero_le_two) hN.le
  have hXs : X * (1 + 7 / 8 * Real.log N) ≤ 1 := rpow_neg78_small hN
  have hlogN : 28 ≤ Real.log N := by
    have h : d.epsS * 28 ≤ d.epsS * Real.log N := by linarith
    exact le_of_mul_le_mul_left h hεs
  have hX : 25 * X ≤ 1 := by
    have : X * (1 + 7 / 8 * 28) ≤ X * (1 + 7 / 8 * Real.log N) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0.le
    linarith
  have hexpρ : 1 - 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) ≤
      Real.exp (-(2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS))) := by
    have := Real.add_one_le_exp (-(2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS)))
    linarith
  have hel : 1 / 4 ≤ (1 - d.L.kZetaLen * d.epsS) *
      Real.exp (-(2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS))) := by
    nlinarith
  have hel0 : 0 < (1 - d.L.kZetaLen * d.epsS) *
      Real.exp (-(2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS))) :=
    lt_of_lt_of_le (by norm_num) hel
  rw [div_le_iff₀ (mul_pos hN hel0)]
  have ha1 : 1 + 2 * steerAPrevTol d.W d.L d.epsS ≤ 3 / 2 := by linarith
  exact arith_theta h1c hσ2 hNζP hX hel ha1 hN.le (Real.exp_pos _).le (sq_nonneg σ)

/-- Under `HypH` at stage `m`, `(1 - kClock εs) sigma (m - 1)^2 ≤ 2 e^{Ghi} N^{1/8}` with
`25 N^{-7/8} ≤ 1`, for `N = N (m - 1)`. -/
private theorem sigma_sq_le_of_hypH (d : LeafData) (hst : GenStanding d) {m : ℕ}
    (H : StageAnalysis.HypH (StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) d.P
        d.N1 d.k d.S m)
    (hm : 2 ≤ m) (hmj : m ≤ d.j + 1) :
    (1 - d.L.kClock * d.epsS) * d.S.sigma (m - 1) ^ 2 ≤
      N d.P d.N1 (m - 1) * (2 * (Real.exp d.W.Ghi * N d.P d.N1 (m - 1) ^ (-(7 : ℝ) / 8))) ∧
    25 * N d.P d.N1 (m - 1) ^ (-(7 : ℝ) / 8) ≤ 1 ∧ 0 < N d.P d.N1 (m - 1) ^ (-(7 : ℝ) / 8) := by
  have hεs := hst.hεs
  have hsm := hst.hsmall
  set Nm := N d.P d.N1 (m - 1)
  set σ := d.S.sigma (m - 1)
  set ζ := ‖d.S.zeta (m - 1) (d.S.tIn m)‖
  set Pm := d.S.Pamp (m - 1) (d.S.tIn m)
  have hN : 0 < Nm := LandingSigns.signs_N_pos hst.hP hst.hN1.le (m - 1)
  have hσ0 : 0 < σ := H.sigma_pos (m - 1) (by omega)
  have hAr := (H.land_Aratio).1
  have hgain := H.land_gain
  have hζhi := (H.zeta_len (m - 1) (by omega) (by omega)).2
  have hAamp : d.S.Aamp d.P d.N1 (m - 1) (d.S.tIn m) = Nm * ζ * Pm := by
    unfold SkeletonReadout.Aamp; rw [ite_eq_right (by omega)]
  rw [hAamp] at hAr
  change 1 - d.L.kClock * d.epsS ≤ Nm * ζ * Pm / σ ^ 2 at hAr
  change Real.exp (1 + I0 - d.L.kGain * d.epsS) * Nm ^ (-(7 : ℝ) / 8) ≤ Pm ∧
    Pm ≤ Real.exp (1 + d.W.vbar + d.L.kGain * d.epsS) * Nm ^ (-(7 : ℝ) / 8) at hgain
  change ζ ≤ 3 / 2 + d.L.kZetaLen * d.epsS at hζhi
  set X := Nm ^ (-(7 : ℝ) / 8)
  have hX0 : 0 < X := Real.rpow_pos_of_pos hN _
  have hP0 : 0 ≤ Pm := le_trans (mul_pos (Real.exp_pos _) hX0).le hgain.1
  have hζh := hsm.zetaLen_half
  have hσ2 : (1 - d.L.kClock * d.epsS) * σ ^ 2 ≤ Nm * ζ * Pm := by
    have := mul_le_mul_of_nonneg_right hAr (sq_nonneg σ)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hσ0.ne')] at this
  have hgainG : Real.exp (1 + d.W.vbar + d.L.kGain * d.epsS) ≤ Real.exp d.W.Ghi :=
    Real.exp_le_exp.2 hsm.gain_window.2
  have hPm : Pm ≤ Real.exp d.W.Ghi * X :=
    hgain.2.trans (mul_le_mul_of_nonneg_right hgainG hX0.le)
  have hζ2 : ζ ≤ 2 := by linarith
  have hNζP : Nm * ζ * Pm ≤ Nm * (2 * (Real.exp d.W.Ghi * X)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hζ2 hPm hP0 zero_le_two) hN.le
  have hlog : 1 ≤ d.epsS * Real.log Nm :=
    (hst.sched_S15_succ (m - 1) (by omega) (by omega)).2.1
  have h28 := hsm.eps_28th
  have hXs : X * (1 + 7 / 8 * Real.log Nm) ≤ 1 := rpow_neg78_small hN
  have hlogN : 28 ≤ Real.log Nm := by
    have h : d.epsS * 28 ≤ d.epsS * Real.log Nm := by linarith
    exact le_of_mul_le_mul_left h hεs
  have hX : 25 * X ≤ 1 := by
    have : X * (1 + 7 / 8 * 28) ≤ X * (1 + 7 / 8 * Real.log Nm) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0.le
    linarith
  exact ⟨hσ2.trans hNζP, hX, hX0⟩

/-- In standing, the amplitude caps of the older layers fit below `thetaMax`. -/
private theorem thetaOld_of_standing (d : LeafData) (hst : GenStanding d) :
    ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
      (1 + d.cS.carried.aOldTolA) * sigAt d.pd i ^ 2 /
        ((Readout.stageSetup d.pd d.j).P.Nlay i * d.cS.conf.lenLo) ≤ d.cS.conf.thetaMax := by
  intro i hi
  have hεs := hst.hεs
  have hHq := (hst.hHbelow (i.val + 2) (by omega) (by omega)).1
  obtain ⟨hσ2, hX, hX0⟩ := sigma_sq_le_of_hypH d hst hHq (by omega) (by omega)
  rw [show i.val + 2 - 1 = i.val + 1 by omega] at hσ2 hX hX0
  have hσeq : sigAt d.pd i = d.S.sigma (i.val + 1) := GrowthFactsBRatesOfLetters.sigma_eq d i.val
  have hNeq : (Readout.stageSetup d.pd d.j).P.Nlay i = N d.P d.N1 (i.val + 1) := by
    rw [← (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2]
    have : i = ⟨i.val, i.isLt⟩ := rfl
    rw [this]
    exact ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j i.val (by omega)
  have hcap : d.cS.conf.thetaMax = 2 * Real.exp d.W.Ghi := by rw [hst.hcSeq]; rfl
  have hlo : d.cS.conf.lenLo = 1 / 2 := by rw [hst.hcSeq]; rfl
  have ha : d.cS.carried.aOldTolA = 2 * d.eps := by rw [hst.hcSeq]; rfl
  rw [hσeq, hNeq, hcap, hlo, ha]
  set Nq := N d.P d.N1 (i.val + 1)
  set X := Nq ^ (-(7 : ℝ) / 8)
  have hN : 0 < Nq := LandingSigns.signs_N_pos hst.hP hst.hN1.le (i.val + 1)
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε0 := hst.hε
  have hlad := hst.hsmall.ladder_small
  have hkr : 0 < d.L.kRhoIncr := hst.hL.kRhoIncr_pos
  have hka : 0 < d.L.kARate := hst.hL.kARate_pos
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have h1c : 1 / 2 ≤ 1 - d.L.kClock * d.epsS := by
    have h0 : 0 ≤ (4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS := by positivity
    have : 2 * (d.L.kClock + 4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS =
        2 * (d.L.kClock * d.epsS) +
          2 * ((4 * d.L.kRhoIncr + d.L.kARate * d.W.CT) * d.epsS) := by ring
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Nq * (1 / 2))]
  have hs : d.S.sigma (i.val + 1) ^ 2 ≤ 2 * (Nq * (2 * (Real.exp d.W.Ghi * X))) := by nlinarith
  have hfin : (1 + 2 * d.eps) * (2 * (Nq * (2 * (Real.exp d.W.Ghi * X)))) ≤
      2 * Real.exp d.W.Ghi * (Nq * (1 / 2)) := by
    have hNE : 0 ≤ Nq * Real.exp d.W.Ghi := by positivity
    nlinarith
  calc (1 + 2 * d.eps) * d.S.sigma (i.val + 1) ^ 2
      ≤ (1 + 2 * d.eps) * (2 * (Nq * (2 * (Real.exp d.W.Ghi * X)))) :=
        mul_le_mul_of_nonneg_left hs (by linarith)
    _ ≤ 2 * Real.exp d.W.Ghi * (Nq * (1 / 2)) := hfin

/-- In standing, `ScaleItems` holds. -/
theorem scaleItems_of_standing (d : LeafData) (hst : GenStanding d) :
    RecoverSCompactBudgetOfLetters.ScaleItems d :=
  ⟨thetaPrev_of_standing d hst, thetaOld_of_standing d hst⟩

/-- In standing, `OldLenBudget` holds. -/
theorem oldLenBudget_of_standing (d : LeafData) (hst : GenStanding d) : OldLenBudget d := by
  have hεs := hst.hεs
  have hW := hst.hW
  have hC_eq : d.C = HypConsts.ofLetters d.W d.L d.P d.epsS := hst.hCdef
  have hconfLo : d.cS.conf.lenLo = 1 / 2 := by rw [hst.hcSeq]; rfl
  have hconfHi : d.cS.conf.lenHi = 2 := by rw [hst.hcSeq]; rfl
  have hconfZ2 : d.cS.conf.z2Lo = 1 / 4 := by rw [hst.hcSeq]; rfl
  have hClo : d.C.lenLo = 1 - d.L.kZetaLen * d.epsS := by rw [hC_eq]; rfl
  have hChi : d.C.lenHi = 3 / 2 + d.L.kZetaLen * d.epsS := by rw [hC_eq]; rfl
  have hlen0 : 0 < 1 - d.L.kZetaLen * d.epsS := by
    have := hst.hsmall.zetaLen_window.1; have := hW.zetaLo_pos; linarith
  have hroomLo := hst.hsmall.rbc_len_old_lo
  have hroomHi := hst.hsmall.rbc_len_old_hi
  have hroomZ2 := hst.hsmall.zeta2C_room_quarter.le
  have harg := hst.hsmall.zeta_room_arg
  have hπ := Real.pi_gt_three
  refine
    { lo := fun i hi ↦ ?_
      hi := fun i hi ↦ ?_
      tilt_le_pi := fun i hi ↦ ?_
      z2 := fun i hi ↦ ?_
      lenLo_pos := by rw [hClo]; exact hlen0
      rateG_nonneg := fun i ↦ (rates_nonneg d hst i).1
      rateBR_nonneg := fun i ↦ (rates_nonneg d hst i).2.1
      rateS_nonneg := fun i ↦ (rates_nonneg d hst i).2.2 }
  · obtain ⟨-, hT⟩ := oldDriftTot_le d hst i hi
    rw [hconfLo, hClo]
    refine hroomLo.trans (mul_le_mul_of_nonneg_left ?_ hlen0.le)
    exact Real.exp_le_exp.2 (neg_le_neg hT)
  · obtain ⟨-, hT⟩ := oldDriftTot_le d hst i hi
    rw [hconfHi, hChi]
    have hk0 : 0 ≤ d.L.kZetaLen * d.epsS := (mul_pos hst.hL.kZetaLen_pos hεs).le
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hroomHi
    exact Real.exp_le_exp.2 hT
  · obtain ⟨-, hA⟩ := angle_le d hst i hi
    linarith
  · obtain ⟨-, hT⟩ := oldDriftTot_le d hst i hi
    obtain ⟨hA0, hA⟩ := angle_le d hst i hi
    rw [hconfZ2, hClo]
    refine hroomZ2.trans ?_
    have hcos : Real.cos ((2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS) ≤
        Real.cos (d.cS.phiPrevA * varpiAt d.pd d.j +
          tiltBetweenS d.cS d.pd d.j i (BoxesGeneric.prevIdx d.j)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hA0 (by linarith) hA
    have hcos0 : 0 ≤ Real.cos ((2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hexp : Real.exp (-(36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS)) ≤
        Real.exp (-oldDriftTot d i) :=
      Real.exp_le_exp.2 (neg_le_neg hT)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hlen0.le) hcos hcos0
      (mul_nonneg hlen0.le (Real.exp_pos _).le)

end AffineCore.Skeleton.StageAux.RecoverSCompactOldLenOfLetters
