/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Framework.StageAux.GExpansion
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionRates
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# The top-pair clause of step G

We prove the goal `GoalTop` of step G: along the growth the top pair stays negative with
`|Omega| ≤ (1 + kTopPair εs) N Pamp / σ_{j-1}`. The growth solution keeps a positive amplitude and a
slope between `0` and `(1 + μ) ustar` (`track_virtualGrowth`), and the top-pair row of the growth
expansion turns this into the bound (`topPair_virtualGrowth`). `KuG` collects the tolerance of the
`ustar` window, and `topPair_dom_of_letters` checks that the letters absorb the product of the
tolerances.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthGoalTop

open Leaves Protocol Protocol.StageSetup StageAnalysis
open AffineCore.Construction.StageAnalysis

/-- The tolerance `kGrowthDrift + 2 (kEpsA + kGrowthDrift + 2 K_og)` of the window on `ustar`. -/
def KuG (d : LeafData) : ℝ :=
  d.L.kGrowthDrift + 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W)

/-- For nonnegative `a`, `b`, `c` with `a + b + c ≤ 1`,
`(1 + a)(1 + b)(1 + c) ≤ 1 + 2(a + b + c)`. -/
private theorem prod_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 1) :
    (1 + a) * (1 + b) * (1 + c) ≤ 1 + 2 * (a + b + c) := by
  have hq : a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hs2 : (a + b + c) ^ 2 ≤ a + b + c := by nlinarith
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have hca : 0 ≤ c * a := mul_nonneg hc ha
  have habc : a * b * c ≤ a * b := by nlinarith [mul_nonneg ha hb]
  have e : (1 + a) * (1 + b) * (1 + c) = 1 + (a + b + c) + (a * b + b * c + c * a) +
      a * b * c := by ring
  rw [e]
  linarith

/-- In standing `KuG εs ≤ 1/2`. -/
private theorem KuG_small (d : LeafData) (hst : GenStanding d) : KuG d * d.epsS ≤ 1 / 2 := by
  have hg := hst.hsmall.gexp_small
  have hεs := hst.hεs.le
  have h1 := hst.hL.kGrowthDrift_pos
  have h3 := hst.hL.kRhoIncr_pos
  unfold KuG GExpansion.K_og
  have : (d.L.kGrowthDrift + 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth))) * d.epsS ≤
      2 * ((d.L.kEpsA + 6 * d.L.kRhoIncr + 7 * d.L.kGrowthDrift + 16 * d.W.Cvth + 4) * d.epsS) := by
    nlinarith
  linarith

/-- In standing, for `0 ≤ ν ≤ 4 kLogCoef εs`,
`(1 + ν)(1 + KuG εs)(1 + 2 kGrowthDrift εs) ≤ 1 + kTopPair εs`. -/
private theorem topPair_dom_of_letters (d : LeafData) (hst : GenStanding d) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : ν ≤ 4 * d.L.kLogCoef * d.epsS) :
    (1 + ν) * (1 + KuG d * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤
      1 + d.L.kTopPair * d.epsS := by
  have hdom := hst.hDom.kTopPair_dom
  have hsm := hst.hsmall.topPair_small
  have hεs := hst.hεs.le
  have h1 := hst.hL.kGrowthDrift_pos
  have h2 := hst.hL.kEpsA_pos
  have h3 := hst.hL.kRhoIncr_pos
  have h4 := hst.hW.Cvth_gt
  have h5 := hst.hL.kEigen_pos
  have h6 := hst.hL.kGyr_pos
  have hb0 : 0 ≤ KuG d * d.epsS := by
    unfold KuG GExpansion.K_og; positivity
  have hc0 : 0 ≤ 2 * (d.L.kGrowthDrift * d.epsS) := by positivity
  have hsum : ν + KuG d * d.epsS + 2 * (d.L.kGrowthDrift * d.epsS) ≤
      (4 * d.L.kLogCoef + 6 * d.L.kEpsA + 24 * d.L.kGrowthDrift + 12 * d.L.kRhoIncr +
        96 * d.W.Cvth + 16) * d.epsS := by
    unfold KuG GExpansion.K_og; nlinarith
  have hs1 : ν + KuG d * d.epsS + 2 * (d.L.kGrowthDrift * d.epsS) ≤ 1 := by linarith
  have hp := prod_three_le hν0 hb0 hc0 hs1
  have h2sum : 2 * (ν + KuG d * d.epsS + 2 * (d.L.kGrowthDrift * d.epsS)) ≤
      d.L.kTopPair * d.epsS := by
    have hk : (8 * d.L.kLogCoef + 2 * d.L.kEigen + 4 * d.L.kGyr + 6 * d.L.kEpsA +
        24 * d.L.kGrowthDrift +
        12 * d.L.kRhoIncr + 96 * d.W.Cvth + 16) * d.epsS ≤ d.L.kTopPair * d.epsS :=
      mul_le_mul_of_nonneg_right hdom hεs
    unfold KuG GExpansion.K_og
    unfold KuG GExpansion.K_og at hb0
    nlinarith
  linarith

/-- In standing, with the stage conclusions, the growth solution is a growth run up to every
`c ∈ [tin, thor]`. -/
private theorem along_virtualGrowth (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor) :
    GExpansion.Along d c ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th) :=
  ⟨GrowthRun.growth_solvesOn d hC hc, GrowthRun.growth_tin d,
    fun t ht ↦ GrowthRun.growth_inAssumed d hst hC t ⟨ht.1, ht.2.trans hc.2⟩,
    fun t ht ↦ RecoverGTop.growthRecAt_of_recovered d hst
      (GrowthRun.growth_inRecovered d hC t ⟨ht.1, ht.2.trans hc.2⟩)⟩

/-- For `j ≥ 1`, `sigJ` is the readout clock `σ_{j-1}`. -/
private theorem sigJ_eq (d : LeafData) (hj : 1 ≤ d.j) :
    RecoverGTop.sigJ d = Readout.sigma d.pd (d.j - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  change (Protocol.readout d.W d.P d.N1 d.k).sigma d.j =
    Readout.sigma (Protocol.protocolData d.W.CS d.P d.N1 d.k) (d.j - 1)
  rw [hn, Bridge.readout_sigma_succ, Nat.add_sub_cancel]

/-- The top-pair bound along the growth solution: given the top-pair and `ustar` rows, a positive
amplitude and a slope in `[0, (1 + ν) ustar]` on `[tin, tb]`, and the letters absorbing the
tolerances, `|Omega| ≤ (1 + kTopPair εs) N Pamp / σ_{j-1}` on `[tin, tb]`. -/
private theorem topPair_virtualGrowth (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d)
    (hT : Leaves.GexpTopPairRec) (hU : Leaves.GexpUstarRec) {ν : ℝ} (hν : 0 ≤ ν)
    (htrack : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb
      d.pd.pr d.pd.th),
      0 < Readings.Pamp ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      0 ≤ Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ≤
        (1 + ν) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j))
    (hKu : KuG d * d.epsS ≤ 1 / 2)
    (hdom : (1 + ν) * (1 + KuG d * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤
      1 + d.L.kTopPair * d.epsS) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      |((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j)| ≤
        (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
          Readings.Pamp ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
            (Fin.last d.j) /
            Readout.sigma d.pd (d.j - 1) := by
  intro t ht
  have htb : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th :=
    ht.1.trans ht.2
  have hA := along_virtualGrowth d hst hC ⟨htb, hC.tb_le_thor⟩
  have hKu0 : 0 ≤ KuG d := by
    unfold KuG GExpansion.K_og
    have := hst.hL.kGrowthDrift_pos
    have := hst.hL.kEpsA_pos
    have := hst.hW.Cvth_gt
    positivity
  have hUw := hU d _ _ hst hA (KuG d) le_rfl hKu
  have h := hT d _ _ ν (KuG d) d.L.kTopPair hst hA htrack hUw hν hKu0 hdom t ht
  rw [← sigJ_eq d hst.one_le]
  exact h

/-- `GoalTop` from the top-pair and `ustar` rows and a slope window `[0, (1 + ν) ustar]` along the
growth solution with `0 ≤ ν ≤ 4 kLogCoef εs`. -/
private theorem goalTop_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d)
    (hT : Leaves.GexpTopPairRec) (hU : Leaves.GexpUstarRec) {ν : ℝ} (hν : 0 ≤ ν)
    (hν4 : ν ≤ 4 * d.L.kLogCoef * d.epsS)
    (htrack : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb
      d.pd.pr d.pd.th),
      0 < Readings.Pamp ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      0 ≤ Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ≤
        (1 + ν) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j)) :
    GrowthGoals.GoalTop d :=
  GrowthRun.growthTopPair_of_standing d hst hC
    (topPair_virtualGrowth d hst hC hT hU hν htrack (KuG_small d hst)
      (topPair_dom_of_letters d hst hν hν4))

/-- Along the growth solution on `[tin, tb]`, the amplitude is positive and the slope lies in
`[0, (1 + μ) ustar]`, for `0 < μ < 1` large enough against the rates of `a` and `b`. -/
private theorem track_virtualGrowth (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμ : (RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d) / 2 ≤
      μ * Real.sqrt (RecoverGTop.aLoG d * RecoverGTop.bLoG d)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      0 < Readings.Pamp ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      0 ≤ Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ∧
      Readings.slope ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) ≤
        (1 + μ) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := by
  intro t ht
  have htb : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th :=
    ht.1.trans ht.2
  have hA := along_virtualGrowth d hst hC ⟨htb, hC.tb_le_thor⟩
  obtain ⟨hΘ, -, hu⟩ := GExpansionRates.gr_signs_along d hst hA htb t ht
  obtain ⟨-, hhi⟩ := GExpansionRates.gr_tracking_along d hst hA htb hμ0 hμ1 hμ t ht
  exact ⟨by unfold Readings.Pamp; linarith, hu.le, hhi⟩

/-- In standing the choice `μ = kLogCoef εs / LTopG` satisfies `0 < μ < 1`, `μ ≤ 4 kLogCoef εs` and
the rate condition of `track_virtualGrowth`. -/
private theorem mu_facts (d : LeafData) (hst : GenStanding d) :
    0 < d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ∧
    d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d < 1 ∧
    d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ≤ 4 * d.L.kLogCoef * d.epsS ∧
    (RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d) / 2 ≤
      (d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d) *
        Real.sqrt (RecoverGTop.aLoG d * RecoverGTop.bLoG d) := by
  have hL := RecoverGTop.one_le_LTopG d hst
  have hL0 : 0 < RecoverGTop.LTopG d := zero_lt_one.trans_le hL
  have hk := hst.hL.kLogCoef_pos
  have hεs := hst.hεs
  have hkε : 0 < d.L.kLogCoef * d.epsS := mul_pos hk hεs
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsm := hst.hsmall.logCoef_eps
  have hle : d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ≤ d.L.kLogCoef * d.epsS :=
    div_le_self hkε.le hL
  refine ⟨div_pos hkε hL0, ?_, ?_, RecoverGTop.raG_rbG_le_of_standing d hst
    (RecoverGTop.growthValues_ofLetters d hst.hcGeq)⟩
  · linarith
  · linarith

/-- `GoalTop` in standing, with the stage conclusions, from the top-pair and `ustar` rows. -/
theorem goalTop_of_rows (hT : Leaves.GexpTopPairRec) (hU : Leaves.GexpUstarRec)
    (d : LeafData) (hst : GenStanding d) (hC : GrowthGoals.Concl d) :
      GrowthGoals.GoalTop d := by
  obtain ⟨hμ0, hμ1, hμ4, hμ⟩ := mu_facts d hst
  exact goalTop_of_standing d hst hC hT hU hμ0.le hμ4 (track_virtualGrowth d hst hC hμ0 hμ1 hμ)

end GrowthGoalTop
end StageAux
end Skeleton
end AffineCore
