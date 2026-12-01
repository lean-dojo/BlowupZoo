/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GenInstances
import AffineCore.Skeleton.Framework.StageAux.GenSchedGlue
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.Stage2Coeff
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.Stage1AtLeaf
import AffineCore.Skeleton.Framework.StageAux.GenPlantAt
public import AffineCore.Skeleton.Leaves.R05Export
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
import Mathlib.Topology.Sheaves.Init

/-!
# Continuing Lemma S (+) and (H4) at the top stage of the leaf data

We apply `GenContinue.continue_plus` and `continue_H4` at the stage `j + 1` of leaf data in
standing, with the statements built from the closed statements and the stage conclusions.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenContinueRec

open Leaves StageAnalysis

/-- The window letter `cv` is nonnegative for valid windows and a compatible design. -/
private theorem cv_nonneg {W : StageWindows} {P : DesignParams} (hW : W.Valid)
    (hPW : P.Compatible W) : 0 ≤ W.cv := by
  have h1 := hPW.cv_gt
  have h2 := hW.vbar_gt
  have : W.vbar ≤ max W.vbar (P.cLam - 1 / 2) := le_max_left _ _
  linarith

/-- For leaf data in standing with the closed statements, the stage conclusions and the time facts,
`LandingBoundsUpTo` extends from `tIn (j + 1)` to `tB (j + 1)`. -/
theorem continue_plus_rec (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    (hIdx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hprev : LandingBoundsUpTo d.W d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))) :
    LandingBoundsUpTo d.W d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)) := by
  obtain ⟨hm, lv, lo, up, hfal, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hIdx
  have hconst2 : d.j + 1 = 2 →
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1)),
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k (d.j + 1)) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))) t ∧
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 (d.j + 1)) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))) t := by
    intro hj
    have hg : SecondStageGrowth d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) :=
      Stage1AtLeaf.secondStageGrowth_of_standing d hst
    rw [hj]
    exact Stage2Coeff.hasDerivWithinAt_zero_of_secondStageGrowth d.P d.eps d.N1 d.k
        (Protocol.readout d.W d.P d.N1 d.k) hg (by rw [← hj]; exact sel.times.2.1.le)
  have hsched : SchedFacts d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact hst.sched
  have hS := GenContinue.stageSigns_of d.W d.L d.P d.epsS d.N1 d.k (d.j + 1) hm d.C hst.hH hT hsched
    (fun n hn ↦ hst.schedBelow n (by omega)) (by linarith [hst.hN1]) (cv_nonneg hst.hW hst.hPW)
  obtain ⟨hPS, _⟩ := GenInstances.statements_of d hst hm lo up sel hS.sigma_pos
      hS.sTilt_nonneg up.holdTails
    (GenPlantAt.plant_at d hst) hconst2
  exact GenContinue.continue_plus hm hst.hsmall hS hPS hprev

/-- For leaf data in standing with the closed statements, the stage conclusions and the time facts,
`CoefficientBoundsUpTo` extends from `tIn (j + 1)` to `tB (j + 1)`. -/
theorem continue_H4_rec (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    (hIdx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hprev : CoefficientBoundsUpTo d.W d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))) :
    CoefficientBoundsUpTo d.W d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)) := by
  obtain ⟨hm, lv, lo, up, hfal, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hIdx
  have hconst2 : d.j + 1 = 2 →
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1)),
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k (d.j + 1)) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))) t ∧
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 (d.j + 1)) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))) t := by
    intro hj
    have hg : SecondStageGrowth d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) :=
      Stage1AtLeaf.secondStageGrowth_of_standing d hst
    rw [hj]
    exact Stage2Coeff.hasDerivWithinAt_zero_of_secondStageGrowth d.P d.eps d.N1 d.k
        (Protocol.readout d.W d.P d.N1 d.k) hg (by rw [← hj]; exact sel.times.2.1.le)
  have hsched : SchedFacts d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact hst.sched
  have hS := GenContinue.stageSigns_of d.W d.L d.P d.epsS d.N1 d.k (d.j + 1) hm d.C hst.hH hT hsched
    (fun n hn ↦ hst.schedBelow n (by omega)) (by linarith [hst.hN1]) (cv_nonneg hst.hW hst.hPW)
  obtain ⟨_, hHS⟩ := GenInstances.statements_of d hst hm lo up sel hS.sigma_pos
      hS.sTilt_nonneg up.holdTails
    (GenPlantAt.plant_at d hst) hconst2
  obtain ⟨_, h12, h23⟩ := sel.times
  have hp := Stage1AtLeaf.firstLanding_of_standing d hst
  have hl := Stage1AtLeaf.firstKickChoice_of_standing d hst
  have hHL : HypH (HypConsts.ofLetters d.W d.L d.P d.epsS) d.P d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1) := hst.hCdef ▸ hst.hH
  have hs_eps : ∀ i : ℕ, 2 ≤ i → i + 1 ≤ d.j + 1 →
      Real.sin ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i) ≤ d.epsS :=
    fun i hi him ↦ GenSchedGlue.sin_sTilt_le d.W d.L d.P d.epsS d.N1 d.k hHL hst.hschedF
      i hi (by omega)
  have hε4 : d.epsS ≤ 1 / 4 :=
    hst.hsmall.epss_le_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcl := GenSchedGlue.clockLaw_of_hypH d.W d.L d.P d.epsS d.N1 d.k hHL
  have htail : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j + 1 →
      d.L.kTail * ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i / SkeletonReadout.L d.P
        d.N1 d.k (i + 1) + (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i + 1)) +
        d.L.kTail * ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i +
          (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i + 1)) *
          (Protocol.readout d.W d.P d.N1 d.k).sigma (i - 1) *
          ∑ n ∈ Finset.Ico (i + 2) (d.j + 1 + 1),
            ((Protocol.readout d.W d.P d.N1 d.k).sigma (n - 2))⁻¹ ≤ 4 * d.L.kTail * d.epsS := by
    intro i hi him
    have h4 := hst.hschedF.tail_sum_le_four_eps hcl hst.hP hst.hεs hε4 hi him
    have eI : Finset.Ico (i + 2) (d.j + 1 + 1) = Finset.Icc (i + 2) (d.j + 1) := by rfl
    rw [eI]
    have hk : 0 ≤ d.L.kTail := hst.hL.kTail_pos.le
    have h4' : (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i / SkeletonReadout.L d.P d.N1
        d.k (i + 1) + (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i + 1) +
        ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i +
          (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i + 1)) *
          (Protocol.readout d.W d.P d.N1 d.k).sigma (i - 1) *
          ∑ n ∈ Finset.Icc (i + 2) (d.j + 1),
            ((Protocol.readout d.W d.P d.N1 d.k).sigma (n - 2))⁻¹ ≤ 4 * d.epsS := h4
    calc _ = d.L.kTail * ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i /
        SkeletonReadout.L d.P d.N1 d.k (i + 1) + (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P
        d.N1 d.k (i + 1) +
        ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k i +
          (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i + 1)) *
          (Protocol.readout d.W d.P d.N1 d.k).sigma (i - 1) *
          ∑ n ∈ Finset.Icc (i + 2) (d.j + 1),
            ((Protocol.readout d.W d.P d.N1 d.k).sigma (n - 2))⁻¹) := by ring
      _ ≤ d.L.kTail * (4 * d.epsS) := mul_le_mul_of_nonneg_left h4' hk
      _ = 4 * d.L.kTail * d.epsS := by ring
  have hholds : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j + 1 →
      HoldAfterLanding d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) i := by
    intro i hi him
    rcases Nat.lt_or_ge i d.j with hlt | hge
    · have h2i : 2 ≤ i + 1 := by omega
      have hi1 : i + 1 ≤ d.j := by omega
      have loB := CloseInstances.lowerAt_below' d hst hCS h2i hi1
      have upB := CloseInstancesB.upperAt_below d hst hCS h2i hi1
      have lvB := CloseInstancesB.liveAt_below d hst h2i hi1
      have hAB : (Protocol.readout d.W d.P d.N1 d.k).tA (i + 1) <
          (Protocol.readout d.W d.P d.N1 d.k).tB (i + 1) := by
        obtain ⟨-, a2, a3, -⟩ := hst.hH.times (i + 1) (by omega) (by omega)
        exact a2.trans a3
      have h3 := CloseInstances.idx_hold d hst h2i (by omega) hAB
      rw [Nat.add_sub_cancel] at h3
      exact CloseInstancesB.holdAfterLanding_of_landing d hst hCS hi
          (hst.noDefaultBelow i hlt) lvB.hyp h3
          loB.stepGEB loB.stepGhitbox loB.oldStrain loB.clos
        upB.holdLengths hp hl (fun h2 ↦
          (CloseInstancesB.upperAt_below d hst hCS h2 (by omega)).landingValues)
        (fun h2 ↦ (CloseInstancesB.upperAt_below d hst hCS h2 (by omega)).clockStep)
    · have : i = d.j := by omega
      subst this
      exact CloseInstancesB.holdAfterLanding_prev_of_instances d hst hC hCS lo up
          (h12.trans h23) hp hl
  have hHd := GenContinue.holdSigns_of d.W d.L d.P d.eps d.epsS d.N1 d.k (d.j + 1) hm d.C hst.hH hT
    (fun n hn ↦ hst.schedBelow n (by omega)) hst.hsmall hst.hL hst.hεs.le hs_eps hholds htail
  have hΛ1 : 0 < d.P.Lambda1 := by
    have h1 := hst.hPW.Lambda1_ge
    have h2 : 3 / 2 < d.P.cLam := hst.hW.vbar_gt.trans hst.hPW.vbar_lt_cLam
    have h3 := hst.hP.one_le_H2
    nlinarith
  exact GenContinue.continue_H4 hm hst.hsmall hΛ1 hS hHd hHS hprev

end GenContinueRec
end StageAux
end Skeleton
end AffineCore
