/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Conclusions

import AffineCore.Skeleton.Framework.StageAux.RampDone
public import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.IndexAt
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.GenContinue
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
# The ramp bound in standing

`ramp_done_of_standing`: in standing, with the hit gap of the growth phase and the stage
conclusions, the readout of layer `d.j + 1` has a positive rate and growth lasting at least
`1 / Gam`, which is the first part of Lemma S (c).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RampDoneStanding

open Protocol Protocol.StageSetup Leaves

/-- In standing, with the growth hit gap and the stage conclusions, `Gam > 0` and `tIn + 1/Gam ≤ tA`
for layer `d.j + 1`. -/
theorem ramp_done_of_standing (d : LeafData) (hst : GenStanding d)
    (hG : GrowthAdequate.HitsGap d.L d.epsS d.W d.P d.N1 d.k d.cG d.j)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    0 < d.S.Gam d.P d.N1 d.k (d.j + 1) ∧
      d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤ d.S.tA (d.j + 1) := by
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    let pd : ProtocolData := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (n + 1)
    let F := BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1)
    have hΓ : 0 < (readout W P N1 k).Gam P N1 k (n + 1 + 1) := hst.sched.Gam_pos
    have hΛ : 0 < SkeletonReadout.Lam P N1 k (n + 1 + 1) := hst.sched.Lam_pos
    have hGF : GrowthAdequate.GrowthFacts W P N1 k C cG (n + 1) := hst.growthFacts
    have hH : StageAnalysis.HypH C P N1 k (readout W P N1 k) (n + 1 + 1) := hst.hH
    have hPadm : P.Admissible := hst.hP
    have hG' : GrowthAdequate.HitsGap L epsS W P N1 k cG (n + 1) := hG
    have hchiLo' : 0 < cG.box.chiLoR := hst.initBS.s_chiLo_pos
    have hC' : StageConclusions pd.pr pd.th Sset
        ((recordOf ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩).runData pd
          (n + 1)) :=
      hC
    have hΓset : 0 < Sset.inp.Gam := by
      have h := hΓ
      rw [ReadoutDict.readout_Gam_succ] at h
      exact h
    have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
      fun τ ↦ RecoverGParentCore.eta_mem_unit hPadm τ
    have hN : 0 < Sset.P.Nlay (Fin.last (n + 1)) := by
      rw [ReadoutAlong.stageSetup_P_Nlay]
      exact GenContinue.N_succ_pos P (one_pos.trans hst.hN1) _
    have hh : 0 ≤ (Readout.inputs pd (n + 1)).horizon := by
      have h1 := hGF.taMax_nonneg
      have h2 := hGF.taMax_fit
      change (Readout.stageSetup pd (n + 1)).tin + _ ≤
        (Readout.stageSetup pd (n + 1)).tin + (Readout.inputs pd (n + 1)).horizon at h2
      linarith
    have hidx := (IndexAt.stageIndex_window hH
      (IndexAt.tIn_lt_tIn_succ_of_sched W P N1 k (n + 1) hΓ hΛ hh)).2
    have hPF := InitGeneric.planting_facts_of_hypH hH hidx
    have hseed : Sset.inp.seed < 0 := hGF.seed_neg
    have hΘx0 : Sset.x0.Theta (Fin.last (n + 1)) < 0 := by
      have h := hPF.top_Theta
      rw [h]
      exact hseed
    have hus0 : 0 < F.ustar0 := hGF.ustar0_pos
    have hΩx0 : Sset.x0.Omega (Fin.last (n + 1)) < 0 := by
      have h := hPF.top_Omega
      rw [h]
      exact mul_neg_of_pos_of_neg hus0 hseed
    have hrec : ∀ t ∈ Icc Sset.tin (Sset.ta pd.pr pd.th),
        (BoxesGrowth.growthBoxes cG.box Sset.P F).InRecovered
          (Sset.virtualGrowth pd.pr pd.th t) := by
      intro t ht
      have h := hC'.growth_recovered t ⟨ht.1, ht.2.trans (ta_le_thor hC')⟩
      have h' := (Boxes.toRunData_recovered _ _).1 h
      rwa [HitsStanding.recordOf_gBoxes_of_one_le _ pd (by omega)] at h'
    have haLo : 0 < HitsFromBoxes.acoefLoPoint cG.box Sset.P F :=
      div_pos hG'.floor_num_pos (mul_pos hN hG'.chiHiR_pos)
    have hac : ∀ t ∈ Ioo Sset.tin (Sset.ta pd.pr pd.th),
        0 < Readings.acoef pd.pr.eta Sset.P t (Sset.virtualGrowth pd.pr pd.th t)
          (Fin.last (n + 1)) := by
      intro t ht
      refine haLo.trans_le (HitsFromBoxes.acoef_top_ge_of_inRecovered cG.box Sset.P F pd.pr.eta t _
        (by omega) hη ?_ hN hG'.aPrevR_le_one hG'.vthTopLo_nonneg
        hG'.vthTopHi_le hG'.sig_pos hG'.floor_num_pos.le (hrec t (Ioo_subset_Icc_self ht)))
      exact PlantingSlopeAt.ramp_parent_eq_one_of_le hH hPadm ht.1.le
    have hb : ∀ t ∈ Ioo Sset.tin (Sset.ta pd.pr pd.th),
        0 ≤ Readings.bcoef Sset.P (Sset.virtualGrowth pd.pr pd.th t) (Fin.last (n + 1)) :=
      fun t ht ↦ HitsGrowth.bcoef_top_nonneg_of_inRecovered cG.box Sset.P F _ (by omega) hN.le
        hGF.tilt_letters (hrec t (Ioo_subset_Icc_self ht))
    have hfit : GrowthAdequate.acoefHiBox cG.box Sset.P F * (cG.box.rHiR * F.ustar0) ≤
        2 * Sset.inp.Gam := by
      have h := hGF.ramp_rate
      rw [mul_assoc] at h
      exact h
    have hgap : F.seedAmp * Real.exp 2 < Sset.inp.target := hGF.ramp_gap
    exact RampDone.ramp_done_of_record _ (show 1 ≤ n + 1 by omega) hC' hη hN hchiLo'
      hG'.sig_pos hus0 hac hb hΘx0 hΩx0 hG'.vthTopLo_nonneg hG'.vthTopHi_le
      (show (0 : ℝ) ≤ 2 by norm_num) hΓset hfit hgap

end RampDoneStanding
end StageAux
end Skeleton
end AffineCore
