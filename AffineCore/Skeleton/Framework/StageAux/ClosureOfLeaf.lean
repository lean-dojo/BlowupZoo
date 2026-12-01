/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.RunGlue

public import AffineCore.Skeleton.Framework.StageAux.ClosureOfParts
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
public import AffineCore.Skeleton.Framework.StageAux.BlendBridge
import AffineCore.Skeleton.Framework.StageAux.SteerClosureReadback
import AffineCore.Skeleton.Framework.StageAux.SteerPrescriptionCurve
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The closure statement at the top stage from the leaves

`closure_of_leaf` gives the closure statement `closure` at stage `j + 1` for leaf data in standing,
from the stage conclusions and the recovered boxes read back into the bootstrap (`BootBReadback`),
the blend facts (`BlendBridge`), the steer readback and the landed previous layer on the growth
window.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClosureOfLeaf

open Protocol Protocol.StageSetup Leaves StageAnalysis BoxesGeneric

/-- For leaf data in standing with the stage conclusions, the leaf facts of the blend and steer and
the landed previous layer (zero tilt and vorticity on `[tIn, tOne]`), `closure` holds at stage
`j + 1`. -/
theorem closure_of_leaf (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hB : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, BlendBox d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hGain : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, BlendGain d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (h13 : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, OldStrain d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (h14 : ∀ lam t' : ℝ, SteerReduction d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t')
    (hmodel : ∀ lam t' : ℝ, SteerReductionModel d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t')
    (hsigns : ∀ lam t' : ℝ, SteerReductionSigns d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t')
    (hexact2 : d.j + 1 = 2 → ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).phi (d.j + 1 - 1) t = 0 ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1 - 1) t = 0) :
    Closure d.W d.L d.P d.eps d.epsS d.N1 d.k (d.j + 1) := by
  have hj : 1 ≤ d.j := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  set S := Protocol.readout d.W d.P d.N1 d.k
  have hpd : d.pd = Protocol.protocolData d.W.CS d.P d.N1 d.k := rfl
  have hHS : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k S (d.j + 1) := by
    refine ⟨?_, hst.hExtra⟩
    have h := hst.hH
    rw [hst.hCdef] at h
    exact h
  have hsched : ScheduleFacts d.W d.P d.epsS d.N1 d.k S.sigma := hst.hschedF
  have hHn : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k S (n + 2) := by rw [hn] at hHS; exact hHS
  obtain ⟨H, hΓinp, h1b, -, hhor, -⟩ :=
    ClosureGlue.stage_setup_kit d.W d.L d.P d.eps d.epsS d.N1 d.k n hst.hW hst.hP
      hst.hsmall hsched hHn
  rw [← hn] at H hΓinp h1b hhor
  obtain ⟨hta, hta1, ht1b, hthor, e0, e3⟩ := BootBReadback.ctx_times d hst hC
  have eT := Bridge.stage_times_eq d.pd d.j
  have e1 : Readout.tOne d.pd d.j = (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := eT.2.2.1
  have eIn : S.tIn (d.j + 1) = Readout.tIn d.pd d.j := by rfl
  have eA : S.tA (d.j + 1) = Readout.tA d.pd d.j := by rfl
  have eOne : S.tOne (d.j + 1) = Readout.tOne d.pd d.j := by rfl
  have eB : S.tB (d.j + 1) = Readout.tB d.pd d.j := by rfl
  have hordR : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j := by grind
  have hND := hC.noDefault
  have hNDR : NoDefaultRuns d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) :=
    ⟨hND.1, hND.2.1, hND.2.2.1, hND.2.2.2.1⟩
  have hlam' : ∀ {lam : ℝ}, lam ∈ Icc 0 (S.lamMax d.P d.N1 d.k (d.j + 1)) →
      lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax := by
    intro lam hlam
    change lam ∈ Icc 0 (Readout.inputs d.pd d.j).lamMax
    rw [hn, hpd, ← ReadoutDict.readout_lamMax_succ d.W d.P d.N1 d.k (n + 1), ← hn]; exact hlam
  refine ClosureOfParts.closure_of_parts d.W d.L d.P d.eps d.epsS d.N1 d.k (d.j + 1) (by omega)
    hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hεle hst.hεs hst.hsmall hst.hML hsched
      hHS hB hGain ?hZ
    h13 h14 hmodel hsigns ?hbootB ?hblend ?hsteer ?hJ
  case hZ =>
    intro lam hlam t ht
    have hbl : 1 ≤ (Readout.stageSetup d.pd d.j).inp.blendLen := by rfl
    have ht' : t ∈ Icc (Readout.tOne d.pd d.j) (Readout.tB d.pd d.j) := by grind
    exact SteerPrescriptionCurve.zeta1_eq_ZsteerAt d.W hst.hP d.N1 d.k d.j H hNDR hΓinp hordR
        (hlam' hlam) t ht'
  case hbootB =>
    intro lam hlam
    exact BootBReadback.bootB_of_recovered d hst ⟨hst.hsmall.epsA_eps, hst.hsmall.aRate_eps⟩
      (by linarith [hst.hDom.kEpsA_dom2]) (hlam' hlam) hC le_rfl
  case hJ =>
    have hthor_eq : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.inputs d.pd d.j).horizon := rfl
    have hh : (Readout.inputs d.pd d.j).horizon = d.W.CS / S.sigma n := hhor
    refine ⟨?_, le_rfl, ?_⟩
    · rw [eIn, eB, e0, e3]; exact (hta.le.trans hta1).trans ht1b
    · rw [eIn, eB, e0, e3, show d.j + 1 - 2 = n by omega]
      rw [hthor_eq, hh] at hthor
      linarith
  case hblend =>
    intro lam hlam t ht
    have hl := hlam' hlam
    have hbB : (recordOf d).bBoxes d.pd d.j = blendBoxes d.cB d.pd d.j := by
      rw [hn]; rfl
    have hpre :
        ∀ s ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th s) := by
      intro s hs
      have h := (Boxes.toRunData_recovered _ _).1 (hC.pre_recovered s hs)
      rw [hbB] at h; exact h
    have hfam := hC.family_eq_pre lam hl
    have htw : t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
        ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th) := by
      rw [eA, eOne, eT.2.1, e1] at ht; exact ht
    have hb := BlendBridge.prev_bounds_of_recovered d.W d.P d.N1 d.k d.cB d.j lam hpre hfam hta.le
      (by change _ ≤ Readout.tB d.pd d.j; rw [e3]; exact ht1b) t htw
    have hidx : (prevIdx d.j).val + 1 = d.j + 1 - 1 := by simp [prevIdx]; omega
    rw [hidx] at hb
    have hφR : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [hst.hcBeq]; rfl
    have hΩR : d.cB.omPrevR = d.L.kBlendPrev * d.epsS := by rw [hst.hcBeq]; rfl
    have hdom : Real.exp 1 * d.L.kF * d.epsS ≤ d.L.kBlendPrev * d.epsS := by
      have := hst.hDom.kBlendPrev_dom
      have hF : 0 ≤ Real.exp 1 * d.L.kF := mul_nonneg (Real.exp_pos 1).le hst.hL.kF_pos.le
      nlinarith [hst.hεs.le]
    have es : S.sTilt d.P d.N1 d.k (d.j + 1) = tiltScaleAt d.pd d.j := by
      rw [hn]; exact ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k (n + 1)
    have eσ : S.sigma (d.j + 1 - 1) = sigAt d.pd (d.j - 1) := by
      rw [hn, show n + 1 + 1 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl]
      exact Bridge.readout_sigma_succ d.W d.P d.N1 d.k n
    have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
    refine ⟨?_, ?_, fun h2 ↦ hexact2 h2 lam hl t ht⟩
    · rw [es]
      calc |_| ≤ d.cB.phiPrevR * tiltScaleAt d.pd d.j := hb.1
        _ = Real.exp 1 * d.L.kF * d.epsS * tiltScaleAt d.pd d.j := by rw [hφR]
        _ ≤ d.L.kBlendPrev * d.epsS * tiltScaleAt d.pd d.j := mul_le_mul_of_nonneg_right hdom hs0
    · rw [eσ, ← hΩR]; exact hb.2
  case hsteer =>
    intro lam hlam
    have hl := hlam' hlam
    have hsB : (recordOf d).sBoxes d.pd d.j =
        steerBoxes (SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) d.pd d.j := by
      rw [hn, ← hst.hcSeq]; rfl
    have hrec :
        ∀ s ∈ Icc ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th) ((setupAt d.pd d.j).tb d.pd.pr d.pd.th),
        (steerBoxes (SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) d.pd d.j).InRecovered
          ((setupAt d.pd d.j).family d.pd.pr d.pd.th lam s) := by
      intro s hs
      have h := (Boxes.toRunData_recovered _ _).1 (hC.family_recovered lam hl s hs)
      rw [hsB] at h; exact h
    have hpre1 := hC.family_eq_pre lam hl ⟨hta.le.trans hta1, le_rfl⟩
    have hsol := RunGlue.solvesOn_family H hND hl
    have hmem := hsol.mem _ ⟨hta.le.trans hta1, ht1b⟩ (Fin.last d.j)
    have hth := hst.thNonneg
    have hχ1 : 0 < steerChi1 d.pd d.j := by
      simp only [steerChi1, setupAt, Protocol.StageSetup.chi1]
      rw [← hpre1]
      exact lt_of_le_of_lt hth.len hmem.2.1
    obtain ⟨-, -, hs, -, -, -, -, -, -⟩ :=
      ClosureGlue.stage_kit d.W d.L d.P d.eps d.epsS d.N1 d.k n hst.hsmall hsched hHn
    have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
    have hKϑ : d.L.kVarthetaFloor * d.epsS ≤ 1 / 4 := by
      have h := hst.hsmall.vartheta_eps
      have : d.L.kVarthetaFloor * d.epsS ≤
          max d.L.kVarthetaFloor (max d.L.kVarthetaLand d.L.kVarthetaHi) * d.epsS :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hst.hεs.le
      linarith
    have hspos : 0 < (2 / 3 - d.L.kVarthetaFloor * d.epsS) * S.sTilt d.P d.N1 d.k (n + 2) :=
      mul_pos (by linarith) hs.1
    rw [hn] at hrec hpre1 hχ1
    have hta1' : (setupAt d.pd (n + 1)).tin ≤ (setupAt d.pd (n + 1)).t1 d.pd.pr d.pd.th := by
      have h := hta.le.trans hta1; rw [hn] at h; exact h
    have hw := SteerClosureReadback.steer_closure_windows_ofLetters d.W d.L d.P d.eps
        d.epsS d.N1 d.k n
      lam hrec hpre1 hχ1 hta1' hspos
    intro t ht
    rw [hn] at ht
    obtain ⟨c1, c2, c3, -, c5, c8⟩ := hw t ht
    rw [hn]
    have hdom : 4 * d.L.kChi ≤ d.L.kZetaLen := hst.hDom.kZetaLen_dom3
    have hε0 : 0 ≤ d.epsS := hst.hεs.le
    have h4 : 4 * d.L.kChi * d.epsS ≤ d.L.kZetaLen * d.epsS := mul_le_mul_of_nonneg_right hdom hε0
    have h3 : 0 ≤ d.L.kChi * d.epsS := mul_nonneg hst.hL.kChi_pos.le hε0
    have hlo : 1 - d.L.kZetaLen * d.epsS ≤ 1 - 3 * (d.L.kChi * d.epsS) := by linarith
    have hhi : 3 / 2 + 4 * (d.L.kChi * d.epsS) ≤ 3 / 2 + d.L.kZetaLen * d.epsS := by linarith
    exact ⟨⟨hlo.trans c1.1, c1.2.trans hhi⟩, c2, c3, c5, c8⟩

end ClosureOfLeaf
end StageAux
end Skeleton
end AffineCore
