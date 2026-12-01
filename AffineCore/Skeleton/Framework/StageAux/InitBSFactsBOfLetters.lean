/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.ConstsOfLetters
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Scale facts of the blend and steer starting states from the letters

The starting states of the blend and of the steer must lie in the recovered bands of the next phase.
For the tilt and relative tilt boxes this comes down to inequalities between the edges of
consecutive phases at the stage scales, `ScaleFactsLo` and `ScaleFactsHi`, which hold for the
constants chosen from the letters (`initBSFactsB_scale_ofLetters`).
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitBSFactsBOfLetters

open BoxesGrowth BoxesGeneric

/-- Under `Dominates`, `kGrowthDrift ≤ kBlendDrift`. -/
private theorem kGrowthDrift_le_kBlendDrift {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) :
    L.kGrowthDrift ≤ L.kBlendDrift := by
  have h := hDom.kBlendDrift_dom
  have h1 := hL.kE23_pos; have h2 := hL.kE1_pos; have h3 := hL.kBlendPrev_pos
  have h4 : 0 ≤ W.Cvth := zero_le_one.trans hW.Cvth_gt.le
  nlinarith

/-- The first group of scaled inequalities between the growth, blend and steer box constants that
`InitBSFactsB` asks for. -/
@[expose] def ScaleFactsLo (cG : GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts)
    (pd : Protocol.ProtocolData) (j : ℕ) : Prop :=
  cG.box.phiPrevR * varpiAt pd j ≤ cB.phiPrevR * tiltScaleAt pd j ∧
  cB.phiTopLoR * tiltScaleAt pd j ≤
    cG.box.vthTopLoR * tiltScaleAt pd j - cG.box.phiPrevR * varpiAt pd j ∧
  cG.box.vthTopHiR * tiltScaleAt pd j + cG.box.phiPrevR * varpiAt pd j ≤
    cB.phiTopHiR * tiltScaleAt pd j ∧
  0 ≤ cB.vthTopDriftR * tiltScaleAt pd j ∧
  cG.box.OmPrevLoR * sigAt pd (j - 1) ≤ cB.omPrevR * sigAt pd (j - 1) ∧
  cG.box.OmPrevHiR * sigAt pd (j - 1) ≤ cB.omPrevR * sigAt pd (j - 1) ∧
  -cB.carried.rhoDriftPrevR ≤ cG.box.rhoDriftLoR * tiltScaleAt pd (j - 1) ∧
  (∀ i : Fin (j - 1), cB.carried.omOldLoR * sigAt pd i ≤ cG.box.OmOldLoR * sigAt pd i) ∧
  (∀ i : Fin (j - 1), cG.box.OmOldHiR * sigAt pd i ≤ cB.carried.omOldHiR * sigAt pd i) ∧
  (∀ i : Fin j, cB.carried.vthOldLoR * tiltScaleAt pd i ≤ cG.box.vthOldLoR * tiltScaleAt pd i) ∧
  (∀ i : Fin j, cG.box.vthOldHiR * tiltScaleAt pd i ≤ cB.carried.vthOldHiR * tiltScaleAt pd i) ∧
  (∀ i : Fin (j + 1), cB.conf.frameK / tiltScaleAt pd i ≤ cS.conf.frameK / tiltScaleAt pd i) ∧
  (∀ i : Fin (j + 1), thetaCap cB.conf pd j i ≤ thetaCap cS.conf pd j i) ∧
  (∀ i : Fin (j + 1), omegaCap cB.conf pd j i ≤ omegaCap cS.conf pd j i) ∧
  -(cS.phiTopVarpiR * varpiAt pd j + cS.phiTopSR * tiltScaleAt pd j) ≤
    cB.phiTopLoR * tiltScaleAt pd j

/-- The second group of scaled inequalities between the growth, blend and steer box constants that
`InitBSFactsB` asks for. -/
@[expose] def ScaleFactsHi (cG : GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts)
    (pd : Protocol.ProtocolData) (j : ℕ) : Prop :=
  cS.vthTopLoR * tiltScaleAt pd j ≤
    cG.box.vthTopLoR * tiltScaleAt pd j - cB.vthTopDriftR * tiltScaleAt pd j ∧
  cG.box.vthTopHiR * tiltScaleAt pd j + cB.vthTopDriftR * tiltScaleAt pd j ≤
    cS.vthTopHiR * tiltScaleAt pd j ∧
  cS.omPrevLoR * sigAt pd (j - 1) ≤ -(cB.omPrevR * sigAt pd (j - 1)) ∧
  cB.omPrevR * sigAt pd (j - 1) ≤ cS.omPrevHiR * sigAt pd (j - 1) ∧
  (∀ i : Fin (j - 1), cS.carried.omOldLoR * sigAt pd i ≤ cB.carried.omOldLoR * sigAt pd i ∧
    cB.carried.omOldHiR * sigAt pd i ≤ cS.carried.omOldHiR * sigAt pd i) ∧
  (∀ i : Fin j, cS.carried.vthOldLoR * tiltScaleAt pd i ≤ cB.carried.vthOldLoR * tiltScaleAt pd i ∧
    cB.carried.vthOldHiR * tiltScaleAt pd i ≤ cS.carried.vthOldHiR * tiltScaleAt pd i) ∧
  -(Real.pi / 2) ≤ cS.vthTopLoA * tiltScaleAt pd j ∧
  (1 - cB.psiTolR) * sStarAt pd ≤ (1 - cG.box.psiTolR) * sStarAt pd ∧
  (1 + cG.box.psiTolR) * sStarAt pd ≤ (1 + cB.psiTolR) * sStarAt pd ∧
  (1 - cS.psiTolR) * sStarAt pd ≤ (1 - cB.psiTolR) * sStarAt pd ∧
  (1 + cB.psiTolR) * sStarAt pd ≤ (1 + cS.psiTolR) * sStarAt pd ∧
  0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j

/-- `ScaleFactsLo` at stage `j` for the constants chosen from the letters. -/
theorem initBSFactsB_scale_ofLetters_lo {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs : ℝ} {N1 : ℝ} {k : ℕ → ℕ} {cG : GrowthBoxConsts}
    {cB : BlendBoxConsts} {cS : SteerBoxConsts} {j : ℕ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hsmall : StageAnalysis.SmallEnough W L P ε εs) (hεs : 0 < εs)
    (hcG : cG.box = Consts.ofLetters W L P ε εs) (hcB : cB = BlendBoxConsts.ofLetters W L ε εs)
    (hcS : cS = SteerBoxConsts.ofLetters W L P ε εs)
    (hs : 0 ≤ tiltScaleAt (Protocol.protocolData W.CS P N1 k) j)
    (hsig : 0 ≤ sigAt (Protocol.protocolData W.CS P N1 k) (j - 1))
    (hvarpi : 0 ≤ varpiAt (Protocol.protocolData W.CS P N1 k) j) :
    ScaleFactsLo cG cB cS (Protocol.protocolData W.CS P N1 k) j := by
  unfold ScaleFactsLo
  subst hcB hcS
  have hkF := hL.kF_pos
  have hkBP := hL.kBlendPrev_pos
  have hkBD := hL.kBlendDrift_pos
  have hkGD := hL.kGrowthDrift_pos
  have hkRho := hL.kRhoIncr_pos
  have hkRR := hL.kRhoRate_pos
  have hCT : 0 < W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hkPhi := hL.kPhiSteer_pos
  have hinner := StageAnalysis.StageLetters.blendInnerDrift_nonneg hW hL
  have hGB := kGrowthDrift_le_kBlendDrift hW hL hDom
  have hBDle : L.kBlendDrift * εs ≤ 1 := by
    have := hsmall.blend_chi1; nlinarith
  have hcLam := hP.cLam_pos
  have hH2 : 0 ≤ P.H2 := zero_le_one.trans hP.one_le_H2
  simp only [hcG, Consts.ofLetters, BlendBoxConsts.ofLetters, SteerBoxConsts.ofLetters,
    CarriedConsts.ofLetters, CarriedConsts.ofLettersSteer, CarriedConsts.ofTols]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ le_rfl, fun i ↦ le_rfl, fun i ↦ le_rfl,
    fun i ↦ le_rfl, fun i ↦ le_rfl, fun i ↦ le_rfl, fun i ↦ le_rfl, ?_⟩
  · rw [zero_mul]; positivity
  · rw [zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs
  · rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs
  · positivity
  · rw [zero_mul]; positivity
  · rw [zero_mul]; positivity
  · rw [zero_mul, neg_nonpos]; positivity
  · have h1 : 0 ≤ P.cLam * P.H2 * (1 + L.kPhiSteer * εs) *
        varpiAt (Protocol.protocolData W.CS P N1 k) j := by positivity
    have h2 : 0 ≤ (1 - L.kBlendDrift * εs) * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j :=
      mul_nonneg (by linarith) hs
    rw [zero_mul, add_zero]
    linarith

/-- `ScaleFactsHi` at stage `j` for the constants chosen from the letters, when `ε ≤ 1/4`. -/
private theorem initBSFactsB_scale_ofLetters_hi {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs : ℝ} {N1 : ℝ} {k : ℕ → ℕ} {cG : GrowthBoxConsts}
    {cB : BlendBoxConsts} {cS : SteerBoxConsts} {j : ℕ}
    (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hsmall : StageAnalysis.SmallEnough W L P ε εs) (hεs : 0 < εs)
    (hcG : cG.box = Consts.ofLetters W L P ε εs) (hcB : cB = BlendBoxConsts.ofLetters W L ε εs)
    (hcS : cS = SteerBoxConsts.ofLetters W L P ε εs)
    (hs : 0 ≤ tiltScaleAt (Protocol.protocolData W.CS P N1 k) j)
    (hsig : 0 ≤ sigAt (Protocol.protocolData W.CS P N1 k) (j - 1))
    (hε4 : ε ≤ 1 / 4) :
    ScaleFactsHi cG cB cS (Protocol.protocolData W.CS P N1 k) j :=
    by
  unfold ScaleFactsHi
  subst hcB hcS
  have hkBP := hL.kBlendPrev_pos
  have hkBD := hL.kBlendDrift_pos
  have hkGD := hL.kGrowthDrift_pos
  have hkChi := hL.kChi_pos
  have hkVF := hL.kVarthetaFloor_pos
  have hkVH := hL.kVarthetaHi_pos
  have hkOP := hDom.kOmegaPrev_dom
  have hcLam := hP.cLam_pos
  have hID : L.blendInnerDrift W + L.kGrowthDrift ≤ L.kBlendDrift := by
    have h := hDom.kBlendDrift_dom
    unfold StageAnalysis.StageLetters.blendInnerDrift
    nlinarith
  have hIH : L.blendInnerDrift W ≤ L.kVarthetaHi := by
    have h1 := hDom.kChi1_dom
    have h2 := hDom.kVarthetaHi_dom
    nlinarith
  have hBD4 : L.kBlendDrift * εs ≤ 1 / 4 := by
    have h := hsmall.vth_real
    nlinarith
  simp only [hcG, Consts.ofLetters, BlendBoxConsts.ofLetters, SteerBoxConsts.ofLetters,
    CarriedConsts.ofLetters, CarriedConsts.ofLettersSteer, CarriedConsts.ofTols]
  refine ⟨?_, ?_, ?_, ?_, fun i ↦ ⟨le_rfl, le_rfl⟩, fun i ↦ ⟨le_rfl, le_rfl⟩, ?_, le_rfl,
    le_rfl, le_rfl, le_rfl, ?_⟩
  · have h : 2 / 3 - L.kVarthetaFloor * εs
        ≤ (1 - L.kGrowthDrift * εs) - L.blendInnerDrift W * εs := by nlinarith
    nlinarith
  · have h : 1 + L.blendInnerDrift W * εs ≤ 1 + L.kVarthetaHi * εs := by nlinarith
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkOP hεs.le) hsig
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkOP hεs.le) hsig
    have h2 : 0 ≤ (1 + P.cLam) * sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) :=
      mul_nonneg (by linarith) hsig
    linarith
  · have := Real.pi_pos
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hs
    linarith
  · have h : 0 ≤ (1 - L.kGrowthDrift * εs) - 2 * (L.blendInnerDrift W * εs) := by nlinarith
    exact mul_nonneg h hs

/-- Both scale facts at stage `j` for the constants chosen from the letters. -/
theorem initBSFactsB_scale_ofLetters {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs : ℝ} {N1 : ℝ} {k : ℕ → ℕ} {cG : GrowthBoxConsts}
    {cB : BlendBoxConsts} {cS : SteerBoxConsts} {j : ℕ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hsmall : StageAnalysis.SmallEnough W L P ε εs) (hεs : 0 < εs) (hε4 : ε ≤ 1 / 4)
    (hcG : cG.box = Consts.ofLetters W L P ε εs) (hcB : cB = BlendBoxConsts.ofLetters W L ε εs)
    (hcS : cS = SteerBoxConsts.ofLetters W L P ε εs)
    (hs : 0 ≤ tiltScaleAt (Protocol.protocolData W.CS P N1 k) j)
    (hsig : 0 ≤ sigAt (Protocol.protocolData W.CS P N1 k) (j - 1))
    (hvarpi : 0 ≤ varpiAt (Protocol.protocolData W.CS P N1 k) j) :
    ScaleFactsLo cG cB cS (Protocol.protocolData W.CS P N1 k) j ∧
      ScaleFactsHi cG cB cS (Protocol.protocolData W.CS P N1 k) j :=
  ⟨initBSFactsB_scale_ofLetters_lo (N1 := N1) (k := k) hW hL hDom hP hsmall hεs hcG hcB hcS hs
      hsig hvarpi,
    initBSFactsB_scale_ofLetters_hi (N1 := N1) (k := k) hL hDom hP hsmall hεs hcG hcB hcS hs
      hsig hε4⟩

end InitBSFactsBOfLetters
end StageAux
end Skeleton
end AffineCore
