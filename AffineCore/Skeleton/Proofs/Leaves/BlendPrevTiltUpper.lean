/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
public import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.HitsFromBoxes
import AffineCore.Skeleton.Framework.StageAux.BlendTiltPrevRate
import AffineCore.Skeleton.Proofs.Leaves.BlendTopLogLengthDriftLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopRelTiltUpper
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Topology.Sheaves.Init

/-!
# Upper recovery of blend box 0: the tilt of the previous layer

We prove `BlendPrevTiltUpperStatement`, the stage-schema leaf for the upper edge of blend box 0 at
every generic stage. The box is the tilt of the previous layer, recovered in `±phiPrevR s`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendPrevTiltUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- A sum over the layers before the previous one of `omOldAbsB cB * sigAt pd q * g q` is
  nonnegative once the scales and every `g q` with `q < prevIdx (j + 1)` are nonnegative. -/
private theorem sum_older_nonneg (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hσ' : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i) (g : Fin (j + 1 + 1) → ℝ)
    (hg : ∀ q : Fin (j + 1 + 1), q < prevIdx (j + 1) → 0 ≤ g q) :
    0 ≤ ∑ q : Fin (j + 1 + 1),
      (if q < prevIdx (j + 1) then omOldAbsB cB * sigAt pd q.val * g q else 0) := by
  refine Finset.sum_nonneg fun q _ ↦ ?_
  split_ifs with hq
  · have hq2 : q.val + 2 ≤ j + 1 := by
      have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg cB) (hσ' q.val hq2)) (hg q hq)
  · exact le_rfl

/-- On a pre-field curve inside the assumed blend boxes, the previous tilt stays between its two
  blend bounds. -/
theorem phiPrevB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hcb : SteerCharts.BlendChartBudgetA cB (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hbud : (cB.omPrevA * Skeleton.StageAux.BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k)
      ((j + 1) - 1) * ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
        Skeleton.StageAux.BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) /
      Real.cos (cB.phiPrevA * Skeleton.StageAux.BoxesGeneric.tiltScaleAt
        (Protocol.protocolData W.CS P N1 k) (j + 1) +
        ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
          Skeleton.StageAux.BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1))) +
      Skeleton.StageAux.BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) /
      Real.cos (cB.phiPrevA * Skeleton.StageAux.BoxesGeneric.tiltScaleAt
        (Protocol.protocolData W.CS P N1 k) (j + 1))) *
      (1 / (Skeleton.StageAux.BoxesGeneric.setupAt
        (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam) ≤ 1 ∧
      (((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
        Skeleton.StageAux.BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) *
        (∑ q : Fin ((j + 1) + 1),
          (if q < Skeleton.StageAux.BoxesGeneric.prevIdx (j +
            1) then
        Skeleton.StageAux.BlendRates.omOldAbsB cB * Skeleton.StageAux.BoxesGeneric.sigAt
         (Protocol.protocolData W.CS P N1 k) q.val *
         ((AffineCore.Skeleton.StageAux.BlendRates.oldTiltSumB cB
           (Protocol.protocolData W.CS P N1 k) (j + 1) q +
           ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
             Skeleton.StageAux.BoxesGeneric.tiltScaleAt
             (Protocol.protocolData W.CS P N1 k) (j + 1))) +
         AffineCore.Skeleton.StageAux.BlendRates.oldTiltSumB cB
         (Protocol.protocolData W.CS P N1 k) (j + 1) q) else 0)) +
        (∑ q : Fin ((j + 1) + 1),
          (if q < Skeleton.StageAux.BoxesGeneric.prevIdx (j +
            1) then
        Skeleton.StageAux.BlendRates.omOldAbsB cB * Skeleton.StageAux.BoxesGeneric.sigAt
         (Protocol.protocolData W.CS P N1 k) q.val *
         (AffineCore.Skeleton.StageAux.BlendRates.oldTiltSumB cB (Protocol.protocolData W.CS P N1 k)
           (j + 1) q + ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
             Skeleton.StageAux.BoxesGeneric.tiltScaleAt
             (Protocol.protocolData W.CS P N1 k) (j + 1))) else 0)) *
        ((cB.phiPrevA * Skeleton.StageAux.BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) (j + 1) +
          ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
            Skeleton.StageAux.BoxesGeneric.tiltScaleAt
            (Protocol.protocolData W.CS P N1 k) (j + 1))) /
        Real.cos (cB.phiPrevA * Skeleton.StageAux.BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) (j + 1) +
          ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
            Skeleton.StageAux.BoxesGeneric.tiltScaleAt
            (Protocol.protocolData W.CS P N1 k) (j + 1))))) *
        (1 / (Skeleton.StageAux.BoxesGeneric.setupAt
          (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam) * Real.exp 1 ≤
        cB.phiPrevR * Skeleton.StageAux.BoxesGeneric.tiltScaleAt
        (Protocol.protocolData W.CS P N1 k) (j + 1) ∧
      cB.phiPrevA * Skeleton.StageAux.BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k)
        (j + 1) + ((max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
          Skeleton.StageAux.BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) <
        Real.pi / 2) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 0 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨0, hn⟩).lo' ≤
        ((blendList cB pd (j + 1)).get ⟨0, hn⟩).f (x t) ∧
        ((blendList cB pd (j + 1)).get ⟨0, hn⟩).f (x t) ≤
          ((blendList cB pd (j + 1)).get ⟨0, hn⟩).hi' := by
  intro pd Sset hn hG _hGsol _hhit cc hcc x hx hx0 hA t ht
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  dsimp only [LeafData.S] at hGam
  have hth : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthd : 0 ≤ pd.th.detLo := hst.thNonneg.det
  set ta : ℝ := Sset.ta pd.pr pd.th
  have hta0 : ta ∈ Icc ta cc := ⟨le_rfl, hcc.1⟩
  have hσ' : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦
    (hsig i (show i + 1 ≤ j + 1 by omega)).le
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, hφ0, -, hvth, -⟩ := hrec
  change cG.box.vthTopLoR * tiltScaleAt pd (j + 1) ≤
      varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ∧
    varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ≤
      cG.box.vthTopHiR * tiltScaleAt pd (j + 1) at hvth
  set V := (max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
      tiltScaleAt pd (j + 1) with hVdef
  have hs0 : 0 ≤ tiltScaleAt pd (j + 1) := (hst.boxFacts.scales.tilt (j + 1) le_rfl).le
  have hVcap : ∀ s ∈ Icc ta cc, |varthetaIdx Sset.P (x s) (Fin.last (j + 1))| ≤ V := by
    intro s hs
    refine Leaves.BlendTopLogLengthDriftLowerStatement.abs_vartheta_le
        hvth ?_ (hA s hs)
    rw [hVdef, abs_mul, abs_mul, abs_of_nonneg hs0, ← max_mul_of_nonneg _ _ hs0]
    linarith
  have h0 : tiltIdx Sset.P (x ta) (prevIdx (j + 1)) = 0 := by
    have hR : cG.box.phiPrevR = 0 := hst.hcG.phiPrevR_zero
    change -(cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)).varpi) ≤
        tiltIdx Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) ∧
      tiltIdx Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) ≤
        cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)).varpi at hφ0
    rw [← hx0, hR, zero_mul, neg_zero] at hφ0
    exact le_antisymm hφ0.2 hφ0.1
  have hxF : ODE.SolvesOn ((setupAt pd (j + 1)).preField pd.pr pd.th) ((setupAt pd (j + 1)).U pd.th)
      ta cc x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0' : ∀ kk : Fin (j + 1 + 1), 0 < Readings.zeta (setupAt pd (j + 1)).P (x ta) kk 1 := by
    intro kk; rw [hx0]
    exact
      Leaves.BlendTopRelTiltUpperStatement.zeta2_pos_of_growthRecovered
        (hG ta hta_mem) kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd
    hxF hA hch0'
  set α := cB.omPrevA * sigAt pd (j + 1 - 1) * V /
        Real.cos (cB.phiPrevA * tiltScaleAt pd (j + 1) + V) +
      rhoPrevRateB cB pd (j + 1) / Real.cos (cB.phiPrevA * tiltScaleAt pd (j + 1)) with hαdef
  set f₀ := V * ∑ q : Fin (j + 1 + 1), (if q < prevIdx (j + 1) then omOldAbsB cB * sigAt pd q.val *
          ((BlendRates.oldTiltSumB cB pd (j + 1) q + V) +
            BlendRates.oldTiltSumB cB pd (j + 1) q) else 0) +
      (∑ q : Fin (j + 1 + 1), (if q < prevIdx (j + 1) then omOldAbsB cB * sigAt pd q.val *
          (BlendRates.oldTiltSumB cB pd (j + 1) q + V) else 0)) *
        ((cB.phiPrevA * tiltScaleAt pd (j + 1) + V) /
          Real.cos (cB.phiPrevA * tiltScaleAt pd (j + 1) + V)) with hf₀def
  have hrate : ∀ s ∈ Ioo ta cc,
      |-(StageField.control pd.pr Sset.P Sset.clock (Sset.frozenWith pd.pr pd.th 0 0 0) s (x s)) -
        Readings.SigmaIdx pd.pr.eta Sset.P s (x s) (prevIdx (j + 1))| ≤
        α * |tiltIdx Sset.P (x s) (prevIdx (j + 1))| + f₀ := fun s hs ↦
    BlendTiltPrevRate.rate_le (W := W) (N1 := N1) (k := k) hst.hP cB (j + 1) (by omega) hcb hσ' s
      (hA s (Ioo_subset_Icc_self hs)) (hVcap s (Ioo_subset_Icc_self hs)) hbud.2.2
        (hcharts s (Ioo_subset_Icc_self hs))
  have hΩ0 : 0 ≤ cB.omPrevA * sigAt pd (j + 1 - 1) := by
    have hb := bound_of_inAssumed_blend (hA ta hta0) (spec_OmegaPrevB_mem cB pd (j + 1))
    simp only [specOmegaPrevB] at hb
    linarith [hb.1, hb.2]
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hVcap ta hta0)
  have hΦP0 : 0 ≤ cB.phiPrevA * tiltScaleAt pd (j + 1) := by
    have hb := bound_of_inAssumed_blend (hA ta hta0) (spec_phiPrevB_mem cB pd (j + 1))
    simp only [specPhiPrevB] at hb
    linarith [hb.1, hb.2]
  have hΦT0 : 0 ≤ cB.phiPrevA * tiltScaleAt pd (j + 1) + V := add_nonneg hΦP0 hV0
  have hcT : 0 < Real.cos (cB.phiPrevA * tiltScaleAt pd (j + 1) + V) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hbud.2.2⟩
  have hcP : 0 < Real.cos (cB.phiPrevA * tiltScaleAt pd (j + 1)) := by
    have h := hcb.tilt_lt (prevIdx (j + 1)) le_rfl
    have h0 : BlendRates.oldTiltSumB cB pd (j + 1) (prevIdx (j + 1)) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  have hR0 : 0 ≤ rhoPrevRateB cB pd (j + 1) := rhoPrevRateB_nonneg cB pd (j + 1) hσ'
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    exact add_nonneg (div_nonneg (mul_nonneg hΩ0 hV0) hcT.le) (div_nonneg hR0 hcP.le)
  have hT0 : ∀ q : Fin (j + 1 + 1), q < prevIdx (j + 1) →
      0 ≤ BlendRates.oldTiltSumB cB pd (j + 1) q :=
    fun q hq ↦ (abs_nonneg _).trans
      (BlendTiltPrevRate.thetaIdx_prev_le hcb.vthOldLo_nonneg hcb.scale_nonneg
        (hA ta hta0) q hq.le).2
  have hsum1 : 0 ≤ ∑ q : Fin (j + 1 + 1),
      (if q < prevIdx (j + 1) then omOldAbsB cB * sigAt pd q.val *
      ((BlendRates.oldTiltSumB cB pd (j + 1) q + V) + BlendRates.oldTiltSumB cB pd (j + 1) q) else
        0) :=
    sum_older_nonneg cB pd j hσ' _ fun q hq ↦ by linarith [hT0 q hq]
  have hsum2 : 0 ≤ ∑ q : Fin (j + 1 + 1),
      (if q < prevIdx (j + 1) then omOldAbsB cB * sigAt pd q.val *
      (BlendRates.oldTiltSumB cB pd (j + 1) q + V) else 0) :=
    sum_older_nonneg cB pd j hσ' _ fun q hq ↦ by linarith [hT0 q hq]
  have hf0 : 0 ≤ f₀ := by
    rw [hf₀def]
    exact add_nonneg (mul_nonneg hV0 hsum1) (mul_nonneg hsum2 (div_nonneg hΦT0 hcT.le))
  have hlen : cc - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith
  have hbud' : α * (1 / Sset.inp.Gam) ≤ 1 ∧
      f₀ * (1 / Sset.inp.Gam) * Real.exp 1 ≤ cB.phiPrevR * tiltScaleAt pd (j + 1) :=
        ⟨hbud.1, hbud.2.1⟩
  have hαℓ : α * (cc - ta) ≤ 1 := (mul_le_mul_of_nonneg_left hlen hα0).trans hbud'.1
  have hbudget : f₀ * (cc - ta) * Real.exp 1 ≤ cB.phiPrevR * tiltScaleAt pd (j + 1) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlen hf0) (Real.exp_pos _).le).trans hbud'.2
  have hres := RecoverBLeaves.phiPrev_recover cB pd (j + 1) (by omega) hth hx h0 hα0 hf0 hrate
      hαℓ hbudget t ht
  exact hres

end BlendPrevTiltUpperStatement

open Leaves.BlendPrevTiltUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the tilt of the previous layer stays at or below the upper edge of its recovered band
`±phiPrevR s`. -/
theorem BlendPrevTiltUpperStatement.proof : BlendPrevTiltUpperStatement := by
  intro d hst
  have hcb := Skeleton.StageAux.ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst
  have hbud :=
    And.intro hst.initBS.b1_phiPrev_alpha
        (And.intro hst.initBS.b1_phiPrev_f0 hst.initBS.b1_phiPrev_cone)
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (phiPrevB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hcb hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves

end
