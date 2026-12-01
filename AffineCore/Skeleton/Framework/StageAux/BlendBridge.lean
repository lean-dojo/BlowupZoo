/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
# Step B for the layer below, from the recovered blend boxes

We read the recovered blend boxes of stage `j` on the family readout and prove two clauses of step B
of Lemma S for every member of the landing family: `BlendLayerBelow`, which keeps the polar angle
and the vorticity of the layer below the newest within `kBlendPrev εs` of flat, and `BlendDrift`,
which bounds the drift of the length and the tilt of the newest covector over the blend.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BlendBridge

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- If the pre-steer stays in the recovered blend boxes on `[ta, t1]` and the family member agrees
with the pre-steer on `[tin, t1]`, then on the blend the readout angle of the layer below is at most
`phiPrevR s_j` and its vorticity at most `omPrevR σ_{j-1}` in size. -/
theorem prev_bounds_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cB : BlendBoxConsts) (j : ℕ) (l : ℝ)
    (hpre : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (blendBoxes cB (Protocol.protocolData W.CS P N1 k) j).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).preSteer
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) j).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) j).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (hta : (setupAt (Protocol.protocolData W.CS P N1 k) j).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (ht1 : (setupAt (Protocol.protocolData W.CS P N1 k) j).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) j) :
    ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      |(Protocol.familyReadout W P N1 k (j + 1) l).phi ((prevIdx j).val + 1) t| ≤
          cB.phiPrevR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ∧
        |(Protocol.familyReadout W P N1 k (j + 1) l).Omega ((prevIdx j).val + 1) t| ≤
          cB.omPrevR * sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) := by
  set pd := Protocol.protocolData W.CS P N1 k
  intro t ht
  have hw : Readout.tIn pd j ≤ t ∧ t ≤ Readout.tB pd j := ⟨hta.trans ht.1, ht.2.trans ht1⟩
  have hstate : (setupAt pd j).family pd.pr pd.th l t = (setupAt pd j).preSteer pd.pr pd.th t :=
    hfam ⟨hta.trans ht.1, ht.2⟩
  have hR := hpre t ht
  rw [← hstate] at hR
  have hR' := (Boxes.ofList_inRecovered _ _ _).1 hR
  have h0 := hR'.2 _ (spec_phiPrevB_mem cB pd j)
  have h3 := hR'.2 _ (spec_OmegaPrevB_mem cB pd j)
  simp only [specPhiPrevB, specOmegaPrevB] at h0 h3
  rw [Bridge.familyReadout_phi_eq W P N1 k l hw, Bridge.familyReadout_Omega_eq W P N1 k l hw]
  change |tiltIdx (setupAt pd j).P ((setupAt pd j).family pd.pr pd.th l t) (prevIdx j)| ≤ _ ∧
    |((setupAt pd j).family pd.pr pd.th l t).Omega (prevIdx j)| ≤ _
  refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩
  · exact ⟨by linarith [h0.1], h0.2⟩
  · exact ⟨by linarith [h3.1], h3.2⟩

/-- Step B for the layer below, `BlendLayerBelow`, at every kick in `[0, lamMax]`: in standing, with
the pre-steer in the recovered blend boxes on `[ta, t1]` and the family equal to the pre-steer up to
`t1`. -/
theorem blendPrev_of_recovered (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hfam : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)
        (Icc (setupAt d.pd d.j).tin ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hta : (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (ht1 : (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j)
    (hexact2 : d.j + 1 = 2 → ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).phi (d.j + 1 - 1) t = 0 ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1 - 1) t = 0) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      AffineCore.StageAnalysis.BlendLayerBelow d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  intro l hl t' hm _ _ _ _ ht1' _ t ht
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have eA : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) =
      (setupAt d.pd d.j).ta d.pd.pr d.pd.th :=
    Bridge.readout_tA_succ d.W d.P d.N1 d.k d.j
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) =
      (setupAt d.pd d.j).t1 d.pd.pr d.pd.th := Bridge.readout_tOne_succ d.W d.P d.N1 d.k d.j
  have htw : t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th) := by
    refine ⟨?_, ?_⟩
    · have := ht.1; rw [← eA]; exact this
    · have := ht.2.trans ht1'; rw [← e1]; exact this
  have hb := prev_bounds_of_recovered d.W d.P d.N1 d.k d.cB d.j l hpre (hfam l hl) hta ht1 t htw
  have hidx : (prevIdx d.j).val + 1 = d.j + 1 - 1 := by
    simp [prevIdx]; omega
  rw [hidx] at hb
  have hφR : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [hst.hcBeq]; rfl
  have hΩR : d.cB.omPrevR = d.L.kBlendPrev * d.epsS := by rw [hst.hcBeq]; rfl
  have hdom : Real.exp 1 * d.L.kF * d.epsS ≤ d.L.kBlendPrev * d.epsS := by
    have := hst.hDom.kBlendPrev_dom
    have hF : 0 ≤ Real.exp 1 * d.L.kF := mul_nonneg (Real.exp_pos 1).le hst.hL.kF_pos.le
    nlinarith
  have es : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sTilt d.P d.N1 d.k (d.j + 1) =
      tiltScaleAt d.pd d.j := ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j
  have eσ : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sigma (d.j + 1 - 1) =
      sigAt d.pd (d.j - 1) := by
    obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
    rw [hj', show j' + 1 + 1 - 1 = j' + 1 from rfl, show j' + 1 - 1 = j' from rfl]
    exact Bridge.readout_sigma_succ d.W d.P d.N1 d.k j'
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  refine ⟨?_, ?_, fun h2 ↦ hexact2 h2 l hl t ⟨ht.1, ht.2.trans ht1'⟩⟩
  · rw [es]
    calc |_| ≤ d.cB.phiPrevR * tiltScaleAt d.pd d.j := hb.1
      _ = Real.exp 1 * d.L.kF * d.epsS * tiltScaleAt d.pd d.j := by rw [hφR]
      _ ≤ d.L.kBlendPrev * d.epsS * tiltScaleAt d.pd d.j := mul_le_mul_of_nonneg_right hdom hs0
  · rw [eσ, ← hΩR]; exact hb.2

/-- Step B for the drift, `BlendDrift`, at every kick in `[0, lamMax]`, under the same
hypotheses. -/
theorem blendDrift_of_recovered (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hfam : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)
        (Icc (setupAt d.pd d.j).tin ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hfamG : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      (setupAt d.pd d.j).family d.pd.pr d.pd.th l ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
        blendStart d.pd d.j)
    (hta : (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (hta1 : (setupAt d.pd d.j).ta d.pd.pr d.pd.th ≤ (setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
    (ht1 : (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      AffineCore.StageAnalysis.BlendDrift d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  intro l hl t' hm _ _ _ _ ht1' _ t ht
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  set pd := d.pd
  have eA : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) = (setupAt pd d.j).ta pd.pr pd.th :=
    Bridge.readout_tA_succ d.W d.P d.N1 d.k d.j
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) = (setupAt pd d.j).t1 pd.pr pd.th :=
    Bridge.readout_tOne_succ d.W d.P d.N1 d.k d.j
  have hta' : t ∈ Icc ((setupAt pd d.j).ta pd.pr pd.th) ((setupAt pd d.j).t1 pd.pr pd.th) := by
    refine ⟨?_, ?_⟩
    · have := ht.1; rw [← eA]; exact this
    · have := ht.2.trans ht1'; rw [← e1]; exact this
  have hwt : Readout.tIn pd d.j ≤ t ∧ t ≤ Readout.tB pd d.j := ⟨hta.trans hta'.1, hta'.2.trans ht1⟩
  have hwa : Readout.tIn pd d.j ≤ (setupAt pd d.j).ta pd.pr pd.th ∧
      (setupAt pd d.j).ta pd.pr pd.th ≤ Readout.tB pd d.j :=
    ⟨hta, hta1.trans ht1⟩
  have hR := hpre t hta'
  rw [← hfam l hl ⟨hta.trans hta'.1, hta'.2⟩] at hR
  have hR' := (Boxes.ofList_inRecovered _ _ _).1 hR
  have h1 := hR'.2 _ (spec_phiTopB_mem d.cB pd d.j)
  have h2 := hR'.2 _ (spec_varthetaTopB_mem d.cB pd d.j)
  have h4 := hR'.2 _ (spec_rhoDriftTopB_mem d.cB pd d.j)
  simp only [specPhiTopB, specVarthetaTopB, specRhoDriftTopB] at h1 h2 h4
  rw [← hfamG l hl] at h2 h4
  have eφlo : d.cB.phiTopLoR = 1 - d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have eφhi : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have eϑ : d.cB.vthTopDriftR = d.L.blendInnerDrift d.W * d.epsS := by rw [hst.hcBeq]; rfl
  have eρ : d.cB.rhoTopDriftR = d.L.blendInnerDrift d.W * d.epsS := by rw [hst.hcBeq]; rfl
  have hinner : d.L.blendInnerDrift d.W * d.epsS ≤ d.L.kBlendDrift * d.epsS := by
    refine mul_le_mul_of_nonneg_right ?_ hεs
    have hdom := hst.hDom.kBlendDrift_dom
    have h1 := hst.hL.kBlendPrev_pos
    have h2 := hst.hL.kGrowthDrift_pos
    change (d.L.kE23 + d.L.kE1) + (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev ≤
        d.L.kBlendDrift
    nlinarith
  have es : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sTilt d.P d.N1 d.k (d.j + 1) =
      tiltScaleAt pd d.j := ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j
  have hlast : (Fin.last d.j).val + 1 = d.j + 1 := by simp
  have eρt : ∀ {s : ℝ}, Readout.tIn pd d.j ≤ s ∧ s ≤ Readout.tB pd d.j →
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).rho (d.j + 1) s =
        Readings.rho (setupAt pd d.j).P ((setupAt pd d.j).family pd.pr pd.th l s)
          (Fin.last d.j) := by
    intro s hs
    have hz := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k l hs (Fin.last d.j)
    simp only [Fin.val_last] at hz
    change Real.log ‖_‖ = Real.log ‖_‖
    rw [hz]
    rfl
  have eϑt : ∀ {s : ℝ}, Readout.tIn pd d.j ≤ s ∧ s ≤ Readout.tB pd d.j →
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).vartheta (d.j + 1) s =
        varthetaIdx (setupAt pd d.j).P ((setupAt pd d.j).family pd.pr pd.th l s)
          (Fin.last d.j) := by
    intro s hs
    have hne : (Fin.last d.j).val ≠ 0 := by simp; omega
    have hφ1 := Bridge.familyReadout_phi_eq d.W d.P d.N1 d.k l hs (Fin.last d.j)
    have hφ0 := Bridge.familyReadout_phi_eq d.W d.P d.N1 d.k l hs ⟨d.j - 1, by omega⟩
    simp only [Fin.val_last] at hφ1
    rw [show d.j - 1 + 1 = d.j by omega] at hφ0
    unfold varthetaIdx
    rw [dite_eq_right hne]
    change (if d.j + 1 = 0 then _ else _) - (if d.j + 1 - 1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show d.j + 1 - 1 = d.j from rfl, hφ1, hφ0]
    simp only [Fin.val_last]
    rfl
  have eφt : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).phi (d.j + 1) t =
      tiltIdx (setupAt pd d.j).P ((setupAt pd d.j).family pd.pr pd.th l t) (Fin.last d.j) := by
    have hφ1 := Bridge.familyReadout_phi_eq d.W d.P d.N1 d.k l hwt (Fin.last d.j)
    simp only [Fin.val_last] at hφ1
    rw [hφ1]
    rfl
  have eA' : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).tA (d.j + 1) =
      (setupAt pd d.j).ta pd.pr pd.th :=
    eA
  refine ⟨?_, ?_, ?_⟩
  · rw [eρt hwt, eA', eρt hwa, abs_le]
    constructor <;> linarith [h4.1, h4.2]
  · rw [eϑt hwt, eA', eϑt hwa, es, abs_le]
    have hsc :
        d.cB.vthTopDriftR * tiltScaleAt pd d.j ≤ d.L.kBlendDrift * d.epsS * tiltScaleAt pd d.j := by
      rw [eϑ]; exact mul_le_mul_of_nonneg_right hinner (hst.boxFacts.scales.tilt d.j le_rfl).le
    constructor <;> linarith [h2.1, h2.2]
  · rw [es, eφt]
    change (1 - d.L.kBlendDrift * d.epsS) * tiltScaleAt pd d.j ≤ _ ∧
      _ ≤ (1 + d.L.kBlendDrift * d.epsS) * tiltScaleAt pd d.j
    rw [← eφlo, ← eφhi]
    exact h1

end AffineCore.Skeleton.StageAux.BlendBridge
