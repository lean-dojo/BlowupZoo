/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactOldLenOfLetters
import AffineCore.Skeleton.Framework.StageAux.SteerSlopeAlong
import AffineCore.Skeleton.Framework.StageAux.SteerPampDipSq
import AffineCore.Skeleton.Framework.StageAux.FramesResidual
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactFrameCapOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# Compact recovery of the steer boxes

We prove `LemSGenRecoverSCompactRec`, the stage-schema leaf that keeps every steer-phase solution of
a generic stage, for every kick `λ ∈ [0, λ_max]`, inside the compact set `steerC` of its boxes while
it stays in the assumed bands. The caps of the compact set are compared with the assumed bands
through the six letter gaps `LetterGapsSix` and the slope bound of the steer.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace LemSGenRecoverSCompactRec

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The linear sharp slope bound of the steer is nonnegative when the top tilt edge lies in
`[0, π/2]`. -/
private theorem slopeBound_nonneg (d : LeafData) (hst : GenStanding d)
    (hphi0 : 0 ≤ d.cB.phiTopHiR * tiltScaleAt d.pd d.j)
    (hphiHi : d.cB.phiTopHiR * tiltScaleAt d.pd d.j ≤ Real.pi / 2) :
    0 ≤ SteerSlopeAlong.slopeBoundSharpLin d := by
  obtain ⟨hΓ, hΛ, hlamMax, -, -, -, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  have hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := hst.growthFacts.nlay_pos
  have hu : 0 < ustarAt d.pd d.j := hst.boxFacts.scales.ustar_pos
  have hlenHiA : d.cS.lenHiA = 2 := by rw [hst.hcSeq]; rfl
  have hH2 : 0 ≤ d.P.H2 := by linarith [hst.hP.one_le_H2]
  have huOne : 0 ≤ SteerSlopeAlong.uOne d := by
    unfold SteerSlopeAlong.uOne; exact mul_nonneg (abs_nonneg _) hu.le
  have hbbar : 0 ≤ SteerSlopeAlong.bbar d := by
    unfold SteerSlopeAlong.bbar; rw [hlenHiA]
    exact mul_nonneg (mul_nonneg (mul_nonneg hN.le hlamMax.le) zero_le_two) hH2
  have hell : 0 ≤ SteerSlopeAlong.ell d := by
    unfold SteerSlopeAlong.ell; exact div_nonneg zero_le_one (mul_pos hΛ hΓ).le
  have hsin : 0 ≤ Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hphi0 (hphiHi.trans (by linarith [Real.pi_pos]))
  have hmid : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      (d.cS.lenHiA * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j)) *
      (1 / (Readout.stageSetup d.pd d.j).inp.Gam) := by positivity
  unfold SteerSlopeAlong.slopeBoundSharpLin
  exact add_nonneg (add_nonneg huOne hmid) (mul_nonneg zero_le_three (mul_nonneg hbbar hell))

/-- In standing the recovered top tilt edge of the blend, `phiTopHiR s`, lies in `[0, π/2]`. -/
private theorem phiTopHiR (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.phiTopHiR * tiltScaleAt d.pd d.j ∧
      d.cB.phiTopHiR * tiltScaleAt d.pd d.j ≤ Real.pi / 2 := by
  have hph : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have hεs := hst.hεs
  have hkb : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hεs).le
  have hkg : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hb := hst.hsmall.blend_chi1
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  obtain ⟨hs, -, -⟩ := RecoverSCompactBudgetOfLetters.tilt_scales_small d hst
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hπ := Real.pi_gt_three
  rw [hph]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 + d.L.kBlendDrift * d.epsS) * tiltScaleAt d.pd d.j ≤ 2 * tiltScaleAt d.pd d.j := by
    nlinarith
  have h2 : 2 * tiltScaleAt d.pd d.j ≤ d.epsS * d.P.sStar := by nlinarith
  have h3 : d.epsS * d.P.sStar ≤ 1 := by nlinarith [hst.hP.sStar_pos]
  linarith

/-- In standing `0 < abar` and `kDip · ell < π/2` for the steer slope data of `SteerSlopeAlong`. -/
private theorem dip (d : LeafData) (hst : GenStanding d) :
    0 < SteerSlopeAlong.abar d ∧ SteerSlopeAlong.kDip d * SteerSlopeAlong.ell d < Real.pi / 2 := by
  obtain ⟨hΓ, hΛ, hlamMax, -, -, -, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  obtain ⟨θ, c₀, hc₀, -, hθ, h1, h2, -⟩ := hst.steerPamp.s11_dip
  have hH2 : 0 < d.P.H2 := lt_of_lt_of_le one_pos hst.hP.one_le_H2
  have hlenHiA : d.cS.lenHiA = 2 := by rw [hst.hcSeq]; rfl
  have hNP : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.Nlay := by
    rw [← (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2]
    change (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P.Nlay ⟨d.j, by omega⟩ =
      (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Nlay
    rw [Skeleton.ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega),
      Skeleton.ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j]
  have hN : 0 < (Readout.stageSetup d.pd d.j).inp.Nlay := by
    rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hb : SteerSlopeAlong.bbar d =
      (Readout.stageSetup d.pd d.j).inp.Nlay *
        ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) := by
    unfold SteerSlopeAlong.bbar; rw [hNP]; ring
  have hb0 : 0 < SteerSlopeAlong.bbar d := by cas
  have h2' : SteerSlopeAlong.bbar d ≤ c₀ * (c₀ * SteerSlopeAlong.abar d) := by
    rw [hb]; exact h2
  have hA : 0 < SteerSlopeAlong.abar d := by
    by_contra hcon
    have : c₀ * (c₀ * SteerSlopeAlong.abar d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc₀.le (mul_nonpos_of_nonneg_of_nonpos hc₀.le (not_lt.1 hcon))
    linarith
  refine ⟨hA, ?_⟩
  have hk : SteerSlopeAlong.kDip d ≤ c₀ * SteerSlopeAlong.abar d := by
    unfold SteerSlopeAlong.kDip
    calc Real.sqrt (SteerSlopeAlong.abar d * SteerSlopeAlong.bbar d)
        ≤ Real.sqrt (SteerSlopeAlong.abar d * (c₀ * (c₀ * SteerSlopeAlong.abar d))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2' hA.le)
      _ = Real.sqrt ((c₀ * SteerSlopeAlong.abar d) ^ 2) := by congr 1; ring
      _ = c₀ * SteerSlopeAlong.abar d := Real.sqrt_sq (mul_pos hc₀ hA).le
  have hell : SteerSlopeAlong.ell d =
      1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) := rfl
  rw [hell]
  calc SteerSlopeAlong.kDip d *
        (1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam))
      ≤ c₀ * SteerSlopeAlong.abar d *
        (1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ θ := h1
    _ < Real.pi / 2 := hθ

/-- The inputs of a generic stage: `Γ = σ_{j-1} sin s`, `Λ = L` the log gain, `λ_max = c_Λ L sin s`,
and the frequency of the top layer is `N_{j+1}`. -/
private theorem inputs (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.Gam = sigAt d.pd (d.j - 1) * Real.sin (tiltScaleAt d.pd d.j) ∧
    (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) ∧
    (Readout.stageSetup d.pd d.j).inp.lamMax =
      d.P.cLam * logGain d.P d.N1 d.k (d.j + 1) * Real.sin (tiltScaleAt d.pd d.j) ∧
    (Readout.stageSetup d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) ∧
    (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.Nlay := by
  have hj := hst.one_le
  have hinp : (Readout.stageSetup d.pd d.j).inp =
      scheduleOf d.W.CS d.P d.N1 d.k (d.j + 1) (d.S.sigma (d.j - 1)) (d.S.sigma d.j) := by
    change Readout.inputs d.pd d.j = _
    unfold LeafData.pd LeafData.S
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
  have hσ : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    change Readout.sigma d.pd (d.j - 1) = _
    rw [GrowthFactsBRatesOfLetters.sigma_eq, show d.j - 1 + 1 = d.j by omega]
  have hs : tiltScaleAt d.pd d.j = (Readout.stageSetup d.pd d.j).inp.sAngle := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ, hs, hinp]; rfl
  · rw [hinp]; change steerRate d.P (d.j + 1) _ = _; unfold steerRate; rw [ite_eq_right (by omega)]
  · rw [hs, hinp]; change steerRange d.P (d.j + 1) _ _ _ =
        _; unfold steerRange; rw [ite_eq_right (by omega)]; rfl
  · rw [hinp]; rfl
  · rw [← (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2]
    change (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P.Nlay ⟨d.j, by omega⟩ =
      (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Nlay
    rw [Skeleton.ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega),
      Skeleton.ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j]

/-- `2 sin(φ s) ≤ φ π sin s` for `φ ≥ 0` and `0 < s ≤ π/2`. -/
private theorem sin_ratio {φ s : ℝ} (hφ : 0 ≤ φ) (hs0 : 0 < s)
    (hs : s ≤ Real.pi / 2) : Real.sin (φ * s) * 2 ≤ φ * Real.pi * Real.sin s := by
  have h1 : Real.sin (φ * s) ≤ φ * s := Real.sin_le (mul_nonneg hφ hs0.le)
  have h2 : 2 / Real.pi * s ≤ Real.sin s := Real.mul_le_sin hs0.le hs
  have hπ := Real.pi_pos
  have h3 : 2 * s ≤ Real.pi * Real.sin s := by
    have := mul_le_mul_of_nonneg_left h2 hπ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hπ.ne'] at this
  nlinarith

/-- The sharp slope bound times `σ_{j-1}` is at most `(2 + (5/2) lenHiA + 3 lenHiA c_Λ H₂) N`. -/
private theorem slope_scale (d : LeafData) (hst : GenStanding d)
    (hl0 : 0 ≤ d.cS.lenHiA) :
    SteerSlopeAlong.slopeBoundSharpLin d * sigAt d.pd (d.j - 1) ≤
      (2 + 5 / 2 * d.cS.lenHiA + 3 * d.cS.lenHiA * (d.P.cLam * d.P.H2)) *
        (Readout.stageSetup d.pd d.j).inp.Nlay := by
  obtain ⟨hGam, hLam, hlamMax, hNeq, hNP⟩ := inputs d hst
  obtain ⟨_, _, _, hsin, -, -, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  have hεs := hst.hεs
  set σ := sigAt d.pd (d.j - 1)
  set Nn := (Readout.stageSetup d.pd d.j).inp.Nlay
  set s := tiltScaleAt d.pd d.j
  set Lg := logGain d.P d.N1 d.k (d.j + 1)
  have hσpos : 0 < σ := hst.boxFacts.scales.sig (d.j - 1) (by have := hst.one_le; omega)
  have hN : 0 < Nn := by rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hsin' : 0 < Real.sin s := hsin
  have hs0 : 0 < s := hst.boxFacts.scales.tilt d.j le_rfl
  have hL0 : 0 < Lg := hst.sched.logGain_pos
  have hcLam : 0 < d.P.cLam := hst.hP.cLam_pos
  have hH2 : 1 ≤ d.P.H2 := hst.hP.one_le_H2
  obtain ⟨hss, -, -⟩ := RecoverSCompactBudgetOfLetters.tilt_scales_small d hst
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hπ := Real.pi_gt_three
  have hsπ : s ≤ Real.pi / 2 := by nlinarith [hst.hP.sStar_pos]
  have hrHi : d.cB.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hlc : d.L.kLogCoef * d.epsS ≤ 1 / 8 := by linarith [hst.hsmall.logCoef_eps]
  have hei : d.L.kEigen * d.epsS ≤ 1 / 4 := le_trans hst.hsmall.eigen_eps hε4
  have hlc0 : 0 ≤ d.L.kLogCoef * d.epsS := (mul_pos hst.hL.kLogCoef_pos hεs).le
  have hei0 : 0 ≤ d.L.kEigen * d.epsS := (mul_pos hst.hL.kEigen_pos hεs).le
  have hr0 : 0 ≤ d.cB.rHiR := by rw [hrHi]; positivity
  have hr : d.cB.rHiR ≤ 45 / 32 := by rw [hrHi]; nlinarith
  have hδ := hst.steerData.dev_le
  have hδ0 := hst.hdev
  have hus : ustarAt d.pd d.j ≤ (1 + d.dev / 4) * (Nn / σ) := by
    have h := hst.steerData.us0_hi
    rw [hNeq]
    exact h
  have hT1 : SteerSlopeAlong.uOne d * σ ≤ 2 * Nn := by
    unfold SteerSlopeAlong.uOne
    rw [abs_of_nonneg hr0]
    have h1 : d.cB.rHiR * ustarAt d.pd d.j ≤ (45 / 32) * ((1 + d.dev / 4) * (Nn / σ)) :=
      mul_le_mul hr hus hst.boxFacts.scales.ustar_pos.le (by norm_num)
    have h2 : (45 / 32) * ((1 + d.dev / 4) * (Nn / σ)) * σ = (45 / 32) * (1 + d.dev / 4) * Nn := by
      grind
    have h3 : (45 / 32) * (1 + d.dev / 4) * Nn ≤ 2 * Nn :=
      mul_le_mul_of_nonneg_right (by linarith) hN.le
    calc d.cB.rHiR * ustarAt d.pd d.j * σ ≤ (45 / 32) * ((1 + d.dev / 4) * (Nn / σ)) * σ :=
          mul_le_mul_of_nonneg_right h1 hσpos.le
      _ = (45 / 32) * (1 + d.dev / 4) * Nn := h2
      _ ≤ 2 * Nn := h3
  have hph : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have hkb : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hεs).le
  have hkg : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hφ0 : 0 ≤ d.cB.phiTopHiR := by rw [hph]; positivity
  have hφ : d.cB.phiTopHiR ≤ 3 / 2 := by rw [hph]; linarith [hst.hsmall.blend_chi1]
  have hlenHiA : d.cS.lenHiA = 2 := by rw [hst.hcSeq]; rfl
  have hratio := sin_ratio hφ0 hs0 hsπ
  have hlH0 : 0 ≤ d.cS.lenHiA := hl0
  set lH := d.cS.lenHiA
  have hT2 : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      (lH * Real.sin (d.cB.phiTopHiR * s)) * (1 / (Readout.stageSetup d.pd d.j).inp.Gam) * σ ≤
      (5 / 2 * lH) * Nn := by
    rw [hNP, hGam]
    have e : Nn * (lH * Real.sin (d.cB.phiTopHiR * s)) * (1 / (σ * Real.sin s)) * σ =
        lH / 2 * (Nn * (Real.sin (d.cB.phiTopHiR * s) * 2)) / Real.sin s := by grind
    rw [e, div_le_iff₀ hsin']
    have hlH2 : 0 ≤ lH / 2 := by linarith [hlH0]
    have h1 : lH / 2 * (Nn * (Real.sin (d.cB.phiTopHiR * s) * 2)) ≤
        lH / 2 * (Nn * (d.cB.phiTopHiR * Real.pi * Real.sin s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hN.le) hlH2
    have hπ' := Real.pi_lt_d2
    have h2 : d.cB.phiTopHiR * Real.pi ≤ 5 :=
      calc d.cB.phiTopHiR * Real.pi ≤
            3 / 2 * Real.pi := mul_le_mul_of_nonneg_right hφ Real.pi_pos.le
        _ ≤ 5 := by linarith
    have hNs : 0 ≤ Nn * Real.sin s := mul_nonneg hN.le hsin'.le
    have h3 : lH / 2 * (Nn * (d.cB.phiTopHiR * Real.pi * Real.sin s)) ≤
        5 / 2 * lH * Nn * Real.sin s :=
      calc lH / 2 * (Nn * (d.cB.phiTopHiR * Real.pi * Real.sin s))
          = (lH / 2 * (Nn * Real.sin s)) * (d.cB.phiTopHiR * Real.pi) := by ring
        _ ≤ (lH / 2 * (Nn * Real.sin s)) * 5 :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hlH2 hNs)
        _ = 5 / 2 * lH * Nn * Real.sin s := by ring
    linarith
  have hT3 : 3 * (SteerSlopeAlong.bbar d * SteerSlopeAlong.ell d) * σ =
      3 * lH * (d.P.cLam * d.P.H2) * Nn := by
    unfold SteerSlopeAlong.bbar SteerSlopeAlong.ell
    rw [hNP, hlamMax, hLam, hGam]
    have hσne : σ ≠ 0 := hσpos.ne'
    have hsne : Real.sin s ≠ 0 := hsin'.ne'
    have hLne : Lg ≠ 0 := hL0.ne'
    field_simp
    ring
  unfold SteerSlopeAlong.slopeBoundSharpLin
  have e : (SteerSlopeAlong.uOne d + (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
        (lH * Real.sin (d.cB.phiTopHiR * s)) * (1 / (Readout.stageSetup d.pd d.j).inp.Gam) +
        3 * (SteerSlopeAlong.bbar d * SteerSlopeAlong.ell d)) * σ =
      SteerSlopeAlong.uOne d * σ + (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
        (lH * Real.sin (d.cB.phiTopHiR * s)) * (1 / (Readout.stageSetup d.pd d.j).inp.Gam) * σ +
        3 * (SteerSlopeAlong.bbar d * SteerSlopeAlong.ell d) * σ := by ring
  rw [e, hT3]
  linarith

/-- Six gaps between the compact set of the steer boxes and the assumed bands: the vertical floor
and the length window of the top covector, and the length window and vertical floor of the previous
covector after its carried drift. -/
structure LetterGapsSix (d : LeafData) : Prop where
  /-- The vertical floor `z2Lo` is below `lenLoA cos` of the largest assumed top tilt. -/
  z2Top : d.cS.conf.z2Lo ≤ d.cS.lenLoA *
      Real.cos (d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j)
  /-- The length floor of the compact set is below the assumed top length floor. -/
  lenTop_lo : d.cS.conf.lenLo ≤ d.cS.lenLoA
  /-- The assumed top length ceiling is below the length ceiling of the compact set. -/
  lenTop_hi : d.cS.lenHiA ≤ d.cS.conf.lenHi
  /-- The length floor of the compact set is below `lenLo e^{-rhoDriftPrevA}`. -/
  lenPrev_lo : d.cS.conf.lenLo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA)
  /-- `lenHi e^{rhoDriftPrevA}` is below the length ceiling of the compact set. -/
  lenPrev_hi : d.C.lenHi * Real.exp d.cS.carried.rhoDriftPrevA ≤ d.cS.conf.lenHi
  /-- The vertical floor is below the previous covector's length floor times `cos` of its largest
  tilt. -/
  z2Prev : d.cS.conf.z2Lo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA) *
      Real.cos (d.cS.phiPrevA * varpiAt d.pd d.j)

/-- The sharp slope bound times the largest top amplitude is below the vorticity cap
`omTopK N target / σ_{j-1}`. -/
private theorem omTop (d : LeafData) (hst : GenStanding d)
    (hl0 : 0 ≤ d.cS.lenHiA)
    (homTopK : (2 + 5 / 2 * d.cS.lenHiA + 3 * d.cS.lenHiA * (d.P.cLam * d.P.H2)) * d.cS.pTopHiA ≤
      d.cS.conf.omTopK) :
    SteerSlopeAlong.slopeBoundSharpLin d *
        (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) ≤
      d.cS.conf.omTopK * (Readout.stageSetup d.pd d.j).inp.Nlay *
        (Readout.stageSetup d.pd d.j).inp.target / sigAt d.pd (d.j - 1) := by
  have hsc := slope_scale d hst hl0
  have hσ : 0 < sigAt d.pd (d.j - 1) :=
    hst.boxFacts.scales.sig (d.j - 1) (by have := hst.one_le; omega)
  have htar : 0 < (Readout.stageSetup d.pd d.j).inp.target := hst.initBS.b_target_pos
  have hp0 : 0 ≤ d.cS.pTopHiA := by
    rw [hst.hcSeq]; change 0 ≤ Real.exp (d.W.GallHi + steerPTopExp d.W) + 1; positivity
  have hN : 0 ≤ (Readout.stageSetup d.pd d.j).inp.Nlay := by
    rw [← (inputs d hst).2.2.2.2]; exact hst.growthFacts.nlay_pos.le
  rw [le_div_iff₀ hσ]
  have h1 : SteerSlopeAlong.slopeBoundSharpLin d *
      (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) *
      sigAt d.pd (d.j - 1) =
      (SteerSlopeAlong.slopeBoundSharpLin d * sigAt d.pd (d.j - 1)) *
        (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) := by ring
  rw [h1]
  calc (SteerSlopeAlong.slopeBoundSharpLin d * sigAt d.pd (d.j - 1)) *
        (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target)
      ≤ ((2 + 5 / 2 * d.cS.lenHiA + 3 * d.cS.lenHiA * (d.P.cLam * d.P.H2)) *
        (Readout.stageSetup d.pd d.j).inp.Nlay) *
        (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) :=
        mul_le_mul_of_nonneg_right hsc (mul_nonneg hp0 htar.le)
    _ = ((2 + 5 / 2 * d.cS.lenHiA + 3 * d.cS.lenHiA * (d.P.cLam * d.P.H2)) * d.cS.pTopHiA) *
        ((Readout.stageSetup d.pd d.j).inp.Nlay * (Readout.stageSetup d.pd d.j).inp.target) := by
          ring
    _ ≤ d.cS.conf.omTopK *
        ((Readout.stageSetup d.pd d.j).inp.Nlay * (Readout.stageSetup d.pd d.j).inp.target) :=
        mul_le_mul_of_nonneg_right homTopK (mul_nonneg hN htar.le)
    _ = d.cS.conf.omTopK * (Readout.stageSetup d.pd d.j).inp.Nlay *
        (Readout.stageSetup d.pd d.j).inp.target := by ring

/-- In standing the dip `kDip ℓ` is at most `1`. -/
private theorem dip_le_one (d : LeafData) (hst : GenStanding d) :
    SteerSlopeAlong.kDip d * SteerSlopeAlong.ell d ≤ 1 := by
  obtain ⟨-, -, -, -, hNP⟩ := inputs d hst
  obtain ⟨hΓ, hΛ, -, -, -, -, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi) := by
    rw [hst.hcSeq]
    exact hlet_steer_ofLetters hst.hW hst.hL hst.hDom hst.hε hε4 hst.hεs hst.hsmall
  have hsq := SteerPampDipSq.spf_dip_sq_le_of_standing d hst hlet
  have hprod : SteerSlopeAlong.abar d * SteerSlopeAlong.bbar d ≤
      ((4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam)) ^
        2 := by
    unfold SteerSlopeAlong.abar SteerSlopeAlong.bbar
    rw [hNP]
    calc SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
          ((Readout.stageSetup d.pd d.j).inp.Nlay * (Readout.stageSetup d.pd d.j).inp.lamMax *
            d.cS.lenHiA * d.P.H2)
        = SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
          ((Readout.stageSetup d.pd d.j).inp.Nlay *
            ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2)) := by ring
      _ ≤ (4 / 5) ^ 2 *
          ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) ^ 2 := hsq
      _ = ((4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam *
          (Readout.stageSetup d.pd d.j).inp.Gam)) ^ 2 := by ring
  have hk : SteerSlopeAlong.kDip d ≤
      (4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam *
        (Readout.stageSetup d.pd d.j).inp.Gam) := by
    unfold SteerSlopeAlong.kDip
    calc Real.sqrt (SteerSlopeAlong.abar d * SteerSlopeAlong.bbar d)
        ≤ Real.sqrt (((4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam *
            (Readout.stageSetup d.pd d.j).inp.Gam)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam *
          (Readout.stageSetup d.pd d.j).inp.Gam) :=
          Real.sqrt_sq (by positivity)
  have hell : SteerSlopeAlong.ell d =
      1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) := rfl
  rw [hell]
  calc SteerSlopeAlong.kDip d *
        (1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam))
      ≤ (4 / 5) * ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) *
        (1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 4 / 5 := by field_simp
    _ ≤ 1 := by norm_num

/-- In standing the cap constant `omTopK` covers `(2 + (5/2) lenHiA + 3 lenHiA c_Λ H₂) pTopHiA`. -/
private theorem omTopK (d : LeafData) (hst : GenStanding d) :
    (2 + 5 / 2 * d.cS.lenHiA + 3 * d.cS.lenHiA * (d.P.cLam * d.P.H2)) * d.cS.pTopHiA ≤
      d.cS.conf.omTopK := by
  have hCphi := hst.hPW.Cphi_gt
  have hcl : 0 ≤ d.P.cLam * d.P.H2 :=
    mul_nonneg hst.hP.cLam_pos.le (zero_le_one.trans hst.hP.one_le_H2)
  rw [hst.hcSeq]
  change (2 + 5 / 2 * 2 + 3 * 2 * (d.P.cLam * d.P.H2)) *
      (Real.exp (d.W.GallHi + steerPTopExp d.W) + 1) ≤
    2 * (Real.exp (d.W.GallHi + steerPTopExp d.W) + 1) * (4 + 6 * d.W.Cphi)
  have hE : 0 ≤ Real.exp (d.W.GallHi + steerPTopExp d.W) + 1 := by positivity
  nlinarith

/-- In standing the six letter gaps hold. -/
private theorem gaps (d : LeafData) (hst : GenStanding d) :
    LetterGapsSix d := by
  have hεs := hst.hεs
  have hW := hst.hW
  have hsm := hst.hsmall
  have hlo : d.cS.conf.lenLo = 1 / 2 := by rw [hst.hcSeq]; rfl
  have hhi : d.cS.conf.lenHi = 2 := by rw [hst.hcSeq]; rfl
  have hz2 : d.cS.conf.z2Lo = 1 / 4 := by rw [hst.hcSeq]; rfl
  have hloA : d.cS.lenLoA = 1 / 2 := by rw [hst.hcSeq]; rfl
  have hhiA : d.cS.lenHiA = 2 := by rw [hst.hcSeq]; rfl
  have hφV : d.cS.phiTopVarpiA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hst.hcSeq]; rfl
  have hφS : d.cS.phiTopSA = 2 * d.W.Cvth := by rw [hst.hcSeq]; rfl
  have hφP : d.cS.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hst.hcSeq]; rfl
  have hClo : d.C.lenLo = 1 - d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
  have hChi : d.C.lenHi = 3 / 2 + d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
  have hρ : d.cS.carried.rhoDriftPrevA =
      2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have hρ' : 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) =
      2 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) * d.epsS := by ring
  obtain ⟨hs, -, -⟩ := RecoverSCompactBudgetOfLetters.tilt_scales_small d hst
  have hϖ := RecoverPsiGlue.cone_varpi d hst
  have hϖ0 : 0 ≤ varpiAt d.pd d.j := by
    change 0 ≤ varpiAt (protocolData d.W.CS d.P d.N1 d.k) d.j
    rw [RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hst.one_le]
    exact mul_nonneg hst.sched.logGain_pos.le (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hCphi : 0 ≤ d.W.Cphi := by
    have h := hst.hPW.Cphi_gt
    have : 0 ≤ d.P.cLam * d.P.H2 := mul_nonneg hst.hP.cLam_pos.le (by linarith [hst.hP.one_le_H2])
    linarith
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hss0 : 0 < d.P.sStar := hst.hP.sStar_pos
  have hbc := hsm.blend_cos
  have hπ := Real.pi_gt_three
  have htop := hsm.zeta2C_room_top_quarter
  have hA1 : 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j ≤ 2 * (d.epsS * d.P.sStar) := by nlinarith
  have hsmallε : 3 * (d.epsS * d.P.sStar) ≤ (2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS := by nlinarith
  have hcT1 : Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) ≤
      Real.cos (2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j +
        2 * d.W.Cvth * tiltScaleAt d.pd d.j) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcosPrev : Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) ≤
      Real.cos (2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d.W.Cvth) hs0])
  have hLprev := hsm.lenPrev_lo
  have hHprev := hsm.lenPrev_hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz2, hloA, hφV, hφS]; linarith
  · rw [hlo, hloA]
  · rw [hhi, hhiA]
  · rw [hlo, hClo, hρ, hρ']; exact hLprev
  · rw [hhi, hChi, hρ, hρ']; exact hHprev
  · rw [hz2, hClo, hρ, hρ', hφP]
    have hpos : 0 ≤ (1 - d.L.kZetaLen * d.epsS) *
        Real.exp (-(2 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) * d.epsS)) := by linarith
    have h2 : 1 / 2 * Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) ≤
        (1 - d.L.kZetaLen * d.epsS) *
          Real.exp (-(2 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) * d.epsS)) *
          Real.cos (2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j) := by
      have hc0 : 0 ≤ Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) := by linarith
      exact mul_le_mul hLprev hcosPrev hc0 hpos
    linarith

end LemSGenRecoverSCompactRec

open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric
  Leaves.LemSGenRecoverSCompactRec in
/-- At every generic stage, given recovered growth and blend runs, every steer-phase solution for
every kick in `[0, λ_max]` that stays in the assumed steer bands stays in the compact set of the
steer boxes. -/
theorem LemSGenRecoverSCompactRec.proof : LemSGenRecoverSCompactRec := by
  intro d hst
  unfold AtStage.RecoverSCompact
  intro pd Sset hG hgsol _ hpre hpsol hB l hl c hc x hx h0x hass
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have hR : GenSteerRun d l c x := ⟨hx, h0x, hass⟩
  have hdip := dip d hst
  have hphi := phiTopHiR d hst
  have hl0 : 0 ≤ d.cS.lenHiA := by
    have ht1 : Sset.t1 pd.pr pd.th ∈ Icc (Sset.t1 pd.pr pd.th) c := ⟨le_rfl, hc.1⟩
    have hA := hass _ ht1
    rw [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hst.one_le] at hA
    obtain ⟨hlo, hhi⟩ := RecoverSCompactItems.zetaTop_norm_mem hA
    exact le_trans hst.steerPamp.s11_lenLoA_pos.le (hlo.trans hhi)
  have hS0 := slopeBound_nonneg d hst hphi.1 hphi.2
  have hOB := RecoverSCompactOldLenOfLetters.oldLenBudget_of_standing d hst
  have hslope := SteerSlopeAlong.slope_top_along_steer_sharp_lin d hst hB hl hc hR hdip.1
    (dip_le_one d hst) hphi.2
  have hfr := FramesResidual.frames_residual_split_of d hst
    (fun i ↦ d.cS.conf.frameK / tiltScaleAt d.pd i) hOB
    (RecoverSCompactBudgetOfLetters.steerCompactBudgetOfStanding d hst
      (SteerSlopeAlong.slopeBoundSharpLin d)
      hS0 (RecoverSCompactOldLenOfLetters.scaleItems_of_standing d hst)
      { z2Top := (gaps d hst).z2Top
        omTop := omTop d hst hl0
            (omTopK d hst)
        lenTop_lo := (gaps d hst).lenTop_lo
        lenTop_hi := (gaps d hst).lenTop_hi
        lenPrev_lo := (gaps d hst).lenPrev_lo
        lenPrev_hi := (gaps d hst).lenPrev_hi
        z2Prev := (gaps d hst).z2Prev })
    hP hc hR hslope
    (fun i hi ↦ RecoverSCompactFrameCapOfLetters.prodBound_le_cap d hst _ hc i hi)
    (RecoverSCompactFrameCapOfLetters.topCellBound_le_cap d hst _ hc)
  exact RecoverSCompactGlue.steerCompact_of d hst
    (RecoverSCompactBudgetOfLetters.steerCompactBudgetOfStanding d hst
      (SteerSlopeAlong.slopeBoundSharpLin d)
      hS0 (RecoverSCompactOldLenOfLetters.scaleItems_of_standing d hst)
      { z2Top := (gaps d hst).z2Top
        omTop := omTop d hst hl0
            (omTopK d hst)
        lenTop_lo := (gaps d hst).lenTop_lo
        lenTop_hi := (gaps d hst).lenTop_hi
        lenPrev_lo := (gaps d hst).lenPrev_lo
        lenPrev_hi := (gaps d hst).lenPrev_hi
        z2Prev := (gaps d hst).z2Prev })
    hP hR
    { frame := fun t ht i ↦ (hfr t ht i).1
      slope := hslope
      oldLen := RecoverSCompactGlue.oldLen_of d hst hOB hP hc hR }

end AffineCore.Leaves
