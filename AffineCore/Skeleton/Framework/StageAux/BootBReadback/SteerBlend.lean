/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.LemmaS.Hypothesis
import AffineCore.Skeleton.Leaves.ConstsOfLetters
public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Steer and blend boxes of Lemma S read back into the bootstrap

The readout identities `familyReadout_tB_succ_eq`, `familyReadout_Aamp_eq` and
`familyReadout_vartheta_eq` match the times, clock sizes, amplitudes and relative tilts of
`Protocol.familyReadout` with those of the protocol and the family trajectory. The letter
arithmetic that follows shows that each recovered steer and blend edge lies inside the
corresponding edge of `BootBB1` or `BootBB2` (`steer_phiTop_le`, `steer_len_hi`, `blend_phiTop_hi`,
`blend_lenTop_two`). From these, `steer_boot` and `blend_boot` give `BootBB1` and `BootBB2` for the
readout on the steer and blend windows of stage `j + 1`. The last lemmas (`growth_phiPrev` to
`growth_chi`) do the same arithmetic for the newest two layers in the growth phase.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BootBReadback

section PU5
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The end time of readout stage `n + 1` of `familyReadout` is `tb` of protocol stage `n`. -/
theorem familyReadout_tB_succ_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).tB (n + 1) =
      (setupAt (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by rfl

/-- The start time of readout stage `n + 1` of `familyReadout` is the planting time of protocol
stage `n`. -/
theorem familyReadout_tIn_succ_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).tIn (n + 1) =
      (setupAt (Protocol.protocolData W.CS P N1 k) n).tin := by rfl

/-- The clock size of readout stage `n + 1` is `σ` of protocol stage `n`. -/
theorem familyReadout_sigma_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).sigma (n + 1) =
      sigAt (Protocol.protocolData W.CS P N1 k) n := by rfl

/-- The tilt of readout stage `n + 1` is the tilt scale of protocol stage `n`. -/
theorem familyReadout_sTilt_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).sTilt P N1 k (n + 1) =
      tiltScaleAt (Protocol.protocolData W.CS P N1 k) n := by
  change (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) = _
  rw [ReadoutDict.readout_sTilt_succ]
  rfl

/-- On the window of protocol stage `m`, the readout gradient size of layer `i + 1` equals `Aamp` of
layer `i` along the family trajectory with kick `l`. -/
theorem familyReadout_Aamp_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℝ) {m : ℕ} {t : ℝ}
    (hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) m) (i : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Aamp P N1 (i.val + 1) t =
      Readings.Aamp (setupAt (Protocol.protocolData W.CS P N1 k) m).P
        ((setupAt (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw i
  have hΘ := Bridge.familyReadout_Theta_eq W P N1 k l hw i
  have hN := ReadoutDict.stageOut_P_Nlay_eq' W P N1 k m i.val i.isLt
  unfold SkeletonReadout.Aamp Readings.Aamp SkeletonReadout.Pamp Readings.Pamp
  rw [ite_eq_right (Nat.succ_ne_zero _), hz, hΘ, ← hN]
  rfl

/-- The frozen tilts of `Frozen.ofStage` are the tilt scales of the protocol. -/
theorem frozen_s_eq (cap : BoxesGrowth.CapConsts) (pd : ProtocolData) (J : ℕ) (i : Fin (J + 1)) :
    (BoxesGrowth.Frozen.ofStage cap pd J).s i = tiltScaleAt pd i.val := by rfl

/-- The frozen clock sizes of `Frozen.ofStage` are the `σ` of the protocol. -/
theorem frozen_sig_eq (cap : BoxesGrowth.CapConsts) (pd : ProtocolData) (J : ℕ) (i : Fin (J + 1)) :
    (BoxesGrowth.Frozen.ofStage cap pd J).sig i = sigAt pd i.val := by rfl

/-- The frozen steering scale of `Frozen.ofStage` is `varpiAt`. -/
theorem frozen_varpi_eq (cap : BoxesGrowth.CapConsts) (pd : ProtocolData) (J : ℕ) :
    (BoxesGrowth.Frozen.ofStage cap pd J).varpi = varpiAt pd J := by rfl

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- On the window of protocol stage `m`, the readout relative tilt of layer `i + 1` equals
`varthetaIdx` of layer `i` along the family trajectory. -/
private theorem familyReadout_vartheta_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (l : ℝ) {m : ℕ} {t : ℝ}
    (hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) m) (i : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).vartheta (i.val + 1) t =
      varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) m).P
        ((setupAt (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  set pd := Protocol.protocolData W.CS P N1 k
  obtain ⟨iv, hi⟩ := i
  cases iv with
  | zero =>
    have hφ := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨0, hi⟩
    have hψ := Bridge.familyReadout_psi_eq W P N1 k l hw
    have eφ : (Protocol.familyReadout W P N1 k (m + 1) l).phi 1 t =
        tiltIdx (setupAt pd m).P ((setupAt pd m).family pd.pr pd.th l t) ⟨0, hi⟩ := hφ
    unfold varthetaIdx
    rw [dite_eq_left rfl, Bridge.vartheta_one, eφ, hψ, sub_neg_eq_add]
    rfl
  | succ n =>
    have hφ1 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n + 1, hi⟩
    have hφ0 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n, by omega⟩
    have e1 : (Protocol.familyReadout W P N1 k (m + 1) l).phi (n + 1 + 1) t =
        tiltIdx (setupAt pd m).P ((setupAt pd m).family pd.pr pd.th l t) ⟨n + 1, hi⟩ := hφ1
    have e0 : (Protocol.familyReadout W P N1 k (m + 1) l).phi (n + 1) t =
        tiltIdx (setupAt pd m).P ((setupAt pd m).family pd.pr pd.th l t) ⟨n, by omega⟩ := hφ0
    unfold varthetaIdx
    rw [dite_eq_right (Nat.succ_ne_zero n), Bridge.vartheta_succ_succ, e1, e0]
    rfl

open AffineCore.LemmaS

/-- The window letter `Cphi` is positive for a compatible admissible design. -/
theorem Cphi_pos {W : LemmaSWindows} {P : DesignParams} (hPW : P.Compatible W)
    (hP : P.Admissible) : 0 < W.Cphi :=
  lt_trans (mul_pos hP.cLam_pos (lt_of_lt_of_le one_pos hP.one_le_H2)) hPW.Cphi_gt

/-- The window letter `CWall` is positive for a compatible admissible design. -/
private theorem CWall_pos {W : LemmaSWindows} {P : DesignParams} (hPW : P.Compatible W)
    (hP : P.Admissible) : 0 < W.CWall := by
  have := hPW.CWall_gt
  have := hP.cLam_pos
  linarith

/-- Steer, previous tilt: `(Cphi + Cvth) ϖ` fits in the `BootBB1` bound `2 (Cphi + Cvth) ϖ`. -/
private theorem steer_phiPrev_le {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid)
    (hPW : P.Compatible W) (hP : P.Admissible) {ϖ : ℝ} (hϖ : 0 ≤ ϖ) :
    (W.Cphi + W.Cvth) * ϖ ≤ 2 * (W.Cphi + W.Cvth) * ϖ := by
  have h1 := Cphi_pos hPW hP
  have h2 := hW.Cvth_gt
  nlinarith

/-- Steer, top tilt: the recovered edge `cLam H2 (1 + kPhiSteer εs) ϖ` fits in the `BootBB1` bound
`2 (Cphi + Cvth) ϖ + 2 Cvth s`. -/
private theorem steer_phiTop_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hPW : P.Compatible W) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    {ϖ s : ℝ} (hϖ : 0 ≤ ϖ) (hs : 0 ≤ s) :
    P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * ϖ + 0 * s ≤
      2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s := by
  have h1 := Cphi_pos hPW hP
  have h2 := hW.Cvth_gt
  have h3 := hsmall.phi_window
  nlinarith

/-- Steer, relative tilt: the recovered lower edge `(2/3 - kVarthetaFloor εs) s` is nonnegative. -/
private theorem steer_vthTop_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hε8 : ε ≤ 1 / 8) (hεs : 0 ≤ εs) (hsmall : SmallEnough W L P ε εs) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (2 / 3 - L.kVarthetaFloor * εs) * s := by
  have h := hsmall.vartheta_eps
  have h1 : L.kVarthetaFloor * εs ≤ max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hεs
  exact mul_nonneg (by linarith) hs

/-- Steer, relative tilt: the recovered upper edge `(1 + kVarthetaHi εs) s` is at most
`2 Cvth s`. -/
private theorem steer_vthTop_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hε8 : ε ≤ 1 / 8) (hεs : 0 ≤ εs) (hsmall : SmallEnough W L P ε εs) {s : ℝ}
    (hs : 0 ≤ s) : (1 + L.kVarthetaHi * εs) * s ≤ 2 * W.Cvth * s := by
  have h := hsmall.vartheta_eps
  have h1 : L.kVarthetaHi * εs ≤ max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs
  have h2 := hW.Cvth_gt
  exact mul_le_mul_of_nonneg_right (by linarith) hs

/-- Steer, previous vorticity: the recovered lower edge `-kOmegaPrev εs σ` is at least `-2 ε σ`. -/
private theorem steer_omPrev_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hsmall : SmallEnough W L P ε εs) {σ : ℝ} (hσ : 0 ≤ σ) :
    -(2 * ε * σ) ≤ -(L.kOmegaPrev * εs) * σ := by
  have h := hsmall.omPrev_env
  nlinarith

/-- Steer, previous vorticity: the recovered upper edge `(1 + cLam + kOmegaPrev εs) σ` is at most
`2 CWall σ`. -/
private theorem steer_omPrev_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hPW : P.Compatible W) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs) {σ : ℝ}
    (hσ : 0 ≤ σ) : (1 + P.cLam + L.kOmegaPrev * εs) * σ ≤ 2 * W.CWall * σ := by
  have h := hsmall.omegaAll_window
  have h1 := CWall_pos hPW hP
  exact mul_le_mul_of_nonneg_right (by linarith) hσ

/-- Steer, top covector length: the recovered lower edge `1 - 3 kChi εs` is at least `1/2`. -/
private theorem steer_len_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hsmall : SmallEnough W L P ε εs) : 1 / 2 ≤ 1 - 3 * (L.kChi * εs) := by
  have h := hsmall.chi_16th
  linarith

/-- Steer, top covector length: the recovered upper edge `3/2 + 4 kChi εs` is at most `2`. -/
private theorem steer_len_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hsmall : SmallEnough W L P ε εs) : 3 / 2 + 4 * (L.kChi * εs) ≤ 2 := by
  have h := hsmall.chi_16th
  linarith

/-- Carried old vorticity: `cW σ` is above the `BootBB2` floor `cW σ / 2`. -/
private theorem carried_omOld_lo {W : LemmaSWindows} (hW : W.Valid) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 / 2 * W.cW * σ ≤ W.cW * σ := by
  have h := hW.cW_pos
  nlinarith

/-- Carried old relative tilt: `cvth s` is above the `BootBB2` floor `cvth s / 2`. -/
private theorem carried_vthOld_lo {W : LemmaSWindows} (hW : W.Valid) {s : ℝ} (hs : 0 ≤ s) :
    1 / 2 * W.cvth * s ≤ W.cvth * s := by
  have h := hW.cvth_pos
  nlinarith

/-- The blend tolerance `blendAPrevTol` of the previous gradient ratio is at most `ε`. -/
theorem blendAPrevTol_le {W : LemmaSWindows} {L : StageLetters} {ε εs : ℝ}
    (hL : L.Valid) (hεs : 0 ≤ εs) (hCT : 0 ≤ W.CT)
    (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    BoxesGeneric.blendAPrevTol W L εs ≤ ε := by
  unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
  have h0 : 0 ≤ L.kARate * W.CT * εs := mul_nonneg (mul_nonneg hL.kARate_pos.le hCT) hεs
  have h1 : (L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT)) * εs ≤ L.kEpsA * εs :=
    mul_le_mul_of_nonneg_right hLad hεs
  nlinarith [hEpsA.1]

/-- The steer tolerance `steerAPrevTol` of the previous gradient ratio is at most `2 ε`. -/
private theorem carried_aPrevSteer_le {W : LemmaSWindows} {L : StageLetters} {ε εs : ℝ}
    (hL : L.Valid) (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hεs : 0 ≤ εs)
    (hCT : 0 ≤ W.CT) (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    BoxesGeneric.steerAPrevTol W L εs ≤ 2 * ε := by
  have hxε := blendAPrevTol_le hL hεs hCT hEpsA hLad
  unfold BoxesGeneric.steerAPrevTol
  set x := BoxesGeneric.blendAPrevTol W L εs with hx
  set y := L.kARate * W.CT * εs
  have hx0 : 0 ≤ x := by
    rw [hx]; unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; have := hL.kARate_pos
    positivity
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg hL.kARate_pos.le hCT) hεs
  have h4 : |Real.exp y - 1 - y| ≤ y ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hy0]; linarith)
  have h5 : Real.exp y ≤ 1 + y + y ^ 2 := by linarith [(abs_le.1 h4).2]
  have h6 : Real.exp y ≤ 1 + 2 * y := by nlinarith
  calc (1 + x) * Real.exp y - 1 ≤ (1 + x) * (1 + 2 * y) - 1 := by nlinarith
    _ ≤ 2 * ε := by nlinarith

/-- Steer, previous covector length: its recovered floor
`(1 - kZetaLen εs) e^{-(kRhoIncr + 2 kRhoRate CT) εs}` is at least `1/2`. -/
private theorem steer_lenPrev_half {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hDom : L.Dominates W P) (hε8 : ε ≤ 1 / 8) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) :
    1 / 2 ≤ (1 - L.kZetaLen * εs) *
      Real.exp (-((L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs)) := by
  have h1 := hsmall.zetaLen_eps
  have h2 := hsmall.rhoIncr_eps
  have h3 := hDom.kRhoIncr_dom
  have h4 : (L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs ≤ 3 * ε := by nlinarith
  have h5 : 1 - 3 * ε ≤ Real.exp (-((L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs)) := by
    have := Real.add_one_le_exp (-((L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs))
    linarith
  have h6 : 0 ≤ 1 - L.kZetaLen * εs := by linarith
  calc (1 : ℝ) / 2 ≤ (1 - ε) * (1 - 3 * ε) := by nlinarith
    _ ≤ (1 - L.kZetaLen * εs) * (1 - 3 * ε) := by nlinarith
    _ ≤ (1 - L.kZetaLen * εs) * Real.exp (-((L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs)) :=
        mul_le_mul_of_nonneg_left h5 h6

open AffineCore.LemmaS AffineCore.Protocol AffineCore.Protocol.StageSetup
open AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The boot box readback at a time in the stage window, from bounds on the stage state there,
the carried slot bounds and the previous length at the stage start. -/
private theorem boot_of_stage_bounds (W : LemmaSWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ} (l t : ℝ) (hW : W.Valid) (pd : ProtocolData)
    (hpd : pd = Protocol.protocolData W.CS P N1 k) (c : CarriedConsts)
    (hc : c.vthOldLoR = W.cvth ∧ c.vthOldHiR = W.Cvth ∧ c.omOldLoR = W.cW ∧ c.omOldHiR = W.CW ∧
      c.aOldTolR = ε ∧ c.aPrevTolR ≤ 2 * ε)
    (hhalf : 1 / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-c.rhoDriftPrevR))
    (hw : Readout.tIn pd (j + 1) ≤ t ∧ t ≤ Readout.tB pd (j + 1))
    (hσ : ∀ i : ℕ, i ≤ j → 0 < sigAt pd i) (hsT : ∀ i : ℕ, i ≤ j + 1 → 0 < tiltScaleAt pd i)
    (hlen0 : 1 - L.kZetaLen * εs ≤
      ‖Readings.zeta (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0 (prevIdx (j + 1))‖)
    {x : StageState (j + 2)} (hx : (setupAt pd (j + 1)).family pd.pr pd.th l t = x)
    (hC : x ∈ confine (ConfineConsts.ofLetters W) pd (j + 1))
    (hφPrev : |tiltIdx (setupAt pd (j + 1)).P x (prevIdx (j + 1))| ≤
      2 * (W.Cphi + W.Cvth) * varpiAt pd (j + 1))
    (hφTop : |tiltIdx (setupAt pd (j + 1)).P x (Fin.last (j + 1))| ≤
      2 * (W.Cphi + W.Cvth) * varpiAt pd (j + 1) + 2 * W.Cvth * tiltScaleAt pd (j + 1))
    (hϑ : 0 ≤ varthetaIdx (setupAt pd (j + 1)).P x (Fin.last (j + 1)) ∧
      varthetaIdx (setupAt pd (j + 1)).P x (Fin.last (j + 1)) ≤ 2 * W.Cvth * tiltScaleAt pd (j + 1))
    (hΩ : -(2 * ε * sigAt pd j) ≤ x.Omega (prevIdx (j + 1)) ∧
      x.Omega (prevIdx (j + 1)) ≤ 2 * W.CWall * sigAt pd j)
    (hζ : 1 / 2 ≤ ‖Readings.zeta (setupAt pd (j + 1)).P x (Fin.last (j + 1))‖ ∧
      ‖Readings.zeta (setupAt pd (j + 1)).P x (Fin.last (j + 1))‖ ≤ 2)
    (hρ : (specRhoDriftPrev c pd (j + 1)).lo' ≤ (specRhoDriftPrev c pd (j + 1)).f x)
    (haP : (specAratioPrev c pd (j + 1)).lo' ≤ (specAratioPrev c pd (j + 1)).f x ∧
      (specAratioPrev c pd (j + 1)).f x ≤ (specAratioPrev c pd (j + 1)).hi')
    (hO : ∀ i, (spec_OmegaOld c pd (j + 1) i).lo' ≤ (spec_OmegaOld c pd (j + 1) i).f x ∧
      (spec_OmegaOld c pd (j + 1) i).f x ≤ (spec_OmegaOld c pd (j + 1) i).hi')
    (hA : ∀ i, (spec_AratioOld c pd (j + 1) i).lo' ≤ (spec_AratioOld c pd (j + 1) i).f x ∧
      (spec_AratioOld c pd (j + 1) i).f x ≤ (spec_AratioOld c pd (j + 1) i).hi')
    (hV : ∀ i, (specVarthetaAll c pd (j + 1) i).lo' ≤ (specVarthetaAll c pd (j + 1) i).f x ∧
      (specVarthetaAll c pd (j + 1) i).f x ≤ (specVarthetaAll c pd (j + 1) i).hi') :
    BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t ∧
      BootBB2 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t := by
  subst hpd hx
  set pd := Protocol.protocolData W.CS P N1 k
  set R := Protocol.familyReadout W P N1 k (j + 2) l
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hle⟩ := hc
  simp only [confine, Set.mem_ofPred_eq] at hC
  have hzT := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last (j + 1))
  have hzP := Bridge.familyReadout_zeta_eq W P N1 k l hw (prevIdx (j + 1))
  have hφT := Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last (j + 1))
  have hφP := Bridge.familyReadout_phi_eq W P N1 k l hw (prevIdx (j + 1))
  have hΩP := Bridge.familyReadout_Omega_eq W P N1 k l hw (prevIdx (j + 1))
  have hvT := familyReadout_vartheta_eq W P N1 k l hw (Fin.last (j + 1))
  have hAP := familyReadout_Aamp_eq W P N1 k l hw (prevIdx (j + 1))
  rw [Fin.val_last] at hzT hφT hvT
  have hprev : (prevIdx (j + 1)).val + 1 = j + 1 := rfl
  rw [hprev] at hzP hφP hΩP hAP
  have eφT : R.phi (j + 2) t = tiltIdx (setupAt pd (j + 1)).P
      ((setupAt pd (j + 1)).family pd.pr pd.th l t) (Fin.last (j + 1)) := hφT
  have eφP : R.phi (j + 1) t = tiltIdx (setupAt pd (j + 1)).P
      ((setupAt pd (j + 1)).family pd.pr pd.th l t) (prevIdx (j + 1)) := hφP
  have ezT : R.zeta (j + 2) t = Readings.zeta (setupAt pd (j + 1)).P
      ((setupAt pd (j + 1)).family pd.pr pd.th l t) (Fin.last (j + 1)) := hzT
  have ezP : R.zeta (j + 1) t = Readings.zeta (setupAt pd (j + 1)).P
      ((setupAt pd (j + 1)).family pd.pr pd.th l t) (prevIdx (j + 1)) := hzP
  have eΩP : R.Omega (j + 1) t =
      ((setupAt pd (j + 1)).family pd.pr pd.th l t).Omega (prevIdx (j + 1)) := hΩP
  have eϖ : R.varpi P N1 k (j + 2) = varpiAt pd (j + 1) :=
    ReadoutDict.readout_varpi_succ W P N1 k (J := j + 1) (by omega)
  have es : ∀ i : ℕ, R.sTilt P N1 k (i + 1) = tiltScaleAt pd i :=
    fun i ↦ familyReadout_sTilt_succ W P N1 k (j + 2) l i
  have eσ : ∀ i : ℕ, R.sigma (i + 1) = sigAt pd i :=
    fun i ↦ familyReadout_sigma_succ W P N1 k (j + 2) l i
  have ej1 : j + 2 - 1 = j + 1 := rfl
  have ej2 : j + 2 - 2 = j := rfl
  have ejj : j + 1 - 1 = j := rfl
  refine ⟨?_, ?_⟩
  · unfold BootBB1
    rw [ej1, eφP, eφT, hvT, eΩP, ezP, ezT, eϖ, es, eσ]
    refine ⟨hφPrev, hφTop, hϑ.1, hϑ.2, hΩ.1, hΩ.2, ?_, hζ.1, hζ.2⟩
    have hpos0 : 0 < ‖Readings.zeta (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
        (prevIdx (j + 1))‖ := by
      nlinarith [Real.exp_pos (-c.rhoDriftPrevR)]
    have hposx : 0 < ‖Readings.zeta (setupAt pd (j + 1)).P
        ((setupAt pd (j + 1)).family pd.pr pd.th l t) (prevIdx (j + 1))‖ := by
      have := (hC.2 (prevIdx (j + 1))).2.2.2.2.1
      simp only [ConfineConsts.ofLetters, BoxesGeneric.confLenLo] at this
      linarith [hW.zetaLo_pos]
    simp only [specRhoDriftPrev] at hρ
    unfold Readings.rho at hρ
    have hlog : Real.log ‖Readings.zeta (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0
        (prevIdx (j + 1))‖ - c.rhoDriftPrevR ≤
        Real.log ‖Readings.zeta (setupAt pd (j + 1)).P
          ((setupAt pd (j + 1)).family pd.pr pd.th l t) (prevIdx (j + 1))‖ := by linarith
    have hexp := Real.exp_le_exp.2 hlog
    rw [Real.exp_sub, Real.exp_log hpos0, Real.exp_log hposx, div_eq_mul_inv, ← Real.exp_neg]
      at hexp
    calc (1 : ℝ) / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-c.rhoDriftPrevR) := hhalf
      _ ≤ ‖Readings.zeta (setupAt pd (j + 1)).P (setupAt pd (j + 1)).x0 (prevIdx (j + 1))‖ *
          Real.exp (-c.rhoDriftPrevR) :=
        mul_le_mul_of_nonneg_right hlen0 (Real.exp_pos _).le
      _ ≤ _ := hexp
  · unfold BootBB2
    rw [ej1, ej2]
    refine ⟨fun i hi1 hij ↦ ?_, fun i hi1 hij ↦ ?_, ?_⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hi' : i' < j + 1 - 1 := by omega
      have hO := hO ⟨i', hi'⟩
      have hA := hA ⟨i', hi'⟩
      simp only [spec_OmegaOld, spec_AratioOld, hc3, hc4, hc5] at hO hA
      have hΩ := Bridge.familyReadout_Omega_eq W P N1 k l hw ⟨i', by omega⟩
      have hAi := familyReadout_Aamp_eq W P N1 k l hw ⟨i', by omega⟩
      have eΩ : R.Omega (i' + 1) t = ((setupAt pd (j + 1)).family pd.pr pd.th l t).Omega
          ⟨i', by omega⟩ := hΩ
      have eA : R.Aamp P N1 (i' + 1) t = Readings.Aamp (setupAt pd (j + 1)).P
          ((setupAt pd (j + 1)).family pd.pr pd.th l t) ⟨i', by omega⟩ := hAi
      rw [eσ, eΩ, eA]
      have hσi := (hσ i' (by omega)).le
      have hlo := carried_omOld_lo hW hσi
      refine ⟨by linarith [hO.1], by linarith [hO.2], ?_, ?_⟩
      · change 1 - 2 * ε ≤ _
        linarith [hA.1]
      · change _ ≤ 1 + 2 * ε
        linarith [hA.2]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hi' : i' < j + 1 := by omega
      have hV := hV ⟨i', hi'⟩
      simp only [specVarthetaAll, hc1, hc2] at hV
      have hv := familyReadout_vartheta_eq W P N1 k l hw (⟨i', hi'⟩ : Fin (j + 1)).castSucc
      rw [Fin.val_castSucc] at hv
      have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw ⟨i', by omega⟩
      have ez : R.zeta (i' + 1) t = Readings.zeta (setupAt pd (j + 1)).P
          ((setupAt pd (j + 1)).family pd.pr pd.th l t) ⟨i', by omega⟩ := hz
      have hz2 := (hC.2 ⟨i', by omega⟩).2.2.2.2.2.2.1
      rw [es, hv, ez]
      have hsi := (hsT i' (by omega)).le
      have hlo := carried_vthOld_lo hW hsi
      exact ⟨by linarith [hV.1], by linarith [hV.2], lt_of_lt_of_le (by norm_num) hz2⟩
    · simp only [specAratioPrev, ejj] at haP
      have eA : R.Aamp P N1 (j + 1) t = Readings.Aamp (setupAt pd (j + 1)).P
          ((setupAt pd (j + 1)).family pd.pr pd.th l t) (prevIdx (j + 1)) := hAP
      rw [eσ, eA]
      refine ⟨?_, ?_⟩
      · change 1 - 2 * ε ≤ _
        linarith [haP.1]
      · change _ ≤ 1 + 2 * ε
        linarith [haP.2]

/-- On the steer window `[t1, tb]` of stage `j + 1`, the recovered steer boxes of the family
trajectory give `BootBB1` and `BootBB2` for the readout `familyReadout` at stage `j + 2`. -/
theorem steer_boot (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (l : ℝ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hPW : P.Compatible W) (hP : P.Admissible) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs)
    (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA)
    (hrec : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (steerBoxes (SteerBoxConsts.ofLetters W L P ε εs) (Protocol.protocolData W.CS P N1 k)
        (j + 1)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t))
    (ht1 : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hσ : ∀ i : ℕ, i ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) i)
    (hsT : ∀ i : ℕ, i ≤ j + 1 → 0 < tiltScaleAt (Protocol.protocolData W.CS P N1 k) i)
    (hϖ : 0 ≤ varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hlen0 : 1 - L.kZetaLen * εs ≤
      ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 (prevIdx (j + 1))‖) :
    ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t ∧
        BootBB2 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set cS := SteerBoxConsts.ofLetters W L P ε εs with hcS
  intro t ht
  have hRb := (Boxes.ofList_inRecovered _ _ _).1 (hrec t ht)
  have h0 := hRb.2 _ (spec_phiPrevS_mem cS pd (j + 1))
  have h1 := hRb.2 _ (spec_phiTopS_mem cS pd (j + 1))
  have h2 := hRb.2 _ (spec_varthetaTopS_mem cS pd (j + 1))
  have h3 := hRb.2 _ (spec_OmegaPrevS_mem cS pd (j + 1))
  have h4 := hRb.2 _ (spec_zetaLenTopS_mem cS pd (j + 1))
  have ejj : j + 1 - 1 = j := rfl
  simp only [specPhiPrevS, specPhiTopS, specVarthetaTopS, specOmegaPrevS, specZetaLenTopS, hcS,
    SteerBoxConsts.ofLetters, ejj] at h0 h1 h2 h3 h4
  have hs := (hsT (j + 1) le_rfl).le
  have hσj := (hσ j le_rfl).le
  have hCT : 0 ≤ W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  refine boot_of_stage_bounds W L P ε εs N1 k l t hW pd hpd cS.carried
    ⟨rfl, rfl, rfl, rfl, rfl, carried_aPrevSteer_le hL hε.le hε8 hεs.le hCT hEpsA hLad⟩
    (steer_lenPrev_half hDom hε8 hεs.le hsmall) ⟨ht1.trans ht.1, ht.2⟩ hσ hsT hlen0 rfl hRb.1
    ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hRb.2 _ (spec_rhoDriftPrev_mem_steer cS pd (j + 1))).1
    (hRb.2 _ (spec_AratioPrev_mem_steer cS pd (j + 1)))
    (fun i ↦ hRb.2 _ (spec_OmegaOld_mem_steer cS pd (j + 1) i))
    (fun i ↦ hRb.2 _ (spec_AratioOld_mem_steer cS pd (j + 1) i))
    (fun i ↦ hRb.2 _ (spec_varthetaAll_mem_steer cS pd (j + 1) i))
  · have := steer_phiPrev_le hW hPW hP hϖ
    exact abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
  · have := steer_phiTop_le hW hPW hP hsmall hϖ hs
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have := steer_vthTop_lo hε8 hεs.le hsmall hs
    linarith [h2.1]
  · have := steer_vthTop_hi hW hε8 hεs.le hsmall hs
    linarith [h2.2]
  · have := steer_omPrev_lo (W := W) (P := P) hsmall hσj
    linarith [h3.1]
  · have := steer_omPrev_hi hPW hP hsmall hσj
    linarith [h3.2]
  · have := steer_len_lo (W := W) (P := P) hsmall
    linarith [h4.1]
  · have := steer_len_hi (W := W) (P := P) hsmall
    linarith [h4.2]

/-- Blend, previous tilt: the recovered edge `e kF εs s` is at most `2 (Cphi + Cvth) ϖ`, using
`s ≤ εs ϖ`. -/
private theorem blend_phiPrev_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hPW : P.Compatible W) (hP : P.Admissible)
    (hsmall : SmallEnough W L P ε εs) {s ϖ : ℝ} (hs : 0 ≤ s) (hϖ : 0 ≤ ϖ) (hsϖ : s ≤ εs * ϖ) :
    Real.exp 1 * L.kF * εs * s ≤ 2 * (W.Cphi + W.Cvth) * ϖ := by
  have h1 := hsmall.blend_gronwall
  have h2 := hsmall.epss_le_one
  have h3 := Cphi_pos hPW hP
  have h4 := hW.Cvth_gt
  have h5 := Real.exp_one_lt_three
  have h6 : s ≤ ϖ := hsϖ.trans (by nlinarith)
  have h8 : Real.exp 1 * L.kF * εs ≤ 3 / 2 := by nlinarith [Real.exp_pos 1]
  calc Real.exp 1 * L.kF * εs * s ≤ 3 / 2 * s :=
        mul_le_mul_of_nonneg_right h8 hs
    _ ≤ 2 * (W.Cphi + W.Cvth) * ϖ := by nlinarith

/-- Blend, top tilt: the recovered lower edge `(1 - kBlendDrift εs) s` is above the lower `BootBB1`
bound. -/
private theorem blend_phiTop_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hPW : P.Compatible W) (hP : P.Admissible) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {s ϖ : ℝ} (hs : 0 ≤ s) (hϖ : 0 ≤ ϖ) :
    -(2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s) ≤ (1 - L.kBlendDrift * εs) * s := by
  have h1 := hsmall.blend_chi1
  have h2 := mul_nonneg hL.kGrowthDrift_pos.le hεs
  have h3 := Cphi_pos hPW hP
  have h4 := hW.Cvth_gt
  have h5 : 0 ≤ (1 - L.kBlendDrift * εs) * s := mul_nonneg (by linarith) hs
  nlinarith

/-- Blend, top tilt: the recovered upper edge `(1 + kBlendDrift εs) s` is below the upper `BootBB1`
bound. -/
private theorem blend_phiTop_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hPW : P.Compatible W) (hP : P.Admissible) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {s ϖ : ℝ} (hs : 0 ≤ s) (hϖ : 0 ≤ ϖ) :
    (1 + L.kBlendDrift * εs) * s ≤ 2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s := by
  have h1 := hsmall.blend_chi1
  have h2 := mul_nonneg hL.kGrowthDrift_pos.le hεs
  have h3 := Cphi_pos hPW hP
  have h4 := hW.Cvth_gt
  nlinarith

/-- The inner blend drift `blendInnerDrift` is at most the letter `kBlendDrift`. -/
private theorem blendInnerDrift_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    (hL : L.Valid) (hDom : L.Dominates W P) :
    blendInnerDrift W L ≤ L.kBlendDrift := by
  have h1 := hDom.kBlendDrift_dom
  have h2 := hL.kBlendPrev_pos
  have h3 := hL.kGrowthDrift_pos
  unfold blendInnerDrift StageLetters.blendInnerDrift
  nlinarith

/-- The growth drift and the inner blend drift together stay below `1/2`:
`(kGrowthDrift + blendInnerDrift) εs ≤ 1/2`. -/
private theorem growth_blend_drift_half {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) :
    (L.kGrowthDrift + blendInnerDrift W L) * εs ≤ 1 / 2 :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [blendInnerDrift_le hL hDom]) hεs)
    hsmall.blend_chi1

/-- Blend, relative tilt: starting at least `(1 - kGrowthDrift εs) s`, the lower edge after the
blend drift is nonnegative. -/
private theorem blend_vthTop_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {s ϑa : ℝ} (hs : 0 ≤ s)
    (hϑa : (1 - L.kGrowthDrift * εs) * s ≤ ϑa) :
    0 ≤ ϑa - blendInnerDrift W L * εs * s := by
  have h := growth_blend_drift_half hL hDom hεs hsmall
  nlinarith

/-- Blend, relative tilt: starting at most `s`, the upper edge after the blend drift is at most
`2 Cvth s`. -/
private theorem blend_vthTop_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {s ϑa : ℝ} (hs : 0 ≤ s) (hϑa : ϑa ≤ s) :
    ϑa + blendInnerDrift W L * εs * s ≤ 2 * W.Cvth * s := by
  have h := growth_blend_drift_half hL hDom hεs hsmall
  have h1 := mul_nonneg hL.kGrowthDrift_pos.le hεs
  have h2 := hW.Cvth_gt
  nlinarith

/-- Blend, previous vorticity: the recovered lower edge `-kBlendPrev εs σ` is at least `-2 ε σ`. -/
private theorem blend_omPrev_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hε : 0 ≤ ε) (hsmall : SmallEnough W L P ε εs) {σ : ℝ} (hσ : 0 ≤ σ) :
    -(2 * ε * σ) ≤ -(L.kBlendPrev * εs * σ) := by
  have h := hsmall.blendPrev_eps
  nlinarith

/-- Blend, previous vorticity: the recovered upper edge `kBlendPrev εs σ` is at most `2 CWall σ`. -/
private theorem blend_omPrev_hi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hPW : P.Compatible W) (hP : P.Admissible) (hε8 : ε ≤ 1 / 8)
    (hsmall : SmallEnough W L P ε εs) {σ : ℝ} (hσ : 0 ≤ σ) :
    L.kBlendPrev * εs * σ ≤ 2 * W.CWall * σ := by
  have h := hsmall.blendPrev_eps
  have h2 := hPW.CWall_gt
  have h3 := hP.cLam_pos
  exact mul_le_mul_of_nonneg_right (by linarith) hσ

/-- Blend, previous covector length: its recovered floor
`(1 - kZetaLen εs) e^{-(kRhoIncr + kRhoRate CT) εs}` is at least `1/2`. -/
private theorem blend_lenPrev_half {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hDom : L.Dominates W P) (hε8 : ε ≤ 1 / 8) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) :
    1 / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-((L.kRhoIncr + L.kRhoRate * W.CT) * εs)) := by
  have h1 := hsmall.zetaLen_eps
  have h2 := hsmall.rhoIncr_eps
  have h3 := hDom.kRhoIncr_dom
  have h4 : (L.kRhoIncr + L.kRhoRate * W.CT) * εs ≤ 2 * ε := by nlinarith
  have h5 : 1 - 2 * ε ≤ Real.exp (-((L.kRhoIncr + L.kRhoRate * W.CT) * εs)) := by
    have := Real.add_one_le_exp (-((L.kRhoIncr + L.kRhoRate * W.CT) * εs))
    linarith
  have h6 : 0 ≤ 1 - L.kZetaLen * εs := by linarith
  calc (1 : ℝ) / 2 ≤ (1 - ε) * (1 - 2 * ε) := by nlinarith
    _ ≤ (1 - L.kZetaLen * εs) * (1 - 2 * ε) := by nlinarith
    _ ≤ (1 - L.kZetaLen * εs) * Real.exp (-((L.kRhoIncr + L.kRhoRate * W.CT) * εs)) :=
        mul_le_mul_of_nonneg_left h5 h6

/-- Blend, top covector length: starting at least `1 - kGrowthDrift εs`, it stays at least `1/2`
after the blend drift. -/
theorem blend_lenTop_half {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {χa : ℝ} (hχa : 1 - L.kGrowthDrift * εs ≤ χa) :
    1 / 2 ≤ χa * Real.exp (-(blendInnerDrift W L * εs)) := by
  have h := growth_blend_drift_half hL hDom hεs hsmall
  have ha := mul_nonneg hL.kGrowthDrift_pos.le hεs
  have hb : 0 ≤ blendInnerDrift W L * εs :=
    mul_nonneg (StageLetters.blendInnerDrift_nonneg hW hL) hεs
  have h5 : 1 - blendInnerDrift W L * εs ≤ Real.exp (-(blendInnerDrift W L * εs)) := by
    have := Real.add_one_le_exp (-(blendInnerDrift W L * εs))
    linarith
  have h6 : 0 ≤ χa := by linarith
  calc (1 : ℝ) / 2 ≤ (1 - L.kGrowthDrift * εs) * (1 - blendInnerDrift W L * εs) := by nlinarith
    _ ≤ χa * (1 - blendInnerDrift W L * εs) :=
        mul_le_mul_of_nonneg_right hχa (by linarith)
    _ ≤ χa * Real.exp (-(blendInnerDrift W L * εs)) := mul_le_mul_of_nonneg_left h5 h6

/-- Blend, top covector length: starting at most `1 + 2 kGrowthDrift εs`, it stays at most `2` after
the blend drift. -/
theorem blend_lenTop_two {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) {χa : ℝ}
    (hχa : χa ≤ 1 + 2 * (L.kGrowthDrift * εs)) :
    χa * Real.exp (blendInnerDrift W L * εs) ≤ 2 := by
  have h := growth_blend_drift_half hL hDom hεs hsmall
  have ha := mul_nonneg hL.kGrowthDrift_pos.le hεs
  set b := blendInnerDrift W L * εs
  have hb0 : 0 ≤ b := mul_nonneg (StageLetters.blendInnerDrift_nonneg hW hL) hεs
  have h4 : |Real.exp b - 1 - b| ≤ b ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hb0]; linarith)
  have h5 : Real.exp b ≤ 1 + b + b ^ 2 := by linarith [(abs_le.1 h4).2]
  have h6 : χa ≤ 2 - 2 * b := by linarith
  calc χa * Real.exp b ≤ (2 - 2 * b) * (1 + b + b ^ 2) := by
        apply mul_le_mul h6 h5 (Real.exp_pos b).le (by linarith)
    _ = 2 - 2 * b ^ 3 := by ring
    _ ≤ 2 := by nlinarith [pow_nonneg hb0 3]

/-- The blend tolerance `blendAPrevTol` of the previous gradient ratio is at most `2 ε`. -/
private theorem carried_aPrevBlend_le {W : LemmaSWindows} {L : StageLetters} {ε εs : ℝ}
    (hL : L.Valid) (hε : 0 ≤ ε) (hεs : 0 ≤ εs) (hCT : 0 ≤ W.CT)
    (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    BoxesGeneric.blendAPrevTol W L εs ≤ 2 * ε := by
  have := blendAPrevTol_le hL hεs hCT hEpsA hLad
  linarith

/-- On the blend window `[ta, t1]` of stage `j + 1`, the recovered blend boxes of the family
trajectory give `BootBB1` and `BootBB2` for `familyReadout` at stage `j + 2`. -/
theorem blend_boot (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (l : ℝ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hPW : P.Compatible W) (hP : P.Admissible) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs)
    (hEpsA : L.kEpsA * εs ≤ ε ∧ 4 * L.kARate * W.CT * εs ≤ ε)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA)
    (hpre : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (blendBoxes (BlendBoxConsts.ofLetters W L ε εs) (Protocol.protocolData W.CS P N1 k)
        (j + 1)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).preSteer
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
    (hfam : EqOn ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin
        ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (hta : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (ht1 : (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hσ : ∀ i : ℕ, i ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) i)
    (hsT : ∀ i : ℕ, i ≤ j + 1 → 0 < tiltScaleAt (Protocol.protocolData W.CS P N1 k) i)
    (hϖ : 0 ≤ varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hsϖ : tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) ≤
      εs * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hlen0 : 1 - L.kZetaLen * εs ≤
      ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 (prevIdx (j + 1))‖)
    (hθa : (1 - L.kGrowthDrift * εs) * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) ≤
        varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
          (blendStart (Protocol.protocolData W.CS P N1 k) (j + 1)) (Fin.last (j + 1)) ∧
      varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
          (blendStart (Protocol.protocolData W.CS P N1 k) (j + 1)) (Fin.last (j + 1)) ≤
        1 * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hχa : 1 - L.kGrowthDrift * εs ≤
        ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
          (blendStart (Protocol.protocolData W.CS P N1 k) (j + 1)) (Fin.last (j + 1))‖ ∧
      ‖Readings.zeta (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).P
          (blendStart (Protocol.protocolData W.CS P N1 k) (j + 1)) (Fin.last (j + 1))‖ ≤
        1 + 2 * (L.kGrowthDrift * εs)) :
    ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t ∧
        BootBB2 W P ε N1 k (Protocol.familyReadout W P N1 k (j + 2) l) (j + 2) t := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set cB := BlendBoxConsts.ofLetters W L ε εs with hcB
  intro t ht
  have hstate : (setupAt pd (j + 1)).family pd.pr pd.th l t =
      (setupAt pd (j + 1)).preSteer pd.pr pd.th t := hfam ⟨hta.trans ht.1, ht.2⟩
  have hR0 := hpre t ht
  rw [← hstate] at hR0
  have hRb := (Boxes.ofList_inRecovered _ _ _).1 hR0
  have hC := hRb.1
  simp only [blendC, confine, Set.mem_ofPred_eq] at hC
  have h0 := hRb.2 _ (spec_phiPrevB_mem cB pd (j + 1))
  have h1 := hRb.2 _ (spec_phiTopB_mem cB pd (j + 1))
  have h2 := hRb.2 _ (spec_varthetaTopB_mem cB pd (j + 1))
  have h3 := hRb.2 _ (spec_OmegaPrevB_mem cB pd (j + 1))
  have h4 := hRb.2 _ (spec_rhoDriftTopB_mem cB pd (j + 1))
  have ejj : j + 1 - 1 = j := rfl
  simp only [specPhiPrevB, specPhiTopB, specVarthetaTopB, specOmegaPrevB,
      specRhoDriftTopB, hcB,
    BlendBoxConsts.ofLetters, ConfineConsts.ofLetters, ejj] at h0 h1 h2 h3 h4 hC
  have hs := (hsT (j + 1) le_rfl).le
  have hσj := (hσ j le_rfl).le
  have hCT : 0 ≤ W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have hposa : 0 < ‖Readings.zeta (setupAt pd (j + 1)).P (blendStart pd (j + 1))
      (Fin.last (j + 1))‖ := by
    have := growth_blend_drift_half hL hDom hεs.le hsmall
    have : 0 ≤ blendInnerDrift W L * εs :=
      mul_nonneg (StageLetters.blendInnerDrift_nonneg hW hL) hεs.le
    linarith [hχa.1]
  have hposx : 0 < ‖Readings.zeta (setupAt pd (j + 1)).P
      ((setupAt pd (j + 1)).family pd.pr pd.th l t) (Fin.last (j + 1))‖ := by
    have := (hC.2 (Fin.last (j + 1))).2.2.2.2.1
    simp only [BoxesGeneric.confLenLo] at this
    linarith [hW.zetaLo_pos]
  unfold Readings.rho at h4
  have hlogLo : Real.log ‖Readings.zeta (setupAt pd (j + 1)).P (blendStart pd (j + 1))
      (Fin.last (j + 1))‖ - blendInnerDrift W L * εs ≤
      Real.log ‖Readings.zeta (setupAt pd (j + 1)).P
        ((setupAt pd (j + 1)).family pd.pr pd.th l t) (Fin.last (j + 1))‖ := by linarith
  have hlogHi : Real.log ‖Readings.zeta (setupAt pd (j + 1)).P
        ((setupAt pd (j + 1)).family pd.pr pd.th l t) (Fin.last (j + 1))‖ ≤
      Real.log ‖Readings.zeta (setupAt pd (j + 1)).P (blendStart pd (j + 1))
        (Fin.last (j + 1))‖ + blendInnerDrift W L * εs := by linarith [h4.2]
  have hexpLo := Real.exp_le_exp.2 hlogLo
  have hexpHi := Real.exp_le_exp.2 hlogHi
  rw [Real.exp_sub, Real.exp_log hposa, Real.exp_log hposx, div_eq_mul_inv, ← Real.exp_neg]
    at hexpLo
  rw [Real.exp_add, Real.exp_log hposa, Real.exp_log hposx] at hexpHi
  have h1s : varthetaIdx (setupAt pd (j + 1)).P (blendStart pd (j + 1)) (Fin.last (j + 1)) ≤
      tiltScaleAt pd (j + 1) := by linarith [hθa.2]
  refine boot_of_stage_bounds W L P ε εs N1 k l t hW pd hpd cB.carried
    ⟨rfl, rfl, rfl, rfl, rfl, carried_aPrevBlend_le hL hε.le hεs.le hCT hEpsA hLad⟩
    (blend_lenPrev_half hDom hε8 hεs.le hsmall) ⟨hta.trans ht.1, ht.2.trans ht1⟩ hσ hsT hlen0 rfl
    hRb.1 ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    ⟨(blend_lenTop_half hW hL hDom hεs.le hsmall hχa.1).trans hexpLo,
      hexpHi.trans (blend_lenTop_two hW hL hDom hεs.le hsmall hχa.2)⟩
    (hRb.2 _ (spec_rhoDriftPrev_mem_blend cB pd (j + 1))).1
    (hRb.2 _ (spec_AratioPrev_mem_blend cB pd (j + 1)))
    (fun i ↦ hRb.2 _ (spec_OmegaOld_mem_blend cB pd (j + 1) i))
    (fun i ↦ hRb.2 _ (spec_AratioOld_mem_blend cB pd (j + 1) i))
    (fun i ↦ hRb.2 _ (spec_varthetaAll_mem_blend cB pd (j + 1) i))
  · have := blend_phiPrev_le hW hPW hP hsmall hs hϖ hsϖ
    exact abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
  · have hl := blend_phiTop_lo hW hL hPW hP hεs.le hsmall hs hϖ
    have hh := blend_phiTop_hi hW hL hPW hP hεs.le hsmall hs hϖ
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have := blend_vthTop_lo hL hDom hεs.le hsmall hs hθa.1
    linarith [h2.1]
  · have := blend_vthTop_hi hW hL hDom hεs.le hsmall hs h1s
    linarith [h2.2]
  · have := blend_omPrev_lo (W := W) (P := P) hε.le hsmall hσj
    linarith [h3.1]
  · have := blend_omPrev_hi hPW hP hε8 hsmall hσj
    linarith [h3.2]

end PU5

section Growth
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
open AffineCore.Skeleton.StageAux.BoxesGrowth AffineCore.LemmaS

/-- The window letter `Cvth` is positive for valid windows. -/
theorem Cvth_pos {W : LemmaSWindows} (hW : W.Valid) : 0 < W.Cvth := zero_lt_one.trans hW.Cvth_gt

/-- `kGrowthDrift εs ≤ 1/2` under `SmallEnough`. -/
private theorem kGD_epss_le_half {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hL : L.Valid) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    L.kGrowthDrift * εs ≤ 1 / 2 := by
  have := hsmall.blend_chi1
  nlinarith [hL.kBlendDrift_pos, hεs]

/-- Growth, previous tilt: the recovered edge `0 · ϖ` fits in the `BootBB1` bound. -/
theorem growth_phiPrev {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) {ϖ : ℝ} (hϖ : 0 ≤ ϖ) : 0 * ϖ ≤ 2 * (W.Cphi + W.Cvth) * ϖ := by
  nlinarith [Cphi_pos hPW hP, Cvth_pos hW]

/-- Growth, top tilt: the recovered edge `0 · ϖ + 1 · s` fits in the `BootBB1` bound. -/
theorem growth_phiTop {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) {ϖ s : ℝ} (hϖ : 0 ≤ ϖ) (hs : 0 ≤ s) :
    0 * ϖ + 1 * s ≤ 2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s := by
  nlinarith [Cphi_pos hPW hP, Cvth_pos hW, hW.Cvth_gt]

/-- Growth, relative tilt: the recovered lower edge `(1 - kGrowthDrift εs) s` is nonnegative. -/
theorem growth_vthTop_lo {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (1 - L.kGrowthDrift * εs) * s :=
  mul_nonneg (by linarith [kGD_epss_le_half hL hεs hsmall]) hs

/-- Growth, relative tilt: the recovered upper edge `s` is at most `2 Cvth s`. -/
theorem growth_vthTop_hi {W : LemmaSWindows} (hW : W.Valid) {s : ℝ} (hs : 0 ≤ s) :
    1 * s ≤ 2 * W.Cvth * s := by nlinarith [hW.Cvth_gt]

/-- Growth, previous vorticity: the recovered band `[0, 0]` fits in `[-2 ε σ, 2 CWall σ]`. -/
theorem growth_OmPrev {W : LemmaSWindows} {P : DesignParams} (hP : P.Admissible)
    (hPW : P.Compatible W)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    -(2 * ε * σ) ≤ -(0 * σ) ∧ 0 * σ ≤ 2 * W.CWall * σ := by
  constructor <;> nlinarith [CWall_pos hPW hP]

/-- Growth, top covector length: the recovered band `[1 - kGrowthDrift εs, 1 + 2 kGrowthDrift εs]`
fits in `[1/2, 2]`. -/
theorem growth_chi {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    1 / 2 ≤ 1 - L.kGrowthDrift * εs ∧ 1 + 2 * (L.kGrowthDrift * εs) ≤ 2 := by
  have := kGD_epss_le_half hL hεs hsmall
  constructor <;> linarith

end Growth
end AffineCore.Skeleton.StageAux.BootBReadback
