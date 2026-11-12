/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.Stage1LeavesSteer
import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.Stage1LeavesHeads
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The first-stage leaves of the record in standing

The record `recordOf` uses for stage `0` the first-stage box lists `growthList1`, `blendList1`,
`steerList1` with their compact sets (`IsFirstStage`). In `OneStanding` with valid first-stage
letters these satisfy the hypotheses `Ties` and `Letters` of the steer leaves (`ties1`,
`letterFacts1`), so the first-stage heads hold: the well-formedness and initial state of the steer
box, its recoveries and the two signs of the landing function (`lemS_one_*_of`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Standing

open Protocol Protocol.StageSetup BoxesStage1 Stage1LeavesSteer Leaves

/-- A box record uses the first-stage lists and compact sets at stage `0`. -/
structure IsFirstStage (R : StageBoxLists) (k1 : FirstStageLetters)
    (pd : Protocol.ProtocolData) : Prop where
  /-- At protocol index zero, the record uses the dedicated first-stage growth box list. -/
  growth_eq : R.growth pd 0 = growthList1 k1 pd
  /-- At protocol index zero, the record uses the dedicated first-stage growth compact set. -/
  growthC_eq : R.growthC pd 0 = CG1 k1 pd
  /-- At protocol index zero, the record uses the dedicated first-stage blend box list. -/
  blend_eq : R.blend pd 0 = blendList1 k1 pd
  /-- At protocol index zero, the record uses the dedicated first-stage blend compact set. -/
  blendC_eq : R.blendC pd 0 = CB1 k1 pd
  /-- At protocol index zero, the record uses the dedicated first-stage steer box list. -/
  steer_eq : R.steer pd 0 = steerList1 k1 pd
  /-- At protocol index zero, the record uses the dedicated first-stage steer compact set. -/
  steerC_eq : R.steerC pd 0 = CS1 k1 pd

/-- Under `IsFirstStage`, the growth boxes at stage `0` are `growthBoxes1`. -/
private theorem gBoxes_eq {R : StageBoxLists} {k1 : FirstStageLetters} {pd : Protocol.ProtocolData}
    (hR : IsFirstStage R k1 pd) : R.gBoxes pd 0 = growthBoxes1 (consts1 k1 pd) := by
  rw [StageBoxLists.gBoxes, hR.growth_eq, hR.growthC_eq]; rfl

/-- Under `IsFirstStage`, the blend boxes at stage `0` are `blendBoxes1`. -/
private theorem bBoxes_eq {R : StageBoxLists} {k1 : FirstStageLetters} {pd : Protocol.ProtocolData}
    (hR : IsFirstStage R k1 pd) : R.bBoxes pd 0 = blendBoxes1 (consts1 k1 pd) := by
  rw [StageBoxLists.bBoxes, hR.blend_eq, hR.blendC_eq]; rfl

/-- Under `IsFirstStage`, the steer boxes at stage `0` are `steerBoxes1`. -/
private theorem sBoxes_eq {R : StageBoxLists} {k1 : FirstStageLetters} {pd : Protocol.ProtocolData}
    (hR : IsFirstStage R k1 pd) : R.sBoxes pd 0 = steerBoxes1 (consts1 k1 pd) := by
  rw [StageBoxLists.sBoxes, hR.steer_eq, hR.steerC_eq]; rfl

/-- For valid windows and a compatible admissible design: `cLam > 3/2`, `H2 ≥ 1`, `Lambda1 ≥ 3`,
`2 cLam H2 ≤ Lambda1`, `0 < s* ≤ 1/8` and `zPlus ≤ 1/4`. -/
theorem design_facts {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) :
    3 / 2 < P.cLam ∧ 1 ≤ P.H2 ∧ 3 ≤ P.Lambda1 ∧ 2 * P.cLam * P.H2 ≤ P.Lambda1 ∧
      0 < P.sStar ∧ P.sStar ≤ 1 / 8 ∧ P.zPlus ≤ 1 / 4 := by
  have hv := hW.vbar_gt
  have hc := hPW.vbar_lt_cLam
  have hH := hP.one_le_H2
  have hL := hPW.Lambda1_ge
  refine ⟨by linarith, hH, by nlinarith, hL, hP.sStar_pos, hPW.sStar_le, hPW.zPlus_le⟩

/-- For `N1 > 1`, `N1 > 0` and `N1^{β - 1} > 0`. -/
private theorem scales_pos {N1 : ℝ} (hN1 : 1 < N1) : 0 < N1 ∧ 0 < N1 ^ (beta - 1) :=
  ⟨by linarith, Real.rpow_pos_of_pos (by linarith) _⟩

/-- For valid first-stage letters, the first-stage box constants are valid. -/
private theorem valid1 (W : LemmaSWindows) {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (k : ℕ → ℕ) {k1 : FirstStageLetters} (hk : k1.Valid P) :
    (consts1 k1 (protocolData W.CS P N1 k)).Valid := by
  obtain ⟨_, _, _, _, hs0, hs8, _⟩ := design_facts hW hP hPW
  have hs : (consts1 k1 (protocolData W.CS P N1 k)).s = P.sStar := Stage1Run.inp0_sAngle W P N1 k
  have hψ : (consts1 k1 (protocolData W.CS P N1 k)).psiPlus = k1.psiPlus := rfl
  have hz0 : 0 ≤ P.zPlus := by
    unfold DesignParams.zPlus
    have := (Stage1Run.rate_pos hP).1
    have := hP.cLam_pos; have := hP.Lambda1_pos; have := hP.one_le_H2
    positivity
  have h1 := hk.psiPlus_ge
  have h2 := hk.psiPlus_lt
  have h3 := hk.psiPlus_le_pi
  have h4 : P.psiPlus = P.sStar + 6 / 5 * P.zPlus := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hs, hψ] <;> linarith

/-- The thresholds satisfy `detLo < 1`, `lenLo < 1` and `z2Lo ≤ 1/2`. -/
private theorem th_facts (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (protocolData W.CS P N1 k).th.detLo < 1 ∧ (protocolData W.CS P N1 k).th.lenLo < 1 ∧
      (protocolData W.CS P N1 k).th.z2Lo ≤ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [protocolData, thresholdsOfRecord]

/-- For valid first-stage letters, the thresholds are also below `cos sAngle` and `cos psiPlus`. -/
private theorem thresholds1 (W : LemmaSWindows) {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (k : ℕ → ℕ) {k1 : FirstStageLetters} (hk : k1.Valid P) :
    (protocolData W.CS P N1 k).th.detLo < 1 ∧ (protocolData W.CS P N1 k).th.lenLo < 1 ∧
      (protocolData W.CS P N1 k).th.z2Lo <
        Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.sAngle ∧
      (protocolData W.CS P N1 k).th.z2Lo < Real.cos k1.psiPlus := by
  obtain ⟨_, _, _, _, hs0, hs8, _⟩ := design_facts hW hP hPW
  obtain ⟨hdet, hlen, hz2⟩ := th_facts W P N1 k
  rw [Stage1Run.inp0_sAngle]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := P.sStar)
  refine ⟨hdet, hlen, hz2.trans_lt ?_, hz2.trans_lt hk.cos_psiPlus⟩
  nlinarith

/-- For valid windows and a compatible admissible design, `FirstStageLetters.ofLetters` is valid. -/
theorem ofLetters_valid {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) : (FirstStageLetters.ofLetters P).Valid P := by
  obtain ⟨_, _, _, _, hs0, hs8, hz⟩ := design_facts hW hP hPW
  have hz0 : 0 ≤ P.zPlus := by
    unfold DesignParams.zPlus
    have := (Stage1Run.rate_pos hP).1
    have := hP.cLam_pos; have := hP.Lambda1_pos; have := hP.one_le_H2
    positivity
  have hψ : (FirstStageLetters.ofLetters P).psiPlus = P.sStar + 6 / 5 * P.zPlus := rfl
  have h2 := Real.one_sub_sq_div_two_le_cos (x := P.sStar + 6 / 5 * P.zPlus)
  have hπ := Real.pi_gt_three
  refine ⟨le_rfl, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl⟩
  · rw [hψ]; linarith
  · rw [hψ]; linarith
  · rw [hψ]; nlinarith

/-- For `N1 > 1`, the first-stage box constants are tied to the first stage. -/
private theorem ties1 (W : LemmaSWindows) {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) {N1 : ℝ} (hN1 : 1 < N1) (k : ℕ → ℕ) (k1 : FirstStageLetters) :
    Ties (protocolData W.CS P N1 k).pr (Readout.stageSetup (protocolData W.CS P N1 k) 0)
      (consts1 k1 (protocolData W.CS P N1 k)) P.H2 := by
  obtain ⟨_, _, hΛ3, _, hs0, hs8, _⟩ := design_facts hW hP hPW
  obtain ⟨hp, hN, hA⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨hsin, _, hΓ0⟩ := Stage1Run.rate_pos hP
  obtain ⟨hN1pos, htarget⟩ := scales_pos hN1
  have hs : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.sAngle = P.sStar :=
    Stage1Run.inp0_sAngle W P N1 k
  have hΓ := Stage1Run.inp0_Gam W P N1 k
  have hΛ := Stage1Run.inp0_Lam W P N1 k
  obtain ⟨_, htgt, _⟩ := Stage1Run.inp0_seed_target W P N1 k
  exact
    { hp := by
        rw [hp]
        change Mat2.unitAt P.sStar = Mat2.unitAt (Readout.stageSetup _ 0).inp.sAngle
        rw [hs]
      A0_pos := by rw [hA]; linarith [hP.one_le_A0]
      N_pos := by rw [hN]; exact hN1pos
      sin_pos := by change 0 < Real.sin (Readout.stageSetup _ 0).inp.sAngle; rw [hs]; exact hsin
      s_nonneg := by change 0 ≤ (Readout.stageSetup _ 0).inp.sAngle; rw [hs]; exact hs0.le
      s_le := by change (Readout.stageSetup _ 0).inp.sAngle ≤ 1 / 8; rw [hs]; exact hs8
      u0_eq := rfl
      rate := by rfl
      Gam_pos := by rw [hΓ]; exact hΓ0
      Lam_pos := by rw [hΛ]; linarith
      blendLen := rfl
      steerLen := rfl
      target_pos := by change 0 < (Readout.stageSetup _ 0).inp.target; rw [htgt]; exact htarget
      gamhB_nonneg := by
        change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam)
        rw [hΓ]
        exact mul_nonneg hΓ0.le (div_nonneg zero_le_one hΓ0.le)
      prof := Stage1SteerMass.ProfileFacts.of_admissible hP
      eta_diff := hP.eta_smooth.differentiable (by simp)
      eta2_diff := hP.eta2_smooth.differentiable (by simp)
      eta2_bound := hP.eta2_bound }

/-- Arithmetic: the smallness quantity of the first dip is at most `2/3` when `Λ ≥ 3` and
`2 cL H2 ≤ Λ`. -/
private theorem small_alg (σ sn cL Λ H2 : ℝ) (hσ : 0 < σ) (hsn : 0 < sn) (hΛ3 : 3 ≤ Λ)
    (hL : 2 * cL * H2 ≤ Λ) :
    σ * σ * sn * (cL * Λ * sn) * H2 * (1 + σ * sn * (1 / (Λ * (σ * sn)))) * (1 / (Λ * (σ * sn))) ^ 2
      ≤ 2 / 3 := by
  have key : σ * σ * sn * (cL * Λ * sn) * H2 * (1 + σ * sn * (1 / (Λ * (σ * sn)))) *
      (1 / (Λ * (σ * sn))) ^ 2
      = cL * H2 * ((1 + 1 / Λ) / Λ) := by cas
  rw [key]
  have h1 : cL * H2 ≤ Λ / 2 := by linarith
  have h2 : 1 / Λ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hΛ3
  have h3 : 0 ≤ (1 + 1 / Λ) / Λ := by positivity
  calc cL * H2 * ((1 + 1 / Λ) / Λ) ≤ Λ / 2 * ((1 + 1 / Λ) / Λ) := mul_le_mul_of_nonneg_right h1 h3
    _ = (1 + 1 / Λ) / 2 := by field_simp
    _ ≤ 2 / 3 := by linarith

/-- Arithmetic: `σ sn cL` written as the kick integral. -/
private theorem intQ_alg (σ sn cL Λ : ℝ) (hσ : 0 < σ) (hsn : 0 < sn) (hΛ : 0 < Λ) :
    σ * sn * cL = σ * σ * sn * (cL * Λ * sn) * (1 / (Λ * (σ * sn))) := by
  field_simp

/-- Arithmetic: the vorticity edge of the first steer box written out. -/
private theorem omega_alg (σ sn cL Λ N tgt : ℝ) (hσ : 0 < σ) (hsn : 0 < sn) (hΛ3 : 3 ≤ Λ)
    (hcL : 3 / 2 < cL) (hN : 0 < N) :
    max (σ * sn) (((1 + σ * sn * (1 / (Λ * (σ * sn)))) *
      (σ * σ * sn * (cL * Λ * sn) * (1 / (Λ * (σ * sn)))) -
        σ * sn / 2) / (1 / 2)) * ((1 + σ * sn * (1 / (Λ * (σ * sn)))) * (tgt *
          Real.exp 1 * Real.exp 1)) /
        (σ * σ * sn / N)
      = (2 * (1 + 1 / Λ) * (cL * Λ * sn / (Λ * sn)) - 1) * (1 + 1 / Λ) * Real.exp 1 * Real.exp 1 *
        (N / σ * tgt) := by
  have hΓ : 0 < σ * sn := mul_pos hσ hsn
  have h1Λ : σ * sn * (1 / (Λ * (σ * sn))) = 1 / Λ := by field_simp
  have hcl : cL * Λ * sn / (Λ * sn) = cL := by field_simp
  have hI : σ * σ * sn * (cL * Λ * sn) * (1 / (Λ * (σ * sn))) = σ * sn * cL := by field_simp
  rw [h1Λ, hcl, hI]
  have hX : ((1 + 1 / Λ) * (σ * sn * cL) - σ * sn / 2) / (1 / 2) =
      σ * sn * (2 * (1 + 1 / Λ) * cL - 1) := by
    linarith
  rw [hX]
  have hge : 1 ≤ 2 * (1 + 1 / Λ) * cL - 1 := by
    have : 0 ≤ 1 / Λ := by positivity
    nlinarith
  have hmax : max (σ * sn) (σ * sn * (2 * (1 + 1 / Λ) * cL - 1)) =
      σ * sn * (2 * (1 + 1 / Λ) * cL - 1) := by
    apply max_eq_right
    have := mul_le_mul_of_nonneg_left hge hΓ.le
    rwa [mul_one] at this
  rw [hmax]
  field_simp

/-- For `N1 > 1` and valid first-stage letters, the first stage satisfies `Letters` with
`cZ = zPlus`, `χlo = 1/2` and `cQ = cLam`. -/
private theorem letterFacts1 (W : LemmaSWindows) {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) {N1 : ℝ} (hN1 : 1 < N1) (k : ℕ → ℕ) {k1 : FirstStageLetters}
    (hk : k1.Valid P) :
    Letters (Readout.stageSetup (protocolData W.CS P N1 k) 0)
      (consts1 k1 (protocolData W.CS P N1 k)) P.H2
      P.zPlus (1 / 2) P.cLam := by
  obtain ⟨hcL, hH2, hΛ3, hL2, hs0, hs8, hz⟩ := design_facts hW hP hPW
  obtain ⟨_, hN, hA⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨hsin, hσ, hΓ0⟩ := Stage1Run.rate_pos hP
  obtain ⟨hN1pos, htarget⟩ := scales_pos hN1
  have hs := Stage1Run.inp0_sAngle W P N1 k
  have hΓ := Stage1Run.inp0_Gam W P N1 k
  have hΛ := Stage1Run.inp0_Lam W P N1 k
  have hlam := Stage1Run.inp0_lamMax W P N1 k
  obtain ⟨_, htgt, _⟩ := Stage1Run.inp0_seed_target W P N1 k
  have hb1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen = 1 := rfl
  have hsq : Real.sqrt P.A0 = P.sigma0 := rfl
  have hA0σ : P.A0 = P.sigma0 * P.sigma0 := (Real.mul_self_sqrt (by linarith [hP.one_le_A0])).symm
  have hΛpos : 0 < P.Lambda1 := by linarith
  have he : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1Λ0 : 0 ≤ 1 / P.Lambda1 := by positivity
  have h1Λ1 : 1 ≤ 1 + 1 / P.Lambda1 := by linarith
  have hsmall := small_alg P.sigma0 (Real.sin P.sStar) P.cLam P.Lambda1 P.H2 hσ hsin hΛ3 hL2
  have hcancel : P.sigma0 * Real.sin P.sStar * (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) =
      1 / P.Lambda1 := by field_simp
  have hge : 1 ≤ 2 * (1 + 1 / P.Lambda1) * P.cLam - 1 := by nlinarith only [h1Λ0, hcL]
  have hK : 1 ≤ (2 * (1 + 1 / P.Lambda1) * P.cLam - 1) * (1 + 1 / P.Lambda1) * Real.exp 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hge h1Λ1) he
  have hz0 : 0 ≤ P.zPlus := by unfold DesignParams.zPlus; positivity
  have hkψ := hk.psiPlus_ge
  have hkψ' := hk.psiPlus_lt
  have hkΘlo := hk.cThetaLo_le
  have hkΘhi := hk.cThetaHi_ge
  have hkΩ := hk.cOmega_ge
  have hψdef : P.psiPlus = P.sStar + 6 / 5 * P.zPlus := rfl
  have hu : 0 ≤ N1 / P.sigma0 * N1 ^ (beta - 1) := by positivity
  have hKΩ : Real.exp 1 ≤ k1.cOmega := by
    have := mul_le_mul_of_nonneg_right hK (Real.exp_pos 1).le
    rw [one_mul] at this
    exact this.trans hkΩ
  constructor
  · simp only [consts1, hs]
    unfold DesignParams.zPlus
    have h1a : 3 / 2 * 3 ≤ P.cLam * P.Lambda1 := mul_le_mul hcL.le hΛ3 (by norm_num) (by linarith)
    have h1 : 1 ≤ P.cLam * P.Lambda1 * P.H2 := by nlinarith only [h1a, hH2, hcL, hΛ3]
    nlinarith only [h1, hsin]
  · rw [hlam]; unfold DesignParams.zPlus; apply le_of_eq; ring
  · exact hz
  · simp only [consts1, hs]
    linarith only [hkψ, hψdef]
  · simp only [consts1]
    have : 0 ≤ P.psiPlus := by rw [hψdef]; positivity
    linarith only [this, hkψ]
  · simp only [consts1, hs]
    exact hkψ'.le
  · rw [hlam]; positivity
  · linarith only [hcL]
  · simp only [consts1, hs, hΓ, hΛ, hlam, hA, hA0σ]
    exact (intQ_alg P.sigma0 (Real.sin P.sStar) P.cLam P.Lambda1 hσ hsin hΛpos).le
  · simp only [consts1, hs, hΓ, hΛ, hlam, hA, hA0σ]
    linarith only [hsmall]
  · norm_num
  · simp only [consts1, hs, hΓ, hΛ, hlam, hA, hA0σ]
    linarith only [hsmall]
  · simp only [consts1, hΓ, hΛ, htgt, hb1]
    rw [hcancel, mul_one_div_cancel hΓ0.ne']
    have h := mul_le_mul_of_nonneg_right hkΘlo htarget.le
    have e : (1 + 1 / P.Lambda1) * (-(N1 ^ (beta - 1) * Real.exp 1) * Real.exp 1) =
        -((1 + 1 / P.Lambda1) * Real.exp 1 * Real.exp 1) * N1 ^ (beta - 1) := by ring
    rw [e]; exact h
  · simp only [consts1, hΓ, htgt, hb1]
    rw [mul_one_div_cancel hΓ0.ne']
    have h1 : 1 ≤ (1 + 1 / P.Lambda1) * Real.exp 1 := one_le_mul_of_one_le_of_one_le h1Λ1 he
    have h2 : 0 ≤ N1 ^ (beta - 1) * Real.exp 1 := by positivity
    have h := mul_le_mul_of_nonneg_right hkΘlo htarget.le
    nlinarith only [h1, h2, h]
  · simp only [consts1, htgt]
    have h := mul_le_mul_of_nonneg_right hkΘhi htarget.le
    linarith only [h]
  · simp only [consts1, htgt]
    have h := mul_le_mul_of_nonneg_right hkΘhi htarget.le
    linarith only [h]
  · simp only [consts1, hs, hΓ, hΛ, hlam, htgt, hN, hA, hb1, hsq]
    rw [hA0σ, mul_one_div_cancel hΓ0.ne', neg_neg,
      omega_alg P.sigma0 (Real.sin P.sStar) P.cLam P.Lambda1 N1 (N1 ^ (beta - 1)) hσ hsin
        hΛ3 hcL hN1pos]
    have hcl : P.cLam * P.Lambda1 * Real.sin P.sStar / (P.Lambda1 * Real.sin P.sStar) = P.cLam := by
      grind
    rw [hcl]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hkΩ hu)
  · simp only [consts1, hΓ, htgt, hN, hA, hb1, hsq]
    rw [mul_one_div_cancel hΓ0.ne']
    have hc := mul_le_mul_of_nonneg_right hKΩ hu
    nlinarith only [hc, hu]
  · simp only [consts1, hs, hΓ, hΛ, hlam, htgt, hN, hA, hb1, hsq]
    rw [hA0σ, mul_one_div_cancel hΓ0.ne', neg_neg,
      omega_alg P.sigma0 (Real.sin P.sStar) P.cLam P.Lambda1 N1 (N1 ^ (beta - 1)) hσ hsin
        hΛ3 hcL hN1pos]
    have hcl : P.cLam * P.Lambda1 * Real.sin P.sStar / (P.Lambda1 * Real.sin P.sStar) = P.cLam := by
      grind
    rw [hcl]
    exact mul_le_mul_of_nonneg_right hkΩ hu
  · simp only [consts1, htgt, hN, hA, hsq]
    exact mul_nonneg ((Real.exp_pos 1).le.trans hKΩ) hu

/-- Every entry of a one-element list is its element. -/
private theorem get_of_eq_singleton {α : Type*} {l : List α} {b : α} (h : l = [b]) {n : ℕ}
    (hn : n < l.length) : l.get ⟨n, hn⟩ = b := by grind

/-- The steer well-formedness head of the first stage. -/
theorem firstStage_steerWellFormed (R : LeafData → StageBoxLists)
    (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P) :
    LemSOneWfS R := by
  intro d hst
  dsimp only [AtStage.WfS]
  rw [sBoxes_eq (hR d)]
  obtain ⟨hdet, hlen, _, hz2⟩ := thresholds1 d.W hst.hW hst.hP hst.hPW d.N1 d.k (hk d hst)
  exact steerBoxes1_wellFormed (consts1 d.k1 d.pd)
      (valid1 d.W hst.hW hst.hP hst.hPW d.N1 d.k (hk d hst))
    (stageSetup_zero_p d.pd) hdet hlen hz2

/-- A state in the recovered blend boxes of the record is in the recovered first-stage blend run
data. -/
private theorem B_recovered_of {d : LeafData} {R : LeafData → StageBoxLists}
    (hR : IsFirstStage (R d) d.k1 d.pd)
    {y : StageState 1} (h : ((R d).bBoxes d.pd 0).InRecovered y) :
    (runData1 (consts1 d.k1 d.pd) (consts1 d.k1 d.pd).taMax).B.Recovered y := by
  rw [bBoxes_eq hR] at h
  exact (Boxes.toRunData_recovered _ _).2 h

/-- A state in the recovered growth boxes of the record is in the recovered first-stage growth run
data. -/
private theorem G_recovered_of {d : LeafData} {R : LeafData → StageBoxLists}
    (hR : IsFirstStage (R d) d.k1 d.pd)
    {y : StageState 1} (h : ((R d).gBoxes d.pd 0).InRecovered y) :
    (runData1 (consts1 d.k1 d.pd) (consts1 d.k1 d.pd).taMax).G.Recovered y := by
  rw [gBoxes_eq hR] at h
  exact (Boxes.toRunData_recovered _ _).2 h

/-- A state in the assumed steer boxes of the record is in the assumed first-stage steer run
data. -/
private theorem st_assumed_of {d : LeafData} {R : LeafData → StageBoxLists}
    (hR : IsFirstStage (R d) d.k1 d.pd)
    {y : StageState 1} (h : ((R d).sBoxes d.pd 0).InAssumed y) :
    (runData1 (consts1 d.k1 d.pd) (consts1 d.k1 d.pd).taMax).St.Assumed y := by
  rw [sBoxes_eq hR] at h
  exact (Boxes.toRunData_assumed _ _).2 h

/-- A state in the recovered first-stage steer run data is in the recovered steer boxes of the
record. -/
private theorem st_inRecovered_of {d : LeafData} {R : LeafData → StageBoxLists}
    (hR : IsFirstStage (R d) d.k1 d.pd)
    {y : StageState 1}
    (h : (runData1 (consts1 d.k1 d.pd) (consts1 d.k1 d.pd).taMax).St.Recovered y) :
    ((R d).sBoxes d.pd 0).InRecovered y := by
  rw [sBoxes_eq hR]
  exact (Boxes.toRunData_recovered _ _).1 h

/-- A state in the recovered steer boxes of the record is in the recovered first-stage steer run
data. -/
private theorem st_recovered_of {d : LeafData} {R : LeafData → StageBoxLists}
    (hR : IsFirstStage (R d) d.k1 d.pd)
    {y : StageState 1} (h : ((R d).sBoxes d.pd 0).InRecovered y) :
    (runData1 (consts1 d.k1 d.pd) (consts1 d.k1 d.pd).taMax).St.Recovered y := by
  rw [sBoxes_eq hR] at h
  exact (Boxes.toRunData_recovered _ _).2 h

/-- The initial steer head of the first stage. -/
theorem firstStage_initSteer (R : LeafData → StageBoxLists) (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P) :
    LemSOneInitS R := by
  intro d hst
  dsimp only [AtStage.InitS]
  intro _ _ _ _ _ hB
  exact st_inRecovered_of (hR d)
    (Stage1LeavesSteer.initS d.pd.pr d.pd.th (ties1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k d.k1)
      (letterFacts1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k (hk d hst)) (consts1 d.k1 d.pd).taMax
      (fun t ht ↦ B_recovered_of (hR d) (hB t ht)))

/-- In `OneStanding`, a steer run in the assumed steer boxes stays in the steer box with
`psi ∈ [0, psiPlus]`. -/
private theorem recoverS_core {d : LeafData} (hst : OneStanding d) (hkd : d.k1.Valid d.P)
    {R : LeafData → StageBoxLists} (hR : IsFirstStage (R d) d.k1 d.pd)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd 0).tin (Readout.stageSetup d.pd 0).thor,
      ((R d).gBoxes d.pd 0).InRecovered
      ((Readout.stageSetup d.pd 0).virtualGrowth d.pd.pr d.pd.th t))
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th) ((Readout.stageSetup d.pd 0).t1
      d.pd.pr d.pd.th),
      ((R d).bBoxes d.pd 0).InRecovered ((Readout.stageSetup d.pd 0).preSteer d.pd.pr d.pd.th t))
    {l : ℝ} (hl : l ∈ Icc 0 (Readout.stageSetup d.pd 0).inp.lamMax) {c : ℝ}
    (hc : c ∈ Icc ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd 0).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd 0).fieldAt d.pd.pr d.pd.th l)
      ((Readout.stageSetup d.pd 0).U d.pd.th) ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) c x)
    (hx0 : x ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd 0).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th))
    (hass : ∀ t ∈ Icc ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) c,
      ((R d).sBoxes d.pd 0).InAssumed (x t)) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) c,
      x t ∈ Stage1SteerSet.box 0 (consts1 d.k1 d.pd).psiPlus (consts1 d.k1 d.pd).thetaLo
        (consts1 d.k1 d.pd).thetaHi
          (consts1 d.k1 d.pd).omegaLo (consts1 d.k1 d.pd).omegaHi ∧
        (x t).psi ∈ Icc 0 (consts1 d.k1 d.pd).psiPlus := by
  intro t ht
  exact (st_recovered_iff _ _ _).1
    (Stage1LeavesSteer.recoverS d.pd.pr d.pd.th (ties1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k d.k1)
      (letterFacts1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k hkd) (consts1 d.k1 d.pd).taMax
      (fun s hs ↦ G_recovered_of hR (hG s hs)) (fun s hs ↦ B_recovered_of hR (hB s hs)) l hl c hc x
      hsol hx0 (fun s hs ↦ st_assumed_of hR (hass s hs)) t ht)

/-- The lower steer recovery heads of the first stage. -/
theorem firstStage_recoverSteerLower (R : LeafData → StageBoxLists)
    (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P)
    (n : ℕ) : LemSOneRecoverSLower R n := by
  intro d hst
  dsimp only [AtStage.RecoverSLower]
  intro hn hG _ _ _ _ hB l hl c hc x hsol hx0 hass t ht
  have hl1 : (R d).steer d.pd 0 = [psiBox (consts1 d.k1 d.pd)] := (hR d).steer_eq
  rw [get_of_eq_singleton hl1 hn]
  exact ((recoverS_core hst (hk d hst) (hR d) hG hB hl hc hsol hx0 hass) t ht).2.1

/-- The upper steer recovery heads of the first stage. -/
theorem firstStage_recoverSteerUpper (R : LeafData → StageBoxLists)
    (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P)
    (n : ℕ) : LemSOneRecoverSUpper R n := by
  intro d hst
  dsimp only [AtStage.RecoverSUpper]
  intro hn hG _ _ _ _ hB l hl c hc x hsol hx0 hass t ht
  have hl1 : (R d).steer d.pd 0 = [psiBox (consts1 d.k1 d.pd)] := (hR d).steer_eq
  rw [get_of_eq_singleton hl1 hn]
  exact ((recoverS_core hst (hk d hst) (hR d) hG hB hl hc hsol hx0 hass) t ht).2.2

/-- The compact steer recovery head of the first stage. -/
theorem firstStage_recoverSteerCompact (R : LeafData → StageBoxLists)
    (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P) : LemSOneRecoverSCompact R := by
  intro d hst
  dsimp only [AtStage.RecoverSCompact]
  intro hG _ _ _ _ hB l hl
  rw [sBoxes_eq (hR d)]
  intro c hc x hsol hx0 hass t ht
  have hass' : ∀ s ∈ Icc ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) c,
      ((R d).sBoxes d.pd 0).InAssumed (x s) := by
    rw [sBoxes_eq (hR d)]; exact hass
  exact ((recoverS_core hst (hk d hst) (hR d) hG hB hl hc hsol hx0 hass') t ht).1

/-- In `OneStanding`, `tin ≤ ta ≤ t1` in the first stage. -/
private theorem times1 {d : LeafData} (h : OneStanding d) :
    (Readout.stageSetup d.pd 0).tin ≤ (Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th ∧
      (Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th ≤
        (Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th := by
  have hN1pos : 0 < d.N1 := by linarith [h.hN1]
  have hta : (Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd 0).tin (Readout.stageSetup d.pd 0).thor :=
    Stage1LeavesHeads.ta_mem_one (W := d.W) (P := d.P) (N1 := d.N1) (k := d.k) h.hW h.hP h.hL1
  refine ⟨hta.1, ?_⟩
  change _ ≤ (Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th +
    (Readout.stageSetup d.pd 0).inp.blendLen / (Readout.stageSetup d.pd 0).inp.Gam
  have hb : (Readout.stageSetup d.pd 0).inp.blendLen = 1 := rfl
  have hG : 0 < (Readout.stageSetup d.pd 0).inp.Gam :=
    Stage1LeavesHeads.Gam_one_pos (W := d.W) (P := d.P) (N1 := d.N1) (k := d.k) h.hP
  rw [hb]
  exact le_add_of_nonneg_right (one_div_pos.mpr hG).le

/-- In `OneStanding`, after recovered runs the landing function of the first stage is negative at
`0` and nonnegative at `lamMax`. -/
private theorem signs_core {d : LeafData} (hst : OneStanding d) (hkd : d.k1.Valid d.P)
    {R : LeafData → StageBoxLists} (hR : IsFirstStage (R d) d.k1 d.pd)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd 0).ta d.pd.pr d.pd.th) ((Readout.stageSetup d.pd 0).t1
      d.pd.pr d.pd.th),
      ((R d).bBoxes d.pd 0).InRecovered ((Readout.stageSetup d.pd 0).preSteer d.pd.pr d.pd.th t))
    (hfam : ∀ l ∈ Icc 0 (Readout.stageSetup d.pd 0).inp.lamMax,
      ODE.SolvesOn ((Readout.stageSetup d.pd 0).fieldAt d.pd.pr d.pd.th l)
        ((Readout.stageSetup d.pd 0).U d.pd.th) (Readout.stageSetup d.pd 0).tin
        ((Readout.stageSetup d.pd 0).tb d.pd.pr d.pd.th)
          ((Readout.stageSetup d.pd 0).family d.pd.pr d.pd.th l) ∧
        EqOn ((Readout.stageSetup d.pd 0).family d.pd.pr d.pd.th l)
          ((Readout.stageSetup d.pd 0).preSteer d.pd.pr d.pd.th)
          (Icc (Readout.stageSetup d.pd 0).tin ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th)) ∧
        ∀ t ∈ Icc ((Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th) ((Readout.stageSetup d.pd 0).tb
          d.pd.pr d.pd.th),
          ((R d).sBoxes d.pd 0).InRecovered
            ((Readout.stageSetup d.pd 0).family d.pd.pr d.pd.th l t)) :
    (Readout.stageSetup d.pd 0).landing d.pd.pr d.pd.th 0 < 0 ∧
    0 ≤ (Readout.stageSetup d.pd 0).landing d.pd.pr d.pd.th
    (Readout.stageSetup d.pd 0).inp.lamMax := by
  obtain ⟨h1, h2⟩ := times1 hst
  have h01 : (Readout.stageSetup d.pd 0).tin ≤ (Readout.stageSetup d.pd 0).t1 d.pd.pr d.pd.th :=
    h1.trans h2
  exact Stage1LeavesSteer.signs_one d.pd.pr d.pd.th
      (ties1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k d.k1)
    (letterFacts1 d.W hst.hW hst.hP hst.hPW hst.hN1 d.k hkd) (consts1 d.k1 d.pd).taMax
    (fun l hl ↦ (hfam l hl).1.mono h01 le_rfl)
    (fun l hl ↦ (hfam l hl).2.1 ⟨h01, le_rfl⟩)
    (fun t ht ↦ B_recovered_of hR (hB t ht))
    (fun l hl t ht ↦ st_recovered_of hR ((hfam l hl).2.2 t ht))

/-- The head for the sign of the landing function at `0`. -/
theorem firstStage_signsZero (R : LeafData → StageBoxLists) (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P) :
    LemSOneSignsZero R := by
  intro d hst
  dsimp only [AtStage.SignsZero]
  intro _ _ _ _ _ hB hfam
  exact (signs_core hst (hk d hst) (hR d) hB hfam).1

/-- The head for the sign of the landing function at `lamMax`. -/
theorem firstStage_signsMax (R : LeafData → StageBoxLists) (hR : ∀ d, IsFirstStage (R d) d.k1 d.pd)
    (hk : ∀ d, OneStanding d → d.k1.Valid d.P) :
    LemSOneSignsMax R := by
  intro d hst
  dsimp only [AtStage.SignsMax]
  intro _ _ _ _ _ hB hfam
  exact (signs_core hst (hk d hst) (hR d) hB hfam).2

/-- The record `recordOf` uses the first-stage lists at stage `0`. -/
theorem isFirstStage_recordOf (d : LeafData) : IsFirstStage (recordOf d) d.k1 d.pd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Stage1Standing
end StageAux
end Skeleton
end AffineCore
