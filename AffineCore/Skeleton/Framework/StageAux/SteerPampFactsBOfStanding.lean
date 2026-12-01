/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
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
# Bounds on the top amplitude during the steer, from standing

Two facts about the amplitude `Pamp` of the newest layer during the steer, from the pre-standing and
the box constants built from the letters. During the dip the slope can turn negative, and the
amplitude can shrink at most by a factor `e^{-θ tan θ}`. `s11_dip_of_letters2` finds such a
`θ < π/2` and shows that the recovered floor `pTopLoR` of the steer lies below the blend floor times
this factor. Over the whole steer the amplitude grows at most by
`e^{a_max · slope_max · steerLen / Γ}`, with the ceilings `acoefHiSteer` and `slopeHiSteer` of
`SteerAcoefState`, and `s11_pTop_upper_of_letters2` shows that the blend ceiling times this factor
stays below the steer ceiling `pTopHiR`.

The intermediate results reduce these to the smallness of `εs`: the squared dip bound
`spf_dip_sq_le_of_dipB_small`, the positive floor of the top coefficient
(`s11_floor_num_pos_of_letters2`), the exponent bound `s11_pTop_exponent_le` and its comparison with
`steerPTopExp` (`spf_KP_le_steerPTopExp`), and the values of the constants (`spf_values`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.SteerPampFactsBOfStanding

open AffineCore.Leaves AffineCore.Protocol AffineCore.Skeleton.StageAux.GrowthPlanting
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.SteerAcoefState

/-- `(4/5) tan(4/5) ≤ 1`. -/
private theorem spf_dipAngle_tan_le : (4 / 5 : ℝ) * Real.tan (4 / 5) ≤ 1 := by
  have hlt : (4 / 5 : ℝ) < Real.pi / 2 := by have := Real.pi_gt_three; linarith
  have hcos : 0 < Real.cos (4 / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  have hc : (17 / 25 : ℝ) ≤ Real.cos (4 / 5) := by cega
  have hs : Real.sin (4 / 5) ≤ 4 / 5 := Real.sin_le (by norm_num)
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_one hcos]
  nlinarith

/-- From the squared dip bound `acoefHiSteer · N lamMax lenHiA H2 ≤ (4/5)^2 (Lam Γ)^2` there are
`c₀ > 0` and `θ ∈ (0, π/2)` with `c₀ acoefHiSteer / (Lam Γ) ≤ θ`,
`N lamMax lenHiA H2 ≤ c₀^2 acoefHiSteer`, and `pTopLoR ≤ pTopLoR(blend) e^{-θ tan θ}`. -/
private theorem s11_dip_of_standing {d : LeafData}
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hA : 0 < acoefHiSteer d.cS d.pd d.j)
    (hΛ : 0 < (Readout.stageSetup d.pd d.j).inp.Lam)
    (hΓ : 0 < (Readout.stageSetup d.pd d.j).inp.Gam)
    (hdip : acoefHiSteer d.cS d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2)) ≤
      (4 / 5) ^ 2 *
        ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) ^ 2) :
    ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * acoefHiSteer d.cS d.pd d.j *
          (1 / ((Readout.stageSetup d.pd d.j).inp.Lam *
            (Readout.stageSetup d.pd d.j).inp.Gam)) ≤ θ ∧
      (Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) ≤
        c₀ * (c₀ * acoefHiSteer d.cS d.pd d.j) ∧
      d.cS.pTopLoR ≤ d.cB.pTopLoR * Real.exp (-(θ * Real.tan θ)) := by
  set A := acoefHiSteer d.cS d.pd d.j
  set G := (Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam
  have hGpos : 0 < G := mul_pos hΛ hΓ
  have hlt : (4 / 5 : ℝ) < Real.pi / 2 := by have := Real.pi_gt_three; linarith
  refine ⟨4 / 5, 4 / 5 * G / A, by positivity, by norm_num, hlt, ?_, ?_, ?_⟩
  · rw [one_div, show 4 / 5 * G / A * A * G⁻¹ = (4 / 5 : ℝ) by field_simp]
  · have hc : 4 / 5 * G / A * (4 / 5 * G / A * A) = (4 / 5 : ℝ) ^ 2 * G ^ 2 / A := by grind
    rw [hc, le_div_iff₀ hA, mul_comm]
    exact hdip
  · rw [hcSeq, hcBeq]
    simp only [SteerBoxConsts.ofLetters, BlendBoxConsts.ofLetters, one_mul]
    exact Real.exp_le_exp.2 (by linarith [spf_dipAngle_tan_le])

/-- The numerator of `acoefLoSteer` is positive in the pre-standing, when
`εs (3 + 2 aOldTolA) < (1 - aPrevTolA) vthTopLoA (2/π)` and `0 < vthTopLoA ≤ 1`. -/
private theorem s11_floor_num_pos_of_standing {d : LeafData} (hst : PreStanding d)
    (hv : 0 < d.cS.vthTopLoA) (hv1 : d.cS.vthTopLoA ≤ 1)
    (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA) (haPrev : d.cS.carried.aPrevTolA ≤ 1)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    0 < (1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin (d.cS.vthTopLoA * tiltScaleAt d.pd d.j) -
        |(setupAt d.pd d.j).P.A0| - oldMassS d.cS d.pd d.j := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hsig : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    have h := (Bridge.readout_sigma_succ d.W d.P d.N1 d.k (d.j - 1)).symm
    rw [show d.j - 1 + 1 = d.j by omega] at h; exact h
  have hs : tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change Readout.tiltS d.pd d.j = (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hA0 : (setupAt d.pd d.j).P.A0 = d.P.A0 := ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  rw [hsig, hs, hA0, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
  set σ := d.S.sigma d.j
  set s := d.S.sTilt d.P d.N1 d.k (d.j + 1)
  set L := logGain d.P d.N1 d.k (d.j + 1)
  have hσ : 0 < σ := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < s := hst.sched.sTilt_pos
  obtain ⟨hsε, hL1⟩ := sTilt_le_epsS hst
  have hL : 0 < L := hst.sched.logGain_pos
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hA := A0_le_sigma_sq_tilt hst
  have hM := oldMassS_le hst haOld
  have hcoefM : (1 + d.cS.carried.aOldTolA) * (d.epsS / ((1 - d.epsS ^ 2) * L)) ≤
      (1 + d.cS.carried.aOldTolA) * (2 * d.epsS) := by
    apply mul_le_mul_of_nonneg_left _ haOld
    rw [div_le_iff₀ (mul_pos h1ε hL)]
    nlinarith
  have hσs : 0 < σ ^ 2 * s := mul_pos (pow_pos hσ 2) hs0
  have hM' : oldMassS d.cS d.pd d.j ≤ (1 + d.cS.carried.aOldTolA) * (2 * d.epsS) * (σ ^ 2 * s) :=
    le_trans hM (mul_le_mul_of_nonneg_right hcoefM hσs.le)
  have hvs : d.cS.vthTopLoA * s ≤ Real.pi / 2 := by
    have : d.cS.vthTopLoA * s ≤ 1 * (1 / 2) := mul_le_mul hv1 (le_trans hsε hεh) hs0.le zero_le_one
    have := Real.pi_gt_three; linarith
  have hsin : 2 / Real.pi * (d.cS.vthTopLoA * s) ≤ Real.sin (d.cS.vthTopLoA * s) :=
    Real.mul_le_sin (mul_nonneg hv.le hs0.le) hvs
  have hmain : (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi) * (σ ^ 2 * s) ≤
      (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s) := by
    have h1a : 0 ≤ 1 - d.cS.carried.aPrevTolA := by linarith
    calc (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi) * (σ ^ 2 * s)
        = (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * (2 / Real.pi * (d.cS.vthTopLoA * s)) := by ring
      _ ≤ (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s) :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg h1a (sq_nonneg _))
  have hgap : d.epsS * (σ ^ 2 * s) + (1 + d.cS.carried.aOldTolA) * (2 * d.epsS) * (σ ^ 2 * s) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi) * (σ ^ 2 * s) := by
    have := mul_lt_mul_of_pos_right hlet hσs
    linarith
  linarith

/-- The ceiling `acoefHiSteer` is positive in the pre-standing. -/
private theorem spf_acoefHiSteer_pos {d : LeafData} (hst : PreStanding d)
    (haPrev : 0 ≤ 1 + d.cS.carried.aPrevTolA) (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA)
    (hvhi0 : 0 ≤ d.cS.vthTopHiA) (hvhi : d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi)
    (hlen : 0 < d.cS.lenLoA) : 0 < acoefHiSteer d.cS d.pd d.j := by
  have hj := hst.one_le
  unfold acoefHiSteer
  have hN : 0 < (setupAt d.pd d.j).inp.Nlay := by
    change 0 < (Readout.inputs d.pd d.j).Nlay
    rw [inputs_Nlay_eq]; exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hs : 0 ≤ tiltScaleAt d.pd d.j := by
    change 0 ≤ Readout.tiltS d.pd d.j
    rw [show Readout.tiltS d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) from by
      change _ = (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
      rw [ReadoutDict.readout_sTilt_succ]; rfl]
    exact hst.sched.sTilt_pos.le
  have hsin : 0 ≤ Real.sin (d.cS.vthTopHiA * tiltScaleAt d.pd d.j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hvhi0 hs) hvhi
  have hA0 : 0 < |(setupAt d.pd d.j).P.A0| := by
    rw [show (setupAt d.pd d.j).P.A0 = d.P.A0 from
      ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j]
    exact abs_pos.2 (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0).ne'
  have hM : 0 ≤ oldMassS d.cS d.pd d.j := by
    unfold oldMassS
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  apply div_pos _ (mul_pos hN hlen)
  have : 0 ≤ (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
      Real.sin (d.cS.vthTopHiA * tiltScaleAt d.pd d.j) :=
    mul_nonneg (mul_nonneg haPrev (sq_nonneg _)) hsin
  linarith

/-- The squared dip bound `acoefHiSteer · N lamMax lenHiA H2 ≤ (4/5)^2 (Lam Γ)^2` from the smallness
`2π ((1 + aPrevTolA) 2 Cvth + vthTopLoA) εs ≤ 16/25`. -/
theorem spf_dip_sq_le_of_dipB_small {d : LeafData} (hst : PreStanding d)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hv : 0 < d.cS.vthTopLoA) (hv1 : d.cS.vthTopLoA ≤ 1)
    (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA) (haPrev0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haPrev : d.cS.carried.aPrevTolA ≤ 1)
    (hfloorLet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi))
    (hH2 : 0 ≤ d.P.H2)
    (hdipB : 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + d.cS.vthTopLoA) * d.epsS ≤
      16 / 25) :
    acoefHiSteer d.cS d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2)) ≤
      (4 / 5) ^ 2 *
        ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) ^ 2 := by
  have hj := hst.one_le
  have hvhiV : d.cS.vthTopHiA = 2 * d.W.Cvth := by rw [hcSeq]; rfl
  have hloV : d.cS.lenLoA = 1 / 2 := by rw [hcSeq]; rfl
  have hhiV : d.cS.lenHiA = 2 := by rw [hcSeq]; rfl
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hvhi0 : 0 ≤ d.cS.vthTopHiA := by rw [hvhiV]; positivity
  have hlen : 0 < d.cS.lenLoA := by rw [hloV]; norm_num
  have hsig : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    have h := (Bridge.readout_sigma_succ d.W d.P d.N1 d.k (d.j - 1)).symm
    rw [show d.j - 1 + 1 = d.j by omega] at h; exact h
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hs : tiltScaleAt d.pd d.j = (Readout.stageSetup d.pd d.j).inp.sAngle := rfl
  have hΛ : (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    have e : (Readout.inputs d.pd d.j).Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).Lam = _
    rw [e]; exact ScheduleAux.steerRate_eq d.P (d.j + 1) (by omega) _
  have hΓ : (Readout.stageSetup d.pd d.j).inp.Gam =
      d.S.sigma d.j * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hsA]
    have e : (Readout.inputs d.pd d.j).Gam =
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).Gam = _
    rw [e]; rfl
  have hlmax : (Readout.stageSetup d.pd d.j).inp.lamMax =
      d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hΛ, hsA]
    have e : (Readout.inputs d.pd d.j).lamMax =
        (Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_lamMax_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).lamMax = _
    rw [e]
    change steerRange d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j + 1 - 2))
      (d.S.sigma (d.j + 1 - 1)) = _
    unfold steerRange SkeletonReadout.sTilt
    rw [ite_eq_right (by omega)]
  set σ := d.S.sigma d.j
  set s := (Readout.stageSetup d.pd d.j).inp.sAngle
  set κ := Real.sin s
  set L := logGain d.P d.N1 d.k (d.j + 1)
  set N := (Readout.stageSetup d.pd d.j).inp.Nlay
  have hσ : 0 < σ := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < s := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : s ≤ d.epsS := by rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsπ : s ≤ Real.pi / 2 := by
    have := hst.hsmall.epss_le_half; have := Real.pi_gt_three; linarith
  have hκ0 : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  have hjordan : s ≤ Real.pi / 2 * κ := by
    have := Real.mul_le_sin hs0.le hsπ
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at this
    nlinarith [Real.pi_pos]
  have hL : 0 < L := hst.sched.logGain_pos
  have hN : 0 < N := by
    change 0 < (Readout.inputs d.pd d.j).Nlay
    rw [inputs_Nlay_eq]; exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hS5 : d.P.cLam * d.P.H2 ≤ d.epsS * L := by
    have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
    exact ((hall.2.2.2.2.1).1 (d.j + 1) (by omega) le_rfl).2.2.2.2.2
  set B := (1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA with hB
  have hB0 : 0 ≤ B := by positivity
  have hfloor := s11_floor_num_pos_of_standing hst hv hv1 haOld haPrev hfloorLet
  rw [hsig] at hfloor
  have hnum : (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin (d.cS.vthTopHiA * tiltScaleAt d.pd d.j) +
      |(setupAt d.pd d.j).P.A0| + oldMassS d.cS d.pd d.j ≤ σ ^ 2 * s * B := by
    rw [hsig, hs]
    have h1 : Real.sin (d.cS.vthTopHiA * s) ≤ d.cS.vthTopHiA * s :=
      Real.sin_le (mul_nonneg hvhi0 hs0.le)
    have h2 : Real.sin (d.cS.vthTopLoA * s) ≤ d.cS.vthTopLoA * s :=
      Real.sin_le (mul_nonneg hv.le hs0.le)
    have h3 : (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s) ≤
        σ ^ 2 * (d.cS.vthTopLoA * s) := by
      have : (1 - d.cS.carried.aPrevTolA) * σ ^ 2 ≤ σ ^ 2 := by nlinarith [sq_nonneg σ, haPrev0]
      calc (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s)
          ≤ (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * (d.cS.vthTopLoA * s) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (sq_nonneg _))
        _ ≤ σ ^ 2 * (d.cS.vthTopLoA * s) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg hv.le hs0.le)
    have h4 : (1 + d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopHiA * s) ≤
        (1 + d.cS.carried.aPrevTolA) * σ ^ 2 * (d.cS.vthTopHiA * s) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (sq_nonneg _))
    rw [hs] at hfloor
    calc _ ≤ (1 + d.cS.carried.aPrevTolA) * σ ^ 2 * (d.cS.vthTopHiA * s) +
          σ ^ 2 * (d.cS.vthTopLoA * s) := by linarith
      _ = σ ^ 2 * s * B := by rw [hB]; ring
  have hA : acoefHiSteer d.cS d.pd d.j ≤ σ ^ 2 * s * B / (N * d.cS.lenLoA) := by
    unfold acoefHiSteer
    exact div_le_div_of_nonneg_right hnum (mul_pos hN hlen).le
  rw [hlmax, hΛ, hΓ, hhiV]
  have hX0 : 0 ≤ N * (d.P.cLam * L * κ * 2 * d.P.H2) := by
    have := hst.hP.cLam_pos; positivity
  calc acoefHiSteer d.cS d.pd d.j * (N * (d.P.cLam * L * κ * 2 * d.P.H2))
      ≤ σ ^ 2 * s * B / (N * d.cS.lenLoA) * (N * (d.P.cLam * L * κ * 2 * d.P.H2)) :=
        mul_le_mul_of_nonneg_right hA hX0
    _ = 4 * σ ^ 2 * κ * L * (s * (B * (d.P.cLam * d.P.H2))) := by grind
    _ ≤ 4 * σ ^ 2 * κ * L * (Real.pi / 2 * κ * (B * (d.epsS * L))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hjordan (mul_le_mul_of_nonneg_left hS5 hB0) (by
          have := hst.hP.cLam_pos; positivity) (by positivity)
    _ = (2 * Real.pi * B * d.epsS) * (L * (σ * κ)) ^ 2 := by ring
    _ ≤ 16 / 25 * (L * (σ * κ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [hB, hvhiV]
        calc 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * (2 * d.W.Cvth) + d.cS.vthTopLoA) *
              d.epsS
            = 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + d.cS.vthTopLoA) *
              d.epsS := by linarith
          _ ≤ 16 / 25 := hdipB
    _ = (4 / 5) ^ 2 * (L * (σ * κ)) ^ 2 := by norm_num

/-- The conclusion of `s11_dip_of_standing` under the smallness condition of
`spf_dip_sq_le_of_dipB_small`. -/
private theorem s11_dip_of_dipB_small {d : LeafData} (hst : PreStanding d)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hv : 0 < d.cS.vthTopLoA) (hv1 : d.cS.vthTopLoA ≤ 1)
    (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA) (haPrev0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haPrev : d.cS.carried.aPrevTolA ≤ 1)
    (hvhi : d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2)
    (hfloorLet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi))
    (hH2 : 0 ≤ d.P.H2)
    (hdipB : 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + d.cS.vthTopLoA) * d.epsS ≤
      16 / 25) :
    ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * acoefHiSteer d.cS d.pd d.j *
          (1 / ((Readout.stageSetup d.pd d.j).inp.Lam *
            (Readout.stageSetup d.pd d.j).inp.Gam)) ≤ θ ∧
      (Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) ≤
        c₀ * (c₀ * acoefHiSteer d.cS d.pd d.j) ∧
      d.cS.pTopLoR ≤ d.cB.pTopLoR * Real.exp (-(θ * Real.tan θ)) := by
  have hj := hst.one_le
  have hvhiV : d.cS.vthTopHiA = 2 * d.W.Cvth := by rw [hcSeq]; rfl
  have hloV : d.cS.lenLoA = 1 / 2 := by rw [hcSeq]; rfl
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hvhi0 : 0 ≤ d.cS.vthTopHiA := by rw [hvhiV]; positivity
  have hlen : 0 < d.cS.lenLoA := by rw [hloV]; norm_num
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hΛ : (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    have e : (Readout.inputs d.pd d.j).Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).Lam = _
    rw [e]; exact ScheduleAux.steerRate_eq d.P (d.j + 1) (by omega) _
  have hΓ : (Readout.stageSetup d.pd d.j).inp.Gam =
      d.S.sigma d.j * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hsA]
    have e : (Readout.inputs d.pd d.j).Gam =
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).Gam = _
    rw [e]; rfl
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hκ0 := Real.sin_pos_of_pos_of_lt_pi hs0 (by
    have := hst.hsmall.epss_le_half; have := Real.pi_gt_three; linarith)
  have hΛp : 0 < (Readout.stageSetup d.pd d.j).inp.Lam := by rw [hΛ]; exact hst.sched.logGain_pos
  have hΓp : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    rw [hΓ]; exact mul_pos (hst.hH.sigma_pos d.j (by omega)) hκ0
  exact s11_dip_of_standing hcBeq hcSeq
    (spf_acoefHiSteer_pos hst (by linarith) haOld hvhi0 (by linarith [hvhi, Real.pi_pos]) hlen)
    hΛp hΓp (spf_dip_sq_le_of_dipB_small hst hcSeq hv hv1 haOld haPrev0 haPrev hfloorLet hH2
      hdipB)

/-- `vthTopLoA s_j ≥ 0` when `vthTopLoA ≥ 0`. -/
private theorem s11_vthTopLo_nonneg_of_standing {d : LeafData} (hst : PreStanding d)
    (hv : 0 ≤ d.cS.vthTopLoA) : 0 ≤ d.cS.vthTopLoA * tiltScaleAt d.pd d.j := by
  rw [TrackLettersOfStanding.tiltScaleAt_eq]
  exact mul_nonneg hv hst.sched.sTilt_pos.le

/-- For the steer constants `ofLetters` and a compatible design, `vthTopHiA s_j ≤ π/2`. -/
theorem s11_vthTopHi_le_of_standing {d : LeafData} (hst : PreStanding d)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) (hPW : d.P.Compatible d.W) :
    d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2 := by
  rw [TrackLettersOfStanding.tiltScaleAt_eq, hcSeq]
  change 2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ Real.pi / 2
  have hs0 := hst.sched.sTilt_pos.le
  have hsε := (sTilt_le_epsS hst).1
  have hcos := hst.hsmall.blend_cos
  have hCφ : 0 < d.W.Cphi :=
    lt_trans (mul_pos hst.hP.cLam_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_H2)) hPW.Cphi_gt
  have hCϑ : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hπ := Real.pi_gt_three
  calc 2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ 2 * d.W.Cvth * d.epsS :=
      mul_le_mul_of_nonneg_left hsε (by positivity)
    _ ≤ Real.pi / 2 := by nlinarith

/-- The conclusion of `s11_dip_of_standing` under `32/π (4 Cvth + 1/2) εs ≤ 1`. -/
private theorem s11_dip_of_letters {d : LeafData} (hst : PreStanding d)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hv : 0 < d.cS.vthTopLoA) (hvhalf : d.cS.vthTopLoA ≤ 1 / 2)
    (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA) (haPrev0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haPrev : d.cS.carried.aPrevTolA ≤ 1)
    (hvhi : d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2)
    (hfloorLet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi))
    (hH2 : 0 ≤ d.P.H2)
    (hdipB_small : 32 / Real.pi * (4 * d.W.Cvth + 1 / 2) * d.epsS ≤ 1) :
    ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * acoefHiSteer d.cS d.pd d.j *
          (1 / ((Readout.stageSetup d.pd d.j).inp.Lam *
            (Readout.stageSetup d.pd d.j).inp.Gam)) ≤ θ ∧
      (Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) ≤
        c₀ * (c₀ * acoefHiSteer d.cS d.pd d.j) ∧
      d.cS.pTopLoR ≤ d.cB.pTopLoR * Real.exp (-(θ * Real.tan θ)) := by
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hεs := hst.hεs
  have hπ := Real.pi_pos
  have hπ2 : Real.pi < 3.15 := Real.pi_lt_d2
  refine s11_dip_of_dipB_small hst hcBeq hcSeq hv (by linarith) haOld haPrev0 haPrev hvhi hfloorLet
    hH2 ?_
  have hb : (1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + d.cS.vthTopLoA ≤
      4 * d.W.Cvth + 1 / 2 := by nlinarith
  have hx : (4 * d.W.Cvth + 1 / 2) * d.epsS ≤ Real.pi / 32 := by
    rw [div_mul_eq_mul_div, mul_comm, ← mul_div_assoc, div_le_one hπ] at hdipB_small
    linarith
  calc 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + d.cS.vthTopLoA) * d.epsS
      ≤ 2 * Real.pi * ((4 * d.W.Cvth + 1 / 2) * d.epsS) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hεs.le) (by positivity)
    _ ≤ 2 * Real.pi * (Real.pi / 32) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 16 / 25 := by nlinarith

/-- Arithmetic for the growth exponent: if `0 ≤ a ≤ a₁ σ^2 s`, `0 ≤ U ≤ (N/σ) u₁` and
`0 ≤ T ≤ (1 + e)/(σ s)`, then `a/(N ℓ) · U · T ≤ (1 + e)(a₁/ℓ) u₁`. -/
private theorem spf_pTop_real {σ sn N ℓ a a₁ U u₁ T e : ℝ} (hσ : 0 < σ) (hsn : 0 < sn) (hN : 0 < N)
    (hℓ : 0 < ℓ) (ha0 : 0 ≤ a) (ha : a ≤ a₁ * (σ ^ 2 * sn)) (hU0 : 0 ≤ U) (hU : U ≤ N / σ * u₁)
    (hT0 : 0 ≤ T) (hT : T ≤ (1 + e) / (σ * sn)) :
    a / (N * ℓ) * U * T ≤ (1 + e) * (a₁ / ℓ) * u₁ := by
  have hdiv : a / (N * ℓ) ≤ a₁ * (σ ^ 2 * sn) / (N * ℓ) :=
    div_le_div_of_nonneg_right ha (by positivity)
  have hdiv0 : 0 ≤ a / (N * ℓ) := div_nonneg ha0 (by positivity)
  calc a / (N * ℓ) * U * T
      ≤ a₁ * (σ ^ 2 * sn) / (N * ℓ) * (N / σ * u₁) * ((1 + e) / (σ * sn)) := by
        apply mul_le_mul (mul_le_mul hdiv hU hU0 (hdiv0.trans hdiv)) hT hT0
        exact mul_nonneg (hdiv0.trans hdiv) (hU0.trans hU)
    _ = (1 + e) * (a₁ / ℓ) * u₁ := by grind

/-- The exponent `acoefHiSteer · slopeHiSteer · steerLen / Γ` of the growth of the top amplitude
over the steer is at most `π V (rHiR (1 + δ/4) + lenHiA (π/2 phiTopHiR + cLam H2)) / lenLoA` with
`V = (1 + aPrevTolA) vthTopHiA + vthTopLoA`, given the window `ustar ≤ (1 + δ/4) N / σ` of the
planting slope and a positive floor numerator. -/
private theorem s11_pTop_exponent_le {d : LeafData} (hst : PreStanding d) {δ : ℝ}
    (hus0 : ustarAt d.pd d.j ≤ (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hfloor : 0 < (1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin (d.cS.vthTopLoA * tiltScaleAt d.pd d.j) -
      |(setupAt d.pd d.j).P.A0| - SteerAcoefState.oldMassS d.cS d.pd d.j)
    (hvHile : d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2)
    (hvLo : 0 ≤ d.cS.vthTopLoA) (hvHi : 0 ≤ d.cS.vthTopHiA)
    (haP0 : 0 ≤ d.cS.carried.aPrevTolA) (haP1 : d.cS.carried.aPrevTolA ≤ 1)
    (haO : 0 ≤ 1 + d.cS.carried.aOldTolA)
    (hlenLo : 0 < d.cS.lenLoA) (hlenHi : 0 ≤ d.cS.lenHiA)
    (hr : 0 ≤ d.cB.rHiR) (hph : 0 ≤ d.cB.phiTopHiR) :
    SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
        SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam) ≤
      Real.pi * ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
        (d.cB.rHiR * (1 + δ / 4) +
          d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) /
        d.cS.lenLoA := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hsA : (setupAt d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have htilt : tiltScaleAt d.pd d.j = (setupAt d.pd d.j).inp.sAngle := rfl
  have hsig : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]; congr 1; omega
  have hsigR : Readout.sigma d.pd (d.j - 1) = d.S.sigma d.j := hsig
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < (setupAt d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (setupAt d.pd d.j).inp.sAngle ≤ d.epsS := by rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsπ : (setupAt d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hsin0 : 0 < Real.sin (setupAt d.pd d.j).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  have hNeq : (setupAt d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) := by rfl
  have hNpos : 0 < (setupAt d.pd d.j).inp.Nlay := by
    rw [hNeq]; exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hΓ : (setupAt d.pd d.j).inp.Gam =
      d.S.sigma d.j * Real.sin (setupAt d.pd d.j).inp.sAngle := by
    rw [hsA]
    have e : (Readout.inputs d.pd d.j).Gam =
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
    change (Readout.inputs d.pd d.j).Gam = _
    rw [e]; rfl
  have hΛ : (setupAt d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).Lam = _
    unfold LeafData.pd; rw [← ReadoutDict.readout_Lam_succ]
    change (if d.j + 1 ≤ 1 then d.P.Lambda1 else logGain d.P d.N1 d.k (d.j + 1)) = _
    rw [ite_eq_right (by omega)]
  have hL := hst.sched.logGain_pos
  have hL1 := (sTilt_le_epsS hst).2
  have hlam : (setupAt d.pd d.j).inp.lamMax =
      d.P.cLam * (setupAt d.pd d.j).inp.Lam * Real.sin (setupAt d.pd d.j).inp.sAngle := by
    change (Readout.inputs d.pd d.j).lamMax =
      d.P.cLam * (Readout.inputs d.pd d.j).Lam * Real.sin (Readout.inputs d.pd d.j).sAngle
    unfold LeafData.pd; rw [ReadoutDict.inputs_eq_scheduleOf]
    change steerRange d.P (d.j + 1) _ _ _ = d.P.cLam * steerRate d.P (d.j + 1) _ *
      Real.sin (stageTilt d.P (d.j + 1) _ _ _)
    unfold steerRange steerRate
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsteer : (setupAt d.pd d.j).inp.steerLen = 1 + 1 / (setupAt d.pd d.j).inp.Lam := by rfl
  have hjordan : (setupAt d.pd d.j).inp.sAngle ≤
      Real.pi / 2 * Real.sin (setupAt d.pd d.j).inp.sAngle := by
    have := Real.mul_le_sin hs0.le hsπ
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith
  set σ := d.S.sigma d.j
  set s := (setupAt d.pd d.j).inp.sAngle with hsdef
  set Nl := (setupAt d.pd d.j).inp.Nlay with hNdef
  set Λ := (setupAt d.pd d.j).inp.Lam with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  have hLampos : 0 < Λ := by rw [hΛ]; exact hL
  have hO : 0 ≤ SteerAcoefState.oldMassS d.cS d.pd d.j := by
    unfold SteerAcoefState.oldMassS
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hsinHi : Real.sin (d.cS.vthTopHiA * s) ≤ d.cS.vthTopHiA * s :=
    Real.sin_le (mul_nonneg hvHi hs0.le)
  have hsinLo :
      (1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s) ≤ d.cS.vthTopLoA * s := by
    have h1 : Real.sin (d.cS.vthTopLoA * s) ≤ d.cS.vthTopLoA * s :=
      Real.sin_le (mul_nonneg hvLo hs0.le)
    have hpos : 0 < (1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s) := by
      have := hfloor
      rw [hsig, htilt] at this
      have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
      have h3 : 0 < (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s) := by grind
      have e : (1 - d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopLoA * s) =
          σ ^ 2 * ((1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s)) := by ring
      rw [e] at h3
      rcases le_or_gt ((1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s)) 0 with h | h
      · exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hσ2.le h))
      · exact h
    have hsinpos : 0 < Real.sin (d.cS.vthTopLoA * s) := by
      rcases le_or_gt (Real.sin (d.cS.vthTopLoA * s)) 0 with h | h
      · exfalso
        have : (1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) h
        linarith
      · exact h
    calc (1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s)
        ≤ 1 * Real.sin (d.cS.vthTopLoA * s) :=
          mul_le_mul_of_nonneg_right (by linarith) hsinpos.le
      _ ≤ d.cS.vthTopLoA * s := by rw [one_mul]; exact h1
  have hBle : (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin (d.cS.vthTopHiA * tiltScaleAt d.pd d.j) +
      |(setupAt d.pd d.j).P.A0| + SteerAcoefState.oldMassS d.cS d.pd d.j ≤
      ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) * (Real.pi / 2) *
        (σ ^ 2 * Real.sin s) := by
    have hf := hfloor
    rw [hsig, htilt] at hf ⊢
    have haP : 0 ≤ 1 + d.cS.carried.aPrevTolA := by linarith
    have h1 : (1 + d.cS.carried.aPrevTolA) * σ ^ 2 * Real.sin (d.cS.vthTopHiA * s) ≤
        (1 + d.cS.carried.aPrevTolA) * σ ^ 2 * (d.cS.vthTopHiA * s) :=
      mul_le_mul_of_nonneg_left hsinHi (mul_nonneg haP (sq_nonneg _))
    have h2 : |(setupAt d.pd d.j).P.A0| + SteerAcoefState.oldMassS d.cS d.pd d.j ≤
        σ ^ 2 * ((1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s)) := by linarith
    have h3 : σ ^ 2 * ((1 - d.cS.carried.aPrevTolA) * Real.sin (d.cS.vthTopLoA * s)) ≤
        σ ^ 2 * (d.cS.vthTopLoA * s) := mul_le_mul_of_nonneg_left hsinLo (sq_nonneg _)
    have hA0 : 0 ≤ (1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA :=
      add_nonneg (mul_nonneg haP hvHi) hvLo
    have h4 : ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) * σ ^ 2 * s ≤
        ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) * σ ^ 2 *
          (Real.pi / 2 * Real.sin s) :=
      mul_le_mul_of_nonneg_left hjordan (mul_nonneg hA0 (sq_nonneg _))
    linarith only [h1, h2, h3, h4]
  have hB0 : 0 ≤ (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin (d.cS.vthTopHiA * tiltScaleAt d.pd d.j) +
      |(setupAt d.pd d.j).P.A0| + SteerAcoefState.oldMassS d.cS d.pd d.j := by
    refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ?_)
      (abs_nonneg _)) hO
    rw [htilt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hvHi hs0.le)
      (by rw [htilt] at hvHile; have := Real.pi_pos; linarith)
  have hu0 : 0 ≤ ustarAt d.pd d.j := by
    change 0 ≤ Readings.ustar _ _ _ _ _
    unfold Readings.ustar; exact Real.sqrt_nonneg _
  have hU : SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j ≤ Nl / σ *
      (d.cB.rHiR * (1 + δ / 4) +
        d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) := by
    unfold SteerAcoefState.slopeHiSteer
    rw [hlam, hΓ, htilt, ← hNdef, ← hΛdef]
    have hΛ0 : Λ ≠ 0 := by positivity
    have hsn0 : Real.sin s ≠ 0 := hsin0.ne'
    have t1 : d.cB.rHiR * ustarAt d.pd d.j ≤ d.cB.rHiR * ((1 + δ / 4) * (Nl / σ)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      rw [hNeq, ← hsigR]; exact hus0
    have t2 : Nl * (d.cS.lenHiA * (d.cB.phiTopHiR * s)) * (1 / (σ * Real.sin s)) ≤
        Nl / σ * (d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR)) := by
      rw [show Nl * (d.cS.lenHiA * (d.cB.phiTopHiR * s)) * (1 / (σ * Real.sin s)) =
        Nl / σ * (d.cS.lenHiA * d.cB.phiTopHiR) * (s / Real.sin s) by
          simp only [div_eq_mul_inv, mul_inv, one_mul]; ring]
      rw [show Nl / σ * (d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR)) =
        Nl / σ * (d.cS.lenHiA * d.cB.phiTopHiR) * (Real.pi / 2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hsin0]; exact hjordan
    have t3 : Nl * (d.P.cLam * Λ * Real.sin s * d.cS.lenHiA * d.P.H2) *
        (1 / (Λ * (σ * Real.sin s))) = Nl / σ * (d.cS.lenHiA * (d.P.cLam * d.P.H2)) := by grind
    have e : Nl / σ * (d.cB.rHiR * (1 + δ / 4) +
        d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) =
        d.cB.rHiR * ((1 + δ / 4) * (Nl / σ)) +
          Nl / σ * (d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR)) +
        Nl / σ * (d.cS.lenHiA * (d.P.cLam * d.P.H2)) := by ring
    rw [e, ← t3]
    linarith [t1, t2]
  have hU0 : 0 ≤ SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j := by
    unfold SteerAcoefState.slopeHiSteer
    have hlm : 0 ≤ (setupAt d.pd d.j).inp.lamMax := by
      rw [hlam]; exact mul_nonneg (mul_nonneg hst.hP.cLam_pos.le (by linarith)) hsin0.le
    have hΓ0 : 0 ≤ (setupAt d.pd d.j).inp.Gam := by rw [hΓ]; positivity
    have hH2 : 0 ≤ d.P.H2 := zero_le_one.trans hst.hP.one_le_H2
    rw [htilt]
    refine add_nonneg (add_nonneg (mul_nonneg hr hu0) (mul_nonneg (mul_nonneg hNpos.le
      (mul_nonneg hlenHi (mul_nonneg hph hs0.le))) ?_)) (mul_nonneg (mul_nonneg hNpos.le
      (mul_nonneg (mul_nonneg hlm hlenHi) hH2)) ?_)
    · rw [one_div]; exact inv_nonneg.2 hΓ0
    · rw [one_div]; exact inv_nonneg.2 (mul_nonneg hLampos.le hΓ0)
  have hT : (setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam ≤
      (1 + 1) / (σ * Real.sin s) := by
    rw [hsteer, hΓ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 1 / Λ ≤ 1 := by rw [div_le_one (by linarith)]; exact hΛ1
    linarith
  have hT0 : 0 ≤ (setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam := by
    rw [hsteer, hΓ]; positivity
  have hE := spf_pTop_real (a₁ := ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
      (Real.pi / 2)) (e := 1) hσ hsin0 hNpos hlenLo hB0 hBle hU0 hU hT0 hT
  have eK : (1 + 1) * (((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
      (Real.pi / 2) / d.cS.lenLoA) *
      (d.cB.rHiR * (1 + δ / 4) + d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) =
      Real.pi * ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
        (d.cB.rHiR * (1 + δ / 4) +
          d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) /
        d.cS.lenLoA := by ring
  change SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
      SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j *
      ((setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam) ≤ _
  unfold SteerAcoefState.acoefHiSteer
  rw [← eK]
  exact hE

/-- The ceiling of the top amplitude: the blend ceiling `pTopHiR` times
`e^{acoefHiSteer · slopeHiSteer · steerLen / Γ}` is at most the steer ceiling `pTopHiR`. -/
private theorem s11_pTop_upper_of_standing {d : LeafData} (hst : PreStanding d) {δ : ℝ}
    (hus0 : ustarAt d.pd d.j ≤ (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hfloor : 0 < (1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin (d.cS.vthTopLoA * tiltScaleAt d.pd d.j) -
      |(setupAt d.pd d.j).P.A0| - SteerAcoefState.oldMassS d.cS d.pd d.j)
    (hvHile : d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2)
    (hvLo : 0 ≤ d.cS.vthTopLoA) (hvHi : 0 ≤ d.cS.vthTopHiA)
    (haP0 : 0 ≤ d.cS.carried.aPrevTolA) (haP1 : d.cS.carried.aPrevTolA ≤ 1)
    (haO : 0 ≤ 1 + d.cS.carried.aOldTolA)
    (hlenLo : 0 < d.cS.lenLoA) (hlenHi : 0 ≤ d.cS.lenHiA)
    (hr : 0 ≤ d.cB.rHiR) (hph : 0 ≤ d.cB.phiTopHiR) (hpB : 0 ≤ d.cB.pTopHiR)
    (hKP : d.cB.pTopHiR * Real.exp (Real.pi *
        ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
        (d.cB.rHiR * (1 + δ / 4) +
          d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) /
        d.cS.lenLoA) ≤ d.cS.pTopHiR) :
    d.cB.pTopHiR * Real.exp (SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
        SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam)) ≤
      d.cS.pTopHiR :=
  le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (s11_pTop_exponent_le hst hus0 hfloor
    hvHile hvLo hvHi haP0 haP1 haO hlenLo hlenHi hr hph)) hpB) hKP

/-- For valid letters and windows and `εs > 0`, the steer tolerance `steerAPrevTol` is
nonnegative. -/
private theorem spf_steerAPrevTol_nonneg {d : LeafData} (hL : d.L.Valid) (hW : d.W.Valid)
    (hεs : 0 < d.epsS) : 0 ≤ steerAPrevTol d.W d.L d.epsS := by
  unfold steerAPrevTol blendAPrevTol growthAPrevTol
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have h1 := hL.kClock_pos; have h2 := hL.kRhoIncr_pos; have h3 := hL.kARate_pos
  have hb : 0 ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS := by
    positivity
  have hx : 1 ≤ Real.exp (d.L.kARate * d.W.CT * d.epsS) := Real.one_le_exp (by positivity)
  nlinarith

/-- The values of the box constants `ofLetters` used here: `vthTopLoA = 1/2`, `lenLoA = 1/2`,
`lenHiA = 2`, `vthTopHiA = 2 Cvth`, `aPrevTolA ∈ [0, 1]`, and nonnegative `1 + aOldTolA`, `rHiR`,
`phiTopHiR` and `pTopHiR`. -/
theorem spf_values {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hε : 0 ≤ d.eps)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.cS.vthTopLoA = 1 / 2 ∧ 0 ≤ d.cS.carried.aPrevTolA ∧ d.cS.carried.aPrevTolA ≤ 1 ∧
      0 ≤ 1 + d.cS.carried.aOldTolA ∧ d.cS.lenLoA = 1 / 2 ∧ d.cS.lenHiA = 2 ∧
      d.cS.vthTopHiA = 2 * d.W.Cvth ∧ 0 ≤ d.cB.rHiR ∧ 0 ≤ d.cB.phiTopHiR ∧ 0 ≤ d.cB.pTopHiR := by
  have hεs := hst.hεs
  have hap0 := spf_steerAPrevTol_nonneg hL hst.hW hεs
  have hap1 : steerAPrevTol d.W d.L d.epsS ≤ d.L.kEpsA * d.epsS :=
    steerAPrevTol_le hst.hW hL hDom hεs hst.hsmall
  have hhalf := hst.hsmall.epsA_half
  have hlog := hL.kLogCoef_pos; have heig := hL.kEigen_pos; have hbd := hL.kBlendDrift_pos
  rw [hcSeq, hcBeq]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change 0 ≤ 2 * steerAPrevTol d.W d.L d.epsS; linarith
  · change 2 * steerAPrevTol d.W d.L d.epsS ≤ 1; linarith
  · change 0 ≤ 1 + 2 * d.eps; linarith
  · change 0 ≤ (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS); positivity
  · change 0 ≤ 1 + d.L.kBlendDrift * d.epsS; positivity
  · change 0 ≤ Real.exp d.W.GallHi; positivity

/-- For the steer constants `ofLetters`, `vthTopLoA s_j ≥ 0`. -/
theorem s11_vthTopLo_nonneg_of_letters2 {d : LeafData} (hst : PreStanding d)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    0 ≤ d.cS.vthTopLoA * tiltScaleAt d.pd d.j :=
  s11_vthTopLo_nonneg_of_standing hst (by rw [hcSeq]; change (0 : ℝ) ≤ 1 / 2; norm_num)

/-- For the constants `ofLetters`, the numerator of `acoefLoSteer` is positive when
`εs (3 + 2 aOldTolA) < (1 - aPrevTolA) vthTopLoA (2/π)`. -/
theorem s11_floor_num_pos_of_letters2 {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hε : 0 ≤ d.eps)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    0 < (1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin (d.cS.vthTopLoA * tiltScaleAt d.pd d.j) -
        |(setupAt d.pd d.j).P.A0| - oldMassS d.cS d.pd d.j := by
  obtain ⟨hv, _, ha1, hao, -, -, -, -⟩ := spf_values hst hL hDom hε hcBeq hcSeq
  exact s11_floor_num_pos_of_standing hst (by rw [hv]; norm_num) (by rw [hv]; norm_num) hao ha1 hlet

/-- The conclusion of `s11_dip_of_standing` for the constants `ofLetters` in the pre-standing. -/
theorem s11_dip_of_letters2 {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hPW : d.P.Compatible d.W) (hε : 0 ≤ d.eps)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * acoefHiSteer d.cS d.pd d.j *
          (1 / ((Readout.stageSetup d.pd d.j).inp.Lam *
            (Readout.stageSetup d.pd d.j).inp.Gam)) ≤ θ ∧
      (Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) ≤
        c₀ * (c₀ * acoefHiSteer d.cS d.pd d.j) ∧
      d.cS.pTopLoR ≤ d.cB.pTopLoR * Real.exp (-(θ * Real.tan θ)) := by
  obtain ⟨hv, ha0, ha1, hao, -, -, -, -⟩ := spf_values hst hL hDom hε hcBeq hcSeq
  exact s11_dip_of_letters hst hcBeq hcSeq (by rw [hv]; norm_num) (by rw [hv]) hao ha0 ha1
    (s11_vthTopHi_le_of_standing hst hcSeq hPW) hlet (zero_le_one.trans hst.hP.one_le_H2)
    hst.hsmall.dipB_small

/-- For the constants `ofLetters` and `0 ≤ δ ≤ 4`, the exponent bound of `s11_pTop_exponent_le` is
at most `steerPTopExp`. -/
private theorem spf_KP_le_steerPTopExp {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hPW : d.P.Compatible d.W) (hε : 0 ≤ d.eps)
    (hεle : d.eps ≤ 1 / 2)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4) :
    Real.pi * ((1 + d.cS.carried.aPrevTolA) * d.cS.vthTopHiA + d.cS.vthTopLoA) *
        (d.cB.rHiR * (1 + δ / 4) +
          d.cS.lenHiA * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2)) / d.cS.lenLoA ≤
      steerPTopExp d.W := by
  obtain ⟨hv, _, ha1, _, hlo, hhi, hvhi, hr0, hph0, -⟩ := spf_values hst hL hDom hε hcBeq hcSeq
  have hεs := hst.hεs
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hCφ : d.P.cLam * d.P.H2 ≤ d.W.Cphi := by have := hPW.Cphi_gt; linarith
  have hcl : 0 ≤ d.P.cLam * d.P.H2 :=
    mul_nonneg hst.hP.cLam_pos.le (zero_le_one.trans hst.hP.one_le_H2)
  have hr : d.cB.rHiR ≤ 2 := by
    rw [hcBeq]; change (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) ≤ 2
    have := hst.hsmall.slope_hi; linarith
  have hph : d.cB.phiTopHiR ≤ 2 := by
    rw [hcBeq]; change 1 + d.L.kBlendDrift * d.epsS ≤ 2
    have := hst.hsmall.blend_chi1; have := hL.kGrowthDrift_pos; nlinarith
  rw [hv, hlo, hhi, hvhi]
  unfold steerPTopExp
  have hπ := Real.pi_pos
  have hB : (1 + d.cS.carried.aPrevTolA) * (2 * d.W.Cvth) + 1 / 2 ≤ 4 * d.W.Cvth + 1 / 2 := by
    nlinarith
  have hR : d.cB.rHiR * (1 + δ / 4) + 2 * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2) ≤
      4 + 2 * Real.pi + 2 * d.W.Cphi := by
    nlinarith
  have hR0 : 0 ≤ d.cB.rHiR * (1 + δ / 4) +
      2 * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2) := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  calc Real.pi * ((1 + d.cS.carried.aPrevTolA) * (2 * d.W.Cvth) + 1 / 2) *
        (d.cB.rHiR * (1 + δ / 4) + 2 * (Real.pi / 2 * d.cB.phiTopHiR + d.P.cLam * d.P.H2))
      ≤ Real.pi * (4 * d.W.Cvth + 1 / 2) * (4 + 2 * Real.pi + 2 * d.W.Cphi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB hπ.le) hR hR0 (by positivity)
    _ = 2 * Real.pi * (4 * d.W.Cvth + 1 / 2) * (4 + 2 * Real.pi + 2 * d.W.Cphi) * (1 / 2) := by ring

/-- The ceiling of the top amplitude over the steer, for the constants `ofLetters` in the
pre-standing. -/
theorem s11_pTop_upper_of_letters2 {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hPW : d.P.Compatible d.W) (hε : 0 ≤ d.eps)
    (hεle : d.eps ≤ 1 / 2)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4)
    (hus0 : ustarAt d.pd d.j ≤ (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    d.cB.pTopHiR * Real.exp (SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
        SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam)) ≤
      d.cS.pTopHiR := by
  obtain ⟨hv, ha0, ha1, hao, hlo, hhi, hvhi, hr0, hph0, hpB⟩ :=
    spf_values hst hL hDom hε hcBeq hcSeq
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  have hKP := spf_KP_le_steerPTopExp hst hL hDom hPW hε hεle hcBeq hcSeq hδ0 hδ
  refine s11_pTop_upper_of_standing hst hus0
    (s11_floor_num_pos_of_letters2 hst hL hDom hε hcBeq hcSeq hlet)
    (s11_vthTopHi_le_of_standing hst hcSeq hPW) (by rw [hv]; norm_num) (by rw [hvhi]; positivity)
    ha0 ha1 hao (by rw [hlo]; norm_num) (by rw [hhi]; norm_num) hr0 hph0 hpB ?_
  have eB : d.cB.pTopHiR = Real.exp d.W.GallHi := by rw [hcBeq]; rfl
  have eS : d.cS.pTopHiR = Real.exp (d.W.GallHi + steerPTopExp d.W) := by rw [hcSeq]; rfl
  rw [eB, eS, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hKP) (Real.exp_pos _).le

end AffineCore.Skeleton.StageAux.SteerPampFactsBOfStanding
