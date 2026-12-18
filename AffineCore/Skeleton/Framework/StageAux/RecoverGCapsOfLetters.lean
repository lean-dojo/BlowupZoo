/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingReads
import AffineCore.Skeleton.Framework.StageAux.GrowthAcoefCeiling
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The growth caps from the letters

We check that the caps frozen at the planting of a later stage, `Frozen.ofStage`, are large enough
for the growth recovery when the box constants come from the letters (`IsOfLetters`). Over the
growth horizon the flow map norms grow at most by `e^{normRate · horizon}`, which stays below the
norm caps (`b1c_norm_below_*`, `b1c_norm_top_*`). The fine tilt rate of the older layers stays below
the cap `ThetaOldCoef`, the angle `psi` stays below `psiCap`, the planted vorticity of the newest
layer is below its cap (`b1c_top_omega_*`), and the growth of `Theta` of the newest layer at rate
`topRateBox` stays below `e^{ThetaTopCoef · Gam · horizon}` (`b1c_top_theta_*`).

The horizon of a later stage is `CS / sigma (j - 1)`, so each estimate is a rate bound in units of
`sigma (j - 1)` times that horizon, and the arithmetic uses `εs ≤ 1/7`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGCapsOfLetters

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting GrowthRates
open GrowthFactsBRatesOfLetters

/-- In pre-standing, the scales increase up to stage `d.j`. -/
private theorem sigma_le_sigma {d : LeafData} (hst : PreStanding d) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ d.j) : d.S.sigma p ≤ d.S.sigma q := by
  have h1 := (schedItems_of_standing hst).1.1
  have hεh := epsS_le_half hst
  induction q with
  | zero => rw [Nat.le_zero.mp hpq]
  | succ n ih =>
    rcases Nat.lt_or_ge p (n + 1) with hlt | hge
    · have hs := (h1 (n + 1) (by omega) (by omega)).2
      rw [Nat.add_sub_cancel] at hs
      have hσ : 1 ≤ d.S.sigma (n + 1) := one_le_sigma hst (q := n + 1) (by omega)
      have := ih (by omega) (by omega)
      nlinarith
    · rw [le_antisymm hpq hge]

/-- `e^{1/2} ≤ 2`. -/
private theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by cega

/-- In pre-standing, the scales of the older layers summed and multiplied by the horizon give at
most `2 CS`. -/
private theorem oldClockSum_horizon_le {d : LeafData} (hst : PreStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) *
        (Readout.inputs d.pd d.j).horizon ≤ 2 * d.W.CS := by
  have hεh := epsS_le_half hst
  have hεs := hst.hεs
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) :=
    lt_of_lt_of_le one_pos (one_le_sigma hst (by have := hst.one_le; omega))
  have hS := sum_old_sigma_le hst
  rw [inputs_horizon_eq hst]
  calc (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) *
        (d.W.CS / d.S.sigma (d.j - 1))
      ≤ d.S.sigma (d.j - 1) / (1 - d.epsS) * (d.W.CS / d.S.sigma (d.j - 1)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = d.W.CS * (1 / (1 - d.epsS)) := by field_simp
    _ ≤ d.W.CS * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hCS.le
        rw [div_le_iff₀ h1ε]; linarith
    _ = 2 * d.W.CS := by ring

/-- In pre-standing with constants from the letters, the norm rate of each flow map times the
horizon is at most `336 CW CS εs^2 s*^2 + 4 CW CS`. -/
private theorem normRateAt_horizon_le {d : LeafData} (hst : PreStanding d)
    (hPW : d.P.Compatible d.W) (hcG : IsOfLetters d) (i : Fin (d.j + 1)) :
    normRateAt d.cG d.pd d.j i * (Readout.inputs d.pd d.j).horizon ≤
      336 * d.W.CW * d.W.CS * (d.epsS ^ 2 * d.P.sStar ^ 2) + 4 * d.W.CW * d.W.CS := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hom := omOldAbs_eq hW hcG
  obtain ⟨-, hψ⟩ := GrowthPlantingReads.psiRateFine_horizon_le hst hPW hcG
  have hh : 0 ≤ (Readout.inputs d.pd d.j).horizon := by
    rw [inputs_horizon_eq hst]
    have := one_le_sigma hst (q := d.j - 1) (by have := hst.one_le; omega)
    have := hW.CS_gt
    positivity
  have hsum : (∑ k : Fin (d.j + 1), if k < i ∧ k < prevIdx d.j then
        1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) else 0) ≤
      omOldAbs d.cG *
        ∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k < prevIdx d.j
    · have hk2 : k.val + 2 ≤ d.j := by
        have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega
      have hσk : 0 ≤ Readout.sigma d.pd k.val := by
        rw [sigma_eq]; exact zero_le_one.trans (one_le_sigma hst (by omega))
      rw [ite_eq_left hk]
      split_ifs
      · rw [one_mul]
      · rw [hom]; positivity
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk h.2), mul_zero]
  have hold := oldClockSum_horizon_le hst
  unfold normRateAt
  rw [add_mul]
  have : (∑ k : Fin (d.j + 1), if k < i ∧ k < prevIdx d.j then
        1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) else 0) *
      (Readout.inputs d.pd d.j).horizon ≤ 2 * d.W.CW * (2 * d.W.CS) := by
    refine (mul_le_mul_of_nonneg_right hsum hh).trans ?_
    rw [mul_assoc, hom]
    exact mul_le_mul_of_nonneg_left hold (by positivity)
  linarith

/-- For valid dominating letters in pre-standing, `εs ≤ 1/7`. -/
private theorem epsS_le_seventh {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hdom : d.L.Dominates d.W d.P) : d.epsS ≤ 1 / 7 := by
  have hεs := hst.hεs
  have h1 := hst.hsmall.psi_window3.2
  have h2 := hdom.kPsi_dom
  have h3 : 0 ≤ d.L.kPsiG * d.epsS * d.epsS := by have := hL.kPsiG_pos; positivity
  nlinarith

/-- In pre-standing with constants from the letters, the norm rate times the horizon is at most
`normCapG W`. -/
private theorem normRateAt_horizon_le_normCapG {d : LeafData} (hst : PreStanding d)
    (hPW : d.P.Compatible d.W) (hL : d.L.Valid) (hdom : d.L.Dominates d.W d.P)
    (hcG : IsOfLetters d) (i : Fin (d.j + 1)) :
    normRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      BoxesGeneric.normCapG d.W := by
  rw [setup_inp_eq]
  have h := normRateAt_horizon_le hst hPW hcG i
  have hs0 := hst.hP.sStar_pos
  have hs1 := hst.hP.sStar_lt_one
  have hεs := hst.hεs
  have hε7 := epsS_le_seventh hst hL hdom
  have hsq : d.epsS ^ 2 * d.P.sStar ^ 2 ≤ 1 / 49 := by cega
  have hK : 0 ≤ d.W.CW * d.W.CS := by
    have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
    have := hst.hW.CS_gt; positivity
  have hζ := hst.hW.zetaHi_gt
  unfold BoxesGeneric.normCapG
  nlinarith [mul_le_mul_of_nonneg_left hsq hK, mul_le_mul_of_nonneg_left hζ.le hK]

/-- In pre-standing, the flow map norm bound of every layer up to the one under the newest, over the
horizon, is below its frozen norm cap. -/
private theorem b1c_norm_below_of_pre {d : LeafData} (hst : PreStanding d)
    (hPW : d.P.Compatible d.W) (hcG : IsOfLetters d)
    (hL : d.L.Valid) (hdom : d.L.Dominates d.W d.P)
    (cap_normCapOne : Real.exp (BoxesGeneric.normCapG d.W) ≤ d.cG.cap.normCapOne)
    (cap_normCapCoef : d.C.CK * Real.exp (BoxesGeneric.normCapG d.W) ≤ d.cG.cap.normCapCoef) :
    ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i.val) *
          Real.exp (normRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
        (Frozen.ofStage d.cG.cap d.pd d.j).normCap i := by
  intro i _
  have hexp := Real.exp_le_exp.2 (normRateAt_horizon_le_normCapG hst hPW hL hdom hcG i)
  have hCK := hst.hcG.b1c_CK_nonneg
  change _ ≤ (if i.val = 0 then d.cG.cap.normCapOne
    else d.cG.cap.normCapCoef / Readout.tiltS d.pd i.val)
  by_cases hi : i.val = 0
  · rw [ite_eq_left (by omega), ite_eq_left hi, one_mul]
    exact hexp.trans cap_normCapOne
  · rw [ite_eq_right (by omega), ite_eq_right hi]
    have hs : 0 < Readout.tiltS d.pd i.val := by
      rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]; exact sTilt_pos hst i.val (by omega)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    exact (mul_le_mul_of_nonneg_left hexp hCK).trans cap_normCapCoef

/-- In pre-standing, if `εs e^{normCapG} ≤ normCapCoef`, the flow map of the newest layer stays
below its frozen norm cap over the horizon. -/
private theorem b1c_norm_top_of_pre {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W)
    (hcG : IsOfLetters d)
    (hL : d.L.Valid) (hdom : d.L.Dominates d.W d.P)
    (cap_normCapCoef_top : d.epsS * Real.exp (BoxesGeneric.normCapG d.W) ≤ d.cG.cap.normCapCoef) :
    Real.exp (normRateAt d.cG d.pd d.j (Fin.last d.j) *
        (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).normCap (Fin.last d.j) := by
  have hj := hst.one_le
  have hexp := Real.exp_le_exp.2
    (normRateAt_horizon_le_normCapG hst hPW hL hdom hcG (Fin.last d.j))
  change _ ≤ (if (Fin.last d.j).val = 0 then d.cG.cap.normCapOne
    else d.cG.cap.normCapCoef / Readout.tiltS d.pd (Fin.last d.j).val)
  rw [ite_eq_right (by simp [Fin.val_last]; omega), Fin.val_last,
      GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d d.j]
  have hs : 0 < d.S.sTilt d.P d.N1 d.k (d.j + 1) := sTilt_pos hst d.j le_rfl
  have hsε := (sTilt_le_epsS hst).1
  rw [le_div_iff₀ hs]
  have h0 : 0 ≤ Real.exp (BoxesGeneric.normCapG d.W) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hsε h0, mul_le_mul_of_nonneg_right hexp hs.le]

/-- If `(1 + psiTolA) s* ≤ psiPlus`, the angle cap of the growth boxes is large enough for the
frozen angle `sOne`. -/
private theorem b1c_psiCap_of_window {d : LeafData} (hcG : IsOfLetters d)
    (psi_window : (1 + (Consts.ofLetters d.W d.L d.P d.eps d.epsS).psiTolA) * d.P.sStar ≤
      d.P.psiPlus) :
    (1 + d.cG.box.psiTolA) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤ d.cG.box.psiCap := by
  rw [GrowthPlantingReads.sOne_eq, box_eq hcG]
  exact psi_window

/-- In pre-standing, the angle cap of the growth boxes is large enough for `sOne`. -/
theorem b1c_psiCap_of_pre {d : LeafData} (hst : PreStanding d) (hcG : IsOfLetters d) :
    (1 + d.cG.box.psiTolA) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤ d.cG.box.psiCap :=
  b1c_psiCap_of_window hcG (by
    change (1 + 2 * ((d.L.kPsi + d.L.kPsiG * d.epsS) * d.epsS)) * d.P.sStar ≤ d.P.psiPlus
    exact hst.hsmall.psi_window3.1)

/-- In pre-standing, the tilt sum between two layers lies in `[0, vthOldHiA]`. -/
private theorem tiltSumBetween_le_coef {d : LeafData} (hst : PreStanding d)
    (hv : 0 ≤ d.cG.box.vthOldHiA) (k i : Fin (d.j + 1)) :
    0 ≤ tiltSumBetween d.cG d.pd d.j k i ∧
      tiltSumBetween d.cG d.pd d.j k i ≤ d.cG.box.vthOldHiA := by
  have h0 : 0 ≤ tiltSumBetween d.cG d.pd d.j k i := by
    unfold tiltSumBetween
    refine Finset.sum_nonneg fun l _ ↦ ?_
    split_ifs
    · rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]; exact mul_nonneg hv
          (sTilt_pos hst l.val (by omega)).le
    · exact le_rfl
  refine ⟨h0, ?_⟩
  by_cases hki : k < i
  · have hk2 : k.val + 2 ≤ d.j + 1 := by have := Fin.lt_def.1 hki; omega
    have h := tiltSumBetween_le hst hv k i hki
    obtain ⟨hs0, hsε⟩ := sTilt_pos_le_of_pre hst (m := k.val + 2) (by omega) hk2
    have hεh := epsS_le_half hst
    have : (1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2) ≤ 1 := by nlinarith
    nlinarith
  · have : tiltSumBetween d.cG d.pd d.j k i = 0 := by
      unfold tiltSumBetween
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun h ↦ hki (lt_of_lt_of_le h.1 h.2)
    rw [this]; exact hv

/-- In pre-standing, the fine tilt rate of an older layer times the horizon is at most
`28 CW Cvth εs / (1 - aOldA)`. -/
private theorem thetaOldRateFine_horizon_le {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d)
    (i : Fin (d.j + 1)) (hi : i < prevIdx d.j) :
    thetaOldRateFine d.cG d.pd d.j i * (Readout.inputs d.pd d.j).horizon ≤
      28 * d.W.CW * d.W.Cvth * d.epsS / (1 - d.cG.box.aOldA) := by
  have hi' : i.val + 2 ≤ d.j := by have := Fin.lt_def.1 hi; simp [prevIdx] at this; omega
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv := hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hW.CS_gt
  have hom := omOldAbs_eq hW hcG
  have hv := vthOldHiA_eq hcG
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv]; linarith
  have ha0 := hst.hcG.b1c_aOldA_nonneg
  have ha1 := hst.hcG.b1c_aOldA_lt_one
  have h1a : 0 < 1 - d.cG.box.aOldA := by linarith
  have hσn : Readout.sigma d.pd i.val = d.S.sigma (i.val + 1) := sigma_eq d i.val
  have hσn1 : 1 ≤ d.S.sigma (i.val + 1) := one_le_sigma hst (by omega)
  have hσj1 : 1 ≤ d.S.sigma (d.j - 1) := one_le_sigma hst (by omega)
  have hσle : d.S.sigma (i.val + 1) ≤ d.S.sigma (d.j - 1) :=
    sigma_le_sigma hst (by omega) (by omega)
  obtain ⟨hs0, _⟩ := sTilt_pos_le_of_pre hst (m := i.val + 2) (by omega) (by omega)
  have hCSs := CS_sTilt_le hst (m := i.val + 2) (by omega) (by omega)
  have hA0 : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hA0pos : 0 ≤ d.P.A0 := zero_le_one.trans hst.hP.one_le_A0
  have h14 := (schedItems_of_standing hst).2.2
  have hA0le :
      d.P.A0 ≤ d.epsS * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) := by
    have := h14.2.2.2.1 (i.val + 2) (by omega) (by omega)
    rw [show i.val + 2 - 1 = i.val + 1 by omega, ← sTilt_eq_tiltAlong d (i.val + 2)] at this
    exact this
  have hs1 : Readout.tiltS d.pd 0 = d.P.sStar := GrowthPlantingReads.sOne_eq d
  have hs1le : Readout.tiltS d.pd 0 ≤ 1 := by rw [hs1]; exact hst.hP.sStar_lt_one.le
  obtain ⟨hT00, hT0⟩ := tiltSumBetween_le_coef hst hv0 ⟨0, by omega⟩ i
  have hS14 : (1 - d.epsS) *
        (∑ q ∈ Finset.Icc 1 (i.val + 1), d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2) ≤
      d.S.sTilt d.P d.N1 d.k (i.val + 1 + 1) * d.S.sigma (i.val + 1) ^ 2 :=
    h14.2.2.1 (i.val + 1) (by omega) (by omega)
  rw [show i.val + 1 + 1 = i.val + 2 by omega] at hS14
  have hC : 0 ≤ (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) := by positivity
  have hT0' : ∀ q : ℕ, q ≤ d.j → 0 ≤ d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2 :=
    fun q hq ↦ mul_nonneg (sTilt_pos hst q hq).le (sq_nonneg _)
  have hS2 : (∑ k : Fin (d.j + 1), if k < i then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) * tiltSumBetween d.cG d.pd d.j k i
        else 0) ≤
      (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
        ∑ q ∈ Finset.Icc 1 (i.val + 1), d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2 := by
    calc (∑ k : Fin (d.j + 1), if k < i then
          1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
            tiltSumBetween d.cG d.pd d.j k i else 0)
        ≤ ∑ k : Fin (d.j + 1), (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
            (if k.val < i.val then
              (fun p ↦ d.S.sTilt d.P d.N1 d.k (p + 1 + 1) * d.S.sigma (p + 1) ^ 2) k.val
            else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : k < i
          · have hk' : k.val < i.val := Fin.lt_def.1 hk
            rw [ite_eq_left hk, ite_eq_left hk', one_mul, sigma_eq]
            have hT := tiltSumBetween_le hst hv0 k i hk
            have hσ2 : 0 ≤ (1 + d.cG.box.aOldA) * d.S.sigma (k.val + 1) ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_left hT hσ2
            change _ ≤ (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
              (d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1) * d.S.sigma (k.val + 1) ^ 2)
            rw [show k.val + 1 + 1 = k.val + 2 by omega]
            nlinarith [this]
          · have hk' : ¬ k.val < i.val := fun h ↦ hk (Fin.lt_def.2 h)
            rw [ite_eq_right hk, ite_eq_right hk', mul_zero]
      _ = (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
            ∑ p ∈ Finset.range i.val,
              d.S.sTilt d.P d.N1 d.k (p + 1 + 1) * d.S.sigma (p + 1) ^ 2 := by
          rw [← Finset.mul_sum, ReadoutDict.sum_fin_ite_lt_eq_sum_range (by omega)
            (fun p ↦ d.S.sTilt d.P d.N1 d.k (p + 1 + 1) * d.S.sigma (p + 1) ^ 2)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have e : Finset.Icc 1 i.val = (Finset.range i.val).image (· + 1) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
            · intro h; exact ⟨m - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩; omega
          have hre : ∑ q ∈ Finset.Icc 1 i.val, d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2 =
              ∑ p ∈ Finset.range i.val,
                d.S.sTilt d.P d.N1 d.k (p + 1 + 1) * d.S.sigma (p + 1) ^ 2 := by cas
          rw [← hre]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq ↦ by simp only [Finset.mem_Icc] at hq ⊢; omega)
            (fun q hq _ ↦ hT0' q (by simp only [Finset.mem_Icc] at hq; omega))
  have hG0 : 0 ≤ ∑ q ∈ Finset.Icc 1 (i.val + 1), d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2 :=
    Finset.sum_nonneg fun q hq ↦ hT0' q (by simp only [Finset.mem_Icc] at hq; omega)
  have hG : ∑ q ∈ Finset.Icc 1 (i.val + 1), d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q ^ 2 ≤
      2 * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) := by nlinarith
  have hX : 0 ≤ d.cG.box.vthOldHiA *
      (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) := by positivity
  have hω0 : 0 ≤ omOldAbs d.cG := by rw [hom]; positivity
  have hσpos : 0 < d.S.sigma (i.val + 1) := lt_of_lt_of_le one_pos hσn1
  have hσj1pos : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos hσj1
  have key : ∀ Num : ℝ, Num ≤ 7 * (d.cG.box.vthOldHiA *
        (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) →
      Num * (omOldAbs d.cG * d.S.sigma (i.val + 1)) /
          ((1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2) * (d.W.CS / d.S.sigma (d.j - 1)) ≤
        28 * d.W.CW * d.W.Cvth * d.epsS / (1 - d.cG.box.aOldA) := by
    intro Num hNum
    have hden : 0 < (1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2 :=
      mul_pos h1a (pow_pos hσpos 2)
    have hmono : Num * (omOldAbs d.cG * d.S.sigma (i.val + 1)) /
          ((1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2) * (d.W.CS / d.S.sigma (d.j - 1)) ≤
        7 * (d.cG.box.vthOldHiA *
            (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) *
          (omOldAbs d.cG * d.S.sigma (i.val + 1)) /
          ((1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2) * (d.W.CS / d.S.sigma (d.j - 1)) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hCS.le hσj1pos.le)
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_right hNum (mul_nonneg hω0 hσpos.le)
    have heq : 7 * (d.cG.box.vthOldHiA *
          (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) *
          (omOldAbs d.cG * d.S.sigma (i.val + 1)) /
          ((1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2) * (d.W.CS / d.S.sigma (d.j - 1)) =
        7 * d.cG.box.vthOldHiA * omOldAbs d.cG / (1 - d.cG.box.aOldA) *
          ((d.W.CS * d.S.sTilt d.P d.N1 d.k (i.val + 2)) *
            (d.S.sigma (i.val + 1) / d.S.sigma (d.j - 1))) := by grind
    have hquot : d.S.sigma (i.val + 1) / d.S.sigma (d.j - 1) ≤ 1 := by
      rw [div_le_one hσj1pos]; exact hσle
    have hsm : (d.W.CS * d.S.sTilt d.P d.N1 d.k (i.val + 2)) *
        (d.S.sigma (i.val + 1) / d.S.sigma (d.j - 1)) ≤ d.epsS * 1 :=
      mul_le_mul hCSs hquot (div_nonneg hσpos.le hσj1pos.le) hεs.le
    have hK : 0 ≤ 7 * d.cG.box.vthOldHiA * omOldAbs d.cG / (1 - d.cG.box.aOldA) := by positivity
    calc _ ≤ _ := hmono
      _ = _ := heq
      _ ≤ 7 * d.cG.box.vthOldHiA * omOldAbs d.cG / (1 - d.cG.box.aOldA) * (d.epsS * 1) :=
          mul_le_mul_of_nonneg_left hsm hK
      _ = 28 * d.W.CW * d.W.Cvth * d.epsS / (1 - d.cG.box.aOldA) := by grind
  unfold thetaOldRateFine
  rw [inputs_horizon_eq hst, hσn, hA0, abs_of_nonneg hA0pos]
  refine key _ ?_
  have hY : 0 ≤ d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
    mul_nonneg (sq_nonneg _) hs0.le
  have ht0 : 0 ≤ Readout.tiltS d.pd 0 := by rw [hs1]; exact hst.hP.sStar_pos.le
  have h1 : d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
      tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i ≤ 2 * d.cG.box.vthOldHiA := by
    have := mul_le_mul_of_nonneg_left hs1le hv0
    linarith
  have h2 : d.P.A0 * (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
      tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i) ≤
      d.epsS * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) *
        (2 * d.cG.box.vthOldHiA) :=
    mul_le_mul hA0le h1 (add_nonneg (mul_nonneg hv0 ht0) hT00) (mul_nonneg hεs.le hY)
  have h2' : d.epsS * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) *
        (2 * d.cG.box.vthOldHiA) ≤
      d.cG.box.vthOldHiA * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) := by
    have e : d.epsS * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2)) *
        (2 * d.cG.box.vthOldHiA) = (2 * d.epsS) * (d.cG.box.vthOldHiA *
          (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (show 2 * d.epsS ≤ 1 by linarith) hX
    linarith
  have h3 := hS2.trans (mul_le_mul_of_nonneg_left hG hC)
  have h3' : (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
        (2 * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) ≤
      6 * (d.cG.box.vthOldHiA *
        (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) := by
    have hae : (1 + d.cG.box.aOldA) * (1 + d.epsS) ≤ 3 := by nlinarith
    have e : (1 + d.cG.box.aOldA) * d.cG.box.vthOldHiA * (1 + d.epsS) *
        (2 * (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) =
        (2 * ((1 + d.cG.box.aOldA) * (1 + d.epsS))) * (d.cG.box.vthOldHiA *
          (d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2))) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (show 2 * ((1 + d.cG.box.aOldA) * (1 + d.epsS)) ≤ 6 by
      linarith) hX
    linarith
  linarith

/-- In pre-standing, with room `56 CW Cvth εs ≤ 1 - aOldA` and `ThetaOldCoef ≥ 2`, the fine tilt
growth of every older layer over the horizon stays below `ThetaOldCoef`. -/
private theorem b1c_thetaOldFine_cap_of_pre {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d)
    (thetaG_room : 56 * d.W.CW * d.W.Cvth * d.epsS ≤ 1 - d.cG.box.aOldA)
    (cap_ThetaOldCoef : 2 ≤ d.cG.cap.ThetaOldCoef) :
    ∀ i : Fin (d.j + 1), i < prevIdx d.j →
      Real.exp (thetaOldRateFine d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
        d.cG.cap.ThetaOldCoef := by
  intro i hi
  rw [setup_inp_eq]
  have h := thetaOldRateFine_horizon_le hst hcG i hi
  have h1a : 0 < 1 - d.cG.box.aOldA := by linarith [hst.hcG.b1c_aOldA_lt_one]
  have hle : thetaOldRateFine d.cG d.pd d.j i * (Readout.inputs d.pd d.j).horizon ≤ 1 / 2 := by
    refine h.trans ?_
    rw [div_le_iff₀ h1a]; linarith
  exact ((Real.exp_le_exp.2 hle).trans exp_half_le_two).trans cap_ThetaOldCoef

/-- The sharp growth rate of `Theta` of the newest layer: the assumed ceiling on `acoef` times
`(1 + slopeMu) ustar0`. -/
def topRateSharp (d : LeafData) : ℝ :=
  HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) *
    ((1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0)

/-- In pre-standing, the sharp top rate is at most an explicit multiple of `Gam`. -/
private theorem topRateSharp_le_Gam {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) {U : ℝ} (hU : 0 ≤ U)
    (hu : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      U * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hmu : 0 ≤ 1 + d.cG.box.slopeMu) :
    topRateSharp d ≤
      (1 + d.epsS) * (1 + d.cG.box.slopeMu) * U *
          ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
            2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA *
        (Readout.inputs d.pd d.j).Gam := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hv : d.cG.box.vthTopHiA = 2 * d.W.Cvth := vthTopHiA_eq hcG
  have haR : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [box_eq hcG]; rfl
  have haA : d.cG.box.aOldA = 2 * (d.L.kAmpHold * d.epsS) := by rw [box_eq hcG]; rfl
  have haP : d.cG.box.aPrevA = 2 * BoxesGeneric.growthAPrevTol d.L d.epsS := by
    rw [box_eq hcG]; rfl
  have haR0 : 0 ≤ d.cG.box.aOldR := by rw [haR]; exact (mul_pos hL.kAmpHold_pos hεs).le
  have haP0 : 0 ≤ d.cG.box.aPrevA := by
    rw [haP]; unfold BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hv0 : 0 ≤ d.cG.box.vthTopHiA := by rw [hv]; linarith [hst.hW.Cvth_gt]
  have hχ0 : 0 < d.cG.box.chiLoA := by
    rw [show d.cG.box.chiLoA = 1 / 2 by rw [box_eq hcG]; rfl]; norm_num
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hsig : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = d.S.sigma d.j := by
    rw [frozen_sig_eq]; congr 1; simp [prevIdx]; omega
  have hsl :
      (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    frozen_s_last_eq d
  have hσR : Readout.sigma d.pd (d.j - 1) = d.S.sigma d.j := GrowthPlantingReads.sigma_parent_eq hst
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < d.S.sTilt d.P d.N1 d.k (d.j + 1) := hst.sched.sTilt_pos
  have hNeq : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) = N d.P d.N1 (d.j + 1) := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change (Readout.inputs d.pd (n + 1)).Nlay = _
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
  have hNpos : 0 < N d.P d.N1 (d.j + 1) := lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hA := massA_le hst (by linarith [haR0] : 0 ≤ 1 + d.cG.box.aOldR)
  have hMA : HitsFromBoxes.oldMassA d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      2 * HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    unfold HitsFromBoxes.oldMassA HitsFromBoxes.oldMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · rw [haA, haR]
      nlinarith [sq_nonneg ((Frozen.ofStage d.cG.cap d.pd d.j).sig k)]
    · simp
  have hA0abs : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| := abs_nonneg _
  have hsin : Real.sin (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) ≤
      d.cG.box.vthTopHiA * d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    rw [hsl]; exact Real.sin_le (mul_nonneg hv0 hs0.le)
  have hnum : (1 + d.cG.box.aPrevA) * (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) ^ 2 *
        Real.sin (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) +
      |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMassA d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
        ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
          2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
    rw [hsig]
    have h1 := mul_le_mul_of_nonneg_left hsin
      (show 0 ≤ (1 + d.cG.box.aPrevA) * d.S.sigma d.j ^ 2 by positivity)
    nlinarith [h1, hA, hMA, hA0abs]
  have hnum0 : 0 ≤ (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
      ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
        2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by positivity
  have hden : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiLoA := by
    rw [hNeq]; exact mul_pos hNpos hχ0
  have hac : HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
        ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
          2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) /
        (N d.P d.N1 (d.j + 1) * d.cG.box.chiLoA) := by
    unfold HitsFromBoxes.acoefHiAssumed
    rw [hNeq] at hden ⊢
    exact div_le_div_of_nonneg_right hnum hden.le
  have hac0 : 0 ≤ (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
      ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
        2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) /
      (N d.P d.N1 (d.j + 1) * d.cG.box.chiLoA) := div_nonneg hnum0 (mul_pos hNpos hχ0).le
  rw [hσR] at hu
  have hmuU : (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      (1 + d.cG.box.slopeMu) * (U * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) :=
    mul_le_mul_of_nonneg_left hu hmu
  have hus0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
    change 0 ≤ Readings.ustar _ _ _ _ _
    unfold Readings.ustar; exact Real.sqrt_nonneg _
  have h9 := sTilt_sigma_le_Gam hst (m := d.j + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel, ← inputs_Gam_eq] at h9
  have hB0 : 0 ≤ (1 + d.cG.box.slopeMu) * U *
      ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
        2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA := by positivity
  unfold topRateSharp
  calc HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
          (Frozen.ofStage d.cG.cap d.pd d.j) *
        ((1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0)
      ≤ (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
          ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
            2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) /
          (N d.P d.N1 (d.j + 1) * d.cG.box.chiLoA) *
        ((1 + d.cG.box.slopeMu) * (U * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j))) :=
        mul_le_mul hac hmuU (mul_nonneg hmu hus0) hac0
    _ = (1 + d.cG.box.slopeMu) * U *
          ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
            2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA *
        (d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j) := by
      field_simp
    _ ≤ (1 + d.cG.box.slopeMu) * U *
          ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
            2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA *
        ((1 + d.epsS) * (Readout.inputs d.pd d.j).Gam) :=
        mul_le_mul_of_nonneg_left h9 hB0
    _ = _ := by ring

/-- In pre-standing, if that multiple is at most `ThetaTopCoef`, then
`e^{topRateSharp · horizon} ≤ e^{ThetaTopCoef Gam horizon}`. -/
private theorem top_theta_sharp_of_pre {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) {U : ℝ} (hU : 0 ≤ U)
    (hu : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      U * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hmu : 0 ≤ 1 + d.cG.box.slopeMu)
    (cap_ThetaTopCoef : (1 + d.epsS) * (1 + d.cG.box.slopeMu) * U *
        ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
          2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA ≤ d.cG.cap.ThetaTopCoef) :
    Real.exp (topRateSharp d * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
        (Readout.inputs d.pd d.j).horizon) := by
  rw [setup_inp_eq]
  have hh : 0 ≤ (Readout.inputs d.pd d.j).horizon := by
    rw [inputs_horizon_eq hst]
    have := one_le_sigma hst (q := d.j - 1) (by have := hst.one_le; omega)
    have := hst.hW.CS_gt
    positivity
  have hΓ : 0 ≤ (Readout.inputs d.pd d.j).Gam := by
    rw [inputs_Gam_eq]; exact hst.sched.Gam_pos.le
  have h := topRateSharp_le_Gam hst hL hcG hU hu hmu
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right cap_ThetaTopCoef hΓ)) hh)

/-- For a nonnegative base amplitude, the box top rate `topRateBox` is the sharp top rate. -/
private theorem topRateBox_eq_sharp {d : LeafData} (hA0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0) :
    topRateBox d.cG d.pd d.j = topRateSharp d := by
  unfold topRateBox topRateSharp HitsFromBoxes.acoefHiAssumed
  have hold : HitsFromBoxes.oldMassA d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) =
      ∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) else 0 := by
    unfold HitsFromBoxes.oldMassA
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : k.val + 2 ≤ d.j ↔ k < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
    by_cases hk : k.val + 2 ≤ d.j
    · rw [ite_eq_left hk, ite_eq_left (hiff.1 hk), one_mul]; rfl
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (hiff.2 h))]
  have e1 : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = Readout.sigma d.pd (d.j - 1) :=
    rfl
  have e2 : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := rfl
  rw [hold, abs_of_nonneg hA0, e1, e2]
  ring

/-- The `Theta` cap of the newest layer in pre-standing, in the box form `topRateBox`. -/
private theorem b1c_top_theta_of_pre {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) {U : ℝ} (hU : 0 ≤ U)
    (hu : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      U * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hmu : 0 ≤ 1 + d.cG.box.slopeMu)
    (cap_ThetaTopCoef : (1 + d.epsS) * (1 + d.cG.box.slopeMu) * U *
        ((1 + d.cG.box.aPrevA) * d.cG.box.vthTopHiA +
          2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) / d.cG.box.chiLoA ≤ d.cG.cap.ThetaTopCoef) :
    Real.exp (topRateBox d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
        (Readout.inputs d.pd d.j).horizon) := by
  have hA0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 := by
    have e : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    rw [e]; exact zero_le_one.trans hst.hP.one_le_A0
  rw [topRateBox_eq_sharp hA0]
  exact top_theta_sharp_of_pre hst hL hcG hU hu hmu cap_ThetaTopCoef

section OfLetters

/-- In pre-standing, `εs ≤ CK`. -/
private theorem epsS_le_CK {d : LeafData} (hst : PreStanding d) : d.epsS ≤ d.W.CK := by
  have hW := hst.hW
  have hεh := epsS_le_half hst
  have h1 := hW.zetaHi_gt
  have h2 := hW.zetaLo_pos
  have h3 := hW.zetaLo_lt_one
  unfold StageWindows.CK
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos h2 h2]

/-- The norm caps of the layers up to the one under the newest, with constants from the letters. -/
theorem b1c_norm_below_ofLetters {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W)
    (hcG : IsOfLetters d)
    (hL : d.L.Valid) (hdom : d.L.Dominates d.W d.P) :
    ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Readout.tiltS d.pd i.val) *
          Real.exp (normRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
        (Frozen.ofStage d.cG.cap d.pd d.j).normCap i :=
  b1c_norm_below_of_pre hst hPW hcG hL hdom (by rw [cap_eq hcG]; exact le_rfl)
    (by rw [cap_eq hcG, hst.hCdef]; exact le_rfl)

/-- The norm cap of the newest layer, with constants from the letters and valid dominating
letters. -/
theorem b1c_norm_top_ofLetters {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W)
    (hcG : IsOfLetters d)
    (hL : d.L.Valid) (hdom : d.L.Dominates d.W d.P) :
    Real.exp (normRateAt d.cG d.pd d.j (Fin.last d.j) *
        (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).normCap (Fin.last d.j) :=
  b1c_norm_top_of_pre hst hPW hcG hL hdom (by
    rw [cap_eq hcG]
    exact mul_le_mul_of_nonneg_right (epsS_le_CK hst) (Real.exp_pos _).le)

/-- The fine tilt cap of the older layers, with constants from the letters and room
`(56 CW Cvth + 2 kAmpHold) εs ≤ 1`. -/
theorem b1c_thetaOldFine_cap_ofLetters {d : LeafData} (hst : PreStanding d) (hcG : IsOfLetters d)
    (thetaG_room : (56 * d.W.CW * d.W.Cvth + 2 * d.L.kAmpHold) * d.epsS ≤ 1) :
    ∀ i : Fin (d.j + 1), i < prevIdx d.j →
      Real.exp (thetaOldRateFine d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
        d.cG.cap.ThetaOldCoef :=
  b1c_thetaOldFine_cap_of_pre hst hcG
    (by rw [box_eq hcG]; change _ ≤ 1 - 2 * (d.L.kAmpHold * d.epsS); linarith)
    (by rw [cap_eq hcG]; exact le_rfl)

/-- With the initial slope facts `Us0Facts`, the planted vorticity slope `(1 + slopeMu) ustar0` is
at most `OmTopCoef · N / sigma (j - 1)` when `(1 + slopeMu)(1 + δ/4) ≤ OmTopCoef`. -/
private theorem b1c_top_omega_of_us0 {d : LeafData} (hst : PreStanding d) {δ : ℝ}
    (hus0 : Us0Facts d.W d.P d.N1 d.k d.j δ) (hmu : 0 ≤ 1 + d.cG.box.slopeMu)
    (cap_OmTopCoef : (1 + d.cG.box.slopeMu) * (1 + δ / 4) ≤ d.cG.cap.OmTopCoef) :
    (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / Readout.sigma d.pd (d.j - 1) := by
  have hj := hst.one_le
  have h := hus0.us0_hi
  have hN : (Readout.inputs d.pd d.j).Nlay = N d.P d.N1 (d.j + 1) := by rfl
  have hσ : 0 < Readout.sigma d.pd (d.j - 1) := by
    rw [GrowthPlantingReads.sigma_parent_eq hst]; exact hst.hH.sigma_pos d.j (by omega)
  have hN1 : 0 ≤ N d.P d.N1 (d.j + 1) := zero_le_one.trans (one_lt_N_of_pre hst _ (by omega)).le
  rw [hN]
  calc (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0
      ≤ (1 + d.cG.box.slopeMu) *
          ((1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1))) :=
        mul_le_mul_of_nonneg_left h hmu
    _ = (1 + d.cG.box.slopeMu) * (1 + δ / 4) *
          (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) := by ring
    _ ≤ d.cG.cap.OmTopCoef * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) :=
        mul_le_mul_of_nonneg_right cap_OmTopCoef (div_nonneg hN1 hσ.le)
    _ = _ := by rw [mul_div_assoc]

/-- The vorticity cap of the newest layer with constants from the letters, given room
`(1 + 2ε)(1 + kGyr εs) ≤ 3`. -/
theorem b1c_top_omega_ofLetters_us0 {d : LeafData} (hst : PreStanding d)
    (hus0 : Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS))
    (hcG : IsOfLetters d) (hε : 0 < d.eps)
    (omTop_room : (1 + 2 * d.eps) * (1 + d.L.kGyr * d.epsS) ≤ 3) :
    (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / Readout.sigma d.pd (d.j - 1) := by
  have hmu : d.cG.box.slopeMu = 2 * d.eps := by rw [box_eq hcG]; rfl
  have hco : d.cG.cap.OmTopCoef = 3 := by rw [cap_eq hcG]; rfl
  refine b1c_top_omega_of_us0 hst hus0 (by rw [hmu]; linarith) ?_
  rw [hmu, hco, show 4 * d.L.kGyr * d.epsS / 4 = d.L.kGyr * d.epsS by ring]
  exact omTop_room

/-- The `Theta` cap of the newest layer with constants from the letters, when
`27 (1 + Cvth) ≤ ThetaTopCoef`. -/
private theorem b1c_top_theta_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) (hus0 : Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS))
    (hε : 0 < d.eps) (hεle : d.eps ≤ 1 / 4) (hgyr : d.L.kGyr * d.epsS ≤ 1 / 2)
    (haPrev : 2 * BoxesGeneric.growthAPrevTol d.L d.epsS ≤ 1)
    (haOld : d.L.kAmpHold * d.epsS ≤ 1 / 2)
    (hTheta : 27 * (1 + d.W.Cvth) ≤ d.cG.cap.ThetaTopCoef) :
    Real.exp (topRateBox d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
        (Readout.inputs d.pd d.j).horizon) := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hmuq : d.cG.box.slopeMu = 2 * d.eps := by rw [box_eq hcG]; rfl
  have hv : d.cG.box.vthTopHiA = 2 * d.W.Cvth := vthTopHiA_eq hcG
  have hχ : d.cG.box.chiLoA = 1 / 2 := by rw [box_eq hcG]; rfl
  have haR : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [box_eq hcG]; rfl
  have haP : d.cG.box.aPrevA = 2 * BoxesGeneric.growthAPrevTol d.L d.epsS := by
    rw [box_eq hcG]; rfl
  have hg0 : 0 ≤ d.L.kGyr * d.epsS := (mul_pos hL.kGyr_pos hεs).le
  have hk0 : 0 ≤ d.L.kAmpHold * d.epsS := (mul_pos hL.kAmpHold_pos hεs).le
  have haP0 : 0 ≤ BoxesGeneric.growthAPrevTol d.L d.epsS := by
    unfold BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hCv := hst.hW.Cvth_gt
  have hu := hus0.us0_hi
  rw [show 4 * d.L.kGyr * d.epsS / 4 = d.L.kGyr * d.epsS by ring] at hu
  refine b1c_top_theta_of_pre hst hL hcG (U := 1 + d.L.kGyr * d.epsS) (by linarith) hu
    (by rw [hmuq]; linarith) (hTheta.trans' ?_)
  rw [hmuq, hv, hχ, haR, haP, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : (1 + d.epsS) * (1 + 2 * d.eps) * (1 + d.L.kGyr * d.epsS) ≤ 27 / 8 := by
    have ha : (1 + d.epsS) * (1 + 2 * d.eps) ≤ 9 / 4 := by nlinarith
    have hb : 0 ≤ (1 + d.epsS) * (1 + 2 * d.eps) := by positivity
    nlinarith
  have h3 : 0 ≤ (1 + 2 * BoxesGeneric.growthAPrevTol d.L d.epsS) * (2 * d.W.Cvth) +
      2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by positivity
  nlinarith

/-- The `Theta` cap of the newest layer with constants from the letters, for `0 < ε ≤ 1/4`. -/
theorem b1c_top_theta_ofLetters' {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) (hus0 : Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS))
    (hε : 0 < d.eps) (hεle : d.eps ≤ 1 / 4) :
    Real.exp (topRateBox d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
        (Readout.inputs d.pd d.j).horizon) := by
  have hεs := hst.hεs
  have hsm := hst.hsmall
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hA : 0 ≤ d.L.kARate * d.W.CT * d.epsS := (mul_pos (mul_pos hL.kARate_pos hCT) hεs).le
  refine b1c_top_theta_ofLetters hst hL hcG hus0 hε hεle hsm.gyr_small ?_ ?_
    (by rw [cap_eq hcG]; exact le_rfl)
  · unfold BoxesGeneric.growthAPrevTol
    nlinarith [hsm.ladder_small]
  · linarith [hsm.ampHold_quarter]

end OfLetters

end RecoverGCapsOfLetters
end StageAux
end Skeleton
end AffineCore
