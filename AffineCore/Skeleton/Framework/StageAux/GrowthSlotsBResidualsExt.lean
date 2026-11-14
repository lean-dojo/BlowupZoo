/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Residual facts for the old amplitudes at planting

Facts under the planting sub-standing used by the stage-side bundles: the floor `cvth` of the old
relative tilts survives their decay (`hcvth_of_sub`), the old amplitudes at planting are at most
`e^{Ghi}` (`Pamp_old_le_exp_Ghi`), and so they sit below the amplitude cap of `confine`
(`capOld_of_sub`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthSlotsBResidualsExt

open Protocol Leaves BoxesGrowth GrowthPlanting

/-- Under the sub-standing, `cvth ≤ (2/3 - kVarthetaLand εs) e^{-2 CT kVarthetaRate εs}`. -/
theorem hcvth_of_sub {d : LeafData} (hst : SubStanding d) :
    d.W.cvth ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) *
      Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS)) := by
  have hwin := hst.hsmall.vartheta_window.1
  have hdom := hst.hDom.kVarthetaFloor_dom
  have hland := hst.hsmall.vthLand_small
  have hεs := hst.hεs
  have hkr := hst.hL.kVarthetaRate_pos
  have hCT : 0 ≤ d.W.CT := by
    unfold LemmaSWindows.CT; nlinarith [hst.hW.CS_gt]
  set x : ℝ := 2 * d.W.CT * d.L.kVarthetaRate * d.epsS with hx
  set a : ℝ := 2 / 3 - d.L.kVarthetaLand * d.epsS with ha
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by
    rw [ha]; nlinarith [hst.hL.kVarthetaLand_pos, hεs]
  have hmax : d.L.kVarthetaFloor ≤ max d.L.kVarthetaFloor d.L.kVarthetaLand := le_max_left _ _
  have h1 : d.W.cvth ≤ a - x := by nlinarith
  have h2 : a - x ≤ a * (1 - x) := by nlinarith
  have h3 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  calc d.W.cvth ≤ a - x := h1
    _ ≤ a * (1 - x) := h2
    _ ≤ a * Real.exp (-x) := mul_le_mul_of_nonneg_left h3 ha0

/-- Under the sub-standing, `ThetaOldCoef = 2`. -/
private theorem thetaOldCoef_eq {d : LeafData} (hst : SubStanding d) :
    d.cG.cap.ThetaOldCoef = 2 := by
  rw [hst.hcGeq]; rfl

/-- Under the sub-standing, the amplitude cap of the blend `confine` is `2 e^{Ghi}`. -/
private theorem thetaMax_eq {d : LeafData} (hst : SubStanding d) :
    d.cB.conf.thetaMax = 2 * Real.exp d.W.Ghi := by
  rw [hst.hcBeq]; rfl

/-- Under the sub-standing, every old amplitude at the planting of stage `j + 1` is at most
`e^{Ghi}`. -/
private theorem Pamp_old_le_exp_Ghi {d : LeafData} (hst : SubStanding d) (ℓ : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ d.j) :
    d.S.Pamp ℓ (d.S.tIn (d.j + 1)) ≤ Real.exp d.W.Ghi := by
  have hH := hst.hH
  have hj := hst.one_le
  have h0 : 1 ≤ d.P.N0 := ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0
  have hN1 : 1 ≤ d.N1 := hst.hN1.le
  have hgainHi : d.C.gainHi = Real.exp (1 + d.W.vbar + d.L.kGain * d.epsS) := by rw [hst.hCdef]; rfl
  have hwin : 1 + d.W.vbar + d.L.kGain * d.epsS ≤ d.W.Ghi := hst.hsmall.gain_window.2
  have hgain_le : d.C.gainHi ≤ Real.exp d.W.Ghi := by rw [hgainHi]; exact Real.exp_le_exp.2 hwin
  have hgain0 : 0 ≤ d.C.gainHi := by rw [hgainHi]; exact (Real.exp_pos _).le
  have hNge : ∀ m, 1 ≤ N d.P d.N1 m := ScheduleAux.one_le_N d.P d.N1 h0 hN1
  have hrpow_le_one : ∀ m, N d.P d.N1 m ^ (-(7 : ℝ) / 8) ≤ 1 := fun m ↦
    Real.rpow_le_one_of_one_le_of_nonpos (hNge m) (by norm_num)
  rcases Nat.lt_or_ge ℓ d.j with hlt | hge
  · have hℓ2 : ℓ ≤ d.j + 1 - 2 := by omega
    obtain ⟨-, hanc⟩ := hH.gain_anchor ℓ h1 (by omega)
    have htB : d.S.tB ℓ ≤ d.S.tIn (d.j + 1) := CloseCarry.tB_le_tIn hH ℓ h1 (by omega)
    have hdrift := hst.hExtra.logP_eps ℓ h1 hℓ2 (d.S.tIn (d.j + 1)) ⟨htB, le_rfl⟩
    have hPb : 0 < d.S.Pamp ℓ (d.S.tB ℓ) := hH.P_pos_after ℓ h1 hℓ2 (d.S.tB ℓ) ⟨le_rfl, htB⟩
    have hPt : 0 < d.S.Pamp ℓ (d.S.tIn (d.j + 1)) := hH.P_pos ℓ h1 (by omega)
    have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
    have hlog : Real.log (d.S.Pamp ℓ (d.S.tIn (d.j + 1))) ≤
        Real.log (d.S.Pamp ℓ (d.S.tB ℓ)) + d.eps := by
      have := (abs_le.1 hdrift).2
      rw [Real.log_div hPt.ne' hPb.ne'] at this
      linarith
    have hS3 := (hst.hschedF (d.j + 1) (clockLaw_of_standing hst.pre)).2.2.1
    have hQ2 : (Q d.P 2 : ℝ) ≤ Real.log d.N1 := by
      have := ((hS3.2.2 2 (by norm_num) (by omega)).2.2 (le_refl 2)).1
      simpa [N] using this
    have hQ2' : (2 : ℝ) ≤ (Q d.P 2 : ℝ) := by
      have := ScheduleAux.q0_add_two_le_Q d.P 0
      exact_mod_cast le_trans (Nat.le_add_left 2 d.P.q0) this
    have hlogN : Real.log d.N1 ≤ Real.log (N d.P d.N1 ℓ) :=
      ScheduleAux.log_N1_le_log_N d.P d.N1 h0 hN1 ℓ h1
    have hNpos : 0 < N d.P d.N1 ℓ := lt_of_lt_of_le one_pos (hNge ℓ)
    have hrpow : N d.P d.N1 ℓ ^ (-(7 : ℝ) / 8) = Real.exp (-(7 / 8) * Real.log (N d.P d.N1 ℓ)) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
    have hP1 : d.S.Pamp ℓ (d.S.tIn (d.j + 1)) ≤ d.S.Pamp ℓ (d.S.tB ℓ) * Real.exp d.eps := by
      have := Real.exp_le_exp.2 hlog
      rwa [Real.exp_add, Real.exp_log hPt, Real.exp_log hPb] at this
    have hfac : N d.P d.N1 ℓ ^ (-(7 : ℝ) / 8) * Real.exp d.eps ≤ 1 := by
      rw [hrpow, ← Real.exp_add]
      apply Real.exp_le_one_iff.2
      linarith
    calc d.S.Pamp ℓ (d.S.tIn (d.j + 1))
        ≤ d.S.Pamp ℓ (d.S.tB ℓ) * Real.exp d.eps := hP1
      _ ≤ (d.C.gainHi * N d.P d.N1 ℓ ^ (-(7 : ℝ) / 8)) * Real.exp d.eps :=
          mul_le_mul_of_nonneg_right hanc (Real.exp_pos _).le
      _ = d.C.gainHi * (N d.P d.N1 ℓ ^ (-(7 : ℝ) / 8) * Real.exp d.eps) := by ring
      _ ≤ d.C.gainHi * 1 := mul_le_mul_of_nonneg_left hfac hgain0
      _ ≤ Real.exp d.W.Ghi := by rw [mul_one]; exact hgain_le
  · have hℓj : ℓ = d.j := le_antisymm hℓ hge
    subst hℓj
    obtain ⟨-, hland⟩ := hH.land_gain
    have e : d.j + 1 - 1 = d.j := by omega
    rw [e] at hland
    calc d.S.Pamp d.j (d.S.tIn (d.j + 1))
        ≤ d.C.gainHi * N d.P d.N1 d.j ^ (-(7 : ℝ) / 8) := hland
      _ ≤ d.C.gainHi * 1 := mul_le_mul_of_nonneg_left (hrpow_le_one d.j) hgain0
      _ ≤ Real.exp d.W.Ghi := by rw [mul_one]; exact hgain_le

/-- The amplitudes of the planted state are the readout amplitudes at the planting time. -/
private theorem Pamp_x0_eq {d : LeafData} (hst : SubStanding d) (i : Fin (d.j + 1)) :
    Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i =
      d.S.Pamp (i.val + 1) (d.S.tIn (d.j + 1)) := by
  have hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j :=
    (hst.idx d.j (Nat.lt_succ_self d.j)).2
  have htIn : d.S.tIn (d.j + 1) = Readout.tIn d.pd d.j :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have hx0 := InitGeneric.traj_tIn_eq_x0 d.pd d.j
  unfold LeafData.S LeafData.pd at *
  rw [htIn, Bridge.readout_Pamp_eq d.W d.P d.N1 d.k hidx i, hx0]

/-- Under the sub-standing, `ThetaOldCoef` times each old planted amplitude is at most
`thetaMax`. -/
theorem capOld_of_sub {d : LeafData} (hst : SubStanding d) :
    ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i ≤
        d.cB.conf.thetaMax := by
  intro i hi
  rw [thetaOldCoef_eq hst, thetaMax_eq hst, Pamp_x0_eq hst i]
  have hle := Pamp_old_le_exp_Ghi hst (i.val + 1) (by omega) (by have := i.isLt; omega)
  linarith

end GrowthSlotsBResidualsExt
end StageAux
end Skeleton
end AffineCore
