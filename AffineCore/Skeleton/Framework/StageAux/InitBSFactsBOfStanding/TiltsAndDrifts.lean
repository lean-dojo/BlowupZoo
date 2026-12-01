/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.Numerics.Generic
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.LandingSigns
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
public import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Times, steer tilts and growth drifts of the starting states

We prove the first fields of `GrowthAdequate.InitBSFactsB` for leaf data in the planting
sub-standing. Section `T` reads times and positive scales (`b_tin_le_thor_of_standing`,
`scales_of_standing`), and section `A` proves the tilt and relative tilt fields of the steer
(`a3_phiPrev_lo_of_standing`, `a3_phiTop_of_standing`, `a3_vthTop_hi_of_line`) from real
inequalities `core_*`. Section `R` bounds the drifts across the blend of `ρ` and of the gradient
ratio of the previous layer (`b1_rhoDriftPrev_drift_hi_of_standing`,
`b1_aPrev_drift_lo_of_standing`) and of `ρ` of the new layer (`b1_rhoTop_drift_of_standing`) by the
blend rates over the blend length `1/Γ`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitBSFactsBOfStanding

open Protocol

section T
open Protocol BoxesGeneric

/-- Under the sub-standing, `tin ≤ thor` for stage `j`. -/
theorem b_tin_le_thor_of_standing {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d) :
    (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).thor := by
  change (Readout.stageSetup d.pd d.j).tin ≤
    (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon
  have hh : (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / d.S.sigma (d.j - 1) :=
    GrowthPlanting.inputs_horizon_eq (hst.pre)
  have hσ : 0 < d.S.sigma (d.j - 1) := hst.hH.sigma_pos (d.j - 1) (by omega)
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hst.hW.CS_gt
  rw [hh]
  have : 0 ≤ d.W.CS / d.S.sigma (d.j - 1) := div_nonneg hCS.le hσ.le
  linarith

/-- Under the sub-standing, the target is positive. -/
theorem b_target_pos_of_standing {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d) :
    0 < (setupAt d.pd d.j).inp.target :=
  LandingSigns.signs_target_pos d.W d.P d.N1 d.k d.j
    (lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_pre hst.pre (d.j + 1) (by omega)))

/-- Under the sub-standing, `ta ≤ t1`. -/
theorem s_ta_le_t1_of_standing {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d) :
    (setupAt d.pd d.j).ta d.pd.pr d.pd.th ≤ (setupAt d.pd d.j).t1 d.pd.pr d.pd.th := by
  refine ta_le_t1_of_nonneg d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ?_
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h := (hst.sched).Gam_pos
    unfold Leaves.LeafData.pd
    rw [← ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j]
    exact h
  have hb : (Readout.inputs d.pd d.j).blendLen = 1 := by rfl
  change 0 ≤ (Readout.inputs d.pd d.j).blendLen / (Readout.inputs d.pd d.j).Gam
  rw [hb]
  exact div_nonneg zero_le_one hΓ.le

/-- Under the sub-standing, the tilt scales up to stage `j` are positive. -/
theorem tiltScaleAt_pos_of_standing {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d)
    (i : ℕ)
    (hi : i ≤ d.j) :
    0 < tiltScaleAt d.pd i := by
  have h := GrowthPlanting.sTilt_pos (hst.pre) i hi
  have heq : tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) := by
    change Readout.tiltS d.pd i = _
    exact (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i).symm
  rw [heq]; exact h

/-- Under the sub-standing, the clock sizes of the earlier stages are positive. -/
private theorem sigAt_pos_of_standing {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d)
    (i : ℕ) (hi : i < d.j) :
    0 < sigAt d.pd i := by
  have hσ : 0 < d.S.sigma (i + 1) := hst.hH.sigma_pos (i + 1) (Nat.succ_lt_succ hi)
  unfold sigAt Leaves.LeafData.pd
  rw [← Bridge.readout_sigma_succ d.W d.P d.N1 d.k i]
  exact hσ

/-- Under the sub-standing with `j ≥ 2`, the tilt of the previous stage is at most `εs`. -/
private theorem tiltScaleAt_prev_le_epsS {d : Leaves.LeafData} (hst : GrowthPlanting.SubStanding d)
    (hj : 2 ≤ d.j) :
    tiltScaleAt d.pd (d.j - 1) ≤ d.epsS := by
  have hpre := hst.pre
  have hall := hst.hschedF (d.j + 1) (GrowthPlanting.clockLaw_of_standing hpre)
  have h3 := hall.2.2.1
  have hs := (h3.1 d.j hj (Nat.le_succ _)).2.1
  have heq : tiltScaleAt d.pd (d.j - 1) = d.S.sTilt d.P d.N1 d.k (d.j - 1 + 1) := by
    change Readout.tiltS d.pd (d.j - 1) = _
    exact (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k (d.j - 1)).symm
  rw [heq, show d.j - 1 + 1 = d.j by omega]
  unfold SkeletonReadout.sTilt
  simpa [tiltAlong] using hs

/-- Under the sub-standing with `j ≥ 2`, the growth `ρ` drift edge `rhoDriftHiR s_{j-1}` fits the
blend edge `rhoDriftPrevR`. -/
theorem b_rhoDriftPrev_hi_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    2 ≤ d.j → d.cG.box.rhoDriftHiR * tiltScaleAt d.pd (d.j - 1) ≤ d.cB.carried.rhoDriftPrevR := by
  intro hj
  have h_sprev := tiltScaleAt_prev_le_epsS hst hj
  have hG : d.cG.box.rhoDriftHiR = d.L.kRhoIncr := by rw [hst.hcGeq]; rfl
  have hB : d.cB.carried.rhoDriftPrevR = (d.L.kRhoIncr + d.L.kRhoRate * d.W.CT) * d.epsS := by
    rw [hst.hcBeq]; rfl
  rw [hG, hB]
  have h1 : d.L.kRhoIncr * tiltScaleAt d.pd (d.j - 1) ≤ d.L.kRhoIncr * d.epsS :=
    mul_le_mul_of_nonneg_left h_sprev hst.hL.kRhoIncr_pos.le
  have hCT : 0 ≤ d.W.CT := by
    unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have h2 : 0 ≤ d.L.kRhoRate * d.W.CT * d.epsS :=
    mul_nonneg (mul_nonneg hst.hL.kRhoRate_pos.le hCT) hst.hεs.le
  nlinarith

/-- The frame caps of the growth boxes fit the frame bound `frameK / s_i` of the blend `confine`,
given the two cap inequalities. -/
theorem b_frame_of_caps (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (h_capOne : d.cG.cap.normCapOne * tiltScaleAt d.pd 0 ≤ d.cB.conf.frameK)
    (h_capCoef : d.cG.cap.normCapCoef ≤ d.cB.conf.frameK) :
    ∀ i : Fin (d.j + 1), (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).normCap i ≤
      d.cB.conf.frameK / tiltScaleAt d.pd i := by
  intro i
  have hs : 0 < tiltScaleAt d.pd i := tiltScaleAt_pos_of_standing hst i (Nat.lt_succ_iff.mp i.isLt)
  change (if i.val = 0 then d.cG.cap.normCapOne
      else d.cG.cap.normCapCoef / Readout.tiltS d.pd i.val) ≤ d.cB.conf.frameK / tiltScaleAt d.pd i
  split_ifs with h0
  · rw [le_div_iff₀ hs]
    have : tiltScaleAt d.pd i = tiltScaleAt d.pd 0 := by rw [h0]
    rw [this]
    exact h_capOne
  · exact div_le_div_of_nonneg_right h_capCoef hs.le

/-- Under the sub-standing with the old cap inequality, the old amplitude caps fit the blend
`thetaCap`. -/
theorem b_theta_old_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (h_capOld : ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i ≤
        d.cB.conf.thetaMax) :
    ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap i ≤
        thetaCap d.cB.conf d.pd d.j i := by
  have _h1 : 1 ≤ d.j := hst.one_le
  intro i hi
  unfold thetaCap
  change (if i.val = d.j then |(Readout.inputs d.pd d.j).seed| *
      Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
        (Readout.inputs d.pd d.j).horizon)
    else d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i) ≤
    (if i.val = d.j then d.cB.conf.thetaTopK * (setupAt d.pd d.j).inp.target
    else d.cB.conf.thetaMax)
  rw [ite_eq_right hi, ite_eq_right hi]
  exact h_capOld i hi

/-- Under the sub-standing, the old vorticity caps of the growth boxes fit the blend `omegaCap`. -/
theorem b_omega_old_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap i ≤
        omegaCap d.cB.conf d.pd d.j i := by
  intro i hi
  have hσi : 0 ≤ sigAt d.pd i :=
    (sigAt_pos_of_standing hst i (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi)).le
  have hO : d.cG.cap.OmOldCoef = 2 * d.W.CW := by rw [hst.hcGeq]; rfl
  have hK : d.cB.conf.omegaK = 2 * max d.W.CW d.W.CWall := by rw [hst.hcBeq]; rfl
  have hle : d.cG.cap.OmOldCoef ≤ d.cB.conf.omegaK := by grind
  unfold omegaCap
  change (if i.val = d.j then d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay *
      (|(Readout.inputs d.pd d.j).seed| *
        Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
          (Readout.inputs d.pd d.j).horizon)) / Readout.sigma d.pd (d.j - 1)
    else d.cG.cap.OmOldCoef * Readout.sigma d.pd i.val) ≤
    (if i.val = d.j then
      d.cB.conf.omTopK * (setupAt d.pd d.j).inp.Nlay * (setupAt d.pd d.j).inp.target /
        sigAt d.pd (d.j - 1)
    else d.cB.conf.omegaK * sigAt d.pd i)
  rw [ite_eq_right hi, ite_eq_right hi]
  change d.cG.cap.OmOldCoef * sigAt d.pd i.val ≤ d.cB.conf.omegaK * sigAt d.pd i
  exact mul_le_mul_of_nonneg_right hle hσi

/-- Under the sub-standing, the target fits the amplitude cap of the new layer in the blend
`confine`. -/
theorem b_theta_top_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (setupAt d.pd d.j).inp.target ≤ thetaCap d.cB.conf d.pd d.j (Fin.last d.j) := by
  have ht : 0 < (setupAt d.pd d.j).inp.target := b_target_pos_of_standing hst
  have hT : d.cB.conf.thetaTopK = Real.exp (d.W.GallHi + steerPTopExp d.W) + 2 := by
    rw [hst.hcBeq]; rfl
  have hT1 : 1 ≤ d.cB.conf.thetaTopK := by
    rw [hT]; linarith [Real.exp_pos (d.W.GallHi + steerPTopExp d.W)]
  unfold thetaCap
  rw [ite_eq_left (Fin.val_last d.j)]
  nlinarith

end T

section A
open Protocol BoxesGeneric BoxesGrowth GrowthPlanting

/-- Real inequality behind `s_phiPrev`: `e kF εs s ≤ (Cphi + Cvth) Λ s`. -/
private theorem core_s_phiPrev {kF εs Cphi Cvth Lam s : ℝ} (hkF : kF * εs ≤ 1 / 2)
    (hCphi : 0 ≤ Cphi)
    (hCvth : 1 < Cvth) (hL : 1 ≤ εs * Lam) (hεs0 : 0 < εs) (hεs : εs ≤ 1 / 2) (hs : 0 ≤ s) :
    Real.exp 1 * kF * εs * s ≤ (Cphi + Cvth) * (Lam * s) := by
  have he : Real.exp 1 ≤ 3 := by cega
  have hLam : 2 ≤ Lam := by nlinarith
  have h1 : Real.exp 1 * kF * εs ≤ 3 / 2 := by nlinarith [Real.exp_pos 1]
  have h2 : 3 / 2 ≤ (Cphi + Cvth) * Lam := by nlinarith
  calc Real.exp 1 * kF * εs * s ≤ 3 / 2 * s := mul_le_mul_of_nonneg_right h1 hs
    _ ≤ (Cphi + Cvth) * Lam * s := mul_le_mul_of_nonneg_right h2 hs
    _ = (Cphi + Cvth) * (Lam * s) := by ring

/-- Real inequality behind `s_phiTop_hi`: `(1 + kBD εs) s ≤ c (1 + kPS εs) Λ s`. -/
private theorem core_s_phiTop_hi {kBD kPS c εs Lam s : ℝ} (hc : 0 < c) (hdom : 48 ≤ c * kPS)
    (hkBD : kBD * εs ≤ 1 / 2) (hL : 1 ≤ εs * Lam) (hεs0 : 0 < εs) (hs : 0 ≤ s) :
    (1 + kBD * εs) * s ≤ c * (1 + kPS * εs) * (Lam * s) + 0 * s := by
  rw [zero_mul, add_zero]
  have hLam0 : 0 < Lam := by nlinarith
  have h1 : 1 + kBD * εs ≤ 3 / 2 := by linarith
  have h2 : 3 / 2 ≤ c * (1 + kPS * εs) * Lam := by nlinarith
  calc (1 + kBD * εs) * s ≤ 3 / 2 * s := mul_le_mul_of_nonneg_right h1 hs
    _ ≤ c * (1 + kPS * εs) * Lam * s := mul_le_mul_of_nonneg_right h2 hs
    _ = c * (1 + kPS * εs) * (Lam * s) := by ring

/-- Real inequality behind `a3_phiPrev_lo`. -/
private theorem core_a3_phiPrev_lo {c kPS kVH εs Cphi Cvth Lam s : ℝ}
    (hphi : c * (1 + kPS * εs) ≤ Cphi)
    (hvth : 1 + kVH * εs ≤ Cvth) (hCvth : 0 ≤ Cvth) (hLam : 1 ≤ Lam) (hs : 0 ≤ s) :
    c * (1 + kPS * εs) * (Lam * s) + (0 + (1 + kVH * εs)) * s ≤ (Cphi + Cvth) * (Lam * s) := by
  have h1 : c * (1 + kPS * εs) * (Lam * s) ≤ Cphi * (Lam * s) :=
    mul_le_mul_of_nonneg_right hphi (by positivity)
  have h2 : (0 + (1 + kVH * εs)) * s ≤ Cvth * (Lam * s) := by
    rw [zero_add]
    calc (1 + kVH * εs) * s ≤ Cvth * s := mul_le_mul_of_nonneg_right hvth hs
      _ = Cvth * (1 * s) := by ring
      _ ≤ Cvth * (Lam * s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLam hs) hCvth
  linarith

/-- Real inequality behind `a3_phiPrev_hi`. -/
private theorem core_a3_phiPrev_hi {c kPS εs Cphi Cvth vlo varpi s : ℝ}
    (hphi : c * (1 + kPS * εs) ≤ Cphi)
    (hvlo : 0 ≤ vlo) (hCvth : 0 ≤ Cvth) (hvarpi : 0 ≤ varpi) (hs : 0 ≤ s) :
    c * (1 + kPS * εs) * varpi + (0 - vlo) * s ≤ (Cphi + Cvth) * varpi := by nlinarith

/-- If `2 Cvth s ≤ εs s*` with `εs ≤ 1/2` and `s* < 1`, then `2 Cvth s ≤ π/2`. -/
private theorem core_a3_vthTopHiA_le {Cvth s εs sStar : ℝ} (hcone : 2 * Cvth * s ≤ εs * sStar)
    (hεs : εs ≤ 1 / 2) (hsStar0 : 0 ≤ sStar) (hsStar : sStar < 1) :
    2 * Cvth * s ≤ Real.pi / 2 := by
  have : εs * sStar ≤ 1 / 2 * 1 := mul_le_mul hεs hsStar.le hsStar0 (by norm_num)
  linarith [Real.pi_gt_three]

/-- If `d εs ≤ 1/2` and `s ≤ εs ≤ 1/2`, then `(1 + 2 d εs) s ≤ π/2`. -/
private theorem core_rb_angle_le {d εs s : ℝ} (hd : d * εs ≤ 1 / 2) (hs0 : 0 ≤ s) (hs : s ≤ εs)
    (hεs : εs ≤ 1 / 2) : (1 + 2 * (d * εs)) * s ≤ Real.pi / 2 := by
  have h1 : (1 + 2 * (d * εs)) * s ≤ 2 * s := mul_le_mul_of_nonneg_right (by linarith) hs0
  linarith [Real.pi_gt_three]

/-- Real inequality behind `a3_phiTop`, under the domination of `kPS`. -/
private theorem core_a3_phiTop {kBD kPS kChi kChi1 c εs w s : ℝ} (hc : 0 < c)
    (hdom : (1 + 4 * kChi + 6 / c) * (8 + 2 * c + 4 * kChi * c) + 16 * kChi + 8 * kChi1 + 1 ≤ kPS)
    (hkChi0 : 0 ≤ kChi) (hkChi1 : 0 ≤ kChi1) (hkChi : kChi * εs ≤ 1 / 4)
    (hkBD0 : 0 ≤ kBD * εs) (hkBD : kBD * εs ≤ 1 / 2) (hεs0 : 0 < εs) (hεs : εs ≤ 1 / 2)
    (hw0 : 0 ≤ w) (hs : 0 ≤ s) (hsw : s ≤ εs * w) (hy : c * (1 + kPS * εs) * w ≤ εs) :
    Real.arcsin ((max (-(1 - kBD * εs)) (1 + kBD * εs) * s + c * w) / (1 - 2 * (kChi * εs))) ≤
      c * (1 + kPS * εs) * w + 0 * s := by
  rw [zero_mul, add_zero, max_eq_right (by linarith)]
  obtain ⟨a, ha⟩ : ∃ a, a = kChi * εs := ⟨_, rfl⟩
  rw [← ha]
  replace hkChi : a ≤ 1 / 4 := ha ▸ hkChi
  have hkPS0 : 0 ≤ kPS := by
    have h1 : 0 ≤ (1 + 4 * kChi + 6 / c) * (8 + 2 * c + 4 * kChi * c) := by positivity
    linarith
  have hdom' : 4 * kChi + 3 * c⁻¹ + 1 / 12 ≤ 23 / 24 * kPS := by
    have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    have hexp : 8 + 32 * kChi + 48 * c⁻¹ ≤ (1 + 4 * kChi + 6 / c) * (8 + 2 * c + 4 * kChi * c) := by
      have : (1 + 4 * kChi + 6 / c) * (8 + 2 * c + 4 * kChi * c) =
          20 + 2 * c + 12 * kChi * c + 56 * kChi + 16 * kChi ^ 2 * c + 48 * c⁻¹ := by grind
      rw [this]
      nlinarith [mul_nonneg hkChi0 hc.le, mul_nonneg (sq_nonneg kChi) hc.le]
    linarith
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hkChi0 hεs0.le
  have hApos : 0 < 1 - 2 * a := by linarith
  have hnum0 : 0 ≤ (1 + kBD * εs) * s + c * w := by positivity
  have hx : ((1 + kBD * εs) * s + c * w) / (1 - 2 * a) ≤ ((1 + kBD * εs) * s + c * w) * (1 + 4 *
        a) := by
    rw [div_le_iff₀ hApos]
    have : 1 ≤ (1 + 4 * a) * (1 - 2 * a) := by nlinarith
    nlinarith
  have hx2 : ((1 + kBD * εs) * s + c * w) * (1 + 4 * a) ≤ c * w + εs * w * (4 * c * kChi + 3) := by
    have h1 : (1 + kBD * εs) * s ≤ 3 / 2 * (εs * w) := by nlinarith
    have h2 : (1 + kBD * εs) * s * (1 + 4 * a) ≤ 3 / 2 * (εs * w) * 2 :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h3 : c * w * (1 + 4 * a) = c * w + εs * w * (4 * c * kChi) := by rw [ha]; ring
    nlinarith
  obtain ⟨y, hy'⟩ : ∃ y, y = c * (1 + kPS * εs) * w := ⟨_, rfl⟩
  rw [← hy'] at hy ⊢
  have hy0 : 0 ≤ y := by rw [hy']; positivity
  have hy1 : y ≤ 1 := by linarith
  apply Numerics.arcsin_le_of_le_poly3 hy0 hy1
  have hy3 : y ^ 3 / 6 ≤ y * εs / 12 := by
    have : y ^ 2 ≤ εs * εs := by nlinarith
    have : y ^ 3 = y * y ^ 2 := by ring
    nlinarith
  have hkey : 4 * c * kChi + 3 + c / 12 ≤ c * (23 / 24 * kPS) := by
    have h1 := mul_le_mul_of_nonneg_left hdom' hc.le
    have h2 : c * (4 * kChi + 3 * c⁻¹ + 1 / 12) = 4 * c * kChi + 3 + c / 12 := by grind
    linarith
  have hbr : 0 ≤ c * kPS - c / 12 - c * kPS * εs / 12 - 4 * c * kChi - 3 := by
    have hckPS : 0 ≤ c * kPS := mul_nonneg hc.le hkPS0
    have : c * kPS * εs / 12 ≤ c * kPS / 24 := by nlinarith
    nlinarith
  have hR : y - y * εs / 12 - (c * w + εs * w * (4 * c * kChi + 3)) =
      εs * w * (c * kPS - c / 12 - c * kPS * εs / 12 - 4 * c * kChi - 3) := by grind
  have hmain : c * w + εs * w * (4 * c * kChi + 3) ≤ y - y * εs / 12 := by
    have h0 : 0 ≤ εs * w * (c * kPS - c / 12 - c * kPS * εs / 12 - 4 * c * kChi - 3) :=
      mul_nonneg (mul_nonneg hεs0.le hw0) hbr
    rw [← hR] at h0
    exact sub_nonneg.1 h0
  calc ((1 + kBD * εs) * s + c * w) / (1 - 2 * a)
      ≤ ((1 + kBD * εs) * s + c * w) * (1 + 4 * a) := hx
    _ ≤ c * w + εs * w * (4 * c * kChi + 3) := hx2
    _ ≤ y - y * εs / 12 := hmain
    _ ≤ y - y ^ 3 / 6 := by linarith [hy3]

/-- Real inequality behind `a3_vthTop_hi`. -/
private theorem core_a3_vthTop_hi {s εs tA tB a g kVH Cvth : ℝ} (hs0 : 0 < s) (hs : s ≤ εs)
    (hεs : εs ≤ 1 / 2) (htA : 0 ≤ tA) (htB : 0 ≤ tB) (htA2 : tA ≤ 2) (htB1 : tB ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 4) (hg0 : 0 ≤ g) (hg : g ≤ 1 / 2) (hvth : 1 + kVH * εs ≤ Cvth)
    (hkVH : 0 ≤ kVH * εs) (hcone : 2 * Cvth * s ≤ 1 / 2)
    (hres : (1 + tA) ^ 2 * (1 + 2 * tB) * (1 + 4 * a) * (1 + 2 * g) ≤
      (1 + kVH * εs) * (1 - Cvth ^ 2 * εs ^ 2 / 6)) :
    Real.arcsin (Real.sin s * Real.exp tA / ((1 - 2 * a) * ((1 - g) * Real.exp (-tB)))) ≤
      (1 + kVH * εs) * s := by
  have hden : (1 - 2 * a) * ((1 - g) * Real.exp (-tB)) = (1 - 2 * a) * (1 - g) / Real.exp tB := by
    cas
  have hD : 0 < (1 - 2 * a) * (1 - g) := mul_pos (by linarith) (by linarith)
  have hx : Real.sin s * Real.exp tA / ((1 - 2 * a) * ((1 - g) * Real.exp (-tB))) =
      Real.sin s * Real.exp (tA + tB) / ((1 - 2 * a) * (1 - g)) := by
    rw [hden, Real.exp_add]; field_simp
  rw [hx]
  have hsin : Real.sin s ≤ s := Real.sin_le hs0.le
  have hexp : Real.exp (tA + tB) ≤ (1 + tA) ^ 2 * (1 + 2 * tB) := by
    rw [Real.exp_add]
    have hA : Real.exp tA ≤ (1 + tA) ^ 2 := by
      have h := Numerics.exp_le_one_add_two_mul (x := tA / 2) (by linarith) (by linarith)
      have e : Real.exp tA = Real.exp (tA / 2) * Real.exp (tA / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [e, show (1 + tA) ^ 2 = (1 + 2 * (tA / 2)) * (1 + 2 * (tA / 2)) by ring]
      exact mul_le_mul h h (Real.exp_pos _).le (by linarith)
    exact mul_le_mul hA (Numerics.exp_le_one_add_two_mul htB htB1) (Real.exp_pos _).le
      (by positivity)
  have hinv : 1 / ((1 - 2 * a) * (1 - g)) ≤ (1 + 4 * a) * (1 + 2 * g) := by
    rw [div_le_iff₀ hD]
    have h1 : 1 ≤ (1 + 4 * a) * (1 - 2 * a) := by nlinarith
    have h2 : 1 ≤ (1 + 2 * g) * (1 - g) := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((1 + 4 * a) * (1 - 2 * a)) * ((1 + 2 * g) * (1 - g)) := mul_le_mul h1 h2 zero_le_one
          (by linarith)
      _ = (1 + 4 * a) * (1 + 2 * g) * ((1 - 2 * a) * (1 - g)) := by ring
  have hxle : Real.sin s * Real.exp (tA + tB) / ((1 - 2 * a) * (1 - g)) ≤
      s * ((1 + tA) ^ 2 * (1 + 2 * tB) * (1 + 4 * a) * (1 + 2 * g)) := by
    rw [div_eq_mul_one_div]
    calc Real.sin s * Real.exp (tA + tB) * (1 / ((1 - 2 * a) * (1 - g)))
        ≤ s * ((1 + tA) ^ 2 * (1 + 2 * tB)) * ((1 + 4 * a) * (1 + 2 * g)) :=
          mul_le_mul (mul_le_mul hsin hexp (Real.exp_pos _).le hs0.le) hinv (by positivity) (by
              positivity)
      _ = s * ((1 + tA) ^ 2 * (1 + 2 * tB) * (1 + 4 * a) * (1 + 2 * g)) := by ring
  set y := (1 + kVH * εs) * s with hy
  have hy0 : 0 ≤ y := by positivity
  have hys : y ≤ Cvth * s := mul_le_mul_of_nonneg_right hvth hs0.le
  have hy1 : y ≤ 1 := by nlinarith
  apply Numerics.arcsin_le_of_le_poly3 hy0 hy1
  have hy3 : y ^ 3 / 6 ≤ y * (Cvth ^ 2 * εs ^ 2 / 6) := by
    have hCs : Cvth * s ≤ Cvth * εs := by nlinarith
    have hy2 : y ^ 2 ≤ (Cvth * εs) ^ 2 := by
      have : y ≤ Cvth * εs := hys.trans hCs
      exact pow_le_pow_left₀ hy0 this 2
    have e3 : y ^ 3 = y * y ^ 2 := by ring
    have h := mul_le_mul_of_nonneg_left hy2 hy0
    have e : (Cvth * εs) ^ 2 = Cvth ^ 2 * εs ^ 2 := by ring
    rw [e] at h
    rw [e3]; linarith
  have hmain : s * ((1 + tA) ^ 2 * (1 + 2 * tB) * (1 + 4 * a) * (1 + 2 * g)) ≤
      y - y * (Cvth ^ 2 * εs ^ 2 / 6) := by
    have := mul_le_mul_of_nonneg_left hres hs0.le
    have e : y - y * (Cvth ^ 2 * εs ^ 2 / 6) = s * ((1 + kVH * εs) * (1 - Cvth ^ 2 * εs ^ 2 / 6))
        := by linarith
    rw [e]; exact this
  linarith

/-- Real inequality behind `a3_vthTop_lo`. -/
private theorem core_a3_vthTop_lo {s εs tA tB a g kVF : ℝ} (hs0 : 0 < s) (hs : s ≤ εs)
    (hεs : εs ≤ 1 / 2) (htA : 0 ≤ tA) (htB : 0 ≤ tB) (htA2 : tA ≤ 2) (htB1 : tB ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 4) (hg0 : 0 ≤ g) (hg : g ≤ 1 / 2)
    (hres : 2 / 3 - kVF * εs ≤
      2 / 3 * ((1 - tA / 2) ^ 2 * (1 - tB)) * (1 - 4 / 3 * a) * (1 - 2 * g) * (1 - εs ^ 2 / 6)) :
    (2 / 3 - kVF * εs) * s ≤
      Real.arcsin (Real.sin s * Real.exp (-tA) / ((3 / 2 + 2 * a) * ((1 + 2 * g) * Real.exp tB)))
          := by
  have hD : 0 < (3 / 2 + 2 * a) * (1 + 2 * g) := by positivity
  have hx : Real.sin s * Real.exp (-tA) / ((3 / 2 + 2 * a) * ((1 + 2 * g) * Real.exp tB)) =
      Real.sin s * Real.exp (-(tA + tB)) / ((3 / 2 + 2 * a) * (1 + 2 * g)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg tB]; field_simp
  rw [hx]
  have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0.le (by linarith
        [Real.pi_gt_three])
  have hsin : s - s ^ 3 / 6 ≤ Real.sin s := Real.sin_ge_sub_cube hs0.le
  have hsin1 : Real.sin s ≤ s := Real.sin_le hs0.le
  have hx0 : 0 ≤ Real.sin s * Real.exp (-(tA + tB)) / ((3 / 2 + 2 * a) * (1 + 2 * g)) := by
        positivity
  have hx1 : Real.sin s * Real.exp (-(tA + tB)) / ((3 / 2 + 2 * a) * (1 + 2 * g)) ≤ 1 := by
    rw [div_le_one hD]
    have h1 : Real.sin s * Real.exp (-(tA + tB)) ≤ 1 * 1 :=
      mul_le_mul (by linarith) (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le zero_le_one
    nlinarith
  refine le_trans ?_ (Numerics.self_le_arcsin hx0 hx1)
  have hexp : (1 - tA / 2) ^ 2 * (1 - tB) ≤ Real.exp (-(tA + tB)) := by
    rw [neg_add, Real.exp_add]
    have h1 : (1 - tA / 2) ^ 2 ≤ Real.exp (-tA) := by
      have h := Real.add_one_le_exp (-(tA / 2))
      have e : Real.exp (-tA) = Real.exp (-(tA / 2)) * Real.exp (-(tA / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e, sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
    have h2 : 1 - tB ≤ Real.exp (-tB) := by have := Real.add_one_le_exp (-tB); linarith
    exact mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
  have hinv : 2 / 3 * (1 - 4 / 3 * a) * (1 - 2 * g) ≤ 1 / ((3 / 2 + 2 * a) * (1 + 2 * g)) := by
    rw [le_div_iff₀ hD]
    have h1 : (1 - 4 / 3 * a) * (3 / 2 + 2 * a) ≤ 3 / 2 := by nlinarith
    have h2 : (1 - 2 * g) * (1 + 2 * g) ≤ 1 := by nlinarith
    have h2' : 0 ≤ (1 - 2 * g) * (1 + 2 * g) := mul_nonneg (by linarith) (by linarith)
    calc 2 / 3 * (1 - 4 / 3 * a) * (1 - 2 * g) * ((3 / 2 + 2 * a) * (1 + 2 * g))
        = 2 / 3 * (((1 - 4 / 3 * a) * (3 / 2 + 2 * a)) * ((1 - 2 * g) * (1 + 2 * g))) := by ring
      _ ≤ 2 / 3 * (3 / 2 * 1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h2' (by norm_num)) (by norm_num)
      _ = 1 := by norm_num
  have hs3 : s * (1 - εs ^ 2 / 6) ≤ s - s ^ 3 / 6 := by
    have : s ^ 2 ≤ εs ^ 2 := pow_le_pow_left₀ hs0.le hs 2
    nlinarith
  have hfac0 : 0 ≤ (1 - tA / 2) ^ 2 * (1 - tB) := mul_nonneg (sq_nonneg _) (by linarith)
  have hfac1 : 0 ≤ 2 / 3 * (1 - 4 / 3 * a) * (1 - 2 * g) := by cega
  calc (2 / 3 - kVF * εs) * s
      ≤ 2 / 3 * ((1 - tA / 2) ^ 2 * (1 - tB)) * (1 - 4 / 3 * a) * (1 - 2 * g) *
          (1 - εs ^ 2 / 6) * s := mul_le_mul_of_nonneg_right hres hs0.le
    _ = (s * (1 - εs ^ 2 / 6)) * ((1 - tA / 2) ^ 2 * (1 - tB)) *
          (2 / 3 * (1 - 4 / 3 * a) * (1 - 2 * g)) := by ring
    _ ≤ Real.sin s * Real.exp (-(tA + tB)) * (1 / ((3 / 2 + 2 * a) * (1 + 2 * g))) := by
        refine mul_le_mul (mul_le_mul (hs3.trans hsin) hexp hfac0 hsin0) hinv hfac1 (by positivity)
    _ = Real.sin s * Real.exp (-(tA + tB)) / ((3 / 2 + 2 * a) * (1 + 2 * g)) := by ring

/-- Under the sub-standing: `0 < s_j ≤ εs`, `0 < ϖ_j`, and the cone bounds `2 Cvth s_j ≤ εs s*` and
`(Cphi + 2 Cvth) ϖ_j ≤ εs s*`. -/
theorem scales_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    0 < tiltScaleAt d.pd d.j ∧ tiltScaleAt d.pd d.j ≤ d.epsS ∧
      varpiAt d.pd d.j = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) * tiltScaleAt d.pd d.j ∧
      1 ≤ d.epsS * SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) ∧
      2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ d.epsS * d.P.sStar ∧
      (d.W.Cphi + 2 * d.W.Cvth) * varpiAt d.pd d.j ≤ d.epsS * d.P.sStar := by
  have hp := hst.pre
  have hj := hst.one_le
  have hs : tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle = (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k
        (d.j + 1)
    unfold Leaves.LeafData.pd
    rw [ReadoutDict.readout_sTilt_succ]
  have hL : (Readout.inputs d.pd d.j).Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := by rfl
  have hϖ : varpiAt d.pd d.j = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) * tiltScaleAt d.pd d.j
        := by rfl
  have hLam : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) = logGain d.P d.N1 d.k (d.j + 1) := by
    unfold SkeletonReadout.Lam steerRate; rw [ite_eq_right (by omega)]
  obtain ⟨hsε, hεL⟩ := sTilt_le_epsS hp
  have hS3 := (hst.hschedF (d.j + 1) (clockLaw_of_standing hp)).2.2.1
  obtain ⟨hs0, -, hϖeq, -, -, hcone, hconeϖ⟩ := hS3.1 (d.j + 1) (by omega) le_rfl
  refine ⟨by rw [hs]; exact hs0, by rw [hs]; exact hsε, hϖ, by rw [hLam]; exact hεL,
    by rw [hs]; exact hcone, ?_⟩
  have : varpiAt d.pd d.j = tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
    rw [hϖ, hLam, hs]; exact hϖeq.symm
  rw [this]; exact hconeϖ

/-- Under the sub-standing, the drift sizes used below are nonnegative and the growth drift is at
most `1/2`. -/
theorem drifts_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    0 ≤ 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) ∧
      2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) ≤ 2 ∧
      0 ≤ blendInnerDrift d.W d.L * d.epsS ∧ blendInnerDrift d.W d.L * d.epsS ≤ 1 ∧
      0 ≤ d.L.kChi * d.epsS ∧ d.L.kChi * d.epsS ≤ 1 / 4 ∧
      0 ≤ d.L.kGrowthDrift * d.epsS ∧ d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
  have hεs := hst.hεs
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hL := hst.hL
  have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hri := hL.kRhoIncr_pos; have hrr := hL.kRhoRate_pos
  have hdomρ := hst.hDom.kRhoIncr_dom
  have hρε := hst.hsmall.rhoIncr_eps
  have h3 := hL.kBlendPrev_pos; have h4 := hL.kGrowthDrift_pos
  have h5 := hL.kE23_pos; have h6 := hL.kE1_pos
  have hCv : 0 ≤ d.W.Cvth := zero_le_one.trans hst.hW.Cvth_gt.le
  have hbid : 0 ≤ blendInnerDrift d.W d.L :=
      StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hL
  have hble : blendInnerDrift d.W d.L ≤ d.L.kBlendDrift := by
    have := hst.hDom.kBlendDrift_dom
    unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift; nlinarith
  have hchi1 := hst.hsmall.blend_chi1
  have hχ := hL.kChi_pos
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, hst.hsmall.chi_eps.trans hε4,
    by positivity, by nlinarith⟩
  · nlinarith
  · nlinarith

/-- Under the sub-standing, the blend edge `phiPrevR s` fits the steer edge `phiPrevR ϖ`. -/
theorem s_phiPrev_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    d.cB.phiPrevR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j ≤
      d.cS.phiPrevR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, _, hϖ, hεL, -, -⟩ := scales_of_standing d hst
  have h1 : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [hst.hcBeq]; rfl
  have h2 : d.cS.phiPrevR = d.W.Cphi + d.W.Cvth := by rw [hst.hcSeq]; rfl
  have hCphi : 0 ≤ d.W.Cphi := by
    have h := hst.hsmall.phi_window
    have : 0 ≤ d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) := by
      have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; have := hst.hL.kPhiSteer_pos
      have := hst.hεs; positivity
    linarith
  change d.cB.phiPrevR * tiltScaleAt d.pd d.j ≤ d.cS.phiPrevR * varpiAt d.pd d.j
  rw [h1, h2, hϖ]
  exact core_s_phiPrev hst.hsmall.blend_gronwall hCphi hst.hW.Cvth_gt hεL hst.hεs
    hst.hsmall.epss_le_half hs0.le

/-- Under the sub-standing, the blend upper top tilt edge fits the steer edge. -/
theorem s_phiTop_hi_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    d.cB.phiTopHiR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j ≤
      d.cS.phiTopVarpiR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        d.cS.phiTopSR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, -, hϖ, hεL, -, -⟩ := scales_of_standing d hst
  have h1 : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have h2 : d.cS.phiTopVarpiR = d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h3 : d.cS.phiTopSR = 0 := by rw [hst.hcSeq]; rfl
  have hc : 0 < d.P.cLam * d.P.H2 := by
    have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; positivity
  have hdom : 48 ≤ d.P.cLam * d.P.H2 * d.L.kPhiSteer := by
    have h := hst.hDom.kPhiSteer_dom
    have hkChi := hst.hL.kChi_pos; have hkChi1 := hst.hL.kChi1_pos
    have h6 : 48 ≤ d.P.cLam * d.P.H2 * ((1 + 4 * d.L.kChi + 6 / (d.P.cLam * d.P.H2)) *
        (8 + 2 * (d.P.cLam * d.P.H2) + 4 * d.L.kChi * (d.P.cLam * d.P.H2))) := by
      have e : d.P.cLam * d.P.H2 * ((1 + 4 * d.L.kChi + 6 / (d.P.cLam * d.P.H2)) *
          (8 + 2 * (d.P.cLam * d.P.H2) + 4 * d.L.kChi * (d.P.cLam * d.P.H2))) =
          (d.P.cLam * d.P.H2 + 4 * d.L.kChi * (d.P.cLam * d.P.H2) + 6) *
            (8 + 2 * (d.P.cLam * d.P.H2) + 4 * d.L.kChi * (d.P.cLam * d.P.H2)) := by grind
      rw [e]; nlinarith [mul_nonneg hkChi.le hc.le]
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hkBD : d.L.kBlendDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1; have := hst.hL.kGrowthDrift_pos; have := hst.hεs; nlinarith
  change d.cB.phiTopHiR * tiltScaleAt d.pd d.j ≤
    d.cS.phiTopVarpiR * varpiAt d.pd d.j + d.cS.phiTopSR * tiltScaleAt d.pd d.j
  rw [h1, h2, h3, hϖ]
  exact core_s_phiTop_hi hc hdom hkBD hεL hst.hεs hs0.le

/-- Under the sub-standing, the recovered steer band of the top tilt plus the upper relative tilt
edge fits in the recovered previous tilt band:
`phiTopVarpiR ϖ + (phiTopSR + vthTopHiR) s ≤ phiPrevR ϖ`. -/
theorem a3_phiPrev_lo_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    d.cS.phiTopVarpiR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        (d.cS.phiTopSR + d.cS.vthTopHiR) * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k)
            d.j ≤
      d.cS.phiPrevR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, -, hϖ, hεL, -, -⟩ := scales_of_standing d hst
  have h1 : d.cS.phiTopVarpiR = d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h2 : d.cS.phiTopSR = 0 := by rw [hst.hcSeq]; rfl
  have h3 : d.cS.vthTopHiR = 1 + d.L.kVarthetaHi * d.epsS := by rw [hst.hcSeq]; rfl
  have h4 : d.cS.phiPrevR = d.W.Cphi + d.W.Cvth := by rw [hst.hcSeq]; rfl
  have hLam : 1 ≤ SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := by
    have := hst.hsmall.epss_le_half; have := hst.hεs; nlinarith
  change d.cS.phiTopVarpiR * varpiAt d.pd d.j + (d.cS.phiTopSR + d.cS.vthTopHiR) * tiltScaleAt d.pd
        d.j ≤
    d.cS.phiPrevR * varpiAt d.pd d.j
  rw [h1, h2, h3, h4, hϖ]
  exact core_a3_phiPrev_lo hst.hsmall.phi_window hst.hsmall.vartheta_window.2
    (zero_le_one.trans hst.hW.Cvth_gt.le) hLam hs0.le

/-- Under the sub-standing, `phiTopVarpiR ϖ + (phiTopSR - vthTopLoR) s ≤ phiPrevR ϖ`, the other side
of `a3_phiPrev_lo_of_standing`. -/
theorem a3_phiPrev_hi_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    d.cS.phiTopVarpiR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        (d.cS.phiTopSR - d.cS.vthTopLoR) * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k)
            d.j ≤
      d.cS.phiPrevR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, -, hϖ, hεL, -, -⟩ := scales_of_standing d hst
  have h1 : d.cS.phiTopVarpiR = d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h2 : d.cS.phiTopSR = 0 := by rw [hst.hcSeq]; rfl
  have h3 : d.cS.vthTopLoR = 2 / 3 - d.L.kVarthetaFloor * d.epsS := by rw [hst.hcSeq]; rfl
  have h4 : d.cS.phiPrevR = d.W.Cphi + d.W.Cvth := by rw [hst.hcSeq]; rfl
  have hvlo : 0 ≤ 2 / 3 - d.L.kVarthetaFloor * d.epsS := by
    have h := hst.hsmall.vartheta_window.1
    have hc := hst.hW.cvth_pos
    have : d.L.kVarthetaFloor * d.epsS ≤ max d.L.kVarthetaFloor d.L.kVarthetaLand * d.epsS :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hst.hεs.le
    linarith
  have hϖ0 : 0 ≤ varpiAt d.pd d.j := by
    rw [hϖ]; have := hst.hεs; nlinarith
  change d.cS.phiTopVarpiR * varpiAt d.pd d.j + (d.cS.phiTopSR - d.cS.vthTopLoR) * tiltScaleAt d.pd
        d.j ≤
    d.cS.phiPrevR * varpiAt d.pd d.j
  rw [h1, h2, h3, h4]
  exact core_a3_phiPrev_hi hst.hsmall.phi_window hvlo (zero_le_one.trans hst.hW.Cvth_gt.le) hϖ0
        hs0.le

/-- Under the sub-standing, `vthTopHiA s ≤ π/2` for the steer. -/
theorem a3_vthTopHiA_le_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    d.cS.vthTopHiA * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j ≤ Real.pi / 2 := by
  obtain ⟨-, -, -, -, hcone, -⟩ := scales_of_standing d hst
  have h1 : d.cS.vthTopHiA = 2 * d.W.Cvth := by rw [hst.hcSeq]; rfl
  change d.cS.vthTopHiA * tiltScaleAt d.pd d.j ≤ Real.pi / 2
  rw [h1]
  exact core_a3_vthTopHiA_le hcone hst.hsmall.epss_le_half hst.hP.sStar_pos.le hst.hP.sStar_lt_one

/-- Under the sub-standing, the largest blend relative tilt `(vthTopHiR + vthTopDriftA) s` is at
most `π/2`. -/
theorem rb_angle_le_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1
        d.k) d.j ≤
      Real.pi / 2 := by
  obtain ⟨hs0, hsε, -, -, -, -⟩ := scales_of_standing d hst
  have h1 : d.cG.box.vthTopHiR = 1 := by rw [hst.hcGeq]; rfl
  have h2 : d.cB.vthTopDriftA = 2 * (blendInnerDrift d.W d.L * d.epsS) := by rw [hst.hcBeq]; rfl
  have hd : blendInnerDrift d.W d.L * d.epsS ≤ 1 / 2 := by
    have hdom := hst.hDom.kBlendDrift_dom
    have hchi := hst.hsmall.blend_chi1
    have h3 := hst.hL.kBlendPrev_pos; have h4 := hst.hL.kGrowthDrift_pos; have h5 := hst.hεs
    have hle : blendInnerDrift d.W d.L ≤ d.L.kBlendDrift := by
      unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift; nlinarith
    nlinarith
  change (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j ≤ Real.pi / 2
  rw [h1, h2]
  exact core_rb_angle_le hd hs0.le hsε hst.hsmall.epss_le_half

/-- Under the sub-standing, the top tilt reachable during the steer, the arcsine of the blend tilt
edge plus the kick `cLam H2 ϖ` over `chiSharpLoA`, fits in the recovered steer band of the top
tilt. -/
theorem a3_phiTop_of_standing (d : Leaves.LeafData) (hst : SubStanding d) :
    Real.arcsin ((max (-d.cB.phiTopLoR) d.cB.phiTopHiR *
          tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        d.P.cLam * d.P.H2 * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) /
            d.cS.chiSharpLoA) ≤
      d.cS.phiTopVarpiR * varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        d.cS.phiTopSR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, -, hϖ, hεL, -, hconeϖ⟩ := scales_of_standing d hst
  have h1 : d.cB.phiTopLoR = 1 - d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have h2 : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have h3 : d.cS.chiSharpLoA = 1 - 2 * (d.L.kChi * d.epsS) := by rw [hst.hcSeq]; rfl
  have h4 : d.cS.phiTopVarpiR = d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h5 : d.cS.phiTopSR = 0 := by rw [hst.hcSeq]; rfl
  have hc : 0 < d.P.cLam * d.P.H2 := by
    have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; positivity
  have hεs := hst.hεs
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hkChi : d.L.kChi * d.epsS ≤ 1 / 4 := hst.hsmall.chi_eps.trans hε4
  have hkBD0 : 0 ≤ d.L.kBlendDrift * d.epsS := by
    have := hst.hL.kGrowthDrift_pos; have := hst.hL.kBlendPrev_pos
    have := hst.hL.kE23_pos; have := hst.hL.kE1_pos; have := hst.hDom.kBlendDrift_dom
    have : 0 ≤ d.W.Cvth := zero_le_one.trans hst.hW.Cvth_gt.le
    have : 0 ≤ d.L.kBlendDrift := by nlinarith
    positivity
  have hkBD : d.L.kBlendDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1; have := hst.hL.kGrowthDrift_pos; nlinarith
  have hw0 : 0 ≤ varpiAt d.pd d.j := by rw [hϖ]; nlinarith
  have hsw : tiltScaleAt d.pd d.j ≤ d.epsS * varpiAt d.pd d.j := by nlinarith
  have hy : d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) * varpiAt d.pd d.j ≤ d.epsS := by
    have hφ := hst.hsmall.phi_window
    have hCv : 0 ≤ d.W.Cvth := zero_le_one.trans hst.hW.Cvth_gt.le
    have hsS := hst.hP.sStar_lt_one
    calc d.P.cLam * d.P.H2 * (1 + d.L.kPhiSteer * d.epsS) * varpiAt d.pd d.j
        ≤ d.W.Cphi * varpiAt d.pd d.j := mul_le_mul_of_nonneg_right hφ hw0
      _ ≤ (d.W.Cphi + 2 * d.W.Cvth) * varpiAt d.pd d.j := by nlinarith
      _ ≤ d.epsS * d.P.sStar := hconeϖ
      _ ≤ d.epsS := by nlinarith
  change Real.arcsin ((max (-d.cB.phiTopLoR) d.cB.phiTopHiR * tiltScaleAt d.pd d.j +
      d.P.cLam * d.P.H2 * varpiAt d.pd d.j) / d.cS.chiSharpLoA) ≤
    d.cS.phiTopVarpiR * varpiAt d.pd d.j + d.cS.phiTopSR * tiltScaleAt d.pd d.j
  rw [h1, h2, h3, h4, h5]
  exact core_a3_phiTop hc hst.hDom.kPhiSteer_dom hst.hL.kChi_pos.le hst.hL.kChi1_pos.le hkChi
    hkBD0 hkBD hεs hst.hsmall.epss_le_half hw0 hs0.le hsw hy

/-- The upper steer relative tilt edge from its line inequality. -/
theorem a3_vthTop_hi_of_line (d : Leaves.LeafData) (hst : SubStanding d)
    (h_vthTop_hi : (1 + 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS)) ^ 2 *
        (1 + 2 * (blendInnerDrift d.W d.L * d.epsS)) * (1 + 4 * (d.L.kChi * d.epsS)) *
        (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤
      (1 + d.L.kVarthetaHi * d.epsS) * (1 - d.W.Cvth ^ 2 * d.epsS ^ 2 / 6)) :
    Real.arcsin (Real.sin (tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
        Real.exp d.cS.carried.rhoDriftPrevA /
        (d.cS.chiSharpLoA * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftR)))) ≤
      d.cS.vthTopHiR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j := by
  obtain ⟨hs0, hsε, -, -, hcone, -⟩ := scales_of_standing d hst
  have h1 : d.cS.carried.rhoDriftPrevA =
      2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h2 : d.cS.chiSharpLoA = 1 - 2 * (d.L.kChi * d.epsS) := by rw [hst.hcSeq]; rfl
  have h3 : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have h4 : d.cB.rhoTopDriftR = blendInnerDrift d.W d.L * d.epsS := by rw [hst.hcBeq]; rfl
  have h5 : d.cS.vthTopHiR = 1 + d.L.kVarthetaHi * d.epsS := by rw [hst.hcSeq]; rfl
  obtain ⟨htA, htA2, htB, htB1, ha0, ha, hg0, hg⟩ := drifts_of_standing d hst
  have hkVH : 0 ≤ d.L.kVarthetaHi * d.epsS := mul_nonneg hst.hL.kVarthetaHi_pos.le hst.hεs.le
  have hcone' : 2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ 1 / 2 := by
    have := hst.hP.sStar_lt_one; have := hst.hsmall.epss_le_half; have := hst.hεs
    nlinarith
  change Real.arcsin (Real.sin (tiltScaleAt d.pd d.j) * Real.exp d.cS.carried.rhoDriftPrevA /
      (d.cS.chiSharpLoA * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftR)))) ≤
    d.cS.vthTopHiR * tiltScaleAt d.pd d.j
  rw [h1, h2, h3, h4, h5]
  exact core_a3_vthTop_hi hs0 hsε hst.hsmall.epss_le_half htA htB htA2 htB1 ha0 ha hg0 hg
    hst.hsmall.vartheta_window.2 hkVH hcone' h_vthTop_hi

/-- The lower steer relative tilt edge from its line inequality. -/
theorem a3_vthTop_lo_of_line (d : Leaves.LeafData) (hst : SubStanding d)
    (h_vthTop_lo : 2 / 3 - d.L.kVarthetaFloor * d.epsS ≤
      2 / 3 * ((1 - 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) / 2) ^ 2 *
          (1 - blendInnerDrift d.W d.L * d.epsS)) * (1 - 4 / 3 * (d.L.kChi * d.epsS)) *
        (1 - 2 * (d.L.kGrowthDrift * d.epsS)) * (1 - d.epsS ^ 2 / 6)) :
    d.cS.vthTopLoR * tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j ≤
      Real.arcsin (Real.sin (tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
        Real.exp (-d.cS.carried.rhoDriftPrevA) /
        (d.cS.chiSharpHiA * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftR))) := by
  obtain ⟨hs0, hsε, -, -, -, -⟩ := scales_of_standing d hst
  have h1 : d.cS.carried.rhoDriftPrevA =
      2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) := by
    rw [hst.hcSeq]; rfl
  have h2 : d.cS.chiSharpHiA = 3 / 2 + 2 * (d.L.kChi * d.epsS) := by rw [hst.hcSeq]; rfl
  have h3 : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by rw [hst.hcGeq]; rfl
  have h4 : d.cB.rhoTopDriftR = blendInnerDrift d.W d.L * d.epsS := by rw [hst.hcBeq]; rfl
  have h5 : d.cS.vthTopLoR = 2 / 3 - d.L.kVarthetaFloor * d.epsS := by rw [hst.hcSeq]; rfl
  obtain ⟨htA, htA2, htB, htB1, ha0, ha, hg0, hg⟩ := drifts_of_standing d hst
  change d.cS.vthTopLoR * tiltScaleAt d.pd d.j ≤
    Real.arcsin (Real.sin (tiltScaleAt d.pd d.j) * Real.exp (-d.cS.carried.rhoDriftPrevA) /
      (d.cS.chiSharpHiA * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftR)))
  rw [h1, h2, h3, h4, h5]
  exact core_a3_vthTop_lo hs0 hsε hst.hsmall.epss_le_half htA htB htA2 htB1 ha0 ha hg0 hg
        h_vthTop_lo

end A

section R
open Protocol BoxesGeneric

/-- The rate of stage `j` is the readout rate of stage `j + 1`. -/
theorem Gam_eq (d : Leaves.LeafData) :
    (setupAt d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) :=
  (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm

/-- Under the sub-standing, `σ_{j-1} > 0`. -/
theorem sigAt_prev_pos (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 < sigAt d.pd (d.j - 1) := by
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 + 1 =
      d.j by have := hst.one_le; omega]
  exact hst.hH.sigma_pos d.j (Nat.lt_succ_self _)

/-- Under the sub-standing, the schedule items `SchedS1` to `SchedS5` at stage `j + 1`. -/
theorem sched_at (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    SchedS1 d.epsS d.S.sigma (d.j + 1) ∧
      SchedS3 d.W d.P d.epsS d.N1 d.k (tiltAlong d.P d.N1 d.k d.S.sigma)
        (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
      SchedS5 d.W d.P d.epsS d.N1 d.k (d.j + 1) := by
  have hall := hst.hschedF (d.j + 1) (GrowthPlanting.clockLaw_of_standing
      hst.pre)
  exact ⟨hall.1, hall.2.2.1, hall.2.2.2.2.1⟩

/-- Under the sub-standing, `(1 - εs) Σ_{p < j} σ_p ≤ σ_{j-1}`. -/
private theorem sum_sigma_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 - d.epsS) * (∑ p ∈ Finset.range d.j, d.S.sigma p) ≤ d.S.sigma (d.j - 1) := by
  have h := (sched_at d hst).1.2.2.2.2.1 (d.j - 1) (by have := hst.one_le; omega)
  have hj : d.j - 1 + 1 = d.j := by have := hst.one_le; omega
  rw [hj] at h
  exact h.1

/-- Under the sub-standing, `1 / logGain ≤ εs`. -/
private theorem inv_logGain_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    1 / logGain d.P d.N1 d.k (d.j + 1) ≤ d.epsS := by
  obtain ⟨hLpos, hL1, -⟩ := (sched_at d hst).2.2.1 (d.j + 1) (by omega) le_rfl
  rw [div_le_iff₀ hLpos]; linarith

/-- Under the sub-standing, `omOldAbsB ≤ 2 CW`. -/
theorem omOldAbsB_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    BlendRates.omOldAbsB d.cB ≤ 2 * d.W.CW := by
  rw [hst.hcBeq]
  change max |d.W.cW / 2| |2 * d.W.CW| ≤ 2 * d.W.CW
  have h1 := hst.hW.cW_pos; have h2 := hst.hW.cW_lt; have h3 := hst.hW.CW_gt
  have h4 := hst.hW.vbar_gt
  refine max_le ?_ ?_
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]

/-- Under the sub-standing, the blend `ρ` rate of the previous layer over the blend length `1/Γ` is
at most `8 CW εs`. -/
theorem rhoPrevRate_over_Gam_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    BlendRates.rhoPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) ≤
      8 * d.W.CW * d.epsS := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hε2 := hst.hsmall.epss_le_half
  have hσp : 0 < d.S.sigma (d.j - 1) := hst.hH.sigma_pos _ (by omega)
  have hsum : BlendRates.rhoPrevRateB d.cB d.pd d.j =
      BlendRates.omOldAbsB d.cB * ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) := by
    unfold BlendRates.rhoPrevRateB
    rw [Finset.mul_sum, ← ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1)
      (n := d.j - 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg : (i < prevIdx d.j) = (i.val < d.j - 1) := by rfl
    simp only [hg, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
  have hS : ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ≤
      ∑ p ∈ Finset.range d.j, d.S.sigma p
      := by
    have h0 : 0 ≤ d.S.sigma 0 := by rw [hst.hH.sigma_zero]; exact Real.sqrt_nonneg _
    have := Finset.sum_range_succ' (fun p ↦ d.S.sigma p) (d.j - 1)
    rw [show d.j - 1 + 1 = d.j by omega] at this
    linarith
  have hS' := sum_sigma_le d hst
  have hΓ := GrowthPlanting.rate_window_of_standing hst.pre
  have hL := inv_logGain_le d hst
  obtain ⟨hLpos, -, -⟩ := (sched_at d hst).2.2.1 (d.j + 1) (by omega) le_rfl
  have hc := omOldAbsB_le d hst
  have hc0 := BlendRates.omOldAbsB_nonneg d.cB
  rw [hsum, Gam_eq]
  have hΓpos : 0 < d.S.Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hsumle : ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ≤ d.S.sigma (d.j - 1) / (1
      - d.epsS) := by
    rw [le_div_iff₀ h1ε]; nlinarith
  have hquot : d.S.sigma (d.j - 1) / (1 - d.epsS) * (1 / d.S.Gam d.P d.N1 d.k (d.j + 1)) ≤
      1 / ((1 - d.epsS) ^ 2 * logGain d.P d.N1 d.k (d.j + 1)) := by
    have h1 : 1 / d.S.Gam d.P d.N1 d.k (d.j + 1) ≤
        1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1))) :=
      one_div_le_one_div_of_le (by positivity) hΓ
    calc d.S.sigma (d.j - 1) / (1 - d.epsS) * (1 / d.S.Gam d.P d.N1 d.k (d.j + 1))
        ≤ d.S.sigma (d.j - 1) / (1 - d.epsS) *
            (1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ((1 - d.epsS) ^ 2 * logGain d.P d.N1 d.k (d.j + 1)) := by grind
  have hinv : 1 / ((1 - d.epsS) ^ 2 * logGain d.P d.N1 d.k (d.j + 1)) ≤ 4 * d.epsS := by
    rw [div_le_iff₀ (by positivity)]
    have h14 : 1 / 4 ≤ (1 - d.epsS) ^ 2 := by nlinarith
    have := mul_le_mul h14 ((div_le_iff₀ hLpos).1 hL) (by positivity) (by positivity)
    nlinarith
  calc BlendRates.omOldAbsB d.cB * (∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1)) *
        (1 / d.S.Gam d.P d.N1 d.k (d.j + 1))
      ≤ BlendRates.omOldAbsB d.cB * (d.S.sigma (d.j - 1) / (1 - d.epsS) *
          (1 / d.S.Gam d.P d.N1 d.k (d.j + 1))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumle (by positivity)) hc0
    _ ≤ BlendRates.omOldAbsB d.cB * (4 * d.epsS) :=
        mul_le_mul_of_nonneg_left (hquot.trans hinv) hc0
    _ ≤ 2 * d.W.CW * (4 * d.epsS) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 8 * d.W.CW * d.epsS := by ring

/-- Under the sub-standing, `rhoDriftPrevR = (kRhoIncr + kRhoRate CT) εs`. -/
private theorem cB_rhoDriftPrevR (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cB.carried.rhoDriftPrevR = (d.L.kRhoIncr + d.L.kRhoRate * d.W.CT) * d.epsS := by
  rw [hst.hcBeq]; rfl

/-- Under the sub-standing, `8 CW ≤ kRhoRate CT`. -/
private theorem eight_CW_le_kRhoRate_CT (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    8 * d.W.CW ≤ d.L.kRhoRate * d.W.CT := by
  have h2 := hst.hDom.kRhoRate_dom
  have h3 := hst.hW.CS_gt
  have h4 := hst.hW.Cvth_gt
  have hCW : 0 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  rw [hCT]
  have hR : 0 ≤ d.L.kRhoRate := le_trans (by positivity) h2
  have h5 : d.L.kRhoRate * 2 ≤ d.L.kRhoRate * (2 * d.W.CS) := by nlinarith
  have h6 : 10 * d.W.CW ≤ 10 * d.W.CW * d.W.Cvth := by nlinarith
  linarith

/-- Under the sub-standing, the growth `rhoDriftLoR` is zero. -/
private theorem cG_rhoDriftLoR (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) : d.cG.box.rhoDriftLoR
    = 0 := by
  rw [hst.hcGeq]; rfl

/-- Under the sub-standing, the growth `rhoDriftHiR` is `kRhoIncr`. -/
private theorem cG_rhoDriftHiR (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cG.box.rhoDriftHiR = d.L.kRhoIncr := by rw [hst.hcGeq]; rfl

/-- Under the sub-standing, the `ρ` drift of the previous layer across the blend keeps it above the
lower blend edge. -/
theorem b1_rhoDriftPrev_drift_lo_of_standing (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) :
    -d.cB.carried.rhoDriftPrevR ≤
      d.cG.box.rhoDriftLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k)
          (d.j - 1) -
        BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam) := by
  have h := rhoPrevRate_over_Gam_le d hst
  have h8 := eight_CW_le_kRhoRate_CT d hst
  have hI := hst.hL.kRhoIncr_pos
  have hεs := hst.hεs
  rw [cB_rhoDriftPrevR d hst, cG_rhoDriftLoR d hst, zero_mul, zero_sub, neg_le_neg_iff]
  change BlendRates.rhoPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) ≤
    (d.L.kRhoIncr + d.L.kRhoRate * d.W.CT) * d.epsS
  nlinarith

/-- Under the sub-standing, the `ρ` drift of the previous layer across the blend keeps it below
`rhoDriftPrevR`. -/
theorem b1_rhoDriftPrev_drift_hi_of_standing (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) :
    2 ≤ d.j →
    d.cG.box.rhoDriftHiR *
        BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) (d.j - 1) +
      BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j *
        (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam) ≤
      d.cB.carried.rhoDriftPrevR := by
  intro hj2
  change d.cG.box.rhoDriftHiR * tiltScaleAt d.pd (d.j - 1) +
      BlendRates.rhoPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) ≤
    d.cB.carried.rhoDriftPrevR
  have h := rhoPrevRate_over_Gam_le d hst
  have h8 := eight_CW_le_kRhoRate_CT d hst
  have hI := hst.hL.kRhoIncr_pos
  have hεs := hst.hεs
  rw [cB_rhoDriftPrevR d hst, cG_rhoDriftHiR d hst, GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
  have hj : d.j - 1 + 1 = d.j := by omega
  rw [hj]
  have hs : d.L.kRhoIncr * d.S.sTilt d.P d.N1 d.k d.j ≤ d.L.kRhoIncr * d.epsS :=
    mul_le_mul_of_nonneg_left ((sched_at d hst).2.1.1 d.j hj2 (Nat.le_succ _)).2.1 hI.le
  nlinarith

/-- Under the sub-standing, `(1 - εs²) gOldCeilB ≤ (1 + 2ε) σ_{j-1}²`. -/
theorem gOldCeilB_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 - d.epsS ^ 2) * BlendRates.gOldCeilB d.cB d.pd d.j ≤
      (1 + 2 * d.eps) * d.S.sigma (d.j - 1) ^ 2 := by
  have hj := hst.one_le
  have hεs := hst.hεs; have hε := hst.hε
  have hε2 := hst.hsmall.epss_le_half
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have hS1 := (hall.1.2.2.2.2.1 (d.j - 1) (by omega)).2
  rw [show d.j - 1 + 1 = d.j by omega] at hS1
  have hA0 : (setupAt d.pd d.j).P.A0 = d.P.A0 := ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hA0p : 0 ≤ d.P.A0 := zero_le_one.trans hst.hP.one_le_A0
  have hσ0 : d.S.sigma 0 ^ 2 = d.P.A0 := by
    rw [hst.hH.sigma_zero]; exact Real.sq_sqrt hA0p
  have ha : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have hsum : (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (1 + d.cB.carried.aOldTolA) * sigAt d.pd q.val ^ 2 else 0) =
      (1 + 2 * d.eps) * ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ^ 2 := by
    rw [Finset.mul_sum, ← ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1)
      (n := d.j - 1) (by omega)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hg : (q < prevIdx d.j) = (q.val < d.j - 1) := by rw [Fin.lt_def]; rfl
    simp only [hg, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, ha]
  have hS : d.P.A0 + ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ^ 2 =
      ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 := by
    rw [← hσ0]
    have := Finset.sum_range_succ' (fun p ↦ d.S.sigma p ^ 2) (d.j - 1)
    rw [show d.j - 1 + 1 = d.j by omega] at this
    linarith
  unfold BlendRates.gOldCeilB
  rw [hsum, hA0, abs_of_nonneg hA0p]
  have h12 : 0 ≤ 1 + 2 * d.eps := by linarith
  have h1ε : 0 ≤ 1 - d.epsS ^ 2 := by nlinarith
  calc (1 - d.epsS ^ 2) * (d.P.A0 + (1 + 2 * d.eps) * ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i
      + 1) ^ 2)
      ≤ (1 - d.epsS ^ 2) * ((1 + 2 * d.eps) *
          (d.P.A0 + ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ h1ε
        nlinarith
    _ = (1 + 2 * d.eps) * ((1 - d.epsS ^ 2) * ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2) := by grind
    _ ≤ (1 + 2 * d.eps) * d.S.sigma (d.j - 1) ^ 2 := mul_le_mul_of_nonneg_left hS1 h12

/-- Under the sub-standing, the blend rate of `log Pamp` of the previous layer over `1/Γ` is at most
`8 kBlendPrev εs³ / (1 - aPrevTolA)`. -/
private theorem logPPrevRate_over_Gam_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (haA : 0 < 1 - d.cB.carried.aPrevTolA) :
    BlendRates.logPPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) ≤
      8 * (d.L.kBlendPrev * d.epsS) * d.epsS ^ 2 / (1 - d.cB.carried.aPrevTolA) := by
  have hj := hst.one_le
  have hεs := hst.hεs; have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε2 := hst.hsmall.epss_le_half
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have hsep := (hall.1.1 d.j hj le_rfl).2
  obtain ⟨hLpos, hL1, -⟩ := (hall.2.2.2.2.1).1 (d.j + 1) (by omega) le_rfl
  have hGlo := GrowthPlanting.rate_window_of_standing hst.pre
  have hG : 0 < (d.S.Gam d.P d.N1 d.k (d.j + 1)) := hst.sched.Gam_pos
  have hσp : 0 < d.S.sigma (d.j - 1) := hst.hH.sigma_pos _ (by omega)
  have hσj : 0 < d.S.sigma d.j := hst.hH.sigma_pos _ (Nat.lt_succ_self _)
  have hA : d.cB.omPrevA = 2 * (d.L.kBlendPrev * d.epsS) := by rw [hst.hcBeq]; rfl
  have hkB := hst.hL.kBlendPrev_pos
  have hg := gOldCeilB_le d hst
  have h1ε2 : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hg' : BlendRates.gOldCeilB d.cB d.pd d.j ≤
      (1 + 2 * d.eps) * d.S.sigma (d.j - 1) ^ 2 / (1 - d.epsS ^ 2) := by
    rw [le_div_iff₀ h1ε2]; linarith
  unfold BlendRates.logPPrevRateB
  rw [Gam_eq, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
      show d.j - 1 + 1 = d.j by omega, hA]
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hiΓ : 1 / (d.S.Gam d.P d.N1 d.k (d.j + 1))
      ≤ 1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1))) :=
    one_div_le_one_div_of_le (mul_pos h1ε (mul_pos hLpos hσp)) hGlo
  have hL : 1 / logGain d.P d.N1 d.k (d.j + 1) ≤ d.epsS := by rw [div_le_iff₀ hLpos]; linarith
  have hnum : 2 * (d.L.kBlendPrev * d.epsS) * BlendRates.gOldCeilB d.cB d.pd d.j /
        ((1 - d.cB.carried.aPrevTolA) * d.S.sigma d.j) * (1 / (d.S.Gam d.P d.N1 d.k (d.j + 1))) ≤
      2 * (d.L.kBlendPrev * d.epsS) * ((1
          + 2 * d.eps) * d.S.sigma (d.j - 1) ^ 2 / (1 - d.epsS ^ 2)) /
        ((1 - d.cB.carried.aPrevTolA) * d.S.sigma d.j) *
        (1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)))) := by
    refine mul_le_mul ?_ hiΓ (by positivity) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hg' (by positivity)
  refine hnum.trans ?_
  have e : 2 * (d.L.kBlendPrev * d.epsS) * ((1
      + 2 * d.eps) * d.S.sigma (d.j - 1) ^ 2 / (1 - d.epsS ^ 2)) /
        ((1 - d.cB.carried.aPrevTolA) * d.S.sigma d.j) *
        (1 / ((1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)))) =
      (2 * (d.L.kBlendPrev * d.epsS)) *
        (((1 + 2 * d.eps) / ((1 - d.epsS ^ 2) * (1 - d.epsS))) *
          ((d.S.sigma (d.j - 1) / d.S.sigma d.j) * (1 / logGain d.P d.N1 d.k (d.j + 1)))) /
        (1 - d.cB.carried.aPrevTolA) := by cas
  rw [e]
  refine div_le_div_of_nonneg_right ?_ haA.le
  have hrat : d.S.sigma (d.j - 1) / d.S.sigma d.j ≤ d.epsS := by
    rw [div_le_iff₀ hσj]; exact hsep
  have hc : (1 + 2 * d.eps) / ((1 - d.epsS ^ 2) * (1 - d.epsS)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hprod : (d.S.sigma (d.j - 1) / d.S.sigma d.j) * (1 / logGain d.P d.N1 d.k (d.j + 1)) ≤
      d.epsS * d.epsS := mul_le_mul hrat hL (by positivity) hεs.le
  have hcl := mul_le_mul hc hprod (by positivity) (by norm_num)
  calc 2 * (d.L.kBlendPrev * d.epsS) *
        ((1 + 2 * d.eps) / ((1 - d.epsS ^ 2) * (1 - d.epsS)) *
          (d.S.sigma (d.j - 1) / d.S.sigma d.j * (1 / logGain d.P d.N1 d.k (d.j + 1))))
      ≤ 2 * (d.L.kBlendPrev * d.epsS) * (4 * (d.epsS * d.epsS)) :=
        mul_le_mul_of_nonneg_left hcl (by positivity)
    _ = 8 * (d.L.kBlendPrev * d.epsS) * d.epsS ^ 2 := by ring

/-- If the blend rate constants times `εs` are at most `1/8`, then `εs ≤ 1/16`,
`blendInnerDrift εs ≤ 1/8` and `blendInnerDrift ≥ 0`. -/
theorem eps_small_of_blend_rate (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (h : (2 + ((d.L.kE23 + d.L.kE1) + (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev)) *
      d.epsS ≤ 1 / 8) :
    d.epsS ≤ 1 / 16 ∧ blendInnerDrift d.W d.L * d.epsS ≤ 1 / 8 ∧ 0 ≤ blendInnerDrift d.W d.L := by
  have hbid0 : 0 ≤ blendInnerDrift d.W d.L :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hst.hL
  have hexp : (2 + blendInnerDrift d.W d.L) * d.epsS ≤ 1 / 8 := by
    unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift; exact h
  have hεs := hst.hεs
  refine ⟨by nlinarith, by nlinarith, hbid0⟩

/-- Under the sub-standing, the increment of the previous gradient ratio across the blend is
nonnegative and at most `1/2`. -/
private theorem aPrev_increment_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 ≤ (BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam) ∧
    4 * ((BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam))
              ≤ d.L.kARate * d.W.CT * d.epsS ∧
    (BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)
              ≤ 1 / 2 := by
  change 0 ≤ (BlendRates.rhoPrevRateB d.cB d.pd d.j + BlendRates.logPPrevRateB d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) ∧
    4 * ((BlendRates.rhoPrevRateB d.cB d.pd d.j + BlendRates.logPPrevRateB d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam)) ≤ d.L.kARate * d.W.CT * d.epsS ∧
    (BlendRates.rhoPrevRateB d.cB d.pd d.j + BlendRates.logPPrevRateB d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) ≤ 1 / 2
  have hεs := hst.hεs; have hε := hst.hε
  obtain ⟨hε16, hbid, _⟩ := eps_small_of_blend_rate d hst hst.hsmall.blend_rate_small
  have hdom := hst.hDom.kEpsA_dom2
  have hhalf := hst.hsmall.aPrevTol_half
  have hKdom := hst.hDom.kARate_dom
  have hRdom := hst.hDom.kRhoRate_dom
  have hLP := hst.hL.kLogPRate_pos
  have hCv := hst.hW.Cvth_gt; have hCS := hst.hW.CS_gt
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hkB := hst.hL.kBlendPrev_pos
  have hkC := hst.hL.kClock_pos; have hkR := hst.hL.kRhoIncr_pos; have hkA := hst.hL.kARate_pos
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  have hK0 : 0 < d.L.kARate * d.W.CT := by rw [hCT]; positivity
  have haA : d.cB.carried.aPrevTolA =
      2 * ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have haA2 : 1 / 2 ≤ 1 - d.cB.carried.aPrevTolA := by nlinarith
  have haApos : 0 < 1 - d.cB.carried.aPrevTolA := by linarith
  have hr := rhoPrevRate_over_Gam_le d hst
  have hl := logPPrevRate_over_Gam_le d hst haApos
  have hkBε : d.L.kBlendPrev * d.epsS ≤ 1 / 2 := by
    have h2 := hst.hDom.kBlendDrift_dom; have h1 := hst.hsmall.blend_chi1
    have h3 := hst.hL.kE23_pos; have h4 := hst.hL.kE1_pos; have h5 := hst.hL.kGrowthDrift_pos
    have hsq : 0 ≤ d.W.Cvth ^ 2 := sq_nonneg _
    have c1 : d.L.kBlendPrev ≤ (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2 + 1) * d.L.kBlendPrev :=
      le_mul_of_one_le_left hkB.le (by linarith)
    have c2 : d.L.kBlendPrev ≤ d.L.kBlendDrift := by linarith
    have c3 := mul_le_mul_of_nonneg_right c2 hεs.le
    have c4 : 0 ≤ d.L.kGrowthDrift * d.epsS := by positivity
    linarith
  have hl' : BlendRates.logPPrevRateB d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) ≤
      d.epsS / 2 := by
    refine hl.trans ?_
    rw [div_le_iff₀ haApos]
    have e2 : d.epsS ^ 2 ≤ d.epsS * (1 / 16) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left hε16 hεs.le
    have e1 : 8 * (d.L.kBlendPrev * d.epsS) * d.epsS ^ 2 ≤ 8 * (1 / 2) * (d.epsS * (1 / 16)) :=
      mul_le_mul (by linarith) e2 (by positivity) (by norm_num)
    have e3 : d.epsS / 2 * (1 / 2) ≤ d.epsS / 2 * (1 - d.cB.carried.aPrevTolA) :=
      mul_le_mul_of_nonneg_left haA2 (by positivity)
    linarith
  have hG : 0 < (setupAt d.pd d.j).inp.Gam := by rw [Gam_eq]; exact hst.sched.Gam_pos
  have hr0 : 0 ≤ BlendRates.rhoPrevRateB d.cB d.pd d.j :=
    BlendRates.rhoPrevRateB_nonneg d.cB d.pd d.j fun i hi ↦ by
      rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
          exact (hst.hH.sigma_pos _ (by omega)).le
  have hl0 : 0 ≤ BlendRates.logPPrevRateB d.cB d.pd d.j := by
    unfold BlendRates.logPPrevRateB
    refine div_nonneg (mul_nonneg ?_ ?_) (mul_nonneg haApos.le (sigAt_prev_pos d hst).le)
    · rw [hst.hcBeq]; change 0 ≤ 2 * (d.L.kBlendPrev * d.epsS); positivity
    · unfold BlendRates.gOldCeilB
      refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun q _ ↦ ?_)
      split_ifs
      · have ha : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
        rw [ha]; positivity
      · exact le_rfl
  have hx0 : 0 ≤ (BlendRates.rhoPrevRateB d.cB d.pd d.j + BlendRates.logPPrevRateB d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) := by positivity
  have hK : 40 * d.W.CW ≤ d.L.kARate * d.W.CT := by
    have a1 : 2 ≤ d.W.CT := by rw [hCT]; linarith
    have a2 : d.L.kARate * 2 ≤ d.L.kARate * d.W.CT := mul_le_mul_of_nonneg_left a1 hkA.le
    have a4 : 10 * d.W.CW ≤ 10 * d.W.CW * d.W.Cvth :=
      le_mul_of_one_le_right (by positivity) hCv.le
    linarith
  have hKε := mul_le_mul_of_nonneg_right hK hεs.le
  have hCWε : d.epsS ≤ d.W.CW * d.epsS := le_mul_of_one_le_left hεs.le hCW
  have hCWs : d.W.CW * d.epsS ≤ 1 / 320 := by
    have hkE1 := hst.hDom.kE1_dom
    have h40 : 40 * d.W.CW ≤ d.L.kE1 := by
      have : 40 * d.W.CW ≤ 40 * d.W.CW * d.W.Cvth ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      linarith
    have h1 : 40 * d.W.CW * d.epsS ≤ d.L.kE1 * d.epsS := mul_le_mul_of_nonneg_right h40 hεs.le
    have h2 : d.L.kE1 * d.epsS ≤ blendInnerDrift d.W d.L * d.epsS := by
      refine mul_le_mul_of_nonneg_right ?_ hεs.le
      unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
      have := hst.hL.kE23_pos
      have : 0 ≤ (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := by positivity
      linarith
    linarith
  rw [add_mul]
  refine ⟨by rw [← add_mul]; exact hx0, by linarith, by linarith⟩

/-- Under the sub-standing, `aPrevR = (kClock + 4 kRhoIncr) εs`. -/
private theorem cG_aPrevR (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS := by rw [hst.hcGeq]; rfl

/-- Under the sub-standing, `aPrevTolR = (kClock + 4 kRhoIncr) εs + kARate CT εs`. -/
private theorem cB_aPrevTolR (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cB.carried.aPrevTolR =
      (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS := by
  rw [hst.hcBeq]; rfl

/-- Under the sub-standing, the previous gradient ratio after the blend drift stays below
`1 + aPrevTolR`. -/
theorem b1_aPrev_drift_hi_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 + d.cG.box.aPrevR) *
        Real.exp ((BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)) ≤
      1 + d.cB.carried.aPrevTolR := by
  obtain ⟨hx0, hx4, hxh⟩ := aPrev_increment_le d hst
  rw [cG_aPrevR d hst, cB_aPrevTolR d hst]
  generalize hx : (BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)
              = x at hx0 hx4 hxh ⊢
  have hεs := hst.hεs
  have ha0 : 0 ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS := by
    have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; positivity
  have ha1 : (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS ≤ 1 := by
    have := hst.hDom.kEpsA_dom2; have := hst.hsmall.aPrevTol_half
    have := hst.hL.kARate_pos; have hCT : d.W.CT = 2 * d.W.CS := rfl
    have := hst.hW.CS_gt
    nlinarith
  have hexp : Real.exp x ≤ 1 + 2 * x := by cega
  nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS
    by linarith)]

/-- Under the sub-standing, the previous gradient ratio after the blend drift stays above
`1 - aPrevTolR`. -/
theorem b1_aPrev_drift_lo_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    1 - d.cB.carried.aPrevTolR ≤
      (1 - d.cG.box.aPrevR) *
        Real.exp (-((BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)))
              := by
  obtain ⟨hx0, hx4, hxh⟩ := aPrev_increment_le d hst
  rw [cG_aPrevR d hst, cB_aPrevTolR d hst]
  generalize hx : (BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
          BlendRates.logPPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)
              = x at hx0 hx4 hxh ⊢
  have hεs := hst.hεs
  have ha0 : 0 ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS := by
    have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; positivity
  have ha1 : (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS ≤ 1 := by
    have := hst.hDom.kEpsA_dom2; have := hst.hsmall.aPrevTol_half
    have := hst.hL.kARate_pos; have hCT : d.W.CT = 2 * d.W.CS := rfl
    have := hst.hW.CS_gt
    nlinarith
  have hexp : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS
    by linarith)]

/-- Under the sub-standing, `s_j σ_{j-1} ≤ (1 + εs) Γ`. -/
theorem s_sigma_le_Gam (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    BoxesGeneric.tiltScaleAt d.pd d.j * BoxesGeneric.sigAt d.pd (d.j - 1) ≤
      (1 + d.epsS) * (setupAt d.pd d.j).inp.Gam := by
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have h9 := (hall.2.2.2.2.2.2.2.2.1.1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.2.2.2.1
  rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq,
      Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, Gam_eq, show d.j - 1 + 1 =
      d.j + 1 - 1 by have := hst.one_le; omega]
  exact h9

/-- Under the sub-standing, `vthTopCap ≤ 2 s_j`. -/
theorem vthTopCap_le (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤ 2 * BoxesGeneric.tiltScaleAt d.pd d.j := by
  have hs : 0 ≤ BoxesGeneric.tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
    exact ((sched_at d hst).2.1.1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).1.le
  unfold BlendCaps.vthTopCap
  refine mul_le_mul_of_nonneg_right ?_ hs
  have hLo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have hHi : d.cG.box.vthTopHiR = 1 := by rw [hst.hcGeq]; rfl
  have hD : d.cB.vthTopDriftA = 2 * (blendInnerDrift d.W d.L * d.epsS) := by rw [hst.hcBeq]; rfl
  rw [hLo, hHi, hD]
  have h1 := hst.hsmall.blend_chi1
  have h2 := hst.hDom.kBlendDrift_dom
  have h3 := hst.hL.kGrowthDrift_pos; have h4 := hst.hL.kBlendPrev_pos
  have h5 := hst.hL.kE23_pos; have h6 := hst.hL.kE1_pos
  have hεs := hst.hεs
  have hCv : 0 ≤ d.W.Cvth := zero_le_one.trans hst.hW.Cvth_gt.le
  have hbid : blendInnerDrift d.W d.L * d.epsS ≤ 1 / 2 := by
    unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
    have : ((d.L.kE23 + d.L.kE1) + (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev) ≤
        d.L.kBlendDrift := by nlinarith
    nlinarith
  have hBD : 0 ≤ d.L.kBlendDrift := by nlinarith
  have hgd : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by nlinarith
  rw [abs_of_nonneg (by nlinarith), abs_one, max_eq_right (by nlinarith)]
  linarith

/-- Under the sub-standing, the `ρ` drift of the new layer across the blend is at most
`rhoTopDriftR`. -/
theorem b1_rhoTop_drift_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (BlendRates.rhoPrevRateB d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j +
        d.cB.omPrevA * BoxesGeneric.sigAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) (d.j - 1) *
          BlendCaps.vthTopCap d.cG d.cB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
      (1 / (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).inp.Gam)
          ≤ d.cB.rhoTopDriftR := by
  change (BlendRates.rhoPrevRateB d.cB d.pd d.j +
      d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j) *
    (1 / (setupAt d.pd d.j).inp.Gam) ≤ d.cB.rhoTopDriftR
  have hrate := rhoPrevRate_over_Gam_le d hst
  have hcap := vthTopCap_le d hst
  have hsg := s_sigma_le_Gam d hst
  have hA : d.cB.omPrevA = 2 * (d.L.kBlendPrev * d.epsS) := by rw [hst.hcBeq]; rfl
  have hR : d.cB.rhoTopDriftR = blendInnerDrift d.W d.L * d.epsS := by rw [hst.hcBeq]; rfl
  have hΓ : 0 < (setupAt d.pd d.j).inp.Gam := by rw [Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 ≤ sigAt d.pd (d.j - 1) := (sigAt_prev_pos d hst).le
  have hεs := hst.hεs
  have hε2 := hst.hsmall.epss_le_half
  have hkB := hst.hL.kBlendPrev_pos
  have h5 := hst.hL.kE23_pos
  have hkE1 := hst.hDom.kE1_dom
  have hCv := hst.hW.Cvth_gt
  have hCW : 0 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hpar : d.cB.omPrevA * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
      (1 / (setupAt d.pd d.j).inp.Gam) ≤ 6 * (d.L.kBlendPrev * d.epsS) := by
    rw [hA]
    have h1 : sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤
        2 * ((1 + d.epsS) * (setupAt d.pd d.j).inp.Gam) := by nlinarith
    have h2 : sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
        (1 / (setupAt d.pd d.j).inp.Gam) ≤ 2 * (1 + d.epsS) := by
      rw [mul_one_div, div_le_iff₀ hΓ]; linarith
    calc 2 * (d.L.kBlendPrev * d.epsS) * sigAt d.pd (d.j - 1)
        * BlendCaps.vthTopCap d.cG d.cB d.pd d.j *
          (1 / (setupAt d.pd d.j).inp.Gam)
        = 2 * (d.L.kBlendPrev * d.epsS) * (sigAt d.pd (d.j - 1) *
            BlendCaps.vthTopCap d.cG d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam)) := by ring
      _ ≤ 2 * (d.L.kBlendPrev * d.epsS) * (2 * (1 + d.epsS)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 6 * (d.L.kBlendPrev * d.epsS) := by
          have h0 : 0 ≤ 2 * (d.L.kBlendPrev * d.epsS) := by positivity
          nlinarith
  rw [add_mul, hR]
  have hsum : 8 * d.W.CW * d.epsS + 6 * (d.L.kBlendPrev * d.epsS) ≤
      blendInnerDrift d.W d.L * d.epsS := by
    unfold blendInnerDrift StageAnalysis.StageLetters.blendInnerDrift
    have h12 : 12 ≤ 4 * d.W.Cvth + 8 * d.W.Cvth ^ 2 := by nlinarith
    have hc2 : 1 ≤ d.W.Cvth ^ 2 := by nlinarith
    have h40 : 40 * d.W.CW ≤ d.L.kE1 := by nlinarith
    have hcoef : 8 * d.W.CW + 6 * d.L.kBlendPrev ≤
        (d.L.kE23 + d.L.kE1) + (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := by nlinarith
    nlinarith
  linarith

/-- Under the sub-standing, the clock sizes below layer `l` sum to at most a multiple of
`σ_{l-1}`. -/
theorem sum_sig_lt_le (d : Leaves.LeafData)
    (hst : GrowthPlanting.SubStanding d) (l : Fin (d.j + 1)) :
    (1 - d.epsS) * (∑ q : Fin (d.j + 1), if q < l then sigAt d.pd q.val else 0) ≤ d.S.sigma l.val
        := by
  have hall := hst.hschedF (d.j + 1)
    (GrowthPlanting.clockLaw_of_standing hst.pre)
  have h := (hall.1.2.2.2.2.1 l.val (by omega)).1
  have hconv : (∑ q : Fin (d.j + 1), if q < l then sigAt d.pd q.val else 0) =
      ∑ i ∈ Finset.range l.val, d.S.sigma (i + 1) := by
    rw [← ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1) (n := l.val) (by omega)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hg : (q < l) = (q.val < l.val) := by rw [Fin.lt_def]
    simp only [hg, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
  have h0 : 0 ≤ d.S.sigma 0 := by rw [hst.hH.sigma_zero]; exact Real.sqrt_nonneg _
  have hle : ∑ i ∈ Finset.range l.val, d.S.sigma (i + 1) ≤ ∑ p ∈ Finset.range (l.val
      + 1), d.S.sigma p := by
    rw [Finset.sum_range_succ' (fun p ↦ d.S.sigma p) l.val]; linarith
  have hε : 0 ≤ 1 - d.epsS := by have := hst.hsmall.epss_le_half; linarith
  rw [hconv]
  exact (mul_le_mul_of_nonneg_left hle hε).trans h

end R
end InitBSFactsBOfStanding
end StageAux
end Skeleton
end AffineCore
