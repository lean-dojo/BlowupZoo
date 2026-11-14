/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.HitsGapResiduals
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.TiltsAndDrifts
import AffineCore.Skeleton.Framework.StageAux.InitGeneric

import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsB
import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsBResidualsExt
public import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The stage-side halves of the fact bundles

We prove the stage-side halves `HitsGapB`, `SteerDataFactsB`, `Us0Facts`, `SteerPampFactsB`,
`GrowthFactsB` and `InitBSFactsB` for leaf data in the planting sub-standing, from the residual and
planting modules.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthSlotsClosed

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting GrowthSlotsB

/-- Under the sub-standing, `HitsGapB` holds at stage `j`. -/
theorem hitsGapB_closed2 {d : LeafData} (hst : SubStanding d) :
    HitsGapB d.L d.epsS d.W d.P d.N1 d.k d.cG d.j :=
  hitsGapB_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
    (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)

/-- Under the sub-standing, `SteerDataFactsB` holds at stage `j`. -/
theorem steerDataFactsB_closed2 {d : LeafData} (hst : SubStanding d) :
    SteerDataFactsB d.W d.P d.N1 d.k d.C d.cG d.cB d.cS d.j d.epsS d.dev :=
  steerDataFactsB_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
    (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)

/-- Under the sub-standing, `Us0Facts` holds with tolerance `4 kGyr εs`. -/
theorem us0Facts_closed2 {d : LeafData} (hst : SubStanding d) :
    Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS) :=
  us0Facts_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
    (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)

/-- Under the sub-standing, `εs (3 + 2 aOldTolA) < (1 - aPrevTolA) vthTopLoA (2/π)`. -/
private theorem hlet_of_sub {d : LeafData} (hst : SubStanding d) :
    d.epsS * (3 + 2 * d.cS.carried.aOldTolA) < (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA *
      (2 / Real.pi) := by
  have hεs := hst.hεs
  have e1 : d.cS.carried.aOldTolA = 2 * d.eps := by rw [hst.hcSeq]; rfl
  have e2 : d.cS.carried.aPrevTolA = 2 * BoxesGeneric.steerAPrevTol d.W d.L d.epsS := by
    rw [hst.hcSeq]; rfl
  have e3 : d.cS.vthTopLoA = 1 / 2 := by rw [hst.hcSeq]; rfl
  rw [e1, e2, e3]
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hA : BoxesGeneric.steerAPrevTol d.W d.L d.epsS ≤ d.L.kEpsA * d.epsS :=
    BoxesGeneric.steerAPrevTol_le hst.hW hst.hL hst.hDom hεs hst.hsmall
  have hq := hst.hsmall.epsA_quarter
  have h28 := hst.hsmall.eps_28th
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hL : d.epsS * (3 + 2 * (2 * d.eps)) ≤ 1 / 7 := by nlinarith
  have hR : (1 : ℝ) / 7 < (1 - 2 * BoxesGeneric.steerAPrevTol d.W d.L d.epsS) * (1 / 2) *
      (2 / Real.pi) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 2 * BoxesGeneric.steerAPrevTol d.W d.L d.epsS := by nlinarith
    have h2 : (1 : ℝ) / 7 < 1 / 2 * (1 / 2) * (2 / Real.pi) := by cega
    have h3 : 0 ≤ (1 / 2) * (2 / Real.pi) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h3]
  linarith

/-- Under the sub-standing, the planted vorticity of the new layer, through the slope ratio window,
is below the vorticity cap of `confine`. -/
private theorem b_omega_top_of_sub {d : LeafData} (hst : SubStanding d) :
    max |d.cG.box.rLoR| |d.cG.box.rHiR| *
        |(BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          min (-(BoxesGeneric.setupAt d.pd d.j).inp.target)
            (-((BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2))| ≤
      BoxesGeneric.omegaCap d.cB.conf d.pd d.j (Fin.last d.j) := by
  have hεs := hst.hεs
  have hpre := hst.pre
  have hus0 := us0Facts_closed2 hst
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hst.hcGeq]; rfl
  have eLo : d.cG.box.rLoR = (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) := by
    rw [hbox]; rfl
  have eHi : d.cG.box.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hbox]; rfl
  have eOm : d.cB.conf.omTopK = 2 * (Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) + 1) *
      (4 + 6 * d.W.Cphi) := by
    rw [hst.hcBeq]; rfl
  have hρ := HitsGapResiduals.logCoef_eigen_quarter hst.hL hst.hDom hst.hεle hεs hst.hsmall
  have hkL := mul_nonneg hst.hL.kLogCoef_pos.le hεs.le
  have hkE := mul_nonneg hst.hL.kEigen_pos.le hεs.le
  have hmax : max |d.cG.box.rLoR| |d.cG.box.rHiR| ≤ 2 := by
    rw [eLo, eHi]
    apply max_le
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have hust : BoxesGeneric.ustarAt d.pd d.j = (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := rfl
  have htgt0 := InitBSFactsBOfStanding.b_target_pos_of_standing hst
  have hσ := InitBSFactsBOfStanding.sigAt_prev_pos d hst
  have hidx := GrowthFactsBRestOfStanding.gfbSide_idx hst
  have hseed : (Frozen.ofStage d.cG.cap d.pd d.j).seedAmp =
      -(Readout.stageSetup d.pd d.j).inp.seed := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
    have hH := hpre.hH
    have hidx' := hidx
    rw [hn] at hH hidx'
    have hPF := InitGeneric.planting_facts_of_hypH hH hidx'
    change Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) = _
    unfold Readings.Pamp
    rw [hn]
    congr 1
    unfold LeafData.pd; exact hPF.top_Theta
  have hsneg := seed_neg hpre
  have hst_lt := seed_lt_target_of_standing hpre
  have hus_pos : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
    obtain ⟨hTol, haOld, _, hp1, -, -, -, -, -⟩ := GrowthSlotsB.growthValues_of_sub hst
    exact ustar0_pos_of_pre hpre hidx hTol hst.cpos.zeta2Floor_pos.le
        (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)
      (floor_num_pos hpre haOld hp1 hst.hcG.b1_vthTopLoR_le_one (GrowthSlotsB.hfloor_of_sub hst))
  have hmin : min (-(BoxesGeneric.setupAt d.pd d.j).inp.target)
      (-((Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2)) =
      -(BoxesGeneric.setupAt d.pd d.j).inp.target := by
    rw [hseed]; apply min_eq_left
    change -(Readout.stageSetup d.pd d.j).inp.target ≤
        -(-(Readout.stageSetup d.pd d.j).inp.seed / 2)
    linarith
  have habs : |(Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
      min (-(BoxesGeneric.setupAt d.pd d.j).inp.target)
        (-((Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2))| =
      (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * (BoxesGeneric.setupAt d.pd d.j).inp.target := by
    grind
  rw [habs]
  have hu : (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      (1 + 4 * d.L.kGyr * d.epsS / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) := by
    rw [← hust]; exact hus0.us0_hi
  have hN : (BoxesGeneric.setupAt d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) := inputs_Nlay_eq d
  have hσeq : BoxesGeneric.sigAt d.pd (d.j - 1) = Readout.sigma d.pd (d.j - 1) := rfl
  change _ ≤ (if (Fin.last d.j).val = d.j then
      d.cB.conf.omTopK * (BoxesGeneric.setupAt d.pd d.j).inp.Nlay *
          (BoxesGeneric.setupAt d.pd d.j).inp.target /
        BoxesGeneric.sigAt d.pd (d.j - 1)
    else d.cB.conf.omegaK * BoxesGeneric.sigAt d.pd (Fin.last d.j))
  rw [ite_eq_left (by simp), eOm, hN, hσeq]
  have hg := hst.hsmall.gyr_small
  have hexp : 0 ≤ Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) := (Real.exp_pos _).le
  have hCphi : 0 ≤ d.W.Cphi := by
    have h := hst.hsmall.phi_window
    have h1 := hst.hP.cLam_pos; have h2 := hst.hP.one_le_H2
    have h3 := mul_nonneg hst.hL.kPhiSteer_pos.le hεs.le
    nlinarith [mul_pos h1 (lt_of_lt_of_le one_pos h2)]
  have hNσ : 0 ≤ N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1) :=
    div_nonneg (lt_trans zero_lt_one (one_lt_N_of_pre hpre (d.j + 1) (by omega))).le hσ.le
  have h1 : max |d.cG.box.rLoR| |d.cG.box.rHiR| * ((Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
      (BoxesGeneric.setupAt d.pd d.j).inp.target) ≤
      2 * ((1 + 4 * d.L.kGyr * d.epsS / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) *
        (BoxesGeneric.setupAt d.pd d.j).inp.target) := by
    have := mul_le_mul hmax (mul_le_mul_of_nonneg_right hu htgt0.le)
        (mul_nonneg hus_pos.le htgt0.le) (by norm_num)
    linarith
  have h2 :
      2 * ((1 + 4 * d.L.kGyr * d.epsS / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) *
        (BoxesGeneric.setupAt d.pd d.j).inp.target) ≤
      2 * (Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) + 1) * (4 + 6 * d.W.Cphi) *
        N d.P d.N1 (d.j + 1) * (BoxesGeneric.setupAt d.pd d.j).inp.target /
          Readout.sigma d.pd (d.j - 1) := by
    rw [show 2 * (Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) + 1) * (4 + 6 * d.W.Cphi) *
        N d.P d.N1 (d.j + 1) * (BoxesGeneric.setupAt d.pd d.j).inp.target /
          Readout.sigma d.pd (d.j - 1) =
        (2 * (Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) + 1) * (4 + 6 * d.W.Cphi)) *
          ((N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) *
            (BoxesGeneric.setupAt d.pd d.j).inp.target) by ring]
    rw [show 2 * ((1 + 4 * d.L.kGyr * d.epsS / 4) *
        (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) *
        (BoxesGeneric.setupAt d.pd d.j).inp.target) =
        (2 * (1 + 4 * d.L.kGyr * d.epsS / 4)) *
          ((N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) *
            (BoxesGeneric.setupAt d.pd d.j).inp.target) by ring]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hNσ htgt0.le)
    nlinarith
  exact le_trans h1 h2

/-- Under the sub-standing, `SteerPampFactsB` holds at stage `j`. -/
theorem steerPampFactsB_closed2 {d : LeafData} (hst : SubStanding d) :
    SteerPampFactsB d.W d.P d.N1 d.k d.cB d.cS d.j d.dev :=
  steerPampFactsB_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
    (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)
    (hlet_of_sub hst)

/-- Under the sub-standing, `GrowthFactsB` holds at stage `j`. -/
theorem growthFactsB_closed2 {d : LeafData} (hst : SubStanding d) :
    GrowthFactsB d.W d.P d.N1 d.k d.C d.cG d.j := by
  have hOmCap : d.W.CW ≤ d.cG.cap.OmOldCoef := by
    rw [hst.hcGeq]; change d.W.CW ≤ 2 * d.W.CW
    have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  exact growthFactsB_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
      (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst) hOmCap
      (GrowthFactsBRestOfStanding.gfbSide_Cvth hst)
    (GrowthSlotsBResidualsExt.hcvth_of_sub hst) hst.hsmall.thetaG_room

/-- Under the sub-standing, `InitBSFactsB` holds at stage `j`. -/
theorem initBSFactsB_closed2 {d : LeafData} (hst : SubStanding d) :
    InitBSFactsB d.W d.P d.N1 d.k d.cG d.cB d.cS d.j :=
  initBSFactsB_closed hst (GrowthFactsBRestOfStanding.gfbSide_idx hst)
    (GrowthFactsBRestOfStanding.gfbSide_oldAmps hst)
    (GrowthSlotsBResidualsExt.capOld_of_sub hst) (b_omega_top_of_sub hst)

end GrowthSlotsClosed
end StageAux
end Skeleton
end AffineCore
