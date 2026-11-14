/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.InitGeneric

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingReads
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.SteerDataResiduals
import AffineCore.Skeleton.Framework.StageAux.HitsGapResiduals
import AffineCore.Skeleton.Framework.StageAux.SteerPampFactsBOfStanding
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfLetters
import AffineCore.Skeleton.Framework.StageAux.RecoverGCapsOfLetters
import AffineCore.Skeleton.Framework.StageAux.Us0OfLetters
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The stage-side halves of the fact bundles from the planting

We prove the stage-side bundles `HitsGapB`, `GrowthFactsB`, `SteerPampFactsB`, `Us0Facts`,
`SteerDataFactsB` and `InitBSFactsB` at the planting of stage `j + 1`, first under explicit linear
inequalities between the letters (`*_of_linear`, `*_of_pre`), then for leaf data in the planting
sub-standing with the old amplitudes at planting controlled (`*_closed`). The arithmetic lemmas
`rate_line_of_linear`, `ramp_line_of_linear` and the room facts `hfloor_of_sub`, `hramp_of_sub`
reduce the bundle fields to the domination and smallness ranges of the letters.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthSlotsB

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting

/-- `HitsGapB` at stage `j` under the planting standing, the stage index at planting and the floor
inequality on the growth constants. -/
private theorem hitsGapB_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) (hchi : 0 < d.cG.box.chiHiR)
    (hr0 : 0 ≤ d.cG.box.rLoR) (hτ0 : 0 ≤ d.cG.cap.taMaxCoef) (hvHi : d.cG.box.vthTopHiR ≤ 3)
    (hfloor : d.epsS * (3 + 2 * d.cG.box.aOldR) <
      (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi))
    (hrate : d.cG.box.chiHiR * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ^ 2 ≤
      d.cG.cap.taMaxCoef * d.cG.box.rLoR *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) :
    HitsGapB d.L d.epsS d.W d.P d.N1 d.k d.cG d.j := by
  have hv0 := hst.hcG.vthTopLoR_nonneg
  have hv1 := hst.hcG.b1_vthTopLoR_le_one
  have hs := frozen_s_pos hst (Fin.last d.j)
  have hsε : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ d.epsS := by
    rw [frozen_s_last_eq]; exact (sTilt_le_epsS hst).1
  have hεh := hst.hsmall.epss_le_half
  have hfl := floor_num_pos hst haOld hp1 hv1 hfloor
  refine ⟨mul_nonneg hv0 hs.le, ?_, frozen_sig_pos hst, hfl,
      ustar0_pos_of_pre hst hidx hTol hz2.le hOld hfl,
    gap_of_rate hst (rate_of_letters hst hidx hTol hz2 hOld haOld hp1 hchi hr0 hτ0 hrate)⟩
  have hπ := Real.pi_gt_three
  change d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ Real.pi / 2
  rcases le_or_gt 0 d.cG.box.vthTopHiR with _ | hv
  · calc d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ 3 * (1 / 2) :=
          mul_le_mul hvHi (le_trans hsε hεh) hs.le (by norm_num)
      _ ≤ Real.pi / 2 := by linarith
  · have : d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hv.le hs.le
    linarith

/-- Under the planting standing with `e^{-1/εs} ≤ 2 pTopLoR`, half the seed amplitude is below the
lower amplitude edge `pTopLoR target` of the blend. -/
private theorem clamp_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hp : Real.exp (-(1 / d.epsS)) ≤ 2 * d.cB.pTopLoR) :
    BoxesGeneric.seedAmpAt d.pd d.j / 2 ≤
      d.cB.pTopLoR * (Readout.stageSetup d.pd d.j).inp.target := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hseed : BoxesGeneric.seedAmpAt d.pd d.j = -(Readout.stageSetup d.pd d.j).inp.seed := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
    have hH := hst.hH
    have hidx' := hidx
    rw [hn] at hH hidx'
    have hPF := InitGeneric.planting_facts_of_hypH hH hidx'
    unfold BoxesGeneric.seedAmpAt Readings.Pamp BoxesGeneric.setupAt
    rw [hn]
    congr 1
    unfold LeafData.pd; exact hPF.top_Theta
  have hlog := log_target_div_seed hst
  have hsneg := seed_neg hst
  have htpos : 0 < (Readout.stageSetup d.pd d.j).inp.target :=
    lt_trans (neg_pos.2 hsneg) (seed_lt_target_of_standing hst)
  have hL1 := (sTilt_le_epsS hst).2
  have hratio : (Readout.stageSetup d.pd d.j).inp.target = -(Readout.stageSetup d.pd d.j).inp.seed *
      Real.exp (logGain d.P d.N1 d.k (d.j + 1)) := by
    rw [← hlog, Real.exp_log (div_pos htpos (neg_pos.2 hsneg))]
    field_simp [hsneg.ne]
  rw [hseed, hratio]
  have hLge : 1 / d.epsS ≤ logGain d.P d.N1 d.k (d.j + 1) := by
    rw [div_le_iff₀ hεs]; linarith
  have hexp : Real.exp (-(1 / d.epsS)) * Real.exp (logGain d.P d.N1 d.k (d.j + 1)) ≥ 1 := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hs0 : 0 < -(Readout.stageSetup d.pd d.j).inp.seed := neg_pos.2 hsneg
  have h2 : 1 ≤ 2 * d.cB.pTopLoR * Real.exp (logGain d.P d.N1 d.k (d.j + 1)) :=
    le_trans hexp (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  nlinarith [h2, hs0]

/-- `(1 + g)(1 + η)² ≤ (1 + t)(1 - ρ)(1 - s)` when the small numbers satisfy
`2 (g + ρ + s + 3η) ≤ t`. -/
private theorem rate_line_of_linear {g η t ρ s : ℝ} (hg : 0 ≤ g) (hη : 0 ≤ η) (hρ0 : 0 ≤ ρ)
    (hs0 : 0 ≤ s) (hη4 : η ≤ 1 / 4) (hρ4 : ρ ≤ 1 / 4) (hg4 : g ≤ 1 / 4) (ht4 : t ≤ 1)
    (hdom : 2 * (g + ρ + s + 3 * η) ≤ t) :
    (1 + g) * (1 + η) ^ 2 ≤ (1 + t) * ((1 - ρ) * (1 - s)) := by
  nlinarith [mul_nonneg hg hη, mul_nonneg hρ0 hs0, mul_nonneg hη hη,
      mul_nonneg hg (mul_nonneg hη hη),
    mul_nonneg (sub_nonneg.2 hρ4) hs0]

/-- Under the planting standing with `phiPast εs ≤ π`, `phiPast s_{i+1} ≤ π` for the earlier
stages. -/
private theorem phiPast_tilt_le_pi_of_pre {d : LeafData} (hst : PreStanding d)
    (hphiPast : d.C.phiPast * d.epsS ≤ Real.pi)
    (i : Fin (d.j + 1)) (hi : i.val + 1 ≤ d.j) :
    d.C.phiPast * Readout.tiltS d.pd (i.val + 1) ≤ Real.pi := by
  have hs : Readout.tiltS d.pd (i.val + 1) ≤ d.epsS := by
    rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]
    exact (sTilt_pos_le_of_pre hst (by omega) (by omega)).2
  have hC : 0 ≤ d.C.phiPast := by
    rw [hst.hCdef]; change (0 : ℝ) ≤ 3 * d.W.Cvth; linarith [hst.hW.Cvth_gt]
  exact le_trans (mul_le_mul_of_nonneg_left hs hC) hphiPast

/-- Under the planting standing, `z2C ≤ lenLo cos (phiPast s_{i+1})`, so the old covectors start
upright. -/
private theorem z2_plant_of_pre {d : LeafData} (hst : PreStanding d) (hphiPast0 : 0 ≤ d.C.phiPast)
    (hphiPast : d.C.phiPast * d.epsS ≤ Real.pi) (hlenLo0 : 0 ≤ d.C.lenLo)
    (hz2plant : d.cG.box.z2C ≤ d.C.lenLo * Real.cos (d.C.phiPast * d.epsS))
    (i : Fin (d.j + 1)) (hi : i.val + 1 ≤ d.j) :
    d.cG.box.z2C ≤ d.C.lenLo * Real.cos (d.C.phiPast * Readout.tiltS d.pd (i.val + 1)) := by
  have hs : Readout.tiltS d.pd (i.val + 1) ≤ d.epsS := by
    rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]
    exact (sTilt_pos_le_of_pre hst (by omega) (by omega)).2
  have hs0 : 0 ≤ Readout.tiltS d.pd (i.val + 1) := by
    rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]; exact (sTilt_pos hst _ (by omega)).le
  refine le_trans hz2plant (mul_le_mul_of_nonneg_left ?_ hlenLo0)
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hphiPast0 hs0) hphiPast
      (mul_le_mul_of_nonneg_left hs hphiPast0)

/-- `GrowthFactsB` at stage `j` under the planting standing and the listed inequalities on the
constants. -/
private theorem growthFactsB_of_pre {d : LeafData} (hst : PreStanding d)
    (hphiPast : d.C.phiPast * d.epsS ≤ Real.pi)
    (hz2plant : d.cG.box.z2C ≤ d.C.lenLo * Real.cos (d.C.phiPast * d.epsS))
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P) (hPW : d.P.Compatible d.W) (hε4 : d.eps ≤ 1 / 4)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) (hp0 : 0 ≤ d.cG.box.aPrevR)
    (hchiLo : 0 < d.cG.box.chiLoR) (hrHi : 0 ≤ d.cG.box.rHiR) (hvH1 : 1 ≤ d.cG.box.vthTopHiR)
    (hvH3 : d.cG.box.vthTopHiR ≤ 3)
    (hramp : (((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * d.cG.box.rHiR) ^ 2 ≤
      4 * d.cG.box.chiLoR ^ 2 *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))))
    (haTol0 : 0 ≤ d.C.aTolLand) (haTolLe : d.C.aTolLand ≤ d.L.kClock * d.epsS)
    (hth_len : d.pd.th.lenLo < d.cG.box.lenLoC) (hth_z2 : d.pd.th.z2Lo < d.cG.box.z2C)
    (hcap : d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS))
    (normCapCoef_room : d.epsS ≤ d.cG.cap.normCapCoef)
    (psiG_room : d.C.psiTol + 336 * d.W.CW * d.W.CS * d.epsS ^ 2 ≤ d.cG.box.psiTolR)
    (hΘcoef : 0 ≤ d.cG.cap.ThetaTopCoef) (hΩcoef : 0 ≤ d.cG.cap.OmTopCoef)
    (OmTopCoef_room : 1 ≤ d.cG.cap.OmTopCoef ^ 2 *
      ((1 - d.cG.box.aPrevR) - Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))))
    (hOmCap : d.W.CW ≤ d.cG.cap.OmOldCoef) (hCvth : 1 + d.C.varthetaUpTol ≤ d.W.Cvth)
    (hcvth : d.W.cvth ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) *
      Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS)))
    (hfloor : d.epsS * (3 + 2 * d.cG.box.aOldR) <
      (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi))
    (psiTol_le : d.C.psiTol ≤ d.cG.box.psiTolR)
    (kGrowthDrift_dom64 : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift)
    (kGrowthDrift_dom88 : 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS ≤ d.L.kGrowthDrift)
    (h_b1c_psiCap : (1 + d.cG.box.psiTolA) * BoxesGrowth.sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      d.cG.box.psiCap)
    (h_b1c_norm_below : ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      (if i.val + 1 ≤ 1 then (1 : ℝ) else d.C.CK / Protocol.Readout.tiltS d.pd i.val) *
          Real.exp (GrowthRates.normRateAt d.cG d.pd d.j i *
            (Protocol.Readout.stageSetup d.pd d.j).inp.horizon) ≤
            (Frozen.ofStage d.cG.cap d.pd d.j).normCap i)
    (h_b1c_norm_top : Real.exp (GrowthRates.normRateAt d.cG d.pd d.j (Fin.last d.j) *
      (Protocol.Readout.stageSetup d.pd d.j).inp.horizon) ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).normCap (Fin.last d.j))
    (h_b1c_thetaOldFine_cap : ∀ i : Fin (d.j + 1), i < prevIdx d.j →
      Real.exp (GrowthRates.thetaOldRateFine d.cG d.pd d.j i *
        (Protocol.Readout.stageSetup d.pd d.j).inp.horizon) ≤ d.cG.cap.ThetaOldCoef)
    (h_b1c_top_theta : Real.exp
      (topRateBox d.cG d.pd d.j * (Protocol.Readout.stageSetup d.pd d.j).inp.horizon) ≤
      Real.exp (d.cG.cap.ThetaTopCoef * (Protocol.Readout.inputs d.pd d.j).Gam *
        (Protocol.Readout.inputs d.pd d.j).horizon))
    (h_b1c_top_omega : (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      d.cG.cap.OmTopCoef * (Protocol.Readout.inputs d.pd d.j).Nlay / Protocol.Readout.sigma
        d.pd (d.j - 1)) :
    GrowthFactsB d.W d.P d.N1 d.k d.C d.cG d.j where
  thLenLo_lt := hth_len
  thZ2Lo_lt := hth_z2
  nlay_pos := nlay_pos hst
  tilt_letters := tilt_letters hst
  seed_neg := seed_neg hst
  seed_lt_target := seed_lt_target_of_standing hst
  taMax_nonneg := taMax_nonneg hst
  taMax_fit := GrowthFactsBRestOfStanding.taMax_fit_of_standing hst hcap
  fit := GrowthFactsBRestOfStanding.fit_of_standing hst hcap
  stageLen := GrowthFactsBRestOfStanding.stageLen_of_standing hst hcap
  normCap_top := GrowthPlantingReads.normCap_top_of_pre hst normCapCoef_room
  tiltS_pos := GrowthFactsBRestOfStanding.tiltS_pos_of_standing hst
  z2_top := GrowthPlantingReads.z2_top_of_pre' hst (by rw [hcGeq]; rfl) hε4
  ThetaTop := thetaTop hst hΘcoef
  OmegaTop := GrowthPlantingReads.OmegaTop_of_pre hst hidx hTol hz2.le hOld haOld hΘcoef
    hΩcoef OmTopCoef_room
  OmegaCap_hi := GrowthFactsBRestOfStanding.OmegaCap_hi_of_standing hst hcGeq hL hDom hOmCap
  phiPrev := GrowthFactsBRestOfStanding.phiPrev_of_standing hcGeq
  phiTop_lo := GrowthFactsBRestOfStanding.phiTop_lo_of_standing hst hcGeq
  phiTop_hi := GrowthFactsBRestOfStanding.phiTop_hi_of_standing hcGeq
  tiltS_top_range := GrowthFactsBRestOfStanding.tiltS_top_range_of_standing hst
  vthTop_lo := GrowthFactsBRestOfStanding.vthTop_lo_of_standing hst hcGeq
  vthTop_hi := GrowthFactsBRestOfStanding.vthTop_hi_of_standing hcGeq
  OmPrev_lo := GrowthFactsBRestOfStanding.OmPrev_lo_of_standing hcGeq
  OmPrev_hi := GrowthFactsBRestOfStanding.OmPrev_hi_of_standing hcGeq
  rhoDrift_lo := GrowthFactsBRestOfStanding.rhoDrift_lo_of_standing hcGeq
  rhoDrift_hi := GrowthFactsBRestOfStanding.rhoDrift_hi_of_standing hst hL hcGeq
  OmOld_hi := GrowthFactsBRestOfStanding.OmOld_hi_of_standing hst hcGeq hL hDom
  aOld := GrowthFactsBRestOfStanding.aOld_of_standing hst hcGeq hL hDom
  vthOld_one_lo := GrowthFactsBRestOfStanding.vthOld_one_lo_of_standing hst hcGeq
  vthOld_one_hi := GrowthFactsBRestOfStanding.vthOld_one_hi_of_standing hst hcGeq
  vthOld_hi := GrowthFactsBRestOfStanding.vthOld_hi_of_standing hst hcGeq hCvth
  vthOld_lo := GrowthFactsBRestOfStanding.vthOld_lo_of_standing hst hcGeq hL hcvth
  ustar0_pos := ustar0_pos_of_pre hst hidx hTol hz2.le hOld
    (floor_num_pos hst haOld hp1 hst.hcG.b1_vthTopLoR_le_one hfloor)
  psi_planting_lo := GrowthPlantingReads.psi_planting_lo_of_pre hst hidx psiTol_le
  psi_planting_hi := GrowthPlantingReads.psi_planting_hi_of_pre hst hidx psiTol_le
  b1_aratioPrev_hi := fun hj2 ↦
    GrowthFactsBRatesOfLetters.b1_aratioPrev_hi_ofLetters hst hL hDom hε4 hj2 (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl)
  b1_aratioPrev_lo := fun hj2 ↦
    GrowthFactsBRatesOfLetters.b1_aratioPrev_lo_ofLetters hst hL hDom hε4 hj2 (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl) haTol0 haTolLe
  b1_tilt_lt := GrowthFactsBRatesOfLetters.b1_tilt_lt_ofLetters hst hcGeq hPW
  b1_rhoDrift_rate_hi := GrowthFactsBRatesOfLetters.b1_rhoDrift_rate_hi_ofLetters hst hDom
    (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl)
  b1_vthTop_drift := GrowthFactsBRatesOfLetters.b1_vthTop_drift_ofLetters hst hcGeq
    kGrowthDrift_dom88
  b1_chart_top := GrowthFactsBRatesOfLetters.b1_chart_top_ofLetters hst hcGeq hPW
  b1_chi_hi := GrowthFactsBRatesOfLetters.b1_chi_hi_ofLetters hst hL (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl) kGrowthDrift_dom64
  b1_chi_lo := GrowthFactsBRatesOfLetters.b1_chi_lo_ofLetters hst (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl) (by rw [hcGeq]; rfl)
    (by rw [hcGeq]; rfl) kGrowthDrift_dom64
  b1_zeta_lo := GrowthFactsBRatesOfLetters.b1_zeta_lo_ofLetters hst hcGeq
  b1_zeta_hi := GrowthFactsBRatesOfLetters.b1_zeta_hi_ofLetters hst hL hcGeq
  b1_zeta_z2 := GrowthFactsBRatesOfLetters.b1_zeta_z2_ofLetters hst hcGeq hPW
  b1_top_tilt_lt := GrowthFactsBRatesOfLetters.b1_top_tilt_lt_ofLetters hst hcGeq hPW
  b1_top_z2 := GrowthFactsBRatesOfLetters.b1_top_z2_ofLetters hst hcGeq hPW
  ramp_rate := GrowthFactsBRestOfStanding.ramp_rate_of_standing hst hidx hTol hz2 hOld haOld hp1 hp0
    hchiLo hrHi hvH1 hvH3 hramp
  ramp_gap := GrowthFactsBRestOfStanding.ramp_gap_of_standing hst hidx
  psi_drift_lo := (GrowthPlantingReads.psi_drift_fine_of_pre hst hPW hidx hcGeq psiG_room).1
  psi_drift_hi := (GrowthPlantingReads.psi_drift_fine_of_pre hst hPW hidx hcGeq psiG_room).2
  b1c_psiCap := h_b1c_psiCap
  b1c_norm_below := h_b1c_norm_below
  b1c_norm_top := h_b1c_norm_top
  b1c_thetaOldFine_cap := h_b1c_thetaOldFine_cap
  b1c_top_theta := h_b1c_top_theta
  b1c_top_omega := h_b1c_top_omega
  z2_plant := fun i hi ↦ z2_plant_of_pre hst
    (by rw [hst.hCdef]; change (0 : ℝ) ≤ 3 * d.W.Cvth; linarith [hst.hW.Cvth_gt]) hphiPast
    (by rw [hst.hCdef]; change (0 : ℝ) ≤
         1 - d.L.kZetaLen * d.epsS; have := hst.hsmall.zetaLen_half; linarith) hz2plant i hi
  phiPast_tilt_le_pi := fun i hi ↦ phiPast_tilt_le_pi_of_pre hst hphiPast i hi

/-- `SteerPampFactsB` from its five fields. -/
private theorem steerPampFactsB_of_fields {d : LeafData}
    (h_s11_vthTopLo_nonneg : 0 ≤ d.cS.vthTopLoA * BoxesGeneric.tiltScaleAt d.pd d.j)
    (h_s11_vthTopHi_le : d.cS.vthTopHiA * BoxesGeneric.tiltScaleAt d.pd d.j ≤ Real.pi / 2)
    (h_s11_floor_num_pos :
      0 < (1 - d.cS.carried.aPrevTolA) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2 *
            Real.sin (d.cS.vthTopLoA * BoxesGeneric.tiltScaleAt d.pd d.j) -
          |(BoxesGeneric.setupAt d.pd d.j).P.A0| - SteerAcoefState.oldMassS d.cS d.pd d.j)
    (h_s11_dip : ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
        c₀ * SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
              (1 / ((Protocol.Readout.stageSetup d.pd d.j).inp.Lam *
                (Protocol.Readout.stageSetup d.pd d.j).inp.Gam)) ≤ θ ∧
        (Protocol.Readout.stageSetup d.pd d.j).inp.Nlay *
              ((Protocol.Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2) ≤
              c₀ * (c₀ * SteerAcoefState.acoefHiSteer d.cS d.pd d.j) ∧
        d.cS.pTopLoR ≤ d.cB.pTopLoR * Real.exp (-(θ * Real.tan θ)))
    (h_s11_pTop_upper :
      d.cB.pTopHiR * Real.exp (SteerAcoefState.acoefHiSteer d.cS d.pd d.j *
              SteerAcoefState.slopeHiSteer d.cB d.cS d.P d.pd d.j *
          ((Protocol.Readout.stageSetup d.pd d.j).inp.steerLen /
              (Protocol.Readout.stageSetup d.pd d.j).inp.Gam)) ≤ d.cS.pTopHiR) :
    SteerPampFactsB d.W d.P d.N1 d.k d.cB d.cS d.j d.dev where
  s11_vthTopLo_nonneg := h_s11_vthTopLo_nonneg
  s11_vthTopHi_le := h_s11_vthTopHi_le
  s11_floor_num_pos := h_s11_floor_num_pos
  s11_dip := h_s11_dip
  s11_pTop_upper := h_s11_pTop_upper

/-- The ramp line `((1 + p + η)(1 + x)(1 + y))² ≤ 4 (1 - g)² ((1 - p)(1 - g π/2) - η)` under a
linear smallness condition. -/
private theorem ramp_line_of_linear {p x y g e η : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : 0 ≤ g) (hη0 : 0 ≤ η) (hη : η ≤ 6 * e) (hS : 2 * p + x + y + 4 * g + 8 * e ≤ 1 / 4) :
    ((1 + p + η) * ((1 + x) * (1 + y))) ^ 2 ≤
      4 * (1 - g) ^ 2 * ((1 - p) * (1 - g * (Real.pi / 2)) - η) := by
  have he : 0 ≤ e := by linarith
  have hπ : Real.pi ≤ 16 / 5 := by have := Real.pi_lt_d2; norm_num at this; linarith
  have hπ0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hxy1 : x + y ≤ 1 / 4 := by linarith only [hS, hp, hg, he]
  have hxy : (1 + x) * (1 + y) ≤ 1 + (x + y) * (5 / 4) := by nlinarith only [hx, hy, hxy1]
  have hpe : p + η ≤ 1 / 4 := by linarith only [hS, hη, hx, hy, hg, he, hp]
  have hA : (1 + p + η) * ((1 + x) * (1 + y)) ≤ 1 + (p + η) + (x + y) * (25 / 16) := by nlinarith
  have hA0 : 0 ≤ (1 + p + η) * ((1 + x) * (1 + y)) := by positivity
  have hU : (p + η) + (x + y) * (25 / 16) ≤ 1 / 4 + 25 / 64 := by nlinarith only [hpe, hxy1]
  have hL : ((1 + p + η) * ((1 + x) * (1 + y))) ^ 2 ≤
      (1 + ((p + η) + (x + y) * (25 / 16))) ^ 2 := by
    apply pow_le_pow_left₀ hA0; linarith only [hA]
  have hg8 : g ≤ 1 / 16 := by linarith only [hS, hp, hx, hy, he]
  have h1 : (1 - 2 * g) ≤ (1 - g) ^ 2 := by nlinarith only [hg]
  have h2 : 1 - p - g * (8 / 5) - η ≤ (1 - p) * (1 - g * (Real.pi / 2)) - η := by
    nlinarith only [mul_nonneg hp hg, hπ, hπ0, hg, hp]
  have h3 : 0 ≤ 1 - p - g * (8 / 5) - η := by linarith only [hpe, hg8, hp, hη0]
  have h12 : (1 - 2 * g) * (1 - p - g * (8 / 5) - η) ≤
      (1 - g) ^ 2 * ((1 - p) * (1 - g * (Real.pi / 2)) - η) :=
    mul_le_mul h1 h2 h3 (sq_nonneg _)
  have key : (1 + ((p + η) + (x + y) * (25 / 16))) ^ 2 ≤
      4 * ((1 - 2 * g) * (1 - p - g * (8 / 5) - η)) := by
    nlinarith only [hS, hη, hp, hx, hy, hg, he, hη0, hU, hg8, hpe, hxy1]
  calc ((1 + p + η) * ((1 + x) * (1 + y))) ^ 2 ≤ (1 + ((p + η) + (x + y) * (25 / 16))) ^ 2 := hL
    _ ≤ 4 * ((1 - 2 * g) * (1 - p - g * (8 / 5) - η)) := key
    _ ≤ 4 * (1 - g) ^ 2 * ((1 - p) * (1 - g * (Real.pi / 2)) - η) := by nlinarith only [h12]

/-- `4 kGyr εs ≤ dev` for the deviation `dev = (1 + kRed + kChi1 + kW0 + kV0) εs`. -/
private theorem four_kGyr_eps_le_dev {d : LeafData} (hεs : 0 ≤ d.epsS)
    (hdevEq : d.dev = (1 + d.L.kRed + d.L.kChi1 + d.L.kW0 + d.L.kV0) * d.epsS)
    (hV0 : (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + 2 * d.L.kGyr) *
      (1 + 2 * d.L.kChi1) ≤ 1 + d.L.kV0)
    (hLog : 1 ≤ d.L.kLogCoef) (hEig : 0 ≤ d.L.kEigen) (hGyr : 0 ≤ d.L.kGyr) (hChi1 : 0 ≤ d.L.kChi1)
    (hRed : 0 ≤ d.L.kRed) (hW0 : 0 ≤ d.L.kW0) :
    4 * d.L.kGyr * d.epsS ≤ d.dev := by
  rw [hdevEq]
  apply mul_le_mul_of_nonneg_right _ hεs
  have h1 : 2 * (1 + 2 * d.L.kGyr) ≤ (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + 2 * d.L.kGyr) *
      (1 + 2 * d.L.kChi1) := by
    have a1 : 2 ≤ (1 + d.L.kLogCoef) * (1 + d.L.kEigen) := by nlinarith
    have a2 : 0 ≤ 1 + 2 * d.L.kGyr := by linarith
    have a3 : 1 ≤ 1 + 2 * d.L.kChi1 := by linarith
    calc 2 * (1 + 2 * d.L.kGyr) = 2 * (1 + 2 * d.L.kGyr) * 1 := by ring
      _ ≤ (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + 2 * d.L.kGyr) * (1 + 2 * d.L.kChi1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right a1 a2) a3 zero_le_one (by positivity)
  linarith

/-- `Us0Facts` with tolerance `δ ∈ [4 kGyr εs, 4]` under the planting standing and constants from
the letters. -/
private theorem us0Facts_of_linear {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) (hL : d.L.Valid)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (hGyrDom : d.L.kEpsA + 2 * d.L.kGrowthDrift + 16 ≤ d.L.kGyr)
    (hGyrSmall : d.L.kGyr * d.epsS ≤ 1 / 2)
    (hEpsA : d.L.kClock + 4 * d.L.kRhoIncr ≤ d.L.kEpsA) (hAmp : d.L.kAmpHold * d.epsS ≤ 1 / 4)
    {δ : ℝ} (hdev : 4 * d.L.kGyr * d.epsS ≤ δ) (hdev4 : δ ≤ 4) :
    Us0Facts d.W d.P d.N1 d.k d.j δ := by
  have hεs := hst.hεs
  obtain ⟨ha0, hb0, hc0, hd0, hba, hsa, hs, ha1⟩ :=
    SteerDataResiduals.us0_linear d.L hL hεs.le hGyrDom hGyrSmall hEpsA hAmp hdev hdev4
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hcGeq]; rfl
  have eP : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hbox]; rfl
  have eO : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hbox]; rfl
  have eV : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have hTol : d.C.aTolLand ≤ d.cG.box.aPrevR := by
    rw [eP, hst.hCdef]; exact HitsGapResiduals.hTol_ofLetters hL hεs.le
  have haOld : 0 ≤ 1 + d.cG.box.aOldR := by
    rw [eO]; have := mul_nonneg hL.kAmpHold_pos.le hεs.le; linarith
  have hp1 : d.cG.box.aPrevR ≤ 1 := by rw [eP]; linarith
  have hδ : 0 ≤ δ := by linarith
  have hlo : (1 - δ / 4) ^ 2 * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ≤ 1 := by
    rw [eO]; exact Us0OfLetters.us0_lo_line_of_linear ha1 hb0 hba
  have hhi : 1 ≤ (1 + δ / 4) ^ 2 *
      ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
    rw [eP, eO, eV]; exact Us0OfLetters.us0_hi_line_of_linear hb0 hc0 hd0 hs hsa
  obtain ⟨h1, h2⟩ := us0_window_of_letters hst hidx hTol hz2 hOld haOld hp1 hδ hlo hhi
  exact ⟨h1, h2⟩

/-- `SteerDataFactsB` under the planting standing and constants from the letters. -/
private theorem steerDataFactsB_of_linear {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hcBeq : d.cB = BoxesGeneric.BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS) (hL : d.L.Valid)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (hGyrDom : d.L.kEpsA + 2 * d.L.kGrowthDrift + 16 ≤ d.L.kGyr)
    (hGyrSmall : d.L.kGyr * d.epsS ≤ 1 / 2)
    (hEpsA : d.L.kClock + 4 * d.L.kRhoIncr ≤ d.L.kEpsA) (hAmp : d.L.kAmpHold * d.epsS ≤ 1 / 4)
    (hdev : 4 * d.L.kGyr * d.epsS ≤ d.dev) (hdev4 : d.dev ≤ 4) :
    SteerDataFactsB d.W d.P d.N1 d.k d.C d.cG d.cB d.cS d.j d.epsS d.dev := by
  obtain ⟨hlo, hhi⟩ :=
    us0Facts_of_linear hst hcGeq hL hidx hz2 hOld hGyrDom hGyrSmall hEpsA hAmp hdev hdev4
  have hp : Real.exp (-(1 / d.epsS)) ≤ 2 * d.cB.pTopLoR := by
    rw [hcBeq]; exact SteerDataResiduals.seedClamp_side d.W d.L d.eps hst.hεs
  exact ⟨hlo, hhi, clamp_of_pre hst hidx hp, (sTilt_le_epsS hst).2⟩

/-- `HitsGapB` under the planting standing, constants from the letters and the floor inequality. -/
private theorem hitsGapB_of_linear {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) (hL : d.L.Valid)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (hτ : d.cG.cap.taMaxCoef = 1 + d.L.kTau * d.epsS)
    (hEpsA : d.L.kClock + 4 * d.L.kRhoIncr ≤ d.L.kEpsA) (hEpsAq : 4 * d.L.kEpsA * d.epsS ≤ 1)
    (hAmp : d.L.kAmpHold * d.epsS ≤ 1 / 4)
    (hg4 : 2 * d.L.kGrowthDrift * d.epsS ≤ 1 / 4)
    (hρ4 : (d.L.kLogCoef + d.L.kEigen) * d.epsS ≤ 1 / 4)
    (hη4 : Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) ≤ 1 / 4)
    (hTauDom : 2 * (4 * d.L.kGrowthDrift + d.L.kLogCoef + d.L.kEigen + d.L.kEpsA + 26) ≤ d.L.kTau)
    (hTauSmall : d.L.kTau * d.epsS ≤ 1)
    (hfloorL : d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)) <
      (1 - d.L.kEpsA * d.epsS) * (1 - d.L.kGrowthDrift * d.epsS) * (2 / Real.pi)) :
    HitsGapB d.L d.epsS d.W d.P d.N1 d.k d.cG d.j := by
  have hεs := hst.hεs
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hcGeq]; rfl
  have eP : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hbox]; rfl
  have eO : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hbox]; rfl
  have eV : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have eH : d.cG.box.vthTopHiR = 1 := by rw [hbox]; rfl
  have eC : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by rw [hbox]; rfl
  have eR : d.cG.box.rLoR = (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) := by
    rw [hbox]; rfl
  have hTol : d.C.aTolLand ≤ d.cG.box.aPrevR := by
    rw [eP, hst.hCdef]; exact HitsGapResiduals.hTol_ofLetters hL hεs.le
  have haOld : 0 ≤ 1 + d.cG.box.aOldR := by
    rw [eO]; have := mul_nonneg hL.kAmpHold_pos.le hεs.le; linarith
  have hp0 : 0 ≤ d.cG.box.aPrevR := by
    rw [eP]; unfold BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hpq : d.cG.box.aPrevR ≤ d.L.kEpsA * d.epsS := by
    rw [eP]; unfold BoxesGeneric.growthAPrevTol; exact mul_le_mul_of_nonneg_right hEpsA hεs.le
  have hp1 : d.cG.box.aPrevR ≤ 1 := by linarith
  have hkL := mul_nonneg hL.kLogCoef_pos.le hεs.le
  have hkE := mul_nonneg hL.kEigen_pos.le hεs.le
  have hkG := mul_nonneg hL.kGrowthDrift_pos.le hεs.le
  have hchi : 0 < d.cG.box.chiHiR := by rw [eC]; positivity
  have hr0 : 0 ≤ d.cG.box.rLoR := by rw [eR]; apply mul_nonneg <;> nlinarith
  have hτ0 : 0 ≤ d.cG.cap.taMaxCoef := by rw [hτ]; have := hL.kTau_pos; positivity
  have hvHi : d.cG.box.vthTopHiR ≤ 3 := by rw [eH]; norm_num
  have hfloor : d.epsS * (3 + 2 * d.cG.box.aOldR) < (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR *
      (2 / Real.pi) := by
    rw [eO, eV]
    have hv0 : 0 ≤ 1 - d.L.kGrowthDrift * d.epsS := by linarith
    have h2π : 0 ≤ 2 / Real.pi := le_of_lt (div_pos two_pos Real.pi_pos)
    have hmono : (1 - d.L.kEpsA * d.epsS) * (1 - d.L.kGrowthDrift * d.epsS) * (2 / Real.pi) ≤
        (1 - d.cG.box.aPrevR) * (1 - d.L.kGrowthDrift * d.epsS) * (2 / Real.pi) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hv0) h2π
    exact lt_of_lt_of_le hfloorL hmono
  have hη0 : 0 ≤ Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by
    have := Real.pi_pos; have := mul_nonneg hL.kAmpHold_pos.le hεs.le; positivity
  have hs0 : 0 ≤ d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
      Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by positivity
  have hηle : Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) ≤ 6 * d.epsS :=
    SteerDataResiduals.forcing_le d.L hεs.le hAmp
  have hdom : 2 * (2 * (d.L.kGrowthDrift * d.epsS) + (d.L.kLogCoef + d.L.kEigen) * d.epsS +
      (d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
        Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) +
      3 * (Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))))) ≤ d.L.kTau * d.epsS := by
    have hπ : Real.pi ≤ 16 / 5 := by have := Real.pi_lt_d2; norm_num at this; linarith
    have h1 := mul_le_mul_of_nonneg_right hTauDom hεs.le
    have hπg : d.L.kGrowthDrift * d.epsS * (Real.pi / 2) ≤ d.L.kGrowthDrift * d.epsS * (8 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith only [hπ]) hkG
    linarith only [h1, hηle, hpq, hπg, hkG, hεs.le]
  have hlin := rate_line_of_linear (g := 2 * (d.L.kGrowthDrift * d.epsS))
    (η := Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))))
    (t := d.L.kTau * d.epsS) (ρ := (d.L.kLogCoef + d.L.kEigen) * d.epsS)
    (s := d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
      Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))))
    (by linarith only [hkG]) hη0 (by linarith only [hkL, hkE]) hs0 hη4 hρ4
      (by linarith only [hkG, hg4]) hTauSmall hdom
  have hrate : d.cG.box.chiHiR * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ^ 2 ≤
      d.cG.cap.taMaxCoef * d.cG.box.rLoR *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
    rw [eC, eO, eR, eV, hτ]
    have hr : (1 - (d.L.kLogCoef + d.L.kEigen) * d.epsS) ≤
        (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) := by
      have h0 := mul_nonneg hkL hkE
      have e : (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) =
          (1 - (d.L.kLogCoef + d.L.kEigen) * d.epsS) + d.L.kLogCoef * d.epsS *
            (d.L.kEigen * d.epsS) := by ring
      rw [e]; linarith only [h0]
    have hc : 1 - (d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
        Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) ≤
        (1 - d.cG.box.aPrevR) * (1 - (1 - (1 - d.L.kGrowthDrift * d.epsS)) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by
      have h0 := mul_nonneg hp0 (mul_nonneg hkG (le_of_lt (half_pos Real.pi_pos)))
      have e : (1 - d.cG.box.aPrevR) * (1 - (1 - (1 - d.L.kGrowthDrift * d.epsS)) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) =
          (1 - (d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
            Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))))) +
          d.cG.box.aPrevR * (d.L.kGrowthDrift * d.epsS * (Real.pi / 2)) := by ring
      rw [e]; linarith only [h0]
    have hρ0 : 0 ≤ 1 - (d.L.kLogCoef + d.L.kEigen) * d.epsS := by linarith
    have hc0 : 0 ≤ 1 - (d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
        Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) := by linarith
    have hτ1 : 0 ≤ 1 + d.L.kTau * d.epsS := by have := hL.kTau_pos; positivity
    calc (1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
          (1 + Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) ^ 2
        ≤ (1 + d.L.kTau * d.epsS) * ((1 - (d.L.kLogCoef + d.L.kEigen) * d.epsS) *
            (1 - (d.cG.box.aPrevR + d.L.kGrowthDrift * d.epsS * (Real.pi / 2) +
              Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))))) := hlin
      _ ≤ (1 + d.L.kTau * d.epsS) * (((1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS)) *
            ((1 - d.cG.box.aPrevR) * (1 - (1 - (1 - d.L.kGrowthDrift * d.epsS)) * (Real.pi / 2)) -
              Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hr hc hc0 (le_trans hρ0 hr)) hτ1
      _ = _ := by ring
  exact hitsGapB_of_pre hst hidx hTol hz2 hOld haOld hp1 hchi hr0 hτ0 hvHi hfloor hrate

/-- `InitBSFactsB` under the sub-standing and `Us0Facts`, with the listed cap inequalities. -/
private theorem initBSFactsB_of_pre {d : LeafData} (hst : SubStanding d)
    (hus0 : Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS))
    (h_capOld : ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i ≤ d.cB.conf.thetaMax)
    (h_b_omega_top : max |d.cG.box.rLoR| |d.cG.box.rHiR| *
        |(BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          min (-(BoxesGeneric.setupAt d.pd d.j).inp.target)
            (-((BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2))| ≤
      BoxesGeneric.omegaCap d.cB.conf d.pd d.j (Fin.last d.j))
    (h_b_ustar0_pos : 0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0)
 :
    InitBSFactsB d.W d.P d.N1 d.k d.cG d.cB d.cS d.j := by
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hst.hcGeq]; rfl
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs : 0 ≤ BoxesGeneric.tiltScaleAt d.pd d.j :=
    (InitBSFactsBOfStanding.tiltScaleAt_pos_of_standing hst d.j le_rfl).le
  have hsig : 0 ≤ BoxesGeneric.sigAt d.pd (d.j - 1) :=
    (InitBSFactsBOfStanding.sigAt_prev_pos d hst).le
  have hvarpi : 0 ≤ BoxesGeneric.varpiAt d.pd d.j := by
    obtain ⟨hs0, -, hv, hL, -⟩ := InitBSFactsBOfStanding.scales_of_standing d hst
    rw [hv]; have := hst.hεs; nlinarith
  obtain ⟨⟨h6, h7, h8, h9, h10, h11, h12, h14, h15, h16, h17, h19, h20, h21, h24⟩,
      ⟨h26, h27, h28, h29, h30, h31, h37, h39, h40, h41, h42, h47⟩⟩ :=
    InitBSFactsBOfLetters.initBSFactsB_scale_ofLetters (N1 := d.N1) (k := d.k) (j := d.j)
      hst.hW hst.hL hst.hDom hst.hP hst.hsmall hst.hεs hε4 hbox hst.hcBeq hst.hcSeq hs hsig hvarpi
  exact {
  b_tin_le_thor := InitBSFactsBOfStanding.b_tin_le_thor_of_standing hst
  b_target_pos := InitBSFactsBOfStanding.b_target_pos_of_standing hst
  b_frame := InitBSFactsBOfStanding.b_frame_of_standing d hst
  b_theta_old := InitBSFactsBOfStanding.b_theta_old_of_standing d hst h_capOld
  b_theta_top := InitBSFactsBOfStanding.b_theta_top_of_standing d hst
  b_omega_old := InitBSFactsBOfStanding.b_omega_old_of_standing d hst
  b_omega_top := h_b_omega_top
  b_ustar0_pos := h_b_ustar0_pos
  b_phiPrev := h6
  b_phiTop_lo := h7
  b_phiTop_hi := h8
  b_vthTopDrift := h9
  b_omPrev_lo := h10
  b_omPrev_hi := h11
  b_rhoDriftPrev_lo := h12
  b_rhoDriftPrev_hi := InitBSFactsBOfStanding.b_rhoDriftPrev_hi_of_standing d hst
  b_omOld_lo := h14
  b_omOld_hi := h15
  b_vthOld_lo := h16
  b_vthOld_hi := h17
  s_ta_le_t1 := InitBSFactsBOfStanding.s_ta_le_t1_of_standing hst
  s_frame := h19
  s_theta := h20
  s_omega := h21
  s_sig_pos := InitBSFactsBOfStanding.sigAt_prev_pos d hst
  s_phiPrev := InitBSFactsBOfStanding.s_phiPrev_of_standing d hst
  s_phiTop_lo := h24
  s_phiTop_hi := InitBSFactsBOfStanding.s_phiTop_hi_of_standing d hst
  s_vthTop_lo := h26
  s_vthTop_hi := h27
  s_omPrev_lo := h28
  s_omPrev_hi := h29
  s_omOld := h30
  s_vthOld := h31
  a3_phiTop := InitBSFactsBOfStanding.a3_phiTop_of_standing d hst
  a3_vthTop_lo := InitBSFactsBOfStanding.a3_vthTop_lo_of_standing d hst
  a3_vthTop_hi := InitBSFactsBOfStanding.a3_vthTop_hi_of_standing d hst
  a3_phiPrev_lo := InitBSFactsBOfStanding.a3_phiPrev_lo_of_standing d hst
  a3_phiPrev_hi := InitBSFactsBOfStanding.a3_phiPrev_hi_of_standing d hst
  a3_vthTopLoA_ge := h37
  a3_vthTopHiA_le := InitBSFactsBOfStanding.a3_vthTopHiA_le_of_standing d hst
  b_psi_lo := h39
  b_psi_hi := h40
  s_psi_lo := h41
  s_psi_hi := h42
  b1_rhoDriftPrev_drift_hi := InitBSFactsBOfStanding.b1_rhoDriftPrev_drift_hi_of_standing d hst
  b1_rhoDriftPrev_drift_lo := InitBSFactsBOfStanding.b1_rhoDriftPrev_drift_lo_of_standing d hst
  b1_aPrev_drift_hi := InitBSFactsBOfStanding.b1_aPrev_drift_hi_of_standing d hst
  b1_aPrev_drift_lo := InitBSFactsBOfStanding.b1_aPrev_drift_lo_of_standing d hst
  rb_angle_nonneg := h47
  rb_angle_le := InitBSFactsBOfStanding.rb_angle_le_of_standing d hst
  rb_num_pos := InitBSFactsBOfStanding.rb_num_pos_of_standing d hst
  b1_rhoTop_drift := InitBSFactsBOfStanding.b1_rhoTop_drift_of_standing d hst
  b1_vthTop_drift_blend := InitBSFactsBOfStanding.b1_vthTop_drift_blend_of_standing d hst
  rb_aHi_nonneg := InitBSFactsBOfStanding.rb_aHi_nonneg_of_standing d hst
  rb_cap := InitBSFactsBOfStanding.rb_cap_of_standing d hst hus0
  s_clock_dom := InitBSFactsBOfStanding.s_clock_dom_of_standing d hst
  b1_phiPrev_alpha := InitBSFactsBOfStanding.b1_phiPrev_alpha_of_standing d hst
  b1_phiPrev_f0 := InitBSFactsBOfStanding.b1_phiPrev_f0_of_standing d hst
  b1_phiPrev_cone := InitBSFactsBOfStanding.b1_phiPrev_cone_of_standing d hst }

/-- `SteerPampFactsB` under the sub-standing, an upper window for `u*₀` and the floor inequality of
the steer constants. -/
private theorem steerPampFactsB_of_letters {d : LeafData} (hst : SubStanding d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4)
    (hus0 : BoxesGeneric.ustarAt d.pd d.j ≤
      (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)))
    (hdevδ : δ = d.dev)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    SteerPampFactsB d.W d.P d.N1 d.k d.cB d.cS d.j d.dev := by
  subst hdevδ
  have hε0 : 0 ≤ d.eps := hst.hε.le
  have hε2 : d.eps ≤ 1 / 2 :=
    le_trans hst.hεle (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by norm_num)))
  exact steerPampFactsB_of_fields
    (SteerPampFactsBOfStanding.s11_vthTopLo_nonneg_of_letters2 hst.pre hst.hcSeq)
    (SteerPampFactsBOfStanding.s11_vthTopHi_le_of_standing hst.pre hst.hcSeq hst.hPW)
    (SteerPampFactsBOfStanding.s11_floor_num_pos_of_letters2 hst.pre hst.hL hst.hDom hε0
      hst.hcBeq hst.hcSeq hlet)
    (SteerPampFactsBOfStanding.s11_dip_of_letters2 hst.pre hst.hL hst.hDom hst.hPW hε0
      hst.hcBeq hst.hcSeq hlet)
    (SteerPampFactsBOfStanding.s11_pTop_upper_of_letters2 hst.pre hst.hL hst.hDom hst.hPW hε0 hε2
      hst.hcBeq hst.hcSeq
      hδ0 hδ hus0 hlet)

/-- Under the sub-standing, `kLogCoef ≥ 1`. -/
private theorem one_le_kLogCoef_of {d : LeafData} (hst : SubStanding d) : 1 ≤ d.L.kLogCoef := by
  have h := hst.hDom.kLogCoef_dom
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv : 1 ≤ d.W.Cvth := hst.hW.Cvth_gt.le
  nlinarith [mul_le_mul hCW (one_le_pow₀ (n := 2) hCv) zero_le_one (by linarith)]

/-- Under the sub-standing, `kClock + 4 kRhoIncr ≤ kEpsA`. -/
private theorem kEpsA_ladder_of {d : LeafData} (hst : SubStanding d) :
    d.L.kClock + 4 * d.L.kRhoIncr ≤ d.L.kEpsA := by
  have h := hst.hDom.kEpsA_dom2
  have : 0 ≤ 4 * d.L.kARate * d.W.CT := by
    have := hst.hL.kARate_pos; have := hst.hW.CS_gt
    have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith
    positivity
  linarith

/-- `HitsGapB` under the sub-standing with the old amplitudes at planting. -/
theorem hitsGapB_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d) :
    HitsGapB d.L d.epsS d.W d.P d.N1 d.k d.cG d.j := by
  have hsm := hst.hsmall
  exact hitsGapB_of_linear hst.pre hst.hcGeq hst.hL hidx hst.cpos.zeta2Floor_pos hOld
    (by rw [hst.hcGeq]; rfl) (kEpsA_ladder_of hst) hsm.epsA_quarter hsm.ampHold_quarter
    (HitsGapResiduals.twoGrowthDrift_quarter hst.hL hst.hDom hst.hεle hst.hεs hsm)
    (HitsGapResiduals.logCoef_eigen_quarter hst.hL hst.hDom hst.hεle hst.hεs hsm)
    (HitsGapResiduals.eta_quarter hst.hL hst.hεle hst.hεs hsm (by have := hsm.eps_28th; linarith))
    hst.hDom.kTau_dom (by have := hsm.tau_small; linarith) hsm.floor_num

/-- `SteerDataFactsB` under the sub-standing with the old amplitudes at planting. -/
theorem steerDataFactsB_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d) :
    SteerDataFactsB d.W d.P d.N1 d.k d.C d.cG d.cB d.cS d.j d.epsS d.dev := by
  have hsm := hst.hsmall
  have hL := hst.hL
  exact steerDataFactsB_of_linear hst.pre hst.hcGeq hst.hcBeq hL hidx hst.cpos.zeta2Floor_pos hOld
    hst.hDom.kGyr_dom hsm.gyr_small (kEpsA_ladder_of hst) hsm.ampHold_quarter
    (four_kGyr_eps_le_dev hst.hεs.le hst.hdevEq hst.hDom.kV0_dom2 (one_le_kLogCoef_of hst)
      hL.kEigen_pos.le
      hL.kGyr_pos.le hL.kChi1_pos.le hL.kRed_pos.le hL.kW0_pos.le)
    (by have := hst.hdev_lt; linarith)

/-- `Us0Facts` with tolerance `4 kGyr εs` under the sub-standing with the old amplitudes at
planting. -/
theorem us0Facts_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d) :
    Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS) :=
  us0Facts_of_linear hst.pre hst.hcGeq hst.hL hidx hst.cpos.zeta2Floor_pos hOld
    hst.hDom.kGyr_dom hst.hsmall.gyr_small (kEpsA_ladder_of hst) hst.hsmall.ampHold_quarter le_rfl
    (by linarith only [hst.hsmall.gyr_small])

/-- Under the sub-standing, the sign and size facts of the growth box constants (`aPrevR`, `aOldR`,
`chiLoR`, `rHiR`, `vthTopHiR`) and the cap bound `taMaxCoef + (2 + εs) εs ≤ CS (1 - εs)`. -/
theorem growthValues_of_sub {d : LeafData} (hst : SubStanding d) :
    d.C.aTolLand ≤ d.cG.box.aPrevR ∧ 0 ≤ 1 + d.cG.box.aOldR ∧ 0 ≤ d.cG.box.aPrevR ∧
    d.cG.box.aPrevR ≤ 1 ∧
      0 < d.cG.box.chiLoR ∧ 0 ≤ d.cG.box.rHiR ∧ 1 ≤ d.cG.box.vthTopHiR ∧ d.cG.box.vthTopHiR ≤ 3 ∧
      d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS) := by
  have hsm := hst.hsmall
  have hL := hst.hL
  have hεs := hst.hεs
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hst.hcGeq]; rfl
  have eP : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hbox]; rfl
  have eO : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hbox]; rfl
  have eH : d.cG.box.vthTopHiR = 1 := by rw [hbox]; rfl
  have eCl : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have eR : d.cG.box.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hbox]; rfl
  have eτ : d.cG.cap.taMaxCoef = 1 + d.L.kTau * d.epsS := by rw [hst.hcGeq]; rfl
  have hkL := mul_nonneg hL.kLogCoef_pos.le hεs.le
  have hkE := mul_nonneg hL.kEigen_pos.le hεs.le
  have hg2 := HitsGapResiduals.twoGrowthDrift_quarter hL hst.hDom hst.hεle hεs hsm
  have hEpsA := kEpsA_ladder_of hst
  have hp0 : 0 ≤ d.cG.box.aPrevR := by
    rw [eP]; unfold BoxesGeneric.growthAPrevTol; have := hL.kClock_pos; have :=
      hL.kRhoIncr_pos; positivity
  have hpq : d.cG.box.aPrevR ≤ d.L.kEpsA * d.epsS := by
    rw [eP]; unfold BoxesGeneric.growthAPrevTol; exact mul_le_mul_of_nonneg_right hEpsA hεs.le
  refine ⟨?_, ?_, hp0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eP, hst.hCdef]; exact HitsGapResiduals.hTol_ofLetters hL hεs.le
  · rw [eO]; have := mul_nonneg hL.kAmpHold_pos.le hεs.le; linarith
  · have := hsm.epsA_quarter; linarith
  · rw [eCl]; linarith
  · rw [eR]; positivity
  · rw [eH]
  · rw [eH]; norm_num
  · rw [eτ]; have := hsm.taMax_fit; linarith

/-- Under the sub-standing, `εs (3 + 2 aOldR) < (1 - aPrevR) vthTopLoR (2/π)`. -/
theorem hfloor_of_sub {d : LeafData} (hst : SubStanding d) :
    d.epsS * (3 + 2 * d.cG.box.aOldR) < (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR *
      (2 / Real.pi) := by
  have hL := hst.hL
  have hεs := hst.hεs
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hst.hcGeq]; rfl
  have eP : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hbox]; rfl
  have eO : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hbox]; rfl
  have eV : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have hg2 := HitsGapResiduals.twoGrowthDrift_quarter hL hst.hDom hst.hεle hεs hst.hsmall
  rw [eO, eP, eV]
  have h := hst.hsmall.floor_num
  have hv0 : 0 ≤ 1 - d.L.kGrowthDrift * d.epsS := by linarith
  have h2π : 0 ≤ 2 / Real.pi := le_of_lt (div_pos two_pos Real.pi_pos)
  have hmono : 1 - d.L.kEpsA * d.epsS ≤ 1 - BoxesGeneric.growthAPrevTol d.L d.epsS := by
    unfold BoxesGeneric.growthAPrevTol
    have := mul_le_mul_of_nonneg_right (kEpsA_ladder_of hst) hεs.le; linarith
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hv0) h2π)

/-- Under the sub-standing, the ramp line inequality for the growth constants. -/
private theorem hramp_of_sub {d : LeafData} (hst : SubStanding d) :
    (((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * d.cG.box.rHiR) ^ 2 ≤
      4 * d.cG.box.chiLoR ^ 2 *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
  have hsm := hst.hsmall
  have hL := hst.hL
  have hεs := hst.hεs
  have hbox : d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by rw [hst.hcGeq]; rfl
  have eP : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hbox]; rfl
  have eO : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hbox]; rfl
  have eV : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have eH : d.cG.box.vthTopHiR = 1 := by rw [hbox]; rfl
  have eCl : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hbox]; rfl
  have eR : d.cG.box.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hbox]; rfl
  have hkG := mul_nonneg hL.kGrowthDrift_pos.le hεs.le
  have hkL := mul_nonneg hL.kLogCoef_pos.le hεs.le
  have hkE := mul_nonneg hL.kEigen_pos.le hεs.le
  have hp0 : 0 ≤ BoxesGeneric.growthAPrevTol d.L d.epsS := by
    unfold BoxesGeneric.growthAPrevTol; have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hη0 : 0 ≤ Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by
    have := Real.pi_pos; have := mul_nonneg hL.kAmpHold_pos.le hεs.le; positivity
  have hS : 2 * BoxesGeneric.growthAPrevTol d.L d.epsS + d.L.kLogCoef * d.epsS +
      d.L.kEigen * d.epsS +
      4 * (d.L.kGrowthDrift * d.epsS) + 8 * d.epsS ≤ 1 / 4 := by
    have h := hsm.ramp_small; unfold BoxesGeneric.growthAPrevTol; linarith
  have hlin := ramp_line_of_linear hp0 hkL hkE hkG hη0
    (SteerDataResiduals.forcing_le d.L hεs.le hsm.ampHold_quarter) hS
  rw [eH, eO, eR, eCl, eV, eP]
  have e1 : ((1 + BoxesGeneric.growthAPrevTol d.L d.epsS) * (1 + (1 - 1) * (Real.pi / 2)) +
      Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) *
      ((1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS)) =
      (1 + BoxesGeneric.growthAPrevTol d.L d.epsS +
        Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)))) *
        ((1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS)) := by ring
  have e2 : (1 - BoxesGeneric.growthAPrevTol d.L d.epsS) *
      (1 - (1 - (1 - d.L.kGrowthDrift * d.epsS)) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) =
      (1 - BoxesGeneric.growthAPrevTol d.L d.epsS) *
        (1 - d.L.kGrowthDrift * d.epsS * (Real.pi / 2)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS))) := by ring
  rw [e1, e2]; exact hlin

/-- `GrowthFactsB` under the sub-standing with the old amplitudes at planting and the room in the
amplitude caps. -/
theorem growthFactsB_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d)
    (hOmCap : d.W.CW ≤ d.cG.cap.OmOldCoef) (hCvth : 1 + d.C.varthetaUpTol ≤ d.W.Cvth)
    (hcvth : d.W.cvth ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) *
      Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS)))
    (thetaG_room : (56 * d.W.CW * d.W.Cvth + 2 * d.L.kAmpHold) * d.epsS ≤ 1) :
    GrowthFactsB d.W d.P d.N1 d.k d.C d.cG d.j := by
  obtain ⟨hTol, haOld, hp0, hp1, hchiLo, hrHi, hvH1, hvH3, hcap⟩ := growthValues_of_sub hst
  have hpre := hst.pre
  have hcGeq := hst.hcGeq
  have hphi : d.C.phiPast * d.epsS ≤ Real.pi := by
    rw [hst.hCdef]; change 3 * d.W.Cvth * d.epsS ≤ Real.pi
    have := hst.hsmall.blend_cos; have := hst.hW.Cvth_gt; have := Real.pi_gt_three
    have hCphi : 0 ≤ d.W.Cphi := by
      have h := hst.hsmall.phi_window; have h1 := hst.hP.cLam_pos; have h2 := hst.hP.one_le_H2
      have h3 := mul_nonneg hst.hL.kPhiSteer_pos.le hst.hεs.le;
          nlinarith [mul_pos h1 (lt_of_lt_of_le one_pos h2)]
    nlinarith [hst.hεs]
  have hz2p : d.cG.box.z2C ≤ d.C.lenLo * Real.cos (d.C.phiPast * d.epsS) := by
    rw [hst.hCdef]; change d.cG.box.z2C ≤
        (1 - d.L.kZetaLen * d.epsS) * Real.cos (3 * d.W.Cvth * d.epsS)
    have ez : d.cG.box.z2C = 1 / 4 := by rw [hcGeq]; rfl
    rw [ez]
    have hζ := hst.hsmall.zetaLen_half
    have hx1 : 3 * d.W.Cvth * d.epsS ≤ 1 := by
      have := hst.hsmall.blend_cos; have := hst.hW.Cvth_gt
      have hCphi : 0 ≤ d.W.Cphi := by
        have h := hst.hsmall.phi_window; have h1 := hst.hP.cLam_pos; have h2 := hst.hP.one_le_H2
        have h3 := mul_nonneg hst.hL.kPhiSteer_pos.le hst.hεs.le;
            nlinarith [mul_pos h1 (lt_of_lt_of_le one_pos h2)]
      nlinarith [hst.hεs]
    have hx0 : 0 ≤ 3 * d.W.Cvth * d.epsS := by have := hst.hW.Cvth_gt; have := hst.hεs; positivity
    have hcos : 1 / 2 ≤ Real.cos (3 * d.W.Cvth * d.epsS) := by
      have := Real.one_sub_sq_div_two_le_cos (x := 3 * d.W.Cvth * d.epsS); nlinarith
    nlinarith
  exact growthFactsB_of_pre hpre hphi hz2p hcGeq hst.hL hst.hDom hst.hPW
    (le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _)))
    hidx hTol hst.cpos.zeta2Floor_pos hOld haOld hp1 hp0 hchiLo hrHi hvH1 hvH3 (hramp_of_sub hst)
    (by rw [hst.hCdef]; exact mul_nonneg hst.hL.kClock_pos.le hst.hεs.le)
      (by rw [hst.hCdef]; exact le_of_eq rfl)
    (by rw [hcGeq]; change Protocol.thresholdsOfRecord.lenLo <
         (1 / 2 : ℝ); norm_num [Protocol.thresholdsOfRecord])
    (by rw [hcGeq]; change Protocol.thresholdsOfRecord.z2Lo <
         (1 / 4 : ℝ); norm_num [Protocol.thresholdsOfRecord])
    hcap (GrowthPlantingReads.normCapCoef_room_ofLetters hpre hcGeq)
    (GrowthPlantingReads.psiG_room_ofLetters hpre hst.hDom hcGeq)
    (GrowthPlantingReads.ThetaTopCoef_nonneg_ofLetters hpre hcGeq)
      (GrowthPlantingReads.OmTopCoef_nonneg_ofLetters hcGeq)
    (GrowthPlantingReads.OmTopCoef_room_ofLetters hpre hst.hL hcGeq) hOmCap hCvth hcvth
      (hfloor_of_sub hst)
    (GrowthPlantingReads.psiTol_le_ofLetters hpre hst.hL hcGeq)
    (GrowthFactsBRatesOfLetters.kGrowthDrift_dom64_of hpre hst.hDom) hst.hDom.kGrowthDrift_dom
    (RecoverGCapsOfLetters.b1c_psiCap_of_pre hpre hcGeq)
    (RecoverGCapsOfLetters.b1c_norm_below_ofLetters hpre hst.hPW hcGeq hst.hL hst.hDom)
    (RecoverGCapsOfLetters.b1c_norm_top_ofLetters hpre hst.hPW hcGeq hst.hL hst.hDom)
    (RecoverGCapsOfLetters.b1c_thetaOldFine_cap_ofLetters hpre hcGeq thetaG_room)
    (RecoverGCapsOfLetters.b1c_top_theta_ofLetters' hpre hst.hL hcGeq
      (us0Facts_closed hst hidx hOld) hst.hε
      (le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))))
    (RecoverGCapsOfLetters.b1c_top_omega_ofLetters_us0 hpre
      (us0Facts_closed hst hidx hOld) hcGeq hst.hε
      (by
        have h1 : 1 + 2 * d.eps ≤ 3 / 2 := by
          have := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _)); linarith
        have h2 : 1 + d.L.kGyr * d.epsS ≤ 3 / 2 := by have := hst.hsmall.gyr_small; linarith
        have h0 : 0 ≤ 1 + d.L.kGyr * d.epsS := by
          have := mul_nonneg hst.hL.kGyr_pos.le hst.hεs.le; linarith
        nlinarith [mul_le_mul h1 h2 h0 (by norm_num : (0 : ℝ) ≤ 3 / 2)]))

/-- `SteerPampFactsB` under the sub-standing with the old amplitudes at planting. -/
theorem steerPampFactsB_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    SteerPampFactsB d.W d.P d.N1 d.k d.cB d.cS d.j d.dev := by
  have hL := hst.hL
  have hdev : 4 * d.L.kGyr * d.epsS ≤ d.dev :=
    four_kGyr_eps_le_dev hst.hεs.le hst.hdevEq hst.hDom.kV0_dom2 (one_le_kLogCoef_of hst)
      hL.kEigen_pos.le
      hL.kGyr_pos.le hL.kChi1_pos.le hL.kRed_pos.le hL.kW0_pos.le
  have hδ0 : 0 ≤ d.dev := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL.kGyr_pos.le) hst.hεs.le; linarith
  exact steerPampFactsB_of_letters hst hδ0 (by have := hst.hdev_lt; linarith)
    (steerDataFactsB_closed hst hidx hOld).us0_hi rfl hlet

/-- `InitBSFactsB` under the sub-standing with the old amplitudes at planting and the vorticity
cap. -/
theorem initBSFactsB_closed {d : LeafData} (hst : SubStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) (hOld : OldAmpsAtPlanting d)
    (h_capOld : ∀ i : Fin (d.j + 1), i.val ≠ d.j →
      d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i ≤ d.cB.conf.thetaMax)
    (h_b_omega_top : max |d.cG.box.rLoR| |d.cG.box.rHiR| *
        |(BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          min (-(BoxesGeneric.setupAt d.pd d.j).inp.target)
            (-((BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2))| ≤
      BoxesGeneric.omegaCap d.cB.conf d.pd d.j (Fin.last d.j)) :
    InitBSFactsB d.W d.P d.N1 d.k d.cG d.cB d.cS d.j := by
  obtain ⟨hTol, haOld, _, hp1, -, -, -, -, -⟩ := growthValues_of_sub hst
  have hus : 0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 :=
    ustar0_pos_of_pre hst.pre hidx hTol hst.cpos.zeta2Floor_pos.le hOld
      (floor_num_pos hst.pre haOld hp1 hst.hcG.b1_vthTopLoR_le_one (hfloor_of_sub hst))
  exact initBSFactsB_of_pre hst (us0Facts_closed hst hidx hOld) h_capOld h_b_omega_top hus

end GrowthSlotsB
end StageAux
end Skeleton
end AffineCore
