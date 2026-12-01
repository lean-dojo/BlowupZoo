/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Leaves.TrackLetters
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.GExpansionArith
import AffineCore.Skeleton.Framework.StageAux.BlendEigenBand
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
public import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.SteerWedgeGlue
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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
# The blend readings in standing

We evaluate the readings of the blend boxes in standing, for the box constants built from the
letters. The window of the top tilt over the blend is `[(1 - drift) s_j, (1 + drift) s_j]` with the
drift below `1/4` (`phiTopLoBlend_eq`, `phiTopHiBlend_eq`), so it lies in `[(3/4) s_j, (5/4) s_j]`.
The window of the top length lies in `[9/16, 2]` (`ell_window`), the sines of the angles within
`[3/4, 3/2]` of `sin s_j` (`sin_angles_window`), and the old mass of the blend is at most
`εs σ_{j-1}^2 s_j` (`oldMassB_le`).

From these come the floors of the blend coefficient (`acoefLoBlend_ge`), the slope (`usLoBlend_ge`)
and the eigen numerator (`num_window`), and the floor `track_floor` of the rate budget of the track
letters, `kLogCoef εs Γ / 17 ≤ 2 kLogCoef εs · acoefLoBlend · usLoBlend`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.TrackLettersOfStanding

open Leaves Protocol BoxesGeneric BoxesGrowth StageAnalysis

/-- In standing the blend constants are the ones built from the letters. -/
theorem cB_eq (d : LeafData) (hst : GenStanding d) :
    d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq

/-- The tilt scale of stage `j` is the scheduled tilt of readout layer `j + 1`. -/
theorem tiltScaleAt_eq (d : LeafData) :
    tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
  change (Readout.inputs d.pd d.j).sAngle = _
  exact (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j).symm

/-- In standing `0 < s_j ≤ εs` and `28 εs ≤ 1`. -/
theorem scale_window (d : LeafData) (hst : GenStanding d) :
    0 < tiltScaleAt d.pd d.j ∧ tiltScaleAt d.pd d.j ≤ d.epsS ∧ 28 * d.epsS ≤ 1 := by
  have hj := hst.one_le
  have hclock : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    have hH := hst.hH
    rw [hst.hCdef] at hH
    rw [Nat.add_sub_cancel]
    refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
    exact hH.clock_all n hn (by omega)
  obtain ⟨-, -, hS3, -⟩ := hst.hschedF (d.j + 1) hclock
  have h := (hS3.1 (d.j + 1) (by omega) le_rfl).2.1
  rw [tiltScaleAt_eq]
  exact ⟨hst.sched.sTilt_pos, h, hst.hsmall.eps_28th⟩

/-- The input frequency of stage `j` is `N_{j+1}`. -/
theorem Nlay_eq (d : LeafData) : (setupAt d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) := by rfl

/-- In standing the input frequency is positive. -/
theorem Nlay_pos (d : LeafData) (hst : GenStanding d) : 0 < (setupAt d.pd d.j).inp.Nlay := by
  have h := hst.growthFacts.nlay_pos
  have e1 : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) = N d.P d.N1 (d.j + 1) := by
    have h := ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j (Fin.last d.j)
    rw [Fin.val_last] at h
    exact h
  rw [Nlay_eq, ← e1]; exact h

/-- In standing the growth drift, the inner blend drift and `e kF εs` are nonnegative and add up to
at most `1/4`. -/
theorem drift_small (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.L.kGrowthDrift * d.epsS ∧ 0 ≤ d.L.blendInnerDrift d.W * d.epsS ∧
      0 ≤ Real.exp 1 * d.L.kF * d.epsS ∧
      d.L.kGrowthDrift * d.epsS + 2 * (d.L.blendInnerDrift d.W * d.epsS) +
        Real.exp 1 * d.L.kF * d.epsS ≤ 1 / 4 := by
  have hεs := hst.hεs
  have h := hst.hsmall.tiltfloor_small
  have hGD := hst.hL.kGrowthDrift_pos
  have hF := hst.hL.kF_pos
  have hID : 0 ≤ d.L.blendInnerDrift d.W := StageLetters.blendInnerDrift_nonneg hst.hW hst.hL
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have : Real.exp 1 * d.L.kF * d.epsS ≤ 3 * d.L.kF * d.epsS := by cas
  nlinarith

/-- In standing the carried tolerance of the old amplitudes is below `1`. -/
theorem aOldTolA_lt_one (d : LeafData) (hst : GenStanding d) : d.cB.carried.aOldTolA < 1 := by
  rw [cB_eq d hst]
  change 2 * d.eps < 1
  have := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  linarith

/-- In standing the floor of the top tilt over the blend is
`(1 - kGrowthDrift εs - 2 blendInnerDrift εs - e kF εs) s_j`. -/
theorem phiTopLoBlend_eq (d : LeafData) (hst : GenStanding d) :
    BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j =
      (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) -
        Real.exp 1 * d.L.kF * d.epsS) * tiltScaleAt d.pd d.j := by
  unfold BlendReadings.phiTopLoBlend
  rw [RecoverGParent.box_eq_ofLetters d hst, cB_eq d hst]
  rfl

/-- In standing the ceiling of the top tilt over the blend is
`(1 + 2 blendInnerDrift εs + e kF εs) s_j`. -/
theorem phiTopHiBlend_eq (d : LeafData) (hst : GenStanding d) :
    BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j =
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) *
        tiltScaleAt d.pd d.j := by
  unfold BlendReadings.phiTopHiBlend
  rw [RecoverGParent.box_eq_ofLetters d hst, cB_eq d hst]
  rfl

/-- In standing the floor of the top tilt is positive and at least `(3/4) s_j`. -/
theorem phiTopLoBlend_ge (d : LeafData) (hst : GenStanding d) :
    3 / 4 * tiltScaleAt d.pd d.j ≤ BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j ∧
      0 < BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j := by
  obtain ⟨hs0, -, -⟩ := scale_window d hst
  obtain ⟨_, _, _, h4⟩ := drift_small d hst
  rw [phiTopLoBlend_eq d hst]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) hs0.le
  · exact mul_pos (by linarith) hs0

/-- In standing the ceiling of the top tilt is at most `(5/4) s_j` and below `π/2`. -/
theorem phiTopHiBlend_le (d : LeafData) (hst : GenStanding d) :
    BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j ≤ 5 / 4 * tiltScaleAt d.pd d.j ∧
      BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j < Real.pi / 2 := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨h1, _, _, h4⟩ := drift_small d hst
  rw [phiTopHiBlend_eq d hst]
  have hle : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) *
      tiltScaleAt d.pd d.j ≤ 5 / 4 * tiltScaleAt d.pd d.j :=
    mul_le_mul_of_nonneg_right (by linarith) hs0.le
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  have : tiltScaleAt d.pd d.j ≤ 1 / 28 := by linarith
  linarith [Real.pi_gt_three]

/-- In standing the floor of the top tilt is below its ceiling. -/
theorem phiTopLoBlend_le_hi (d : LeafData) (hst : GenStanding d) :
    BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j ≤
      BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j := by
  obtain ⟨hs0, -, -⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, _⟩ := drift_small d hst
  rw [phiTopLoBlend_eq d hst, phiTopHiBlend_eq d hst]
  exact mul_le_mul_of_nonneg_right (by linarith) hs0.le

/-- In standing the sine of the floor of the top tilt is positive. -/
theorem sin_phiTopLoBlend_pos (d : LeafData) (hst : GenStanding d) :
    0 < Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
  have h2 := (phiTopLoBlend_ge d hst).2
  have h3 := (phiTopHiBlend_le d hst).2
  have h := phiTopLoBlend_le_hi d hst
  exact Real.sin_pos_of_pos_of_lt_pi h2 (by linarith [Real.pi_pos])

/-- In standing the floor of the coefficient `b` over the blend is positive. -/
theorem bLoBlend_pos (d : LeafData) (hst : GenStanding d) :
    0 < BlendReadings.bLoBlend d.cG d.cB d.pd d.j := by
  have hN := Nlay_pos d hst
  have hsin := sin_phiTopLoBlend_pos d hst
  obtain ⟨_, -, -, h4⟩ := drift_small d hst
  have hchi : 0 < d.cG.box.chiLoR := by
    rw [RecoverGParent.box_eq_ofLetters d hst]
    change 0 < 1 - d.L.kGrowthDrift * d.epsS
    obtain ⟨-, h2, h3, -⟩ := drift_small d hst
    linarith
  unfold BlendReadings.bLoBlend
  exact mul_pos (mul_pos hN (mul_pos hchi (Real.exp_pos _))) hsin

/-- In standing the seed amplitude is at most `pTopLoA` times the target. -/
theorem seedAmp_le (d : LeafData) (hst : GenStanding d) :
    seedAmpAt d.pd d.j ≤ d.cB.pTopLoA * (setupAt d.pd d.j).inp.target := by
  have hgap := hst.growthFacts.ramp_gap
  have htar := hst.initBS.b_target_pos
  have hcoef : d.cB.pTopLoA = 1 / 2 := by rw [cB_eq d hst]; rfl
  rw [hcoef]
  have he : (3 : ℝ) ≤ Real.exp 2 := by cega
  have hgap' : seedAmpAt d.pd d.j * Real.exp 2 < (setupAt d.pd d.j).inp.target := hgap
  have htar' : 0 < (setupAt d.pd d.j).inp.target := htar
  by_cases h0 : 0 ≤ seedAmpAt d.pd d.j
  · nlinarith
  · push Not at h0
    nlinarith

/-- `sigAt (j - 1)` is the readout clock `σ_j`. -/
theorem sigAt_prev_eq (d : LeafData) (hst : GenStanding d) :
    sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
  have hj := hst.one_le
  have h := (Bridge.readout_sigma_succ d.W d.P d.N1 d.k (d.j - 1)).symm
  rw [show d.j - 1 + 1 = d.j from by omega] at h
  exact h

/-- In standing `sigAt (j - 1) > 0`. -/
theorem sigAt_prev_pos (d : LeafData) (hst : GenStanding d) : 0 < sigAt d.pd (d.j - 1) := by
  rw [sigAt_prev_eq d hst]
  exact hst.hH.sigma_pos d.j (Nat.lt_succ_self _)

/-- In standing the growth rate of stage `j` is `σ_{j-1} sin s_j`. -/
theorem Gam_eq_sigma_mul_sin (d : LeafData) (hst : GenStanding d) :
    (setupAt d.pd d.j).inp.Gam = sigAt d.pd (d.j - 1) * Real.sin (tiltScaleAt d.pd d.j) :=
  SteerWedgeGlue.inp_Gam_eq_sigma_mul_sin d.W d.P d.N1 d.k hst.one_le

/-- In standing the growth rate of stage `j` is positive. -/
theorem Gam_pos (d : LeafData) (hst : GenStanding d) : 0 < (setupAt d.pd d.j).inp.Gam := by
  rw [Gam_eq_sigma_mul_sin d hst]
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  exact mul_pos (sigAt_prev_pos d hst)
    (Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three]))

/-- In standing the carried tolerance of the previous amplitude lies in `[0, 1/2]`. -/
theorem aPrevTolA_window (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.carried.aPrevTolA ∧ d.cB.carried.aPrevTolA ≤ 1 / 2 := by
  rw [cB_eq d hst]
  change 0 ≤ 2 * blendAPrevTol d.W d.L d.epsS ∧ 2 * blendAPrevTol d.W d.L d.epsS ≤ 1 / 2
  unfold blendAPrevTol growthAPrevTol
  have hεs := hst.hεs
  have h1 := hst.hsmall.ramp_small
  have h2 := hst.hsmall.aPrevTol_half
  have hc := hst.hL.kClock_pos; have hi := hst.hL.kRhoIncr_pos; have ha := hst.hL.kARate_pos
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hLC : 0 ≤ d.L.kLogCoef := hst.hL.kLogCoef_pos.le
  have hE : 0 ≤ d.L.kEigen := hst.hL.kEigen_pos.le
  have hGD := hst.hL.kGrowthDrift_pos
  have hEA := hst.hL.kEpsA_pos
  constructor
  · positivity
  · nlinarith

/-- In standing the window of the top length over the blend, `chiLoR e^{-rhoTopDriftA}` to
`chiHiR e^{rhoTopDriftA}`, lies in `[9/16, 2]`. -/
theorem ell_window (d : LeafData) (hst : GenStanding d) :
    0 < d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) ∧
      9 / 16 ≤ d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) ∧
      0 < d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA ∧
      d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA ≤ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  have hlo : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hhi : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hρ : d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  rw [hlo, hhi, hρ]
  have hx0 : 0 ≤ 2 * (d.L.blendInnerDrift d.W * d.epsS) := by linarith
  have heL : 3 / 4 ≤ Real.exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))) := by
    have := Real.add_one_le_exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))); linarith
  have heU : Real.exp (2 * (d.L.blendInnerDrift d.W * d.epsS)) ≤ 4 / 3 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 2 * (d.L.blendInnerDrift d.W * d.epsS))
      (by rw [abs_of_nonneg hx0]; linarith)
    have h' := (abs_le.1 h).2
    nlinarith
  refine ⟨mul_pos (by linarith) (Real.exp_pos _), ?_, mul_pos (by linarith) (Real.exp_pos _), ?_⟩
  · calc (9 : ℝ) / 16 = 3 / 4 * (3 / 4) := by norm_num
      _ ≤ (1 - d.L.kGrowthDrift * d.epsS) * Real.exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))) :=
          mul_le_mul (by linarith) heL (by norm_num) (by linarith)
  · calc (1 + 2 * (d.L.kGrowthDrift * d.epsS)) * Real.exp (2 * (d.L.blendInnerDrift d.W * d.epsS))
        ≤ 3 / 2 * (4 / 3) :=
          mul_le_mul (by linarith) heU (Real.exp_pos _).le (by norm_num)
      _ = 2 := by norm_num

/-- In standing the sines of the edges of the tilt gap window and of the floor of the top tilt lie
between `(3/4) sin s_j` and `(3/2) sin s_j`. -/
theorem sin_angles_window (d : LeafData) (hst : GenStanding d) :
    3 / 4 * Real.sin (tiltScaleAt d.pd d.j) ≤
        Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) ∧
      Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) ≤
        3 / 2 * Real.sin (tiltScaleAt d.pd d.j) ∧
      3 / 4 * Real.sin (tiltScaleAt d.pd d.j) ≤
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  have hlo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hhi : d.cG.box.vthTopHiR = 1 := by rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hdr : d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  have hsπ : tiltScaleAt d.pd d.j ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have chord : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      c * Real.sin (tiltScaleAt d.pd d.j) ≤ Real.sin (c * tiltScaleAt d.pd d.j) := by
    intro c hc0 hc1
    have h := GExpansionArith.sin_chord (ϑ := c * tiltScaleAt d.pd d.j) (s := tiltScaleAt d.pd d.j)
      (mul_nonneg hc0 hs0.le) (by nlinarith) hs0 hsπ
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo, hdr]
    have hc := chord (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS))
      (by linarith) (by linarith)
    nlinarith
  · rw [hhi, hdr]
    have hlip :=
      Real.abs_sin_sub_sin_le ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j)
      (tiltScaleAt d.pd d.j)
    have hdiff : |(1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j -
        tiltScaleAt d.pd d.j| =
        2 * (d.L.blendInnerDrift d.W * d.epsS) * tiltScaleAt d.pd d.j := by grind
    rw [hdiff] at hlip
    have hup := (abs_le.1 hlip).2
    have hs2 : tiltScaleAt d.pd d.j ≤ 2 * Real.sin (tiltScaleAt d.pd d.j) :=
      GExpansionArith.le_two_sin hs0.le (by linarith [Real.pi_gt_three])
    nlinarith
  · have hc := chord (3 / 4) (by norm_num) (by norm_num)
    have hmono : Real.sin (3 / 4 * tiltScaleAt d.pd d.j) ≤
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
      have hφ := (phiTopLoBlend_ge d hst).1
      have hφhi := (phiTopHiBlend_le d hst)
      have hlohi := phiTopLoBlend_le_hi d hst
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) hφ
    linarith

/-- In standing `0 ≤ A0 ≤ εs σ_{j-1}^2 s_j`. -/
theorem A0_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ (setupAt d.pd d.j).P.A0 ∧
      |(setupAt d.pd d.j).P.A0| ≤ d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have hA0 : (setupAt d.pd d.j).P.A0 = d.P.A0 := ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hclock : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    have hH := hst.hH
    rw [hst.hCdef] at hH
    rw [Nat.add_sub_cancel]
    refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
    exact hH.clock_all n hn (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hS14, -⟩ := hst.hschedF (d.j + 1) hclock
  have h := hS14.2.2.2.1 (d.j + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel] at h
  have h1 : 1 ≤ d.P.A0 := hst.hP.one_le_A0
  rw [hA0, abs_of_nonneg (by linarith), sigAt_prev_eq d hst, tiltScaleAt_eq]
  exact ⟨by linarith, h⟩

/-- In standing, with the old mass at most `εs σ_{j-1}^2 s_j`, the eigen numerators of the blend lie
between `σ_{j-1} Γ / 5` and `(12/5) σ_{j-1} Γ`. -/
private theorem num_window (d : LeafData) (hst : GenStanding d)
    (hold : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) :
    sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / 5 ≤
      BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j ∧
      BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j ≤
        12 / 5 * (sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨_, ha1⟩ := aPrevTolA_window d hst
  obtain ⟨hlo, hhi, -⟩ := sin_angles_window d hst
  obtain ⟨-, hA0⟩ := A0_le d hst
  have hσ := sigAt_prev_pos d hst
  have hΓ := Gam_eq_sigma_mul_sin d hst
  have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hs2 : tiltScaleAt d.pd d.j ≤ 2 * Real.sin (tiltScaleAt d.pd d.j) :=
    GExpansionArith.le_two_sin hs0.le (by linarith [Real.pi_gt_three])
  have hold0 : 0 ≤ RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
    unfold RecoverBPampBoxes.oldMassB
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · have : 0 ≤ 1 + d.cB.carried.aOldTolA := by
        rw [cB_eq d hst]; change 0 ≤ 1 + 2 * d.eps; linarith [hst.hε]
      positivity
    · exact le_rfl
  have hsmall : d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) ≤
      1 / 14 * (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) := by
    have hσ2 : 0 ≤ sigAt d.pd (d.j - 1) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hs2 hσ2]
  rw [hΓ]
  unfold BlendEigenBand.numLoBlend BlendEigenBand.numHiBlend
  have hσ2 : 0 < sigAt d.pd (d.j - 1) ^ 2 := pow_pos hσ 2
  constructor
  · have h1 : 1 / 2 * sigAt d.pd (d.j - 1) ^ 2 * (3 / 4 * Real.sin (tiltScaleAt d.pd d.j)) ≤
        (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hσ2.le) hlo (by positivity)
        (mul_nonneg (by linarith) hσ2.le)
    nlinarith
  · have h1 : (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) ≤
        3 / 2 * sigAt d.pd (d.j - 1) ^ 2 * (3 / 2 * Real.sin (tiltScaleAt d.pd d.j)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hσ2.le) hhi ?_ (by positivity)
      have hang : 0 ≤ (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j ∧
          (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j ≤ Real.pi := by
        obtain ⟨h1', h2', h3', h4'⟩ := drift_small d hst
        have hh : d.cG.box.vthTopHiR = 1 := by rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
        have hdr : d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by
          rw [cB_eq d hst]; rfl
        rw [hh, hdr]
        constructor
        · positivity
        · nlinarith [Real.pi_gt_three]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hang.1 hang.2
    nlinarith

/-- In standing the old mass of the blend is nonnegative. -/
theorem oldMassB_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
  unfold RecoverBPampBoxes.oldMassB
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · have : 0 ≤ 1 + d.cB.carried.aOldTolA := by
      rw [cB_eq d hst]; change 0 ≤ 1 + 2 * d.eps; linarith [hst.hε]
    positivity
  · exact le_rfl

/-- In standing the lower eigen numerator is below the upper one. -/
private theorem numLo_le_numHi (d : LeafData) (hst : GenStanding d) :
    BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j ≤
      BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨ha0, _⟩ := aPrevTolA_window d hst
  obtain ⟨hslo, -, -⟩ := sin_angles_window d hst
  obtain ⟨-, _⟩ := A0_le d hst
  obtain ⟨h1', h2', h3', h4'⟩ := drift_small d hst
  have hold0 := oldMassB_nonneg d hst
  have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hl : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hh : d.cG.box.vthTopHiR = 1 := by rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hdr : d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  have hlo_le : (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
      tiltScaleAt d.pd d.j ≤
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j :=
    mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hhi_le : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j ≤
      Real.pi / 2 := by
    have : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j ≤
        5 / 4 * tiltScaleAt d.pd d.j :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    linarith [Real.pi_gt_three]
  have hlo_ge : -(Real.pi / 2) ≤
      (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        tiltScaleAt d.pd d.j := by
    have : 0 ≤ (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        tiltScaleAt d.pd d.j :=
      mul_nonneg (by linarith) hs0.le
    linarith [Real.pi_pos]
  have hmono : Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) ≤
      Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) := by
    rw [hl, hh, hdr]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo_ge hhi_le hlo_le
  unfold BlendEigenBand.numLoBlend BlendEigenBand.numHiBlend
  have hσ2 : 0 ≤ sigAt d.pd (d.j - 1) ^ 2 := sq_nonneg _
  have hsinlo : 0 ≤ Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) :=
    le_trans (by positivity) hslo
  have h3 : (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) ≤
      (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hσ2) hmono hsinlo (by positivity)
  have habs : 0 ≤ |(setupAt d.pd d.j).P.A0| := abs_nonneg _
  linarith

/-- In standing, with the old mass bound, the floor of `a` over the blend is at least
`σ_{j-1} Γ / (10 N)`. -/
private theorem acoefLoBlend_ge (d : LeafData) (hst : GenStanding d)
    (hold : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) :
    sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / (10 * (setupAt d.pd d.j).inp.Nlay) ≤
      RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j := by
  obtain ⟨_, _, hupos, huhi⟩ := ell_window d hst
  obtain ⟨hnlo, -⟩ := num_window d hst hold
  have hσ := sigAt_prev_pos d hst
  have hN := Nlay_pos d hst
  have hΓpos := Gam_pos d hst
  have e : RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j =
      BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j /
        ((setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA)) := by rfl
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum0 : 0 ≤ BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j := le_trans (by positivity) hnlo
  calc sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam *
        ((setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA))
      = (sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / 5) *
          (5 * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA)) *
            (setupAt d.pd d.j).inp.Nlay := by ring
    _ ≤ BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j * 10 * (setupAt d.pd d.j).inp.Nlay := by cas
    _ = BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j * (10 * (setupAt d.pd d.j).inp.Nlay) := by ring

/-- In standing, with the old mass bound, the floor of the slope over the blend is at least
`(3/10) N / σ_{j-1}`. -/
private theorem usLoBlend_ge (d : LeafData) (hst : GenStanding d)
    (hold : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) :
    3 / 10 * ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)) ≤
      BlendReadings.usLoBlend d.cG d.cB d.pd d.j
        (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨hlpos, hllo, _, _⟩ := ell_window d hst
  obtain ⟨hnlo, hnhi⟩ := num_window d hst hold
  obtain ⟨-, -, hsinφ⟩ := sin_angles_window d hst
  have hσ := sigAt_prev_pos d hst
  have hN := Nlay_pos d hst
  have hΓpos := Gam_pos d hst
  have hΓ := Gam_eq_sigma_mul_sin d hst
  have hnumHi_pos : 0 < BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j := by
    have := numLo_le_numHi d hst
    have : 0 < sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / 5 := by positivity
    linarith
  have eHi : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j =
      BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j /
        ((setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA))) := by rfl
  have haHi_pos : 0 < RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j := by cas
  unfold BlendReadings.usLoBlend
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ haHi_pos, eHi]
  unfold BlendReadings.bLoBlend
  have key : 9 / 100 * BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j ≤
      sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) ^ 2 *
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
    have h2 : sigAt d.pd (d.j - 1) ^ 2 * ((9 : ℝ) / 16) ^ 2 *
        (3 / 4 * Real.sin (tiltScaleAt d.pd d.j)) ≤
        sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) ^ 2 *
          Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
      have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
        Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
      refine mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) hllo 2) (sq_nonneg _))
        hsinφ (by positivity) (by positivity)
    rw [hΓ] at hnhi
    nlinarith
  have hmid : (3 / 10 * ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1))) ^ 2 *
        (BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j /
          ((setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)))) =
      (9 / 100 * BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j) *
        ((setupAt d.pd d.j).inp.Nlay /
          (sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)))) := by
    grind
  rw [hmid]
  calc 9 / 100 * BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j *
        ((setupAt d.pd d.j).inp.Nlay /
          (sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA))))
      ≤ sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) ^ 2 *
          Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) *
        ((setupAt d.pd d.j).inp.Nlay /
          (sigAt d.pd (d.j - 1) ^ 2 * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)))) :=
          mul_le_mul_of_nonneg_right key (by positivity)
    _ = (setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) *
          Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by grind

/-- In standing the old mass of the blend is at most `εs σ_{j-1}^2 s_j`. -/
theorem oldMassB_le (d : LeafData) (hst : GenStanding d) :
    RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have haOld : d.cB.carried.aOldTolA = 2 * d.eps := by rw [cB_eq d hst]; rfl
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have hε0 := hst.hε
  have hclock : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    have hH := hst.hH
    rw [hst.hCdef] at hH
    rw [Nat.add_sub_cancel]
    refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
    exact hH.clock_all n hn (by omega)
  obtain ⟨hS1, -, hS3, -, hS5, -, -, -, hS9, -⟩ := hst.hschedF (d.j + 1) hclock
  unfold RecoverBPampBoxes.oldMassB
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have : (∑ k : Fin (d.j + 1), if k.val + 2 ≤ d.j then
        (1 + d.cB.carried.aOldTolA) * sigAt d.pd k ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]
    rw [this]; positivity
  · have hco : 0 ≤ 1 + d.cB.carried.aOldTolA := by rw [haOld]; linarith
    have hsum : (∑ k : Fin (d.j + 1), if k.val + 2 ≤ d.j then
        (1 + d.cB.carried.aOldTolA) * sigAt d.pd k ^ 2 else 0) ≤
        (1 + d.cB.carried.aOldTolA) * ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 := by
      rw [Finset.mul_sum]
      have hre : ∀ k : Fin (d.j + 1), (if k.val + 2 ≤ d.j then
          (1 + d.cB.carried.aOldTolA) * sigAt d.pd k ^ 2 else 0) =
          (if k.val + 2 ≤
              d.j then (1 + d.cB.carried.aOldTolA) * d.S.sigma (k.val + 1) ^ 2 else 0) := by
        intro k; split_ifs <;> simp
            [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
      simp_rw [hre]
      rw [← Finset.sum_range (fun k ↦ if k + 2 ≤ d.j then
          (1 + d.cB.carried.aOldTolA) * d.S.sigma (k + 1) ^ 2 else 0), ← Finset.sum_filter]
      rw [← Finset.sum_image (g := fun k : ℕ ↦ k + 1)
        (f := fun p ↦ (1 + d.cB.carried.aOldTolA) * d.S.sigma p ^ 2)
        (fun a _ b _ h ↦ by simpa using h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
        obtain ⟨k, ⟨_, hk2⟩, rfl⟩ := hp
        simp only [Finset.mem_range]; omega
      · intro p _ _; exact mul_nonneg hco (sq_nonneg _)
    have hS1v := (hS1.2.2.2.2.1 (d.j - 1) (by omega)).2
    rw [show d.j - 1 + 1 = d.j from by omega] at hS1v
    have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
    have hS9 := (hS9.1 (d.j + 1) (by omega) le_rfl).1
    rw [Nat.add_sub_cancel, show d.j + 1 - 2 = d.j - 1 from by omega] at hS9
    obtain ⟨hLpos, hL1, -⟩ := hS5.1 (d.j + 1) (by omega) le_rfl
    have hsj := (hS3.1 (d.j + 1) (by omega) le_rfl).2.1
    have eσ : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
      rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
          show d.j - 1 + 1 = d.j from by omega]
    have es : tiltScaleAt d.pd d.j = tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
      rw [tiltScaleAt_eq]; rfl
    rw [eσ, es]
    rw [es] at hs0 hsε
    rw [eσ] at hσ
    set σ := d.S.sigma d.j
    set s := tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1)
    set L := logGain d.P d.N1 d.k (d.j + 1)
    set σp := d.S.sigma (d.j - 1)
    have hσp : σp = s * σ / L := by grind
    have hσp2 : σp ^ 2 ≤ d.epsS / L * (σ ^ 2 * s) := by
      rw [hσp, div_pow, div_le_iff₀ (by positivity)]
      calc (s * σ) ^ 2 = s * (σ ^ 2 * s) := by ring
        _ ≤ d.epsS * (σ ^ 2 * s) := mul_le_mul_of_nonneg_right hsε (by positivity)
        _ = d.epsS / L * (σ ^ 2 * s) * L := by field_simp
        _ ≤ d.epsS / L * (σ ^ 2 * s) * L ^ 2 := by
            refine mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hsumσ : ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 ≤ σp ^ 2 / (1 - d.epsS ^ 2) := by
      rw [le_div_iff₀ h1ε]; linarith
    calc (∑ k : Fin (d.j + 1), if k.val + 2 ≤ d.j then
          (1 + d.cB.carried.aOldTolA) * sigAt d.pd k ^ 2 else 0)
        ≤ (1 + d.cB.carried.aOldTolA) * ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 := hsum
      _ ≤ (1 + d.cB.carried.aOldTolA) * (σp ^ 2 / (1 - d.epsS ^ 2)) :=
        mul_le_mul_of_nonneg_left hsumσ hco
      _ ≤ (3 / 2) * ((d.epsS / L * (σ ^ 2 * s)) / (1 - d.epsS ^ 2)) := by
          rw [haOld]
          exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hσp2 h1ε.le)
              (by positivity) (by norm_num)
      _ ≤ d.epsS * (σ ^ 2 * s) := by
          rw [mul_div_assoc', div_le_iff₀ h1ε]
          have hinvL : d.epsS / L ≤ d.epsS * d.epsS := by
            rw [div_le_iff₀ hLpos]; nlinarith
          have hx : 0 ≤ σ ^ 2 * s := by positivity
          have step1 : 3 / 2 * (d.epsS / L * (σ ^ 2 * s)) ≤
              3 / 2 * (d.epsS * d.epsS * (σ ^ 2 * s)) := by
            cas
          have hc : 3 / 2 * d.epsS + d.epsS ^ 2 ≤ 1 := by nlinarith
          have step2 : 3 / 2 * (d.epsS * d.epsS * (σ ^ 2 * s)) ≤
              d.epsS * (σ ^ 2 * s) * (1 - d.epsS ^ 2) := by
            have h0 : 0 ≤ d.epsS * (σ ^ 2 * s) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hc h0]
          linarith

/-- In standing the floor `GloB` of the blend gradient is at least `σ_{j-1} Γ / 18`. -/
theorem GloB_ge (d : LeafData) (hst : GenStanding d) :
    sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / 18 ≤
      BlendAcoefRate.GloB d.cG d.cB d.pd d.j := by
  have hold := oldMassB_le d hst
  obtain ⟨_, hllo, _, _⟩ := ell_window d hst
  have haLo := acoefLoBlend_ge d hst hold
  have hσ := sigAt_prev_pos d hst
  have hN := Nlay_pos d hst
  have hΓpos := Gam_pos d hst
  unfold BlendAcoefRate.GloB
  calc sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / 18
      ≤ sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / (10 * (setupAt d.pd d.j).inp.Nlay) *
          ((setupAt d.pd d.j).inp.Nlay * ((9 : ℝ) / 16)) := by
        field_simp
        nlinarith
    _ ≤ RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j *
          ((setupAt d.pd d.j).inp.Nlay * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA))) :=
        mul_le_mul haLo (mul_le_mul_of_nonneg_left hllo hN.le) (by positivity)
          (le_trans (by positivity) haLo)

/-- In standing, with the old mass bound,
`kLogCoef εs Γ / 17 ≤ 2 kLogCoef εs · acoefLoBlend · usLoBlend`. -/
theorem track_floor (d : LeafData) (hst : GenStanding d)
    (hold : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) :
    d.L.kLogCoef * d.epsS * (setupAt d.pd d.j).inp.Gam / 17 ≤
      2 * (d.L.kLogCoef * d.epsS) * (RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j *
        BlendReadings.usLoBlend d.cG d.cB d.pd d.j
          (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j)) := by
  have haLo := acoefLoBlend_ge d hst hold
  have husLo := usLoBlend_ge d hst hold
  have hσ := sigAt_prev_pos d hst
  have hN := Nlay_pos d hst
  have hΓpos := Gam_pos d hst
  have hμ : 0 < d.L.kLogCoef * d.epsS := mul_pos hst.hL.kLogCoef_pos hst.hεs
  have haLo0 : 0 ≤ sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam /
      (10 * (setupAt d.pd d.j).inp.Nlay) := by
    positivity
  have hprod : sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam /
      (10 * (setupAt d.pd d.j).inp.Nlay) *
      (3 / 10 * ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1))) =
        3 / 100 * (setupAt d.pd d.j).inp.Gam := by
    grind
  calc d.L.kLogCoef * d.epsS * (setupAt d.pd d.j).inp.Gam / 17
      ≤ 2 * (d.L.kLogCoef * d.epsS) * (3 / 100 * (setupAt d.pd d.j).inp.Gam) := by nlinarith
    _ = 2 * (d.L.kLogCoef * d.epsS) *
        (sigAt d.pd (d.j - 1) * (setupAt d.pd d.j).inp.Gam / (10 * (setupAt d.pd d.j).inp.Nlay) *
          (3 / 10 * ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)))) := by rw [hprod]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul haLo husLo (by positivity) (haLo0.trans haLo)

end AffineCore.Skeleton.StageAux.TrackLettersOfStanding

end
