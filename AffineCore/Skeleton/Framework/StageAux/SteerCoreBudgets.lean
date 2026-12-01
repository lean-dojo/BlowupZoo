/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

import AffineCore.Skeleton.Leaves.CoreBudgets
public import AffineCore.Skeleton.Framework.StageAux.SteerRateBounds
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The core budgets of the steer in standing

During the steer of stage `j` the log length `rho` and the amplitude of the previous layer drift at
the rates `rhoRatePrev` and `logPRatePrev` for a time `steerLen / Γ`. In standing,
`coreBudget_rho_of_standing` and `coreBudget_A_of_standing` keep the products within the core
budgets `K.rhoRateS εs` and `K.aRateS εs`, and `carry_rho_of_standing` and `carry_a_of_standing`
show that the drifts carried from the blend plus the steer drifts fit inside the carried tolerances
of the steer boxes.

The rest are the standing facts these need: the values of the box constants built from the letters,
the schedule facts `SchedS1`, `SchedS3`, `SchedS5` at layer `j + 1`, the inputs `Lam` and `Gam`,
the steer length `steerLen ≤ 1 + εs`, the clock identities `s_j σ_{j-1} = Lam σ_{j-2}` and the scale
comparison `mixed_step`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerCoreBudgets

open BoxesGeneric OldStrainSteer SteerRateBounds Leaves Protocol

/-- In standing the larger edge of the vorticity band of the previous layer is `2 CWall`. -/
private theorem omPrevMax_ofLetters (d : LeafData) (hst : GenStanding d) :
    omPrevMax d.cS = 2 * d.W.CWall := by
  rw [hst.hcSeq]
  change max |-(2 * d.eps)| |2 * d.W.CWall| = 2 * d.W.CWall
  have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCWall : 1 ≤ d.W.CWall := by
    have h := hst.hsmall.omegaAll_window
    have h1 := hst.hP.cLam_pos
    have h2 : 0 ≤ d.L.kOmegaPrev * d.epsS := (mul_pos hst.hL.kOmegaPrev_pos hst.hεs).le
    linarith
  rw [abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact max_eq_right (by linarith)

/-- In standing the carried tolerance of the old amplitudes is `2 ε`. -/
private theorem aOldTolA_ofLetters (d : LeafData) (hst : GenStanding d) :
    d.cS.carried.aOldTolA = 2 * d.eps := by
  rw [hst.hcSeq]; rfl

/-- In standing the clock facts `SchedS1` hold up to layer `j + 1`. -/
theorem sched_S1_rec (d : LeafData) (hst : GenStanding d) : SchedS1 d.epsS d.S.sigma (d.j + 1) :=
  ScheduleFacts.S1 hst.hschedF (RecoverGTop.clockLaw_of d hst hst.hCdef)

/-- In standing, `(1 - εs^2) Σ_{k < j-1} σ_k^2 ≤ σ_{j-2}^2`: the sum of the squared clocks is
dominated by its last term (for `j ≤ 1` the sum is empty). -/
theorem sigma_sq_sum_le (d : LeafData) (hst : GenStanding d) :
    (1 - d.epsS ^ 2) * ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k ^ 2 ≤
      sigAt d.pd (d.j - 2) ^ 2 := by
  rcases Nat.lt_or_ge d.j 2 with hj | hj
  · rw [show d.j - 1 = 0 by omega, Finset.sum_range_zero, mul_zero]
    exact sq_nonneg _
  have h := SchedS1.sum_sigma_sq (sched_S1_rec d hst) (q := d.j - 1) (by omega)
  have hσ : d.S.sigma (d.j - 1) = sigAt d.pd (d.j - 2) := by
    rw [show d.j - 1 = (d.j - 2) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  rw [hσ] at h
  refine le_trans ?_ h
  have hε : 0 ≤ 1 - d.epsS ^ 2 := by
    have h1 := hst.hsmall.epss_le_half; have h2 := hst.hεs; nlinarith
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [show d.j - 1 + 1 = (d.j - 1) + 1 by rfl, Finset.sum_range_succ']
  simp only [Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  linarith [sq_nonneg (d.S.sigma 0)]

/-- In standing, for `j ≥ 2`, `A0 ≤ εs σ_{j-2}^2 s_{j-1}`. -/
private theorem A0_le (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    d.P.A0 ≤ d.epsS * (sigAt d.pd (d.j - 2) ^ 2 * tiltScaleAt d.pd (d.j - 1)) := by
  have h := (sched_S14_rec d hst).2.2.2.1 d.j hj (by omega)
  rw [show d.j - 1 = (d.j - 2) + 1 by
      omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq] at h
  have hs : d.S.sTilt d.P d.N1 d.k d.j = tiltScaleAt d.pd (d.j - 1) := by
    rw [show d.j = (d.j - 1) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq,
        show d.j - 1 + 1 - 1 = d.j - 1 by omega]
  rwa [hs] at h

/-- The sum of `a σ_k^2` over the layers below the previous one is `a Σ_{k < j-1} σ_k^2`. -/
private theorem oldSq_sum_eq (pd : ProtocolData) (j : ℕ) (a : ℝ) :
    ∑ k : Fin (j + 1), (if k < prevIdx j then a * sigAt pd k ^ 2 else 0) =
      a * ∑ k ∈ Finset.range (j - 1), sigAt pd k ^ 2 := by
  have h1 : ∑ k : Fin (j + 1), (if k < prevIdx j then a * sigAt pd k ^ 2 else 0) =
      ∑ k ∈ Finset.range (j + 1), (if k < j - 1 then a * sigAt pd k ^ 2 else 0) := by
    rw [Finset.sum_range (fun k ↦ if k < j - 1 then a * sigAt pd k ^ 2 else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k < prevIdx j) ↔ (k.val < j - 1) := by rw [Fin.lt_def]; simp [prevIdx]
    simp only [hk]
  rw [h1, Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- In standing, for `j ≥ 2`, the log rate of the previous amplitude is at most
`6 CWall / (1 - aPrevTolA) · σ_{j-2}^2 / σ_{j-1}`. -/
theorem logPRatePrev_le (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    logPRatePrev d.cS d.pd d.j (Readout.stageSetup d.pd d.j).P.A0 ≤
      6 * d.W.CWall / (1 - d.cS.carried.aPrevTolA) *
        (sigAt d.pd (d.j - 2) ^ 2 / sigAt d.pd (d.j - 1)) := by
  have hεs := hst.hεs
  have hεs4 : d.epsS ≤ 1 / 4 :=
    hst.hsmall.epss_le_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ' : 0 < sigAt d.pd (d.j - 1) := hst.boxFacts.scales.sig _ (by omega)
  have ha : d.cS.carried.aPrevTolA < 1 := hst.boxFacts.strictS.aPrevTolA_lt_one
  have hA0 : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hA0pos : 0 ≤ d.P.A0 := by linarith [hst.hP.one_le_A0]
  have hs : tiltScaleAt d.pd (d.j - 1) ≤ 2 := by
    have h := (hst.schedBelow (d.j - 1) (by omega)).sTilt_lt
    rw [Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq] at h
    linarith [Real.pi_lt_four]
  have hom := omPrevMax_ofLetters d hst
  have haO := aOldTolA_ofLetters d hst
  have hCWall : 0 ≤ d.W.CWall := by linarith [hom ▸ (le_trans (abs_nonneg _) (le_max_left _ _) :
    0 ≤ omPrevMax d.cS)]
  set Ssq := ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k ^ 2 with hSsq
  have hSsq0 : 0 ≤ Ssq := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hsum := sigma_sq_sum_le d hst
  have hA0le := A0_le d hst hj
  have hnum : |(Readout.stageSetup d.pd d.j).P.A0| +
      ∑ k : Fin (d.j + 1), (if k < prevIdx d.j then
        (1 + |d.cS.carried.aOldTolA|) * sigAt d.pd k ^ 2 else 0) ≤
            3 * sigAt d.pd (d.j - 2) ^ 2 := by
    rw [hA0, abs_of_nonneg hA0pos, haO, abs_of_pos (by linarith), oldSq_sum_eq, ← hSsq]
    rw [← hSsq] at hsum
    have h15 : 15 / 16 ≤ 1 - d.epsS ^ 2 := by nlinarith
    have h1 : Ssq ≤ 16 / 15 * sigAt d.pd (d.j - 2) ^ 2 := by nlinarith
    have hspos : 0 ≤ tiltScaleAt d.pd (d.j - 1) :=
      (hst.boxFacts.scales.tilt (d.j - 1) (by omega)).le
    have hσs : sigAt d.pd (d.j - 2) ^ 2 * tiltScaleAt d.pd (d.j - 1) ≤
        sigAt d.pd (d.j - 2) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    have h2 : d.P.A0 ≤ 1 / 2 * sigAt d.pd (d.j - 2) ^ 2 := by
      have := mul_le_mul hεs4 hσs (by positivity) (by norm_num)
      linarith
    have h3 : (1 + 2 * d.eps) * Ssq ≤ 3 / 2 * (16 / 15 * sigAt d.pd (d.j - 2) ^ 2) :=
      mul_le_mul (by linarith) h1 hSsq0 (by norm_num)
    linarith
  unfold logPRatePrev
  rw [hom, abs_of_pos hσ']
  have hden : 0 < (1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 := by positivity
  have h1a : 0 < 1 - d.cS.carried.aPrevTolA := by linarith
  calc (|(Readout.stageSetup d.pd d.j).P.A0| +
        ∑ k : Fin (d.j + 1), (if k < prevIdx d.j then
          (1 + |d.cS.carried.aOldTolA|) * sigAt d.pd k ^ 2 else 0)) *
        (2 * d.W.CWall * sigAt d.pd (d.j - 1)) /
        ((1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2)
      ≤ 3 * sigAt d.pd (d.j - 2) ^ 2 * (2 * d.W.CWall * sigAt d.pd (d.j - 1)) /
        ((1 - d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) hden.le
    _ = 6 * d.W.CWall / (1 - d.cS.carried.aPrevTolA) *
        (sigAt d.pd (d.j - 2) ^ 2 / sigAt d.pd (d.j - 1)) := by grind

/-- In standing the schedule facts `SchedS3` hold at layer `j + 1`. -/
theorem sched_S3_rec (d : LeafData) (hst : GenStanding d) :
    SchedS3 d.W d.P d.epsS d.N1 d.k (d.S.sTilt d.P d.N1 d.k) (d.S.varpi d.P d.N1 d.k) (d.j + 1) :=
  ScheduleFacts.S3 hst.hschedF (RecoverGTop.clockLaw_of d hst hst.hCdef)

/-- In standing the log gain facts `SchedS5` hold at layer `j + 1`. -/
private theorem sched_S5_rec (d : LeafData) (hst : GenStanding d) :
    SchedS5 d.W d.P d.epsS d.N1 d.k (d.j + 1) :=
  ScheduleFacts.S5 hst.hschedF (RecoverGTop.clockLaw_of d hst hst.hCdef)

/-- For `j ≥ 1` the steering rate of stage `j` is the log gain of layer `j + 1`. -/
theorem inp_Lam_eq (d : LeafData) (hj : 1 ≤ d.j) :
    (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) := by
  change (Readout.inputs d.pd d.j).Lam = _
  unfold LeafData.pd
  rw [← ReadoutDict.readout_Lam_succ, SkeletonReadout.Lam, ScheduleAux.steerRate_eq _ _ (by omega)]

/-- The growth rate of stage `j` is the readout `Gam` of layer `j + 1`. -/
private theorem inp_Gam_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  change (Readout.inputs d.pd d.j).Gam = _
  unfold LeafData.pd LeafData.S
  rw [ReadoutDict.readout_Gam_succ]

/-- In standing `1 ≤ εs Lam`. -/
theorem one_le_eps_Lam (d : LeafData) (hst : GenStanding d) :
    1 ≤ d.epsS * (Readout.stageSetup d.pd d.j).inp.Lam := by
  rw [inp_Lam_eq d hst.one_le]
  exact SchedS5.one_le_eps_L (sched_S5_rec d hst) (by omega) le_rfl

/-- In standing the steering rate is positive. -/
theorem inp_Lam_pos (d : LeafData) (hst : GenStanding d) :
    0 < (Readout.stageSetup d.pd d.j).inp.Lam := by
  have h := one_le_eps_Lam d hst
  have hε := hst.hεs
  by_contra h0
  rw [not_lt] at h0
  nlinarith

/-- In standing the steer length lies in `[0, 1 + εs]`. -/
theorem steerLen_bounds (d : LeafData) (hst : GenStanding d) :
    0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen ∧
      (Readout.stageSetup d.pd d.j).inp.steerLen ≤ 1 + d.epsS := by
  have hSL : (Readout.stageSetup d.pd d.j).inp.steerLen =
      1 + 1 / (Readout.stageSetup d.pd d.j).inp.Lam := by
    rfl
  have hΛ := inp_Lam_pos d hst
  have h1 := one_le_eps_Lam d hst
  rw [hSL]
  constructor
  · positivity
  · have : 1 / (Readout.stageSetup d.pd d.j).inp.Lam ≤ d.epsS := by
      rw [div_le_iff₀ hΛ]; linarith
    linarith

/-- In standing the tilt scale of stage `j` is at most `εs`. -/
theorem tiltScale_le_eps (d : LeafData) (hst : GenStanding d) : tiltScaleAt d.pd d.j ≤ d.epsS := by
  have h := ((sched_S3_rec d hst).1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.1
  rwa [Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq] at h

/-- In standing, for `j ≥ 2`, `s_j σ_{j-1} = Lam σ_{j-2}`. -/
private theorem tilt_clock_eq (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1) =
      (Readout.stageSetup d.pd d.j).inp.Lam * sigAt d.pd (d.j - 2) := by
  rw [inp_Lam_eq d (by omega), ← Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq,
    show sigAt d.pd (d.j - 1) = d.S.sigma (d.j + 1 - 1) by
      rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
          Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq],
    show sigAt d.pd (d.j - 2) = d.S.sigma (d.j + 1 - 2) by
      rw [show d.j + 1 - 2 = (d.j - 2) + 1 by omega,
          Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]]
  have hσ : d.S.sigma (d.j + 1 - 1) ≠ 0 := by
    rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
        Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
    exact (hst.boxFacts.scales.sig _ (by omega)).ne'
  exact ScheduleAux.stageTilt_mul_clock d.P (d.j + 1) (by omega) _ _ _ hσ

/-- In standing the readout clocks up to `j` are nonnegative. -/
theorem S_sigma_nonneg (d : LeafData) (hst : GenStanding d) {n : ℕ} (hn : n ≤ d.j) :
    0 ≤ d.S.sigma n := by
  have hc := RecoverGTop.clockLaw_of d hst hst.hCdef
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have h := SchedClockLaw.sigma_zero hc
    unfold LeafData.S
    rw [h]
    unfold DesignParams.sigma0
    exact Real.sqrt_nonneg _
  · exact (SchedClockLaw.pos hc hpos (by omega)).le

/-- In standing `logGain (j + 1) · S.sigma (j - 1) = s_j · sigAt (j - 1)`, the clock identity on the
readout side. -/
private theorem L_sigma_eq (d : LeafData) (hst : GenStanding d) :
    logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j + 1 - 2) =
      tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1) := by
  have hj := hst.one_le
  have hσ : d.S.sigma (d.j + 1 - 1) ≠ 0 := by
    rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
        Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
    exact (hst.boxFacts.scales.sig _ (by omega)).ne'
  have h := ScheduleAux.stageTilt_mul_clock d.P (d.j + 1) (by omega)
      (logGain d.P d.N1 d.k (d.j + 1))
    (d.S.sigma (d.j + 1 - 2)) (d.S.sigma (d.j + 1 - 1)) hσ
  rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
      Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq] at h
  have hs : stageTilt d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j + 1 - 2))
      (sigAt d.pd (d.j - 1)) = tiltScaleAt d.pd d.j := by
    rw [← Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq,
        ← Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq, show d.j - 1 + 1 =
        d.j + 1 - 1 by omega]
    rfl
  rw [hs] at h
  linarith

/-- In standing `Γ ≥ (1 - εs) σ_{j-1} s_j`. -/
theorem Gam_ge' (d : LeafData) (hst : GenStanding d) :
    (1 - d.epsS) * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) ≤
      (Readout.stageSetup d.pd d.j).inp.Gam := by
  have hj := hst.one_le
  rw [inp_Gam_eq]
  have hσ' : 0 < sigAt d.pd (d.j - 1) := hst.boxFacts.scales.sig _ (by omega)
  have hσ'' : 0 ≤ d.S.sigma (d.j + 1 - 2) := S_sigma_nonneg d hst (by omega)
  have hL : 0 ≤ logGain d.P d.N1 d.k (d.j + 1) :=
    (SchedS5.L_pos (sched_S5_rec d hst) (by omega) le_rfl).le
  have hge := ScheduleAux.stageRate_ge d.P (d.j + 1) (by omega) (logGain d.P d.N1 d.k (d.j + 1))
    (d.S.sigma (d.j + 1 - 2)) (d.S.sigma (d.j + 1 - 1)) hL hσ''
    (by rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
         Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]; exact hσ')
  have hs_eq : stageTilt d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j + 1 - 2))
      (d.S.sigma (d.j + 1 - 1)) = tiltScaleAt d.pd d.j := by
    rw [← Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]; rfl
  rw [hs_eq, L_sigma_eq d hst] at hge
  have hs : tiltScaleAt d.pd d.j ≤ d.epsS := tiltScale_le_eps d hst
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt _ le_rfl).le
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hεs := hst.hεs
  have hsq : tiltScaleAt d.pd d.j ^ 2 / 6 ≤ d.epsS := by nlinarith
  refine le_trans ?_ (le_of_eq_of_le rfl hge)
  have hprod : 0 ≤ tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1) := by positivity
  nlinarith

/-- In standing, for `j ≥ 2`, `σ_{j-2} s_{j-1} ≤ εs σ_{j-1} s_j`. -/
theorem mixed_step (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    sigAt d.pd (d.j - 2) * tiltScaleAt d.pd (d.j - 1) ≤
      d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
  have h := (sched_S14_rec d hst).2.1 d.j hj le_rfl
  have e1 : d.S.sigma (d.j - 1) = sigAt d.pd (d.j - 2) := by
    rw [show d.j - 1 = (d.j - 2) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  have e2 : d.S.sTilt d.P d.N1 d.k d.j = tiltScaleAt d.pd (d.j - 1) := by
    rw [show d.j = (d.j - 1) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq,
        show d.j - 1 + 1 - 1 = d.j - 1 by omega]
  have e3 : d.S.sigma d.j = sigAt d.pd (d.j - 1) := by
    rw [show d.j = (d.j - 1) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq,
        show d.j - 1 + 1 - 1 = d.j - 1 by omega]
  rw [e1, e2, e3, Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq] at h
  exact h

/-- In standing the drift of `rho` of the previous layer over the steer is within budget:
`rhoRatePrev · steerLen / Γ ≤ K.rhoRateS εs`. -/
private theorem coreBudget_rho_of_standing (d : LeafData) (hst : GenStanding d) :
    rhoRatePrev d.cS d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam) ≤
      d.K.rhoRateS * d.epsS := by
  have hεs := hst.hεs
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hz : rhoRatePrev d.cS d.pd d.j = 0 := by
      have h := rhoRatePrev_le d hst
      unfold rhoRatePrev
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right (by rw [Fin.lt_def]; simp [prevIdx]; omega)]
    rw [hz, zero_mul, hst.hKeq]
    change 0 ≤ d.L.kRhoRate * d.W.CT * d.epsS
    have h1 := hst.hL.kRhoRate_pos
    have h2 : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
    positivity
  · have hSL := steerLen_bounds d hst
    exact coreBudget_rho hst.hW hst.hL hst.hDom hεs
        (Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst) hst.hKeq
      (by have h := rhoRatePrev_le d hst; linarith [h]) (mixed_step d hst hj2) (Gam_ge' d hst)
      (hst.boxFacts.scales.sig _ (by omega)) (hst.boxFacts.scales.tilt _ le_rfl) hSL.2 hSL.1

/-- In standing the drift of `rho` carried from the blend plus the steer drift is at most the
carried tolerance `rhoDriftPrevR` of the steer boxes. -/
theorem carry_rho_of_standing (d : LeafData) (hst : GenStanding d) :
    d.cB.carried.rhoDriftPrevR + rhoRatePrev d.cS d.pd d.j *
        ((setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam) ≤
      d.cS.carried.rhoDriftPrevR := by
  have h1 := hst.boxFacts.carry.rhoDriftPrev
  have h2 := coreBudget_rho_of_standing d hst
  exact le_trans (by unfold setupAt; linarith) h1

/-- In standing `A0 ≤ εs σ_{j-1}^2 s_j`. -/
private theorem A0_le' (d : LeafData) (hst : GenStanding d) :
    d.P.A0 ≤ d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have h := (sched_S14_rec d hst).2.2.2.1 (d.j + 1) (by omega) le_rfl
  rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq,
      Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq] at h
  exact h

/-- In standing `8 CWall ≤ K.aRateS`. -/
private theorem eight_CWall_le_aRateS (d : LeafData) (hst : GenStanding d) :
    8 * d.W.CWall ≤ d.K.aRateS := by
  rw [hst.hKeq]
  change 8 * d.W.CWall ≤ d.L.kARate * d.W.CT
  have h1 := hst.hDom.kARate_dom
  have h2 := hst.hDom.kLogPRate_dom
  have h3 := hst.hDom.kCalG_dom
  have h4 := hst.hL.kRhoRate_pos
  have h5 := hst.hW.Cvth_gt
  have hCS := hst.hW.CS_gt
  have hCT : 2 ≤ d.W.CT := by unfold StageWindows.CT; linarith
  have hCWall : 0 ≤ d.W.CWall := by
    have h := omPrevMax_ofLetters d hst
    have : 0 ≤ omPrevMax d.cS := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  have hmax : 2 * d.W.CWall ≤ max (2 * d.W.CW) (max (2 * d.W.CWall) (d.W.vbar + 3 / 2)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hLogP : 2 * d.W.CWall ≤ d.L.kLogPRate := by nlinarith
  nlinarith

/-- In standing, with `aPrevTolA ≤ 1/2`, the drifts of `rho` and of `log Pamp` of the previous layer
over the steer are within budget: `(rhoRatePrev + logPRatePrev) steerLen / Γ ≤ K.aRateS εs`. -/
private theorem coreBudget_A_of_standing (d : LeafData) (hst : GenStanding d)
    (ha : d.cS.carried.aPrevTolA ≤ 1 / 2) :
    (rhoRatePrev d.cS d.pd d.j + logPRatePrev d.cS d.pd d.j (Readout.stageSetup d.pd d.j).P.A0) *
        ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam) ≤
      d.K.aRateS * d.epsS := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hSL := steerLen_bounds d hst
  have hσ' : 0 < sigAt d.pd (d.j - 1) := hst.boxFacts.scales.sig _ (by omega)
  have hs : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt _ le_rfl
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hz : rhoRatePrev d.cS d.pd d.j = 0 := by
      unfold rhoRatePrev
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right (by rw [Fin.lt_def]; simp [prevIdx]; omega)]
    have hsum0 : ∑ k : Fin (d.j + 1), (if k < prevIdx d.j then
        (1 + |d.cS.carried.aOldTolA|) * sigAt d.pd k ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by rw [Fin.lt_def]; simp [prevIdx]; omega)]
    have hA0 : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    have hA0pos : 0 ≤ d.P.A0 := by linarith [hst.hP.one_le_A0]
    have hom := omPrevMax_ofLetters d hst
    have hCWall : 0 ≤ d.W.CWall := by
      have : 0 ≤ omPrevMax d.cS := le_trans (abs_nonneg _) (le_max_left _ _)
      linarith
    have hA0le := A0_le' d hst
    have h1a : 0 < 1 - d.cS.carried.aPrevTolA := by linarith
    have hrate : logPRatePrev d.cS d.pd d.j (Readout.stageSetup d.pd d.j).P.A0 ≤
        2 * d.W.CWall * d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) /
          (1 - d.cS.carried.aPrevTolA) := by
      unfold logPRatePrev
      rw [hsum0, add_zero, hA0, abs_of_nonneg hA0pos, hom, abs_of_pos hσ',
        div_le_div_iff₀ (by positivity) h1a]
      have := mul_le_mul_of_nonneg_left hA0le
        (mul_nonneg (mul_nonneg (by norm_num) hCWall) hσ'.le : 0 ≤
          2 * d.W.CWall * sigAt d.pd (d.j - 1))
      nlinarith
    have hdur :=
      coreBudget_duration_le hεs hε4
          (by positivity : 0 < sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j)
      hSL.2 hSL.1 (Gam_ge' d hst)
    have hK := eight_CWall_le_aRateS d hst
    rw [hz, zero_add]
    have hlp0 : 0 ≤ logPRatePrev d.cS d.pd d.j (Readout.stageSetup d.pd d.j).P.A0 := by
      unfold logPRatePrev
      rw [hsum0, add_zero, hA0, abs_of_nonneg hA0pos, hom, abs_of_pos hσ']
      exact div_nonneg (mul_nonneg hA0pos (mul_nonneg (mul_nonneg (by norm_num) hCWall) hσ'.le))
        (mul_nonneg h1a.le (sq_nonneg _))
    have hdur0 : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen /
        (Readout.stageSetup d.pd d.j).inp.Gam :=
      div_nonneg hSL.1 (le_trans
        (mul_nonneg (by linarith) (mul_nonneg hσ'.le hs.le)) (Gam_ge' d hst))
    calc logPRatePrev d.cS d.pd d.j (Readout.stageSetup d.pd d.j).P.A0 *
          ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam)
        ≤ (2 * d.W.CWall * d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) /
            (1 - d.cS.carried.aPrevTolA)) *
          ((1 + d.epsS) / ((1 - d.epsS) * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j))) :=
          mul_le_mul hrate hdur hdur0 (le_trans hlp0 hrate)
      _ = 2 * d.W.CWall * d.epsS *
          ((1 + d.epsS) / ((1 - d.epsS) * (1 - d.cS.carried.aPrevTolA))) := by
          field_simp
      _ ≤ 2 * d.W.CWall * d.epsS * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hCWall) hεs.le)
          rw [div_le_iff₀ (mul_pos (by linarith) h1a)]
          nlinarith
      _ ≤ d.K.aRateS * d.epsS := by nlinarith
  · exact coreBudget_A hst.hW hst.hL hst.hDom hst.hPW hst.hP hε4 hst.hKeq
      (by have h := rhoRatePrev_le d hst; linarith [h]) (logPRatePrev_le d hst hj2) ha
      (mixed_step d hst hj2)
      (by rw [mul_comm (sigAt d.pd (d.j - 2)), ← tilt_clock_eq d hst hj2])
      (one_le_eps_Lam d hst) (tiltScale_le_eps d hst) (Gam_ge' d hst) hσ'
      (hst.boxFacts.scales.sig _ (by omega)).le hs hSL.2 hSL.1

/-- In standing the amplitude tolerance carried from the blend, grown or shrunk by `e^{±D}` with `D`
the drift of `rho + log Pamp` over the steer, stays within the carried tolerance `aPrevTolR` of the
steer boxes on both sides. -/
theorem carry_a_of_standing (d : LeafData) (hst : GenStanding d)
    (ha : d.cS.carried.aPrevTolA ≤ 1 / 2) (htolR : 0 ≤ 1 + d.cB.carried.aPrevTolR) :
    (1 + d.cB.carried.aPrevTolR) *
          Real.exp ((rhoRatePrev d.cS d.pd d.j +
              logPRatePrev d.cS d.pd d.j (setupAt d.pd d.j).P.A0) *
            ((setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam)) ≤
        1 + d.cS.carried.aPrevTolR ∧
      1 - d.cS.carried.aPrevTolR ≤ (1 - d.cB.carried.aPrevTolR) *
        Real.exp (-((rhoRatePrev d.cS d.pd d.j +
            logPRatePrev d.cS d.pd d.j (setupAt d.pd d.j).P.A0) *
          ((setupAt d.pd d.j).inp.steerLen / (setupAt d.pd d.j).inp.Gam))) := by
  have hD := coreBudget_A_of_standing d hst ha
  have hhi := hst.boxFacts.carry.aPrev_hi
  have hlo := hst.boxFacts.carry.aPrev_lo
  have h1 : 0 ≤ 1 - d.cB.carried.aPrevTolR := by linarith [hst.boxFacts.strictB.aPrevTolR_le_one]
  unfold setupAt
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hD) htolR) hhi
  · exact le_trans hlo (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h1)

end SteerCoreBudgets
end StageAux
end Skeleton
end AffineCore
