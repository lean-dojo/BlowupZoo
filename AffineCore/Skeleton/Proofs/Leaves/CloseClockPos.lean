/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.CloseClockPos
import AffineCore.Skeleton.Framework.StageAux.ClockHiStanding
import AffineCore.Skeleton.Framework.StageAux.LandedProduct
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Positivity of the next clock

We prove `CloseClockPosStatement`, the close leaf that gives `Step.ClockPos`: after a generic stage
has run, the gradient scale `σ` of the new layer is positive and `σ^2` lies between `c_Σ` and `C_Σ`
times `N^β`.
-/

public section

open Set
open AffineCore.StageAnalysis

namespace AffineCore.Leaves

/-- At every generic stage in standing, under the close statements, with the facts of Lemma S up to
the start `tIn (j + 1)` of the stage and the stage conclusions, the clock `σ_{j+1}` is positive and
`σ_{j+1}^2` lies in its `N^β` window. -/
theorem CloseClockPosStatement.proof : CloseClockPosStatement := by
  intro d hst hS _ hC
  have hj := hst.one_le
  have hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA := by
    rw [← mul_assoc]; exact hst.hDom.kEpsA_dom2
  have hmodel : SteerReductionModelStatement := hS.model
  have hfloor := Skeleton.StageAux.LandedProduct.product_landed_floor d hst hC hS hmodel
  have hceil := Skeleton.StageAux.LandedProduct.product_landed_ceiling d hst hC hS hmodel
  have hcS := hst.hcSeq
  have htO : d.cS.carried.aOldTolR ≤ 1 := by
    rw [hcS]; change d.eps ≤ 1
    linarith [hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hlen : 0 < d.cS.conf.lenLo := by rw [hcS]; change (0 : ℝ) < 1 / 2; norm_num
  have hpsi : d.cS.conf.psiMax ≤ Real.pi / 2 := by
    rw [hcS]; change (1 : ℝ) ≤ Real.pi / 2
    linarith [Real.pi_gt_three]
  have htP := Skeleton.StageAux.ClockHiStanding.aPrevTolR_le_one d hst hLad
  have hlow := Skeleton.StageAux.CloseClockPos.top_amp_le_sigma_sq_of_standing d hst hC
      htP htO hlen hpsi
  have hup := Skeleton.StageAux.ClockHiStanding.top_plus_old_le_CSig_of d hst hLad le_rfl
  have htgt := Skeleton.StageAux.GrowthPlanting.nlay_mul_target_eq hst
  have hN : 0 < N d.P d.N1 (d.j + 1) :=
    lt_trans zero_lt_one (Skeleton.StageAux.GrowthPlanting.one_lt_N_of_standing hst
      (d.j + 1) (by omega))
  have hNβ : 0 < N d.P d.N1 (d.j + 1) ^ beta := Real.rpow_pos_of_pos hN _
  have hNt : N d.P d.N1 (d.j + 1) * (Protocol.Readout.stageSetup d.pd d.j).inp.target =
      N d.P d.N1 (d.j + 1) ^ beta := by
    cas
  have h2 : d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta ≤ d.S.sigma (d.j + 1) ^ 2 := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hfloor hN.le) hlow)
    calc d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta
        ≤ (1 - d.L.kAmpLand * d.epsS) * Real.exp (1 + I0) * N d.P d.N1 (d.j + 1) ^ beta :=
          mul_le_mul_of_nonneg_right hst.hsmall.clock_window.1 hNβ.le
      _ = N d.P d.N1 (d.j + 1) * ((1 - d.L.kAmpLand * d.epsS) * Real.exp (1 + I0) *
            (Protocol.Readout.stageSetup d.pd d.j).inp.target) := by rw [← hNt]; ring
  have hM : N d.P d.N1 (d.j + 1) *
      (Readings.Pamp ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) *
        ‖Readings.zeta (Protocol.Readout.stageSetup d.pd d.j).P
          ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
            ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
          (Fin.last d.j)‖) ≤
      (3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS) *
        (N d.P d.N1 (d.j + 1) * (Protocol.Readout.stageSetup d.pd d.j).inp.target) := by
    have := mul_le_mul_of_nonneg_left hceil hN.le
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : d.S.sigma (d.j + 1) ^ 2 ≤ d.W.CSig * N d.P d.N1 (d.j + 1) ^ beta :=
    (Skeleton.StageAux.CloseClockPos.sigma_sq_le_of_top_product d hst hC hM).trans hup
  have hσ0 : 0 ≤ d.S.sigma (d.j + 1) := by
    change 0 ≤ (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1)
    rw [Skeleton.StageAux.Bridge.readout_sigma_succ]
    exact Real.sqrt_nonneg _
  have hq : 0 < d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta := mul_pos (Real.exp_pos _) hNβ
  refine ⟨?_, h2, h3⟩
  rcases eq_or_lt_of_le hσ0 with h | h
  · rw [← h] at h2
    linarith
  · exact h

end AffineCore.Leaves
