/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.PlantingSlope
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
import AffineCore.Skeleton.Framework.StageAux.OldAmps
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# The planted state from the induction hypothesis

At the planting time of stage `j + 1` the induction hypothesis `HypH` holds, and `PreStanding d`
packages it with the letter ranges, the schedule facts and adequate growth constants. From it
follow the inputs of the stage (seed, target, frequency, horizon), positive tilts and clock sizes,
and the schedule items (`schedItems_of_standing`). The old layers' gradients are small against the
new one (`sum_sigma_sq_le`, `oldMassBox_le`, `massA_le`, `oldLayers_lacunary`) and the old
amplitudes at planting are bounded (`OldAmpsAtPlanting`). The coefficient `acoef` of the new layer
at planting lies between explicit bounds (`acoef_top_x0_ge`, `acoef_top_x0_le`), the planted slope
`u*₀` is positive (`ustar0_pos_of_pre`), and the log gap is bounded through the rate
(`gap_of_rate`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthPlanting

open Protocol Leaves BoxesGrowth GrowthAdequate

/-- Standing assumptions at the planting of stage `j + 1 ≥ 2`: valid windows, an admissible design,
`N1 > 1`, `εs > 0` with `SmallEnough`, constants chosen from the letters, `HypH` at stage `j + 1`,
the schedule facts and adequate growth constants. -/
structure PreStanding (d : LeafData) : Prop where
  /-- At least one earlier stage is available at planting. -/
  one_le : 1 ≤ d.j
  /-- The fixed numerical windows satisfy their validity conditions. -/
  hW : d.W.Valid
  /-- The design parameters satisfy their admissibility conditions. -/
  hP : d.P.Admissible
  /-- The first frequency is strictly greater than one. -/
  hN1 : 1 < d.N1
  /-- The stage error size is positive. -/
  hεs : 0 < d.epsS
  /-- The design and stage letters meet the full smallness conditions. -/
  hsmall : StageAnalysis.SmallEnough d.W d.L d.P d.eps d.epsS
  /-- The hypothesis constants are the ones obtained from the stage letters. -/
  hCdef : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS
  /-- The induction hypothesis holds for the layers through the planted stage. -/
  hH : StageAnalysis.HypH d.C d.P d.N1 d.k d.S (d.j + 1)
  /-- The clock sequence satisfies the schedule estimates. -/
  hschedF : ScheduleFacts d.W d.P d.epsS d.N1 d.k d.S.sigma
  /-- The current readout satisfies the stagewise schedule facts. -/
  sched : SchedFacts d.P d.N1 d.k d.S d.j
  /-- The supplied growth constants satisfy the required adequacy conditions. -/
  hcG : GrowthAdequate.Adequate d.cG d.W d.C

/-- Leaf data in standing is in planting standing. -/
theorem PreStanding.of {d : LeafData} (hst : GenStanding d) : PreStanding d :=
  ⟨hst.one_le, hst.hW, hst.hP, hst.hN1, hst.hεs, hst.hsmall, hst.hCdef, hst.hH,
    hst.hschedF, hst.sched, hst.hcG⟩

/-- The planting sub-standing contains the planting standing. -/
theorem SubStanding.pre {d : LeafData} (hst : SubStanding d) : PreStanding d :=
  ⟨hst.one_le, hst.hW, hst.hP, hst.hN1, hst.hεs, hst.hsmall, hst.hCdef, hst.hH,
    hst.hschedF, hst.sched, hst.hcG⟩

/-- Under the planting standing the log gain of every stage is positive. -/
theorem logGain_pos {d : LeafData} (hst : PreStanding d) (m : ℕ) (hm : 1 ≤ m) :
    0 < logGain d.P d.N1 d.k m := by
  have h0 : 1 ≤ d.P.N0 := ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0
  have hlogm : 0 < Real.log (N d.P d.N1 m) :=
    lt_of_lt_of_le (Real.log_pos hst.hN1) (ScheduleAux.log_N1_le_log_N d.P d.N1 h0 hst.hN1.le m hm)
  unfold logGain
  have : 0 < (d.k m : ℝ) + 5 + beta := by unfold beta; positivity
  exact mul_pos this hlogm

/-- Under the planting standing the tilts of the stages up to `j + 1` are positive. -/
theorem sTilt_pos {d : LeafData} (hst : PreStanding d) (i : ℕ) (hi : i ≤ d.j) :
    0 < d.S.sTilt d.P d.N1 d.k (i + 1) := by
  unfold SkeletonReadout.sTilt stageTilt
  split_ifs with h
  · exact hst.hP.sStar_pos
  · have hL := logGain_pos hst (i + 1) (by omega)
    have hσ1 : 0 < d.S.sigma (i + 1 - 2) := hst.hH.sigma_pos _ (by omega)
    have hσ2 : 0 < d.S.sigma (i + 1 - 1) := hst.hH.sigma_pos _ (by omega)
    exact div_pos (mul_pos hL hσ1) hσ2

/-- Under the planting standing the frozen tilts are positive. -/
theorem frozen_s_pos {d : LeafData} (hst : PreStanding d) (i : Fin (d.j + 1)) :
    0 < (Frozen.ofStage d.cG.cap d.pd d.j).s i := by
  change 0 < Readout.tiltS d.pd i.val
  unfold Readout.tiltS LeafData.pd
  rw [← ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i.val]
  exact sTilt_pos hst i.val (by omega)

/-- Under the planting standing the frozen clock sizes of the earlier stages are positive. -/
theorem frozen_sig_pos {d : LeafData} (hst : PreStanding d) :
    ∀ i : Fin (d.j + 1), i.val + 1 ≤ d.j → 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig i :=
      fun i hi ↦ by
  change 0 < Readout.sigma d.pd i.val
  unfold LeafData.pd
  rw [← Bridge.readout_sigma_succ d.W d.P d.N1 d.k i.val]
  exact hst.hH.sigma_pos _ (by omega)

/-- The seed of stage `j` is `thetaSeed` of readout stage `j + 1`. -/
theorem inputs_seed_eq (d : LeafData) :
    (Readout.inputs d.pd d.j).seed = thetaSeed d.P d.N1 d.k (d.j + 1) := by rfl

/-- The target of stage `j` is `N^{β - 1}`. -/
theorem inputs_target_eq (d : LeafData) :
    (Readout.inputs d.pd d.j).target = N d.P d.N1 (d.j + 1) ^ (beta - 1) := by rfl

/-- The frequency of stage `j` is `N (j + 1)`. -/
theorem inputs_Nlay_eq (d : LeafData) :
    (Readout.inputs d.pd d.j).Nlay = N d.P d.N1 (d.j + 1) :=
  ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j

/-- Under the planting standing the horizon of stage `j` is `CS / σ_{j-1}`. -/
theorem inputs_horizon_eq {d : LeafData} (hst : PreStanding d) :
    (Readout.inputs d.pd d.j).horizon = d.W.CS / d.S.sigma (d.j - 1) := by
  have hj := hst.one_le
  unfold LeafData.pd
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change (if d.j + 1 ≤ 1 then
      _ else d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
  rw [ite_eq_right (by omega)]
  rfl

/-- Under the planting standing every frequency `N m` with `m ≥ 1` exceeds one. -/
theorem one_lt_N_of_pre {d : LeafData} (hst : PreStanding d) (m : ℕ) (hm : 1 ≤ m) :
    1 < N d.P d.N1 m := by
  have h0 : 1 ≤ d.P.N0 := ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0
  have hlog : 0 < Real.log (N d.P d.N1 m) :=
    lt_of_lt_of_le (Real.log_pos hst.hN1) (ScheduleAux.log_N1_le_log_N d.P d.N1 h0 hst.hN1.le m hm)
  have hpos : 0 < N d.P d.N1 m :=
    lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N d.P d.N1 h0 hst.hN1.le m)
  exact (Real.log_pos_iff hpos.le).1 hlog

/-- Under the planting standing `N target = N^β` for stage `j`. -/
theorem nlay_mul_target_eq_of_pre {d : LeafData} (hst : PreStanding d) :
    (Readout.inputs d.pd d.j).Nlay * (Readout.inputs d.pd d.j).target =
      N d.P d.N1 (d.j + 1) ^ beta := by
  rw [inputs_Nlay_eq, inputs_target_eq]
  have hN : 0 < N d.P d.N1 (d.j + 1) :=
    lt_trans zero_lt_one (one_lt_N_of_pre hst (d.j + 1) (by omega))
  rw [← Real.rpow_one_add' hN.le (by unfold beta; norm_num), add_sub_cancel]

/-- For leaf data in standing every frequency exceeds one. -/
theorem one_lt_N_of_standing {d : LeafData} (hst : GenStanding d) (m : ℕ) (hm : 1 ≤ m) :
    1 < N d.P d.N1 m :=
  one_lt_N_of_pre (PreStanding.of hst) m hm

/-- For leaf data in standing `N target = N^β`. -/
theorem nlay_mul_target_eq {d : LeafData} (hst : GenStanding d) :
    (Readout.inputs d.pd d.j).Nlay * (Readout.inputs d.pd d.j).target =
      N d.P d.N1 (d.j + 1) ^ beta :=
  nlay_mul_target_eq_of_pre (PreStanding.of hst)

/-- Under the planting standing the frequency of the new layer is positive. -/
theorem nlay_pos {d : LeafData} (hst : PreStanding d) :
    0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have key : ∀ j (_ : j = n + 1), 0 < (Readout.stageSetup d.pd j).P.Nlay (Fin.last j) := by
    intro j hj
    subst hj
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd
    rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst (n + 2) (by omega))
  exact key d.j hn

/-- Under the planting standing the seed is negative. -/
theorem seed_neg {d : LeafData} (hst : PreStanding d) :
    (Readout.stageSetup d.pd d.j).inp.seed < 0 := by
  change (Readout.inputs d.pd d.j).seed < 0
  rw [inputs_seed_eq]
  unfold thetaSeed
  have hN := one_lt_N_of_pre hst (d.j + 1) (by omega)
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (by linarith) _)

/-- Under the planting standing the seed amplitude is below the target. -/
theorem seed_lt_target_of_standing {d : LeafData} (hst : PreStanding d) :
    -(Readout.stageSetup d.pd d.j).inp.seed < (Readout.stageSetup d.pd d.j).inp.target := by
  change -(Readout.inputs d.pd d.j).seed < (Readout.inputs d.pd d.j).target
  rw [inputs_seed_eq, inputs_target_eq]
  unfold thetaSeed
  rw [neg_neg]
  have hN := one_lt_N_of_pre hst (d.j + 1) (by omega)
  apply Real.rpow_lt_rpow_of_exponent_lt hN
  have : (0 : ℝ) ≤ d.k (d.j + 1) := Nat.cast_nonneg _
  unfold seedSlack beta
  linarith

/-- Under the planting standing the recovered previous tilt edge `phiPrevR ϖ` is at most the lower
relative tilt edge `vthTopLoR s`. -/
theorem tilt_letters {d : LeafData} (hst : PreStanding d) :
    d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      d.cG.box.vthTopLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
  rw [hst.hcG.phiPrevR_zero, zero_mul]
  exact mul_nonneg hst.hcG.vthTopLoR_nonneg (frozen_s_pos hst _).le

/-- Under the planting standing the seed lies below the amplitude cap of the new layer. -/
theorem thetaTop {d : LeafData} (hst : PreStanding d) (hcoef : 0 ≤ d.cG.cap.ThetaTopCoef) :
    |(Readout.inputs d.pd d.j).seed| ≤
        (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) := by
  change |(Readout.inputs d.pd d.j).seed| ≤ (if (Fin.last d.j).val = d.j then
      |(Readout.inputs d.pd d.j).seed| *
        Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
          (Readout.inputs d.pd d.j).horizon)
      else d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j))
  rw [ite_eq_left (Fin.val_last d.j)]
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Gam_succ]; exact hst.sched.Gam_pos
  have hh : 0 < (Readout.inputs d.pd d.j).horizon := by
    rw [inputs_horizon_eq hst]
    exact div_pos (lt_trans zero_lt_one hst.hW.CS_gt)
        (hst.hH.sigma_pos _ (by have := hst.one_le; omega))
  have : 1 ≤ Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
      (Readout.inputs d.pd d.j).horizon) :=
    Real.one_le_exp (by positivity)
  nlinarith [abs_nonneg (Readout.inputs d.pd d.j).seed]

/-- Under the planting standing the growth time bound `taMaxG` is nonnegative. -/
theorem taMax_nonneg {d : LeafData} (hst : PreStanding d) : 0 ≤ taMaxG d.cG d.pd d.j := by
  unfold taMaxG
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Gam_succ]; exact hst.sched.Gam_pos
  have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Lam_succ]; exact hst.sched.Lam_pos
  have hτ := hst.hcG.taMaxCoef_pos
  positivity

/-- Under the planting standing the clock law holds at stage `j`. -/
theorem clockLaw_of_standing {d : LeafData} (hst : PreStanding d) :
    SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
  refine ⟨Bridge.readout_sigma_zero d.W d.P d.N1 d.k, fun i hi1 hij ↦ ?_⟩
  have hc := hst.hH.clock_all i hi1 (by omega)
  rw [hst.hCdef] at hc
  exact ⟨hst.hH.sigma_pos i (by omega), hc.1, hc.2⟩

/-- Under the pre-standing hypotheses every tilt from stage two up to `j + 1` lies in `(0, epsS]`.
-/
theorem sTilt_pos_le_of_pre {d : LeafData} (hst : PreStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) : 0 < d.S.sTilt d.P d.N1 d.k m ∧ d.S.sTilt d.P d.N1 d.k m ≤ d.epsS := by
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  have h := (hall.2.2.1.1 m h2 hm)
  refine ⟨?_, ?_⟩
  · unfold SkeletonReadout.sTilt; simpa [tiltAlong] using h.1
  · unfold SkeletonReadout.sTilt; simpa [tiltAlong] using h.2.1

/-- At every old stage the clock term plus the tilted amplitude rate is at most the old
amplitude ceiling, once that ceiling is `kAmpHold * epsS`. -/
theorem oldAmps_lines_of_pre {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hA : d.cG.box.aOldR = d.L.kAmpHold * d.epsS) :
    ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j →
      d.L.kClock * d.epsS + d.L.kARate *
        (if i = 1 then d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)
          else d.S.sTilt d.P d.N1 d.k i) * (2 * d.W.CS) ≤ d.cG.box.aOldR := by
  intro i hi hij
  have hεs := hst.hεs
  have hkA := hL.kARate_pos
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hdom := hDom.kAmpHold_dom2
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  rw [hA]
  suffices hX : (if i = 1 then d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)
      else d.S.sTilt d.P d.N1 d.k i) ≤ d.epsS by
    have h0 : 0 ≤ (if i = 1 then d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)
        else d.S.sTilt d.P d.N1 d.k i) := by
      split_ifs with h1
      · have hs1 : d.S.sTilt d.P d.N1 d.k 1 = d.P.sStar := by rfl
        rw [hs1]
        have := hst.hP.sStar_pos
        have := hst.hH.sigma_pos 0 (by omega); have := hst.hH.sigma_pos 1 (by omega)
        positivity
      · exact (sTilt_pos_le_of_pre hst (m := i) (by omega) (by omega)).1.le
    rw [hCT] at hdom
    set X := (if i = 1 then d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)
      else d.S.sTilt d.P d.N1 d.k i)
    have h2CS : 0 ≤ d.L.kARate * (2 * d.W.CS) := by positivity
    have h1' : d.L.kARate * X * (2 * d.W.CS) ≤ d.L.kARate * (2 * d.W.CS) * d.epsS := by nlinarith
    have h2' : (d.L.kClock + d.L.kARate * (2 * d.W.CS)) * d.epsS ≤ d.L.kAmpHold * d.epsS :=
      mul_le_mul_of_nonneg_right hdom hεs.le
    linarith
  split_ifs with h1
  · have hs1 : d.S.sTilt d.P d.N1 d.k 1 = d.P.sStar := by rfl
    have hσ0 : 0 < d.S.sigma 0 := hst.hH.sigma_pos 0 (by omega)
    have hσ1 : 0 < d.S.sigma 1 := hst.hH.sigma_pos 1 (by omega)
    have hsep := (hst.hH.clock_sep 1 le_rfl (by omega)).1
    rw [hst.hCdef] at hsep
    change d.S.sigma (1 - 1) ≤ d.epsS * d.S.sigma 1 at hsep
    rw [Nat.sub_self] at hsep
    rw [hs1]
    have hq : d.S.sigma 0 / d.S.sigma 1 ≤ d.epsS := (div_le_iff₀ hσ1).2 hsep
    have hs : d.P.sStar ≤ 1 := hst.hP.sStar_lt_one.le
    calc d.P.sStar * (d.S.sigma 0 / d.S.sigma 1) ≤ 1 * d.epsS :=
        mul_le_mul hs hq (by positivity) zero_le_one
      _ = d.epsS := one_mul _
  · exact (sTilt_pos_le_of_pre hst (m := i) (by omega) (by omega)).2

/-- Under the planting standing `Γ ≥ (1 - εs) logGain σ_{j-1}`. -/
theorem rate_window_of_standing {d : LeafData} (hst : PreStanding d) :
    (1 - d.epsS) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)) ≤
      d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  have h9 := hall.2.2.2.2.2.2.2.2.1
  have := (h9.1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.2.1
  have hG : d.S.Gam d.P d.N1 d.k (d.j + 1) =
      stageRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j - 1))
        (d.S.sigma d.j) := by
    rfl
  rw [hG]
  simpa [rateAlong] using this

/-- If the cap coefficient satisfies the fit inequality, the rate and growth time fit in
`CS (1 - ε) L`. -/
theorem fit_of_coef {d : LeafData} (hst : PreStanding d)
    (hcoef : d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 +
      1 / logGain d.P d.N1 d.k (d.j + 1) ≤
      d.W.CS * (1 - d.epsS) * logGain d.P d.N1 d.k (d.j + 1)) :
    ∃ ε : ℝ, ε < 1 ∧
      (1 - ε) * (logGain d.P d.N1 d.k (d.j + 1) *
        (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) ≤
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) ∧
      d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 + 1 / logGain d.P d.N1 d.k (d.j + 1) ≤
        d.W.CS * (1 - ε) * logGain d.P d.N1 d.k (d.j + 1) :=
  ⟨d.epsS, by linarith [hst.hsmall.epss_le_half], rate_window_of_standing hst, hcoef⟩

/-- The same fit with the stage length constant `lenStage`. -/
theorem stageLen_of_coef {d : LeafData} (hst : PreStanding d)
    (hcoef : d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 +
      1 / logGain d.P d.N1 d.k (d.j + 1) ≤
      d.C.lenStage * (1 - d.epsS) * logGain d.P d.N1 d.k (d.j + 1)) :
    ∃ ε : ℝ, ε < 1 ∧
      (1 - ε) * (logGain d.P d.N1 d.k (d.j + 1) *
        (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) ≤
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) ∧
      d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 + 1 / logGain d.P d.N1 d.k (d.j + 1) ≤
        d.C.lenStage * (1 - ε) * logGain d.P d.N1 d.k (d.j + 1) :=
  ⟨d.epsS, by linarith [hst.hsmall.epss_le_half], rate_window_of_standing hst, hcoef⟩

/-- If the cap coefficient satisfies the fit inequality, `tin + taMaxG ≤ thor`. -/
theorem taMax_fit_of_coef {d : LeafData} (hst : PreStanding d)
    (hcoef : d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 +
      1 / logGain d.P d.N1 d.k (d.j + 1) ≤
      d.W.CS * (1 - d.epsS) * logGain d.P d.N1 d.k (d.j + 1)) :
    (Readout.stageSetup d.pd d.j).tin + taMaxG d.cG d.pd d.j ≤
      (Readout.stageSetup d.pd d.j).thor := by
  have hfit := fit_taMaxG (W := d.W) (P := d.P) (N1 := d.N1)
      (k := d.k) hst.one_le d.cG hst.hcG.taMaxCoef_pos
    (by linarith [hst.hsmall.epss_le_half] : d.epsS < 1) hst.sched.logGain_pos hst.sched.Gam_pos
    (hst.hH.sigma_pos _ (by have := hst.one_le; omega)) (rate_window_of_standing hst) hcoef
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Gam_succ]; exact hst.sched.Gam_pos
  have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Lam_succ]; exact hst.sched.Lam_pos
  have hbl : 0 ≤ (Readout.stageSetup d.pd d.j).inp.blendLen /
      (Readout.stageSetup d.pd d.j).inp.Gam := by
    change 0 ≤ (Readout.inputs d.pd d.j).blendLen / (Readout.inputs d.pd d.j).Gam
    unfold LeafData.pd; rw [ReadoutDict.inputs_blendLen]; exact div_nonneg zero_le_one hΓ.le
  have hsl : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen /
      (Readout.stageSetup d.pd d.j).inp.Gam := by
    change 0 ≤ (Readout.inputs d.pd d.j).steerLen / (Readout.inputs d.pd d.j).Gam
    unfold LeafData.pd at *; rw [ReadoutDict.inputs_steerLen]; positivity
  have h2 : taMaxG d.cG d.pd d.j + (Readout.stageSetup d.pd d.j).inp.blendLen /
      (Readout.stageSetup d.pd d.j).inp.Gam +
      (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam ≤
      (Readout.stageSetup d.pd d.j).inp.horizon := hfit.2
  change (Readout.stageSetup d.pd d.j).tin + taMaxG d.cG d.pd d.j ≤
    (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon
  linarith

/-- Under the planting standing, the schedule items `SchedS1` to `sched_S14` at stage `j + 1`. -/
theorem schedItems_of_standing {d : LeafData} (hst : PreStanding d) :
    SchedS1 d.epsS d.S.sigma (d.j + 1) ∧
    SchedS9 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
      (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k)
        (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
    sched_S14 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
      (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k) (d.j + 1) := by
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  exact ⟨hall.1, hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The frozen clock size of layer `i` is the readout `σ (i + 1)`. -/
theorem frozen_sig_eq (d : LeafData) (i : Fin (d.j + 1)) :
    (Frozen.ofStage d.cG.cap d.pd d.j).sig i = d.S.sigma (i.val + 1) := by rfl

/-- The frozen tilt of the new layer is the readout tilt of stage `j + 1`. -/
theorem frozen_s_last_eq (d : LeafData) :
    (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
  change Readout.tiltS d.pd (Fin.last d.j).val =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
  rw [Fin.val_last, ReadoutDict.readout_sTilt_succ]
  rfl

/-- Under the planting standing `A0 ≤ εs σ_j² s_{j+1}`: the base gradient is small against the new
layer. -/
theorem A0_le_sigma_sq_tilt {d : LeafData} (hst : PreStanding d) :
    d.P.A0 ≤ d.epsS * (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  have h14 := (schedItems_of_standing hst).2.2
  have := h14.2.2.2.1 (d.j + 1) (by have := hst.one_le; omega) le_rfl
  unfold SkeletonReadout.sTilt
  simpa [tiltAlong, Nat.add_sub_cancel] using this

/-- Under the planting standing with `j ≥ 2`, `σ_{j-1}² ≤ (εs / logGain) σ_j² s_{j+1}`. -/
private theorem sigma_pred_sq_le {d : LeafData} (hst : PreStanding d) (hj : 2 ≤ d.j) :
    d.S.sigma (d.j - 1) ^ 2 ≤
      d.epsS / logGain d.P d.N1 d.k (d.j + 1) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  obtain ⟨h1, h9, -⟩ := schedItems_of_standing hst
  have hS9 := (h9.1 (d.j + 1) (by omega) le_rfl).1
  have hL := hst.sched.logGain_pos
  have hσ := hst.hH.sigma_pos d.j (by omega)
  have hS9' : d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j =
      logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1) := by cas
  have hsep' : d.S.sigma (d.j - 1) ≤ d.epsS * d.S.sigma d.j :=
    (h1.1 d.j (by omega) le_rfl).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  calc d.S.sigma (d.j - 1) ^ 2 * logGain d.P d.N1 d.k (d.j + 1)
      = d.S.sigma (d.j - 1) * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)) := by ring
    _ = d.S.sigma (d.j - 1) * (d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j) := by rw [hS9']
    _ ≤ (d.epsS * d.S.sigma d.j) * (d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j) :=
        mul_le_mul_of_nonneg_right hsep' (mul_nonneg hst.sched.sTilt_pos.le hσ.le)
    _ = d.epsS * (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by ring

/-- Under the planting standing `(1 - εs²) Σ_{p < j} σ_p² ≤ σ_{j-1}²`. -/
private theorem sum_sigma_sq_le {d : LeafData} (hst : PreStanding d) :
    (1 - d.epsS ^ 2) * (∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2) ≤ d.S.sigma (d.j - 1) ^ 2 := by
  have h1 := (schedItems_of_standing hst).1
  have := (h1.2.2.2.2.1 (d.j - 1) (by have := hst.one_le; omega)).2
  have hr : d.j - 1 + 1 = d.j := by have := hst.one_le; omega
  rw [hr] at this
  exact this

/-- With `a ≥ 0`, the sum of `a * σ (k + 1) ^ 2` over the stages `k + 2 ≤ j` is at most
`a * (epsS / ((1 - epsS ^ 2) * logGain (j + 1))) * (σ j ^ 2 * sTilt (j + 1))`. -/
theorem sum_ite_sigma_sq_le {d : LeafData} (hst : PreStanding d) {a : ℝ} (ha : 0 ≤ a) :
    (∑ k : Fin (d.j + 1), if k.val + 2 ≤ d.j then a * d.S.sigma (k.val + 1) ^ 2 else 0) ≤
      a * (d.epsS / ((1 - d.epsS ^ 2) * logGain d.P d.N1 d.k (d.j + 1))) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hL := hst.sched.logGain_pos
  have hσ := hst.hH.sigma_pos d.j (by omega)
  have hs := hst.sched.sTilt_pos
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  rcases Nat.lt_or_ge d.j 2 with hj | hj
  · have : (∑ k : Fin (d.j + 1), if k.val + 2 ≤
        d.j then a * d.S.sigma (k.val + 1) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]
    rw [this]
    exact mul_nonneg (mul_nonneg ha (div_nonneg hεs.le (mul_nonneg h1ε.le hL.le)))
        (mul_nonneg (sq_nonneg _) hs.le)
  · have hsum : (∑ k : Fin (d.j + 1), if k.val + 2 ≤
        d.j then a * d.S.sigma (k.val + 1) ^ 2 else 0) ≤
        a * ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_range (fun k ↦ if k + 2 ≤ d.j then a * d.S.sigma (k + 1) ^ 2 else 0),
        ← Finset.sum_filter]
      rw [← Finset.sum_image (g := fun k : ℕ ↦ k + 1) (f := fun p ↦ a * d.S.sigma p ^ 2)
        (fun a _ b _ h ↦ by simpa using h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
        obtain ⟨k, ⟨_, hk2⟩, rfl⟩ := hp
        simp only [Finset.mem_range]; omega
      · intro p _ _; exact mul_nonneg ha (sq_nonneg _)
    have hS1 := sum_sigma_sq_le hst
    have hpred := sigma_pred_sq_le hst hj
    have hsum' : ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 ≤
        d.S.sigma (d.j - 1) ^ 2 / (1 - d.epsS ^ 2) := by
      rw [le_div_iff₀ h1ε]; linarith
    calc (∑ k : Fin (d.j + 1), if k.val + 2 ≤ d.j then a * d.S.sigma (k.val + 1) ^ 2 else 0)
        ≤ a * ∑ p ∈ Finset.range d.j, d.S.sigma p ^ 2 := hsum
      _ ≤ a * (d.S.sigma (d.j - 1) ^ 2 / (1 - d.epsS ^ 2)) := mul_le_mul_of_nonneg_left hsum' ha
      _ ≤ a * ((d.epsS / logGain d.P d.N1 d.k (d.j + 1) *
            (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1))) / (1 - d.epsS ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpred h1ε.le) ha
      _ = _ := by grind

/-- Under the planting standing the old gradient mass of the growth boxes is at most
`(1 + aOldR) (εs / ((1 - εs²) logGain)) σ_j² s_{j+1}`. -/
private theorem oldMassBox_le {d : LeafData} (hst : PreStanding d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) :
    HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      (1 + d.cG.box.aOldR) * (d.epsS / ((1 - d.epsS ^ 2) * logGain d.P d.N1 d.k (d.j + 1))) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  unfold HitsFromBoxes.oldMass
  refine Eq.trans_le (Finset.sum_congr rfl fun k _ ↦ ?_) (sum_ite_sigma_sq_le hst haOld)
  split_ifs <;> simp [frozen_sig_eq]

/-- Under the planting standing `s_{j+1} ≤ εs` and `εs logGain ≥ 1`. -/
theorem sTilt_le_epsS {d : LeafData} (hst : PreStanding d) :
    d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ d.epsS ∧
    1 ≤ d.epsS * logGain d.P d.N1 d.k (d.j + 1) := by
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  have h3 := hall.2.2.1
  have h5 := hall.2.2.2.2.1
  have hs := (h3.1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.1
  have hL := (h5.1 (d.j + 1) (by omega) le_rfl).2.1
  refine ⟨?_, hL⟩
  unfold SkeletonReadout.sTilt
  simpa [tiltAlong] using hs

/-- Under the planting standing the floor numerator of `acoef` (previous gradient times the sine of
the smallest relative tilt minus `|A0|` and the old mass) is positive. -/
theorem floor_num_pos {d : LeafData} (hst : PreStanding d) (haOld : 0 ≤ 1 + d.cG.box.aOldR)
    (haPrev : d.cG.box.aPrevR ≤ 1) (hvth1 : d.cG.box.vthTopLoR ≤ 1)
    (hlet : d.epsS * (3 + 2 * d.cG.box.aOldR) <
      (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi)) :
    0 < (1 - d.cG.box.aPrevR) * (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) -
      |(Readout.stageSetup d.pd d.j).P.A0| -
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hv0 := hst.hcG.vthTopLoR_nonneg
  have hsig : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = d.S.sigma d.j := by
    rw [frozen_sig_eq]; congr 1; simp [prevIdx]; omega
  have hs := frozen_s_last_eq d
  have hA0 : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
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
  have hM := oldMassBox_le hst haOld
  have hcoefM : (1 + d.cG.box.aOldR) * (d.epsS / ((1 - d.epsS ^ 2) * L)) ≤
      (1 + d.cG.box.aOldR) * (2 * d.epsS) := by
    apply mul_le_mul_of_nonneg_left _ haOld
    rw [div_le_iff₀ (mul_pos h1ε hL)]
    nlinarith
  have hσs : 0 < σ ^ 2 * s := mul_pos (pow_pos hσ 2) hs0
  have hM' : HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      (1 + d.cG.box.aOldR) * (2 * d.epsS) * (σ ^ 2 * s) :=
    le_trans hM (mul_le_mul_of_nonneg_right hcoefM hσs.le)
  have hvs : d.cG.box.vthTopLoR * s ≤ Real.pi / 2 := by
    have : d.cG.box.vthTopLoR * s ≤ 1 * (1 / 2) :=
      mul_le_mul hvth1 (le_trans hsε hεh) hs0.le zero_le_one
    have := Real.pi_gt_three; linarith
  have hsin : 2 / Real.pi * (d.cG.box.vthTopLoR * s) ≤ Real.sin (d.cG.box.vthTopLoR * s) :=
    Real.mul_le_sin (mul_nonneg hv0 hs0.le) hvs
  have hmain : (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi) * (σ ^ 2 * s) ≤
      (1 - d.cG.box.aPrevR) * σ ^ 2 * Real.sin (d.cG.box.vthTopLoR * s) := by
    have h1a : 0 ≤ 1 - d.cG.box.aPrevR := by linarith
    calc (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi) * (σ ^ 2 * s)
        = (1 - d.cG.box.aPrevR) * σ ^ 2 * (2 / Real.pi * (d.cG.box.vthTopLoR * s)) := by ring
      _ ≤ (1 - d.cG.box.aPrevR) * σ ^ 2 * Real.sin (d.cG.box.vthTopLoR * s) :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg h1a (sq_nonneg _))
  have hgap : d.epsS * (σ ^ 2 * s) + (1 + d.cG.box.aOldR) * (2 * d.epsS) * (σ ^ 2 * s) <
      (1 - d.cG.box.aPrevR) * d.cG.box.vthTopLoR * (2 / Real.pi) * (σ ^ 2 * s) := by
    have := mul_lt_mul_of_pos_right hlet hσs
    linarith
  linarith

/-- At the planting of stage `j + 1` every old layer has gradient size at most
`(1 + aOldR) σ_i²`. -/
@[expose] def OldAmpsAtPlanting (d : LeafData) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j → d.S.Aamp d.P d.N1 i (d.S.tIn (d.j + 1)) ≤
    (1 + d.cG.box.aOldR) * d.S.sigma i ^ 2

/-- `OldAmpsAtPlanting` from the landing tolerance and the drift rate of the gradient ratio over the
elapsed time, when these fit in `aOldR`. -/
private theorem oldAmpsAtPlanting_of_C {d : LeafData} (hst : PreStanding d)
    (hlet : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j →
      d.C.aTolLand + d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) i *
        (2 * d.C.lenStage / d.S.sigma (i - 1)) ≤ d.cG.box.aOldR)
    (hkA : 0 ≤ d.L.kARate) : OldAmpsAtPlanting d := by
  intro i hi1 hij
  have hH := hst.hH
  have hsep : d.C.sigmaSep ≤ 1 / 2 := by rw [hst.hCdef]; exact hst.hsmall.epss_le_half
  have hlen : 0 ≤ d.C.lenStage := by rw [hst.hCdef]; exact (lt_trans zero_lt_one hst.hW.CS_gt).le
  have hσ0 : 0 ≤ d.S.sigma 0 := by
    change 0 ≤ (Protocol.readout d.W d.P d.N1 d.k).sigma 0
    rw [Bridge.readout_sigma_zero]; exact Real.sqrt_nonneg _
  have hrate : ∀ i, 1 ≤ i → i ≤ d.j + 1 - 2 →
      0 ≤ d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) i := by
    intro i hi1 hi2
    have hs : 0 ≤ d.S.sTilt d.P d.N1 d.k i := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (sTilt_pos hst i' (by omega)).le
    have hs1 : 0 ≤ d.S.sTilt d.P d.N1 d.k 1 := (sTilt_pos hst 0 (by omega)).le
    have hσ1 : 0 ≤ d.S.sigma 1 := (hH.sigma_pos 1 (by omega)).le
    have hσp : 0 ≤ d.S.sigma (i - 1) := by
      rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
      · rw [h0]; exact hσ0
      · exact (hH.sigma_pos _ (by omega)).le
    rw [hst.hCdef]
    change 0 ≤ (if i = 1 then d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1
      else d.L.kARate * d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1))
    split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg hkA hs1) (sq_nonneg _)) hσ1
    · exact mul_nonneg (mul_nonneg hkA hs) hσp
  have habs := OldAmps.oldAratio_at_planting hH hsep hlen hrate i hi1 (by omega)
  have hσ : 0 < d.S.sigma i := hH.sigma_pos i (by omega)
  have h1 := (abs_le.1 habs).2
  have h2 := hlet i hi1 hij
  have h3 : d.S.Aamp d.P d.N1 i (d.S.tIn (d.j + 1)) / d.S.sigma i ^ 2 ≤ 1 + d.cG.box.aOldR := by
    linarith
  rwa [div_le_iff₀ (pow_pos hσ 2)] at h3

/-- `OldAmpsAtPlanting` under the planting standing, from the letter inequality on the drift. -/
theorem oldAmpsAtPlanting_of_pre {d : LeafData} (hst : PreStanding d)
    (hlet : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d.j →
      d.L.kClock * d.epsS + d.L.kARate *
        (if i = 1 then d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)
        else d.S.sTilt d.P d.N1 d.k i) * (2 * d.W.CS) ≤ d.cG.box.aOldR)
    (hkA : 0 ≤ d.L.kARate) : OldAmpsAtPlanting d := by
  refine oldAmpsAtPlanting_of_C hst (fun i hi1 hij ↦ ?_) hkA
  have hH := hst.hH
  have hσ0 : 0 < d.S.sigma 0 := by
    change 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma 0
    rw [Bridge.readout_sigma_zero]
    exact Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)
  have hσ1 : 0 < d.S.sigma 1 := hH.sigma_pos 1 (by omega)
  have hσp : 0 < d.S.sigma (i - 1) := by
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | _
    · rw [h0]; exact hσ0
    · exact hH.sigma_pos _ (by omega)
  have h := hlet i hi1 hij
  rw [hst.hCdef]
  change d.L.kClock * d.epsS +
      (if i = 1 then d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1
      else d.L.kARate * d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) * (2 * d.W.CS /
        d.S.sigma (i - 1)) ≤ d.cG.box.aOldR
  by_cases hi : i = 1
  · subst hi
    rw [ite_eq_left rfl] at h ⊢
    have e : d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1 *
        (2 * d.W.CS / d.S.sigma (1 - 1)) =
        d.L.kARate * (d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 / d.S.sigma 1)) * (2 * d.W.CS) := by
      grind
    rw [e]; exact h
  · rw [ite_eq_right hi] at h ⊢
    have e : d.L.kARate * d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1) *
        (2 * d.W.CS / d.S.sigma (i - 1)) =
        d.L.kARate * d.S.sTilt d.P d.N1 d.k i * (2 * d.W.CS) := by field_simp
    rw [e]; exact h

/-- Under the planting standing the old gradient mass of the steer boxes is at most
`(1 + aOldTolA) (εs / ((1 - εs²) logGain)) σ_j² s_{j+1}`. -/
theorem oldMassS_le {d : LeafData} (hst : PreStanding d) (haOld : 0 ≤ 1 + d.cS.carried.aOldTolA) :
    SteerAcoefState.oldMassS d.cS d.pd d.j ≤
      (1 + d.cS.carried.aOldTolA) * (d.epsS / ((1 - d.epsS ^ 2) * logGain d.P d.N1 d.k (d.j + 1))) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  have hsig : ∀ k : Fin (d.j + 1), BoxesGeneric.sigAt d.pd k = d.S.sigma (k.val + 1) := fun k ↦ by
    rfl
  unfold SteerAcoefState.oldMassS
  simp_rw [hsig]
  exact sum_ite_sigma_sq_le hst haOld

/-- Under the planting standing `|A0|` and the old gradients sum to at most a factor of order `εs²`
times `cSig N^β`. -/
theorem oldLayers_lacunary {d : LeafData} (hst : PreStanding d) {tP tO : ℝ} (htP : 0 ≤ tP)
    (htO : 0 ≤ tO) :
    |(Readout.stageSetup d.pd d.j).P.A0| +
      ∑ i ∈ Finset.univ.erase (Fin.last d.j),
        (if i.val + 1 = d.j then (1 + tP) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2
          else (1 + tO) * BoxesGeneric.sigAt d.pd i ^ 2) ≤
      (1 + tP + tO + d.epsS ^ 2) * (d.epsS ^ 2 / (1 - d.epsS ^ 2)) *
        (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  have hS1 := hall.1
  have hS7 := hall.2.2.2.2.2.2.1
  have hsig : ∀ p : ℕ, BoxesGeneric.sigAt d.pd p = d.S.sigma (p + 1) := fun p ↦ by rfl
  have hA0 : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  set T := 1 + tP + tO with hT
  set Q := ∑ p ∈ Finset.range (d.j + 1), d.S.sigma p ^ 2 with hQ
  have hsum : ∑ i ∈ Finset.univ.erase (Fin.last d.j),
        (if i.val + 1 = d.j then (1 + tP) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2
          else (1 + tO) * BoxesGeneric.sigAt d.pd i ^ 2) ≤ T * Q := by
    have hterm : ∀ i ∈ Finset.univ.erase (Fin.last d.j),
        (if i.val + 1 = d.j then (1 + tP) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2
          else (1 + tO) * BoxesGeneric.sigAt d.pd i ^ 2) ≤ T * d.S.sigma (i.val + 1) ^ 2 := by
      intro i _
      split_ifs with h
      · have : d.j - 1 = i.val := by omega
        rw [this, hsig]; nlinarith [sq_nonneg (d.S.sigma (i.val + 1))]
      · rw [hsig]; nlinarith [sq_nonneg (d.S.sigma (i.val + 1))]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by rw [hT]; linarith)
    have hfull : ∑ i : Fin (d.j + 1), d.S.sigma (i.val + 1) ^ 2 =
        ∑ p ∈ Finset.range d.j, d.S.sigma (p + 1) ^ 2 + d.S.sigma (d.j + 1) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun p ↦ d.S.sigma (p + 1) ^ 2), Finset.sum_range_succ]
    have herase := Finset.sum_erase_eq_sub (f := fun i : Fin (d.j + 1) ↦ d.S.sigma (i.val + 1) ^ 2)
        (Finset.mem_univ (Fin.last d.j))
    rw [herase, hfull, Fin.val_last, add_sub_cancel_right, hQ, Finset.sum_range_succ']
    have h0 : 0 ≤ d.S.sigma 0 ^ 2 := sq_nonneg _
    linarith
  have hQle : (1 - d.epsS ^ 2) * Q ≤ d.S.sigma d.j ^ 2 := by
    have := (hS1.2.2.2.2.1 d.j (by omega)).2
    simpa [hQ] using this
  have hclk : d.S.sigma d.j ^ 2 ≤ d.W.CSig * N d.P d.N1 d.j ^ beta := by
    have := (hst.hH.clock_all d.j hj (by omega)).2
    rw [hst.hCdef] at this
    exact this
  have hS7i : d.W.CSig * N d.P d.N1 d.j ^ beta ≤
      d.epsS ^ 2 * (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta) := by
    have := hS7.1 (d.j + 1) (by omega) le_rfl
    simpa using this
  have hA0le : d.P.A0 ≤ d.epsS ^ 2 * d.S.sigma 1 ^ 2 := hS7.2.1 (by omega)
  have hσ1Q : d.S.sigma 1 ^ 2 ≤ Q := by
    rw [hQ]
    exact Finset.single_le_sum (f := fun p ↦ d.S.sigma p ^ 2) (fun p _ ↦ sq_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hQbd : Q ≤ d.epsS ^ 2 / (1 - d.epsS ^ 2) * (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ε]
    nlinarith
  rw [hA0, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
  calc d.P.A0 + _ ≤ d.epsS ^ 2 * Q +
        T * Q := add_le_add (le_trans hA0le (mul_le_mul_of_nonneg_left hσ1Q (sq_nonneg _))) hsum
    _ = (T + d.epsS ^ 2) * Q := by ring
    _ ≤ (T + d.epsS ^ 2) * (d.epsS ^ 2 / (1 - d.epsS ^ 2) *
        (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta)) :=
        mul_le_mul_of_nonneg_left hQbd (by positivity)
    _ = (1 + tP + tO + d.epsS ^ 2) * (d.epsS ^ 2 / (1 - d.epsS ^ 2)) *
        (d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta) := by
        linarith

/-- At the planting time, `acoef` of the new layer is at least the floor built from the previous
gradient and relative tilt. -/
theorem acoef_top_x0_ge (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (cG : GrowthBoxConsts) (n : ℕ) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hTol : C.aTolLand ≤ cG.box.aPrevR) (hz2 : 0 ≤ C.zeta2Floor) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hs0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle)
    (hs1 : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle ≤ Real.pi / 2)
    (hOld : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout W P N1 k).Aamp P N1 i ((Protocol.readout W P N1 k).tIn (n + 2)) ≤
        (1 + cG.box.aOldR) * (Protocol.readout W P N1 k).sigma i ^ 2) :
    ((1 - cG.box.aPrevR) * (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 *
        Real.sin (v * (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle) -
      |(Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.A0| -
      ∑ i : Fin (n + 2), (if i.val + 2 ≤
          n +
          1 then (1 + cG.box.aOldR) * (Protocol.readout W P N1 k).sigma (i.val + 1) ^ 2 else 0)) /
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) ≤
      Readings.acoef P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        (Readout.tIn (protocolData W.CS P N1 k) (n + 1))
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0 (Fin.last (n + 1)) := by
  set pd := protocolData W.CS P N1 k with hpd
  set Sset := Readout.stageSetup pd (n + 1) with hS
  set S := Protocol.readout W P N1 k
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hw := PlantingSlopeAt.ramp_parent_eq_one hH hP
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
  have hNpos : 0 < Sset.P.Nlay (Fin.last (n + 1)) := by
    rw [hS, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs pd (n + 1)).Nlay
    rw [hpd, ReadoutDict.inputs_Nlay]
    exact lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N P N1 h0 hN1 _)
  have eta_unit_pl : ∀ τ : ℝ, 0 ≤ P.eta τ ∧ P.eta τ ≤ 1 := fun τ ↦ by
    rcases le_or_gt τ 0 with h0' | h0'
    · rw [hP.eta_zero τ h0']; exact ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt 1 τ with h1 | h1
    · rw [hP.eta_one τ h1]; exact ⟨zero_le_one, le_rfl⟩
    exact ⟨(hP.eta_zero 0 le_rfl).symm.le.trans (hP.eta_mono h0'.le),
        (hP.eta_mono h1.le).trans (hP.eta_one 1 le_rfl).le⟩
  have htIn : S.tIn (n + 2) = Readout.tIn pd (n + 1) := Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hx0 := InitGeneric.traj_tIn_eq_x0 pd (n + 1)
  have hPout := InitGeneric.stageOut_P_eq pd (n + 1)
  have hAamp : ∀ i : Fin (n + 2), S.Aamp P N1 (i.val + 1) (S.tIn (n + 2)) =
      Readings.Aamp Sset.P Sset.x0 i := by
    intro i; rw [htIn, Bridge.readout_Aamp_eq_Aamp W P N1 k hidx i, hx0, hPout]
  have hNl : ∀ i : Fin (n + 2), Sset.P.Nlay i = N P N1 (i.val + 1) := by
    intro i; rw [← hPout]; exact ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (n + 1) i.val i.isLt
  have hK : ∑ i : Fin n, |Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) i.castSucc.castSucc *
      Sset.x0.Theta i.castSucc.castSucc * Sset.P.Nlay i.castSucc.castSucc| * ‖Readings.zeta Sset.P
        Sset.x0 i.castSucc.castSucc‖ ≤
      ∑ i : Fin (n + 2), (if i.val + 2 ≤
        n + 1 then (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 else 0) := by
    have hterm : ∀ i : Fin n,
        |Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) i.castSucc.castSucc *
        Sset.x0.Theta i.castSucc.castSucc * Sset.P.Nlay i.castSucc.castSucc| * ‖Readings.zeta Sset.P
          Sset.x0 i.castSucc.castSucc‖ ≤
        (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 := by
      intro i
      set ii : Fin (n + 2) := i.castSucc.castSucc with hii
      have hiv : ii.val = i.val := by simp [hii]
      have hPpos := hPF.P_pos ii (by rw [hiv]; omega)
      have hramp := eta_unit_pl (Sset.P.Gam ii * (Readout.tIn pd (n + 1) - Sset.P.tin ii))
      have hNi : 0 ≤ Sset.P.Nlay ii := by
        rw [hNl]; exact le_trans zero_le_one (ScheduleAux.one_le_N P N1 h0 hN1 _)
      have hA := hOld (i.val + 1) (by omega) (by omega)
      rw [show (i.val + 1 : ℕ) = ii.val + 1 by rw [hiv], hAamp] at hA
      unfold Readings.Aamp Readings.Pamp at hA
      unfold Readings.Pamp at hPpos
      change |Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) ii * Sset.x0.Theta ii *
          Sset.P.Nlay ii| *
        ‖Readings.zeta Sset.P Sset.x0 ii‖ ≤ (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2
      unfold Readings.ramp at hramp ⊢
      have hΘ : Sset.x0.Theta ii < 0 := by linarith
      rw [abs_mul, abs_mul, abs_of_nonneg hramp.1, abs_of_nonneg hNi, abs_of_neg hΘ]
      rw [hiv] at hA
      calc P.eta (Sset.P.Gam ii * (Readout.tIn pd (n + 1) - Sset.P.tin ii)) * -Sset.x0.Theta ii *
            Sset.P.Nlay ii *
            ‖Readings.zeta Sset.P Sset.x0 ii‖
          ≤ 1 * -Sset.x0.Theta ii * Sset.P.Nlay ii * ‖Readings.zeta Sset.P Sset.x0 ii‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            apply mul_le_mul_of_nonneg_right _ hNi
            exact mul_le_mul_of_nonneg_right hramp.2 (by linarith)
        _ = Sset.P.Nlay ii * ‖Readings.zeta Sset.P Sset.x0 ii‖ * -Sset.x0.Theta ii := by ring
        _ ≤ (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 := hA
    calc _ ≤ ∑ i : Fin n, (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 := Finset.sum_le_sum
          fun i _ ↦ hterm i
      _ = ∑ i : Fin (n + 2), (if i.val + 2 ≤
          n + 1 then (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 else 0) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          rw [ite_eq_right (by simp), ite_eq_right (by simp), add_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ite_eq_left (by simp)]
          simp
  have hσ : 0 < S.sigma (n + 1) := hH.sigma_pos (n + 1) (by omega)
  have hApar : (1 - cG.box.aPrevR) * S.sigma (n + 1) ^ 2 ≤
      Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc := by
    have h := hPF.land_Aratio.1
    have hidx' : ((Fin.last n).castSucc : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by simp)
    rw [hidx']
    rw [le_div_iff₀ (pow_pos hσ 2)] at h
    nlinarith [pow_pos hσ 2]
  have hz0 : (Readings.zeta Sset.P Sset.x0 (Fin.last n).castSucc) 0 = 0 := by
    have := hPF.land_zeta1
    have hidx' : ((Fin.last n).castSucc : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by simp)
    rw [hidx']; exact this
  have hz1 : 0 ≤ (Readings.zeta Sset.P Sset.x0 (Fin.last n).castSucc) 1 := by
    have := hPF.zeta2_floor ⟨n, by omega⟩ (by simp)
    have hidx' : ((Fin.last n).castSucc : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by simp)
    rw [hidx']
    exact le_trans hz2 this
  have hfloor := PlantingSlope.acoef_top_ge P.eta Sset.P (Readout.tIn pd (n + 1)) Sset.x0
      Sset.inp.sAngle _
    hPF.top_zeta hNpos hz0 hz1 hw hK
  refine le_trans ?_ hfloor
  apply div_le_div_of_nonneg_right _ hNpos.le
  have hsin_le : Real.sin (v * Sset.inp.sAngle) ≤ Real.sin Sset.inp.sAngle := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hs1
    · nlinarith
    · nlinarith [Real.pi_gt_three]
  have hsin0 : 0 ≤ Real.sin (v * Sset.inp.sAngle) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hv0 hs0) (by nlinarith [Real.pi_gt_three])
  have hApos : 0 ≤ Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc := by
    have hPp := hPF.P_pos ⟨n, by omega⟩ (by simp)
    have hidx' : ((Fin.last n).castSucc : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by simp)
    rw [hidx']
    unfold Readings.Aamp
    exact mul_nonneg (mul_nonneg
        (by rw [hNl]; exact le_trans zero_le_one (ScheduleAux.one_le_N P N1 h0 hN1 _))
        (norm_nonneg _)) hPp.le
  have hmain : (1 - cG.box.aPrevR) * S.sigma (n + 1) ^ 2 * Real.sin (v * Sset.inp.sAngle) ≤
      Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc * Real.sin Sset.inp.sAngle := by
    rcases le_or_gt 0 (1 - cG.box.aPrevR) with _ | h1
    · calc (1 - cG.box.aPrevR) * S.sigma (n + 1) ^ 2 * Real.sin (v * Sset.inp.sAngle)
          ≤ Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc * Real.sin (v * Sset.inp.sAngle) :=
            mul_le_mul_of_nonneg_right hApar hsin0
        _ ≤ Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc * Real.sin Sset.inp.sAngle :=
            mul_le_mul_of_nonneg_left hsin_le hApos
    · have : (1 - cG.box.aPrevR) * S.sigma (n + 1) ^ 2 * Real.sin (v * Sset.inp.sAngle) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1.le (sq_nonneg _)) hsin0
      have : 0 ≤ Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc * Real.sin Sset.inp.sAngle :=
        mul_nonneg hApos (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_gt_three]))
      linarith
  linarith

/-- Under the planting standing with a positive floor numerator, the planted slope `u*₀` is
positive. -/
theorem ustar0_pos_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 ≤ d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (hfloor : 0 < (1 - d.cG.box.aPrevR) * (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) -
      |(Readout.stageSetup d.pd d.j).P.A0| -
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) :
    0 < (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
  have hj1 := hst.one_le
  have hv0 := hst.hcG.vthTopLoR_nonneg
  have hv1 := hst.hcG.b1_vthTopLoR_le_one
  have hH := hst.hH
  have hs0 := hst.sched.sTilt_pos
  have hsε := (sTilt_le_epsS hst).1
  have hεh := hst.hsmall.epss_le_half
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
        (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hsig : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = d.S.sigma d.j := by
    rw [frozen_sig_eq]; congr 1; simp [prevIdx]; omega
  rw [hsig, frozen_s_last_eq, ← hsA] at hfloor
  unfold HitsFromBoxes.oldMass at hfloor
  simp_rw [frozen_sig_eq] at hfloor
  rw [hn] at hH hidx hfloor ⊢
  have hang0 : 0 ≤ (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn, hsA]; exact hs0.le
  have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle ≤ Real.pi / 2 := by
    rw [← hn, hsA]; have := Real.pi_gt_three; linarith
  have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
        ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
    intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
  have ha := acoef_top_x0_ge d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hH hidx hTol hz2 hv0 hv1
      hang0 hang1 hOld'
  have hNpos : 0 < (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) := by
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hσeq : (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) = d.S.sigma (n + 1) := rfl
  rw [hσeq] at ha
  have hapos : 0 < Readings.acoef d.P.eta (Readout.stageSetup d.pd (n + 1)).P
      (Readout.tIn d.pd (n + 1))
      (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1)) :=
    lt_of_lt_of_le (div_pos hfloor hNpos) ha
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hb : 0 < Readings.bcoef (Readout.stageSetup d.pd (n + 1)).P
      (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1)) := by
    unfold Readings.bcoef LeafData.pd
    rw [hPF.top_zeta, (Mat2.unitAt_coord _).1]
    refine mul_pos hNpos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · change 0 < (Readout.stageSetup d.pd (n + 1)).inp.sAngle
      rw [← hn, hsA]; exact hs0
    · change (Readout.stageSetup d.pd (n + 1)).inp.sAngle < Real.pi
      rw [← hn, hsA]; have := Real.pi_gt_three; linarith
  change 0 < Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd (n + 1)).P
      (Readout.stageSetup d.pd (n + 1)).tin
    (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1))
  unfold Readings.ustar
  rw [Protocol.stageSetup_tin]
  exact Real.sqrt_pos.2 (div_pos hb hapos)

/-- At the planting time, `acoef` of the new layer is at most the ceiling with the base, the
previous and the old gradients. -/
private theorem acoef_top_x0_le (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (cG : GrowthBoxConsts) (n : ℕ) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hz2 : 0 < C.zeta2Floor)
    (hs0 : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle)
    (hs1 : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle < Real.pi / 2)
    (hOld : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout W P N1 k).Aamp P N1 i ((Protocol.readout W P N1 k).tIn (n + 2)) ≤
        (1 + cG.box.aOldR) * (Protocol.readout W P N1 k).sigma i ^ 2) :
    Readings.acoef P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        (Readout.tIn (protocolData W.CS P N1 k) (n + 1))
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0 (Fin.last (n + 1)) ≤
      ((Protocol.readout W P N1 k).sigma (n + 1) ^ 2 *
        Real.sin (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.sAngle +
        |(Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.A0| +
        ∑ i : Fin (n + 2), (if i.val + 2 ≤
            n +
            1 then (1 + cG.box.aOldR) * (Protocol.readout W P N1 k).sigma (i.val + 1) ^ 2 else 0)) /
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) := by
  set pd := protocolData W.CS P N1 k with hpd
  set Sset := Readout.stageSetup pd (n + 1) with hS
  set S := Protocol.readout W P N1 k
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hw := PlantingSlopeAt.ramp_parent_eq_one hH hP
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
  have hNpos : 0 < Sset.P.Nlay (Fin.last (n + 1)) := by
    rw [hS, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs pd (n + 1)).Nlay
    rw [hpd, ReadoutDict.inputs_Nlay]
    exact lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N P N1 h0 hN1 _)
  have eta_unit_pl : ∀ τ : ℝ, 0 ≤ P.eta τ ∧ P.eta τ ≤ 1 := fun τ ↦ by
    rcases le_or_gt τ 0 with h0' | h0'
    · rw [hP.eta_zero τ h0']; exact ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt 1 τ with h1 | h1
    · rw [hP.eta_one τ h1]; exact ⟨zero_le_one, le_rfl⟩
    exact ⟨(hP.eta_zero 0 le_rfl).symm.le.trans (hP.eta_mono h0'.le),
        (hP.eta_mono h1.le).trans (hP.eta_one 1 le_rfl).le⟩
  have htIn : S.tIn (n + 2) = Readout.tIn pd (n + 1) := Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hx0 := InitGeneric.traj_tIn_eq_x0 pd (n + 1)
  have hPout := InitGeneric.stageOut_P_eq pd (n + 1)
  have hAamp : ∀ i : Fin (n + 2), S.Aamp P N1 (i.val + 1) (S.tIn (n + 2)) =
      Readings.Aamp Sset.P Sset.x0 i := by
    intro i; rw [htIn, Bridge.readout_Aamp_eq_Aamp W P N1 k hidx i, hx0, hPout]
  have hNl : ∀ i : Fin (n + 2), Sset.P.Nlay i = N P N1 (i.val + 1) := by
    intro i; rw [← hPout]; exact ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (n + 1) i.val i.isLt
  have hpar : ((Fin.last n).castSucc : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by simp)
  have hlt : (Fin.last n).castSucc < Fin.last (n + 1) := by rw [Fin.lt_def]; simp
  have hζtop2 : 0 < Readings.zeta Sset.P Sset.x0 (Fin.last (n + 1)) 1 := by
    rw [hPF.top_zeta, (Mat2.unitAt_coord _).2]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hs1⟩
  have hζpar2 : 0 < Readings.zeta Sset.P Sset.x0 (Fin.last n).castSucc 1 := by
    rw [hpar]; exact lt_of_lt_of_le hz2 (hPF.zeta2_floor ⟨n, by omega⟩ (by simp))
  have htopAng : Real.arcsin (Readings.ehat Sset.P Sset.x0 (Fin.last (n + 1)) 0) =
      Sset.inp.sAngle := by
    unfold Readings.ehat
    rw [hPF.top_zeta, Mat2.unitVec_unitAt, (Mat2.unitAt_coord _).1]
    exact Real.arcsin_sin (by linarith) hs1.le
  have hparAng : Real.arcsin (Readings.ehat Sset.P Sset.x0 (Fin.last n).castSucc 0) = 0 := by
    rw [hpar]; exact hPF.land_phi
  have hσ : 0 < S.sigma (n + 1) := hH.sigma_pos (n + 1) (by omega)
  have hApar : Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc ≤ S.sigma (n + 1) ^ 2 := by
    have h := hPF.land_Aratio.2
    rw [hpar]
    rwa [div_le_iff₀ (pow_pos hσ 2), one_mul] at h
  have hceil : Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) (Fin.last n).castSucc *
      Readings.Aamp Sset.P Sset.x0 (Fin.last n).castSucc *
      Real.sin (Real.arcsin (Readings.ehat Sset.P Sset.x0 (Fin.last (n + 1)) 0) -
        Real.arcsin (Readings.ehat Sset.P Sset.x0 (Fin.last n).castSucc 0)) ≤
      S.sigma (n + 1) ^ 2 * Real.sin Sset.inp.sAngle := by
    rw [htopAng, hparAng, sub_zero]
    have hw' : Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) (Fin.last n).castSucc = 1 := hw
    rw [hw', one_mul]
    exact mul_le_mul_of_nonneg_right hApar
        (Real.sin_nonneg_of_nonneg_of_le_pi hs0.le (by linarith [Real.pi_gt_three]))
  have hK : ∑ kk : Fin (n + 2), (if kk < Fin.last (n + 1) ∧ kk ≠ (Fin.last n).castSucc then
      |Readings.ramp P.eta Sset.P (Readout.tIn pd (n + 1)) kk * Readings.Aamp Sset.P
          Sset.x0 kk| else 0) ≤
      ∑ i : Fin (n + 2), (if i.val + 2 ≤
          n + 1 then (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have hiff : (i < Fin.last (n + 1) ∧ i ≠ (Fin.last n).castSucc) ↔ i.val + 2 ≤ n + 1 := by grind
    by_cases hi : i.val + 2 ≤ n + 1
    · rw [ite_eq_left (hiff.2 hi), ite_eq_left hi]
      have hramp := eta_unit_pl (Sset.P.Gam i * (Readout.tIn pd (n + 1) - Sset.P.tin i))
      have hPp := hPF.P_pos i (by omega)
      have hA0 : 0 ≤ Readings.Aamp Sset.P Sset.x0 i := by
        unfold Readings.Aamp
        exact mul_nonneg (mul_nonneg
            (by rw [hNl]; exact le_trans zero_le_one (ScheduleAux.one_le_N P N1 h0 hN1 _))
            (norm_nonneg _)) hPp.le
      have hA := hOld (i.val + 1) (by omega) (by omega)
      rw [hAamp] at hA
      unfold Readings.ramp at hramp ⊢
      rw [abs_mul, abs_of_nonneg hramp.1, abs_of_nonneg hA0]
      calc _ ≤ 1 * Readings.Aamp Sset.P Sset.x0 i := mul_le_mul_of_nonneg_right hramp.2 hA0
        _ ≤ _ := by rw [one_mul]; exact hA
    · rw [ite_eq_right (fun h ↦ hi (hiff.1 h)), ite_eq_right hi]
  have hnum : 0 ≤ S.sigma (n + 1) ^ 2 * Real.sin Sset.inp.sAngle + |Sset.P.A0| +
      ∑ i : Fin (n + 2), (if i.val + 2 ≤
        n + 1 then (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 else 0) := by
    have h1 : 0 ≤ S.sigma (n + 1) ^ 2 * Real.sin Sset.inp.sAngle :=
      mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hs0.le
        (by linarith [Real.pi_gt_three]))
    have h3 : 0 ≤ ∑ i : Fin (n + 2),
        (if i.val + 2 ≤ n + 1 then (1 + cG.box.aOldR) * S.sigma (i.val + 1) ^ 2 else 0) := by
      refine le_trans (Finset.sum_nonneg fun i _ ↦ ?_) hK
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    positivity
  have hℓ : Sset.P.Nlay (Fin.last (n + 1)) ≤
      Sset.P.Nlay (Fin.last (n + 1)) * ‖Readings.zeta Sset.P Sset.x0 (Fin.last (n + 1))‖ := by
    rw [hPF.top_zeta_norm, mul_one]
  exact SteerAcoefState.acoef_ceiling_two P.eta Sset.P (Readout.tIn pd (n + 1)) Sset.x0
      (Fin.last (n + 1)) (Fin.last n).castSucc
    hlt _ _ _ hNpos hnum hζtop2 hζpar2 hNpos hℓ hceil hK

/-- Under the planting standing `log (target / -seed)` is the log gain of the stage. -/
theorem log_target_div_seed {d : LeafData} (hst : PreStanding d) :
    Real.log ((Readout.stageSetup d.pd d.j).inp.target / -(Readout.stageSetup d.pd d.j).inp.seed) =
      logGain d.P d.N1 d.k (d.j + 1) := by
  change Real.log ((Readout.inputs d.pd d.j).target / -(Readout.inputs d.pd d.j).seed) = _
  rw [inputs_target_eq, inputs_seed_eq]
  unfold thetaSeed logGain seedSlack
  have hN : 0 < N d.P d.N1 (d.j + 1) := lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  rw [neg_neg, ← Real.rpow_sub hN, Real.log_rpow hN]
  ring

/-- If `Γ` is at most `taMaxCoef` times the rate floor `HitsFromBoxes.acoefLoPoint rLoR u*₀`, the
log gap `log (target / -seed)` is at most that floor times `taMaxG`. -/
theorem gap_of_rate {d : LeafData} (hst : PreStanding d)
    (hrate : (Readout.inputs d.pd d.j).Gam ≤
      d.cG.cap.taMaxCoef * (HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rLoR * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0)) :
    Real.log ((Readout.stageSetup d.pd d.j).inp.target / -(Readout.stageSetup d.pd d.j).inp.seed) ≤
      HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rLoR * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * taMaxG d.cG d.pd d.j := by
  rw [log_target_div_seed hst]
  unfold taMaxG
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Gam_succ]; exact hst.sched.Gam_pos
  have hΛ : (Readout.inputs d.pd d.j).Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    unfold LeafData.pd; rw [← ReadoutDict.readout_Lam_succ]
    change steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) = _
    unfold steerRate; rw [ite_eq_right (by have := hst.one_le; omega)]
  have hL : 0 < logGain d.P d.N1 d.k (d.j + 1) := hst.sched.logGain_pos
  rw [hΛ]
  set R := HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) *
    d.cG.box.rLoR * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0
  have : logGain d.P d.N1 d.k (d.j + 1) * (Readout.inputs d.pd d.j).Gam ≤
      R * (d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1)) := by nlinarith
  calc logGain d.P d.N1 d.k (d.j + 1)
      = logGain d.P d.N1 d.k (d.j + 1) * (Readout.inputs d.pd d.j).Gam /
        (Readout.inputs d.pd d.j).Gam := by
        grind
    _ ≤ R * (d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1)) / (Readout.inputs d.pd d.j).Gam :=
        div_le_div_of_nonneg_right this hΓ.le
    _ = R * (d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) /
        (Readout.inputs d.pd d.j).Gam) := by ring

/-- Under the planting standing the planted slope `u*₀` is at least the square root of the floor of
`b` over the ceiling of `a`. -/
theorem ustar0_ge_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d) {aLo : ℝ} (haLo : 0 < aLo)
    (hfl : aLo ≤ Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
      (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j)) :
    Real.sqrt ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
      ((d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
        |(Readout.stageSetup d.pd d.j).P.A0| +
            HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) /
        (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))) ≤
            (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
  have hj1 := hst.one_le
  have hH := hst.hH
  have hs0 := hst.sched.sTilt_pos
  have hsε := (sTilt_le_epsS hst).1
  have hεh := hst.hsmall.epss_le_half
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
        (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  unfold HitsFromBoxes.oldMass
  simp_rw [frozen_sig_eq]
  rw [hn] at hH hidx hfl ⊢
  have hang0 : 0 < (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn, hsA]; exact hs0
  have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle < Real.pi / 2 := by
    rw [← hn, hsA]; have := Real.pi_gt_three; linarith
  have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
        ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
    intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
  have hup := acoef_top_x0_le d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hH hidx hz2
      hang0 hang1 hOld'
  have hσeq : (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) = d.S.sigma (n + 1) := rfl
  rw [hσeq] at hup
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hNpos : 0 < (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) := by
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hb : Readings.bcoef (Readout.stageSetup d.pd (n + 1)).P (Readout.stageSetup d.pd (n + 1)).x0
      (Fin.last (n + 1)) =
      (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) *
        Real.sin (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by
    unfold Readings.bcoef LeafData.pd
    rw [hPF.top_zeta, (Mat2.unitAt_coord _).1]
  have hsin : 0 < Real.sin (Readout.stageSetup d.pd (n + 1)).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hang0 (by have := Real.pi_gt_three; linarith)
  have hbpos : 0 < (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) *
      Real.sin (Readout.stageSetup d.pd (n + 1)).inp.sAngle :=
    mul_pos hNpos hsin
  have hapos : 0 < Readings.acoef d.P.eta (Readout.stageSetup d.pd (n + 1)).P
      (Readout.tIn d.pd (n + 1))
      (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1)) := lt_of_lt_of_le haLo hfl
  change _ ≤ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd (n + 1)).P
      (Readout.stageSetup d.pd (n + 1)).tin
    (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1))
  unfold Readings.ustar
  rw [Protocol.stageSetup_tin, hb]
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left hbpos.le hapos hup

/-- Algebraic step: `h sqrt (X (X + A)) ≤ κ num` from `A ≤ η X` and
`h (1 + η)² ≤ κ c₁ ≤ κ num / X`. -/
private theorem rate_algebra {X A η h κ c₁ num : ℝ} (hX : 0 < X) (hA0 : 0 ≤ A)
    (hAη : A ≤ η * X) (hη : 0 ≤ η)
    (hh : 0 < h) (hκ : 0 ≤ κ) (hlet : h * (1 + η) ^ 2 ≤ κ * c₁) (hnum : c₁ * X ≤ num) :
    h * Real.sqrt (X * (X + A)) ≤ κ * num := by
  have hsq : Real.sqrt (X * (X + A)) ≤ X * (1 + η) := by cas
  calc h * Real.sqrt (X * (X + A)) ≤ h * (X * (1 + η)) := mul_le_mul_of_nonneg_left hsq hh.le
    _ ≤ h * (X * (1 + η) ^ 2) := by cas
    _ = (h * (1 + η) ^ 2) * X := by ring
    _ ≤ (κ * c₁) * X := mul_le_mul_of_nonneg_right hlet hX.le
    _ = κ * (c₁ * X) := by ring
    _ ≤ κ * num := mul_le_mul_of_nonneg_left hnum hκ

/-- Real inequality behind `rate_of_letters`: `σ sn ≤ τ (num / (N h)) r u`. -/
theorem rate_real {σ sn N h r τ num A η c₁ u : ℝ} (hσ : 0 < σ) (hsn : 0 < sn)
    (hN : 0 < N) (hh : 0 < h)
    (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hnum0 : 0 < num) (hA0 : 0 ≤ A)
    (hAη : A ≤ η * (σ ^ 2 * sn)) (hη : 0 ≤ η)
    (hlet : h * (1 + η) ^ 2 ≤ τ * r * c₁) (hnum : c₁ * (σ ^ 2 * sn) ≤ num)
    (hu : Real.sqrt (N * sn / ((σ ^ 2 * sn + A) / N)) ≤ u) :
    σ * sn ≤ τ * (num / (N * h) * r * u) := by
  have hX : 0 < σ ^ 2 * sn := by positivity
  have hkey := rate_algebra hX hA0 hAη hη hh (mul_nonneg hτ hr) hlet hnum
  have hXA : 0 < σ ^ 2 * sn + A := by linarith
  have hsq : Real.sqrt (N * sn / ((σ ^ 2 * sn + A) / N)) =
      N * Real.sqrt sn / Real.sqrt (σ ^ 2 * sn + A) := by
    rw [show N * sn / ((σ ^ 2 * sn + A) / N) = (N ^ 2 * sn) / (σ ^ 2 * sn + A) by field_simp]
    rw [Real.sqrt_div' _ hXA.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le]
  rw [hsq] at hu
  have hσs : σ * sn = Real.sqrt (σ ^ 2 * sn) * Real.sqrt sn := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le, mul_assoc, Real.mul_self_sqrt hsn.le]
  have hsqX : Real.sqrt (σ ^ 2 * sn * (σ ^ 2 * sn + A)) =
      Real.sqrt (σ ^ 2 * sn) * Real.sqrt (σ ^ 2 * sn + A) :=
    Real.sqrt_mul hX.le _
  have hXAs : 0 < Real.sqrt (σ ^ 2 * sn + A) := Real.sqrt_pos.2 hXA
  have hchain : σ * sn * (h * Real.sqrt (σ ^ 2 * sn + A)) ≤ τ * r * num * Real.sqrt sn := by
    rw [hσs]
    have := mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg sn)
    rw [hsqX] at this
    nlinarith [this]
  have hden : 0 < h * Real.sqrt (σ ^ 2 * sn + A) := mul_pos hh hXAs
  calc σ * sn = σ * sn * (h * Real.sqrt (σ ^ 2 * sn + A)) /
        (h * Real.sqrt (σ ^ 2 * sn + A)) := by field_simp
    _ ≤ τ * r * num * Real.sqrt sn / (h * Real.sqrt (σ ^ 2 * sn + A)) :=
      div_le_div_of_nonneg_right hchain hden.le
    _ = τ * (num / (N * h) * r * (N * Real.sqrt sn / Real.sqrt (σ ^ 2 * sn + A))) := by field_simp
    _ ≤ τ * (num / (N * h) * r * u) := by
        apply mul_le_mul_of_nonneg_left _ hτ
        exact mul_le_mul_of_nonneg_left hu
            (mul_nonneg (div_nonneg hnum0.le (mul_nonneg hN.le hh.le)) hr)

/-- Under the planting standing `|A0|` plus the old mass is at most
`εs (3 + 2 aOldR) σ_j² s_{j+1}`. -/
theorem massA_le {d : LeafData} (hst : PreStanding d) (haOld : 0 ≤ 1 + d.cG.box.aOldR) :
    |(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      d.epsS * (3 + 2 * d.cG.box.aOldR) *
        (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hA0abs : |(Readout.stageSetup d.pd d.j).P.A0| = d.P.A0 := by
    have : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    rw [this]; exact abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)
  have h1 := A0_le_sigma_sq_tilt hst
  have h2 := oldMassBox_le hst haOld
  have hL := hst.sched.logGain_pos
  have hL1 := (sTilt_le_epsS hst).2
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hq : d.epsS / ((1 - d.epsS ^ 2) * logGain d.P d.N1 d.k (d.j + 1)) ≤ 2 * d.epsS := by
    rw [div_le_iff₀ (mul_pos h1ε hL)]; nlinarith
  have hσs : 0 ≤ d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    mul_nonneg (sq_nonneg _) hst.sched.sTilt_pos.le
  have h2' := le_trans h2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq haOld) hσs)
  rw [hA0abs]
  nlinarith

end GrowthPlanting
end StageAux
end Skeleton
end AffineCore
