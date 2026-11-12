/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.StageAux.Stage1Leaves
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Construction.OrderChoice
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The first-stage leaves of the protocol instance

We instantiate `Stage1Leaves` for the first stage of the protocol: its growth data, thresholds,
lengths, fit and regular inputs, and the growth and blend arcs `growthArcOne`, `blendArcOne` as
compact sets of empty box lists. The `firstStage_*` lemmas state each first-stage leaf at a datum in
`OneStanding`, the heads that `OneHeads` collects.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1LeavesHeads

open Protocol Protocol.StageSetup Stage1GrowthSet Leaves

/-- The growth box of stage one: the arc from the seed at rate `Gam` up to the horizon. -/
@[expose] def growthArcOne (pd : ProtocolData) : Set (StageState 1) :=
  arc ((Readout.stageSetup pd 0).P.Nlay 0 / Real.sqrt (Readout.stageSetup pd 0).P.A0)
    (Readout.stageSetup pd 0).inp.seed (Readout.stageSetup pd 0).inp.Gam
    (Readout.stageSetup pd 0).inp.horizon

/-- The blend box of stage one: the arc from minus the target over the blend length. -/
@[expose] def blendArcOne (pd : ProtocolData) : Set (StageState 1) :=
  arc ((Readout.stageSetup pd 0).P.Nlay 0 / Real.sqrt (Readout.stageSetup pd 0).P.A0)
    (-(Readout.stageSetup pd 0).inp.target) (Readout.stageSetup pd 0).inp.Gam
    ((Readout.stageSetup pd 0).inp.blendLen / (Readout.stageSetup pd 0).inp.Gam)

/-- With `N1 > 0` and first log gain at least `1`, `N1 > 1`. -/
private theorem one_lt_N1_of_logGain {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hN1 : 0 < N1)
    (hL1 : 1 ≤ logGain P N1 k 1) : 1 < N1 := by
  unfold logGain at hL1
  rw [Construction.Cascade.OrderChoice.N_one] at hL1
  have hc : 0 < (k 1 : ℝ) + 5 + beta := by unfold beta; positivity
  have hlog : 0 < Real.log N1 := by nlinarith
  exact (Real.log_pos_iff hN1.le).1 hlog

/-- The seed of the first stage is negative. -/
private theorem thetaSeed_one_neg {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hN1 : 0 < N1) :
    thetaSeed P N1 k 1 < 0 := by
  unfold thetaSeed
  rw [Construction.Cascade.OrderChoice.N_one]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos hN1 _)

/-- The log of the target over minus the seed is the first log gain. -/
private theorem log_target_div_seed_one {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hN1 : 0 < N1) :
    Real.log (N1 ^ (beta - 1) / -thetaSeed P N1 k 1) = logGain P N1 k 1 := by
  unfold thetaSeed logGain seedSlack
  rw [Construction.Cascade.OrderChoice.N_one, neg_neg, ← Real.rpow_sub hN1, Real.log_rpow hN1]
  ring

/-- For `N1 > 1`, minus the seed is below the target. -/
private theorem neg_seed_lt_target_one {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hN1 : 1 < N1) :
    -thetaSeed P N1 k 1 < N1 ^ (beta - 1) := by
  unfold thetaSeed seedSlack
  rw [Construction.Cascade.OrderChoice.N_one, neg_neg]
  refine Real.rpow_lt_rpow_of_exponent_lt hN1 ?_
  unfold beta
  have : (0 : ℝ) ≤ (k 1 : ℝ) := Nat.cast_nonneg _
  linarith

/-- For an admissible design, the first stage of the protocol has `GrowthData` with angle `s*`, rate
`Gam` and slope `N / sqrt A0`. -/
private theorem growthData_one {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hP : P.Admissible) (hN1 : 0 < N1) :
    Stage1Leaves.GrowthData (protocolData W.CS P N1 k).pr
      (Readout.stageSetup (protocolData W.CS P N1 k) 0)
      P.sStar (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 /
        Real.sqrt (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0) := by
  obtain ⟨hp, hNl, -, -, hA0⟩ := Stage1Readout.P_zero W P N1 k
  have hA : 0 < P.A0 := by linarith [hP.one_le_A0]
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
  refine ⟨hp, by rw [hA0]; exact hA, by rw [hNl]; exact hN1, hsin, ?_, rfl, ?_, ?_⟩
  · rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_Gam, hA0]
    rfl
  · rw [Stage1Readout.x0_zero W P N1 k hA hN1.le hsin.ne', hNl, hA0,
      Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_seed]
  · rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_seed]
    exact thetaSeed_one_neg hN1

/-- For an admissible design, the rate of the first stage is positive. -/
theorem Gam_one_pos {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hP : P.Admissible) :
    0 < (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam := by
  rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_Gam]
  unfold DesignParams.sigma0
  have hA : 0 < P.A0 := by linarith [hP.one_le_A0]
  exact mul_pos (Real.sqrt_pos.2 hA)
    (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three])))

/-- For an admissible design, the thresholds are nonnegative, `detLo < 1`, `lenLo < 1` and
`z2Lo < cos s*`. -/
private theorem thresholds_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hP : P.Admissible) :
    (protocolData W.CS P N1 k).th.Nonneg ∧ (protocolData W.CS P N1 k).th.detLo < 1 ∧
      (protocolData W.CS P N1 k).th.lenLo < 1 ∧ (protocolData W.CS P N1 k).th.z2Lo <
        Real.cos P.sStar := by
  have hcos : (1 : ℝ) / 2 < Real.cos P.sStar := by
    have hb := Real.one_sub_sq_div_two_le_cos (x := P.sStar)
    have h1 : P.sStar ^ 2 < 1 := by
      have := hP.sStar_pos
      have := hP.sStar_lt_one
      nlinarith
    linarith
  rw [Protocol.protocolData_th]
  refine ⟨thresholdsOfRecord_nonneg, ?_, ?_, ?_⟩
  · norm_num [thresholdsOfRecord]
  · norm_num [thresholdsOfRecord]
  · exact lt_of_le_of_lt (show thresholdsOfRecord.z2Lo ≤
        1 / 2 by norm_num [thresholdsOfRecord]) hcos

/-- The growth time `log (target / -seed) / Gam` of the first stage is `logGain 1 / Gam`,
nonnegative, and long enough for the target to be reached. -/
private theorem taMax_one_facts {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hP : P.Admissible) (hN1 : 0 < N1) (hL1 : 1 ≤ logGain P N1 k 1) :
    let Sset := Readout.stageSetup (protocolData W.CS P N1 k) 0
    Real.log (Sset.inp.target / -Sset.inp.seed) / Sset.inp.Gam = logGain P N1 k 1 / Sset.inp.Gam ∧
      0 ≤ Real.log (Sset.inp.target / -Sset.inp.seed) / Sset.inp.Gam ∧
      -Sset.inp.seed < Sset.inp.target ∧
      Sset.inp.target ≤ -Sset.inp.seed *
        Real.exp (Sset.inp.Gam * (Real.log (Sset.inp.target / -Sset.inp.seed) / Sset.inp.Gam)) := by
  intro Sset
  have hG : 0 < Sset.inp.Gam := Gam_one_pos hP
  have hseed : Sset.inp.seed = thetaSeed P N1 k 1 := by rfl
  have htgt : Sset.inp.target = N1 ^ (beta - 1) := by rfl
  rw [hseed, htgt, log_target_div_seed_one hN1]
  have hlow := neg_seed_lt_target_one (P := P) (k := k) (one_lt_N1_of_logGain hN1 hL1)
  have hsp : 0 < -thetaSeed P N1 k 1 := by linarith [thetaSeed_one_neg (P := P) (k := k) hN1]
  refine ⟨rfl, div_nonneg (by linarith) hG.le, hlow, ?_⟩
  rw [mul_div_cancel₀ _ hG.ne', ← log_target_div_seed_one hN1,
      Real.exp_log (div_pos (hsp.trans hlow) hsp),
    mul_div_cancel₀ _ hsp.ne']

/-- The three phases of the first stage, with growth time `logGain 1 / Gam`, fit in its horizon. -/
private theorem horizon_one_facts {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) :
    let Sset := Readout.stageSetup (protocolData W.CS P N1 k) 0
    0 < logGain P N1 k 1 / Sset.inp.Gam ∧
      logGain P N1 k 1 / Sset.inp.Gam + Sset.inp.blendLen / Sset.inp.Gam +
          Sset.inp.steerLen / Sset.inp.Gam ≤ Sset.inp.horizon ∧
      0 ≤ Sset.inp.horizon ∧ 0 ≤ Sset.inp.blendLen / Sset.inp.Gam := by
  intro Sset
  have hG : 0 < Sset.inp.Gam := Gam_one_pos hP
  have hGe : Sset.inp.Gam = P.sigma0 * Real.sin P.sStar := by rfl
  have hbl : Sset.inp.blendLen = 1 := by rfl
  have hst : Sset.inp.steerLen = 1 + 1 / P.Lambda1 := by rfl
  have hho : Sset.inp.horizon =
      W.CS * (logGain P N1 k 1 + 1 + (1 + 1 / P.Lambda1)) / (P.sigma0 * Real.sin P.sStar) := by rfl
  have hfit := Stage1Leaves.fit_exact (L := logGain P N1 k 1) (Gam := Sset.inp.Gam)
      (Lam := P.Lambda1)
    (CS := W.CS) (by linarith) hG hP.Lambda1_pos hW.CS_gt.le
  rw [hbl, hst, hho, ← hGe]
  refine ⟨hfit.1, hfit.2, ?_, (div_pos one_pos hG).le⟩
  refine div_nonneg (mul_nonneg (by linarith [hW.CS_gt]) ?_) hG.le
  have : 0 ≤ 1 / P.Lambda1 := (div_pos one_pos hP.Lambda1_pos).le
  linarith

/-- The length leaf for the first stage. -/
private theorem lengths_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hP : P.Admissible) :
    let Sset := Readout.stageSetup (protocolData W.CS P N1 k) 0
    0 ≤ Sset.inp.blendLen / Sset.inp.Gam ∧ 0 ≤ Sset.inp.steerLen / Sset.inp.Gam ∧
    0 < Sset.inp.lamMax := by
  intro Sset
  have hG : 0 < Sset.inp.Gam := Gam_one_pos hP
  refine Stage1Leaves.lengths_of_pos Sset hG ?_ ?_ ?_
  · change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen
    rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_blendLen]; exact zero_le_one
  · change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.steerLen
    rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_steerLen]
    have : 0 ≤ 1 / P.Lambda1 := (div_pos one_pos hP.Lambda1_pos).le
    linarith
  · change 0 < (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax
    rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_lamMax]
    exact mul_pos (mul_pos hP.cLam_pos hP.Lambda1_pos)
      (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
        (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three])))

/-- The fit leaf for the first stage when `taMax` is the growth time. -/
private theorem fit_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists}
    (hW : W.Valid) (hP : P.Admissible) (hN1 : 0 < N1) (hL1 : 1 ≤ logGain P N1 k 1)
    (hRt : R.taMax (protocolData W.CS P N1 k) 0 =
      Real.log ((Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target /
          -(Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.seed) /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    0 < R.taMax pd 0 ∧
      R.taMax pd 0 + Sset.inp.blendLen / Sset.inp.Gam + Sset.inp.steerLen / Sset.inp.Gam ≤
        Sset.inp.horizon := by
  intro pd Sset
  obtain ⟨heq, -, -, -⟩ := taMax_one_facts (W := W) (k := k) hP hN1 hL1
  obtain ⟨hpos, hfit, -, -⟩ := horizon_one_facts (k := k) hW hP hL1
  rw [hRt, heq]
  exact ⟨hpos, hfit⟩

/-- Well-formedness of the growth box of the first stage, an empty list on `growthArcOne`. -/
private theorem wfG_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hP : P.Admissible)
    (hRg : R.growth (protocolData W.CS P N1 k) 0 = [])
    (hRgC : R.growthC (protocolData W.CS P N1 k) 0 = growthArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    (R.gBoxes pd 0).WellFormed ((Readout.stageSetup pd 0).U pd.th) := by
  intro pd
  have hn : (R.gBoxes pd 0).n = 0 := by
    change (R.growth pd 0).length = 0
    rw [hRg]; rfl
  obtain ⟨-, hdet, hlen, hz2⟩ := thresholds_inst (W := W) (N1 := N1) (k := k) hP
  exact Stage1Leaves.wellFormed_of_arc hn hRgC (Stage1Readout.P_zero W P N1 k).1 hdet hlen hz2

/-- Well-formedness of the blend box of the first stage, an empty list on `blendArcOne`. -/
private theorem wfB_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hP : P.Admissible)
    (hRb : R.blend (protocolData W.CS P N1 k) 0 = [])
    (hRbC : R.blendC (protocolData W.CS P N1 k) 0 = blendArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    (R.bBoxes pd 0).WellFormed ((Readout.stageSetup pd 0).U pd.th) := by
  intro pd
  have hn : (R.bBoxes pd 0).n = 0 := by
    change (R.blend pd 0).length = 0
    rw [hRb]; rfl
  obtain ⟨-, hdet, hlen, hz2⟩ := thresholds_inst (W := W) (N1 := N1) (k := k) hP
  exact Stage1Leaves.wellFormed_of_arc hn hRbC (Stage1Readout.P_zero W P N1 k).1 hdet hlen hz2

/-- The first stage of the protocol has regular inputs. -/
private theorem regularInputs_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) (hN1 : 0 < N1) :
    let pd := protocolData W.CS P N1 k
    RegularInputs pd.pr pd.th (Readout.stageSetup pd 0) := by
  intro pd
  obtain ⟨-, hNl, -, -, -⟩ := Stage1Readout.P_zero W P N1 k
  refine ⟨?_, ?_, ?_, (Gam_one_pos hP).le, ?_, (horizon_one_facts (k := k) hW hP hL1).2.2.2⟩
  · rw [Protocol.protocolData_pr]; exact profileFacts_of_admissible hP
  · exact (thresholds_inst (W := W) (N1 := N1) (k := k) hP).1
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [hNl]; exact hN1.ne'
  · change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Lam
    rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_Lam]; exact hP.Lambda1_pos.le

/-- The initial growth leaf for the first stage. -/
private theorem initG_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) (hN1 : 0 < N1)
    (hRg : R.growth (protocolData W.CS P N1 k) 0 = [])
    (hRgC : R.growthC (protocolData W.CS P N1 k) 0 = growthArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    (R.gBoxes pd 0).InRecovered (Readout.stageSetup pd 0).x0 := by
  intro pd
  have hn : (R.gBoxes pd 0).n = 0 := by
    change (R.growth pd 0).length = 0
    rw [hRg]; rfl
  exact Stage1Leaves.initG_head (growthData_one (W := W) (k := k) hP hN1) hn hRgC
    (horizon_one_facts (k := k) hW hP hL1).2.2.1

/-- The growth list of the first stage is empty, so no recovery leaf has an index. -/
private theorem recoverG_noIndex {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hRg : R.growth (protocolData W.CS P N1 k) 0 = []) (n : ℕ)
    (hn : n < (R.growth (protocolData W.CS P N1 k) 0).length) : False := by grind

/-- The compact growth recovery for the first stage. -/
private theorem recoverG_compact_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hP : P.Admissible) (hN1 : 0 < N1)
    (hRgC : R.growthC (protocolData W.CS P N1 k) 0 = growthArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    (R.gBoxes pd 0).RecoverCompact (StageField.growthField pd.pr Sset.P) (Sset.U pd.th)
      Sset.tin Sset.thor
      Sset.x0 :=
  Stage1Leaves.recoverG_compact_head (growthData_one (W := W) (k := k) hP hN1) hRgC

/-- The hit leaf for the first stage. -/
private theorem hits_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) (hN1 : 0 < N1)
    (hRt : R.taMax (protocolData W.CS P N1 k) 0 =
      Real.log ((Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target /
          -(Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.seed) /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    (∀ t ∈ Icc Sset.tin Sset.thor, (R.gBoxes pd 0).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th Sset.tin < Sset.inp.target ∧
      Sset.inp.target ≤ Sset.growthAmp pd.pr pd.th (Sset.tin + R.taMax pd 0) ∧
      StrictMonoOn (Sset.growthAmp pd.pr pd.th) (Icc Sset.tin Sset.thor) := by
  intro pd Sset hrec hsol
  obtain ⟨heq, h0, hlow, hreach⟩ := taMax_one_facts (W := W) (k := k) hP hN1 hL1
  obtain ⟨_, hfit, _, _⟩ := horizon_one_facts (k := k) hW hP hL1
  rw [hRt]
  refine Stage1Leaves.hits_head (growthData_one (W := W) (k := k) hP hN1) (R.gBoxes pd 0)
      hlow hreach h0 ?_
    hrec hsol
  change Sset.tin + _ ≤ Sset.tin + Sset.inp.horizon
  rw [heq]
  have := (lengths_inst (W := W) (N1 := N1) (k := k) hP)
  linarith [this.1, this.2.1]

/-- The hit time of the first stage lies between its planting and its horizon end. -/
theorem ta_mem_one {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := by
  intro pd Sset
  refine ODE.hitTime_mem ?_
  change Sset.tin ≤ Sset.tin + Sset.inp.horizon
  linarith [(horizon_one_facts (k := k) hW hP hL1).2.2.1]

/-- The target of the first stage is nonnegative. -/
private theorem target_one_nonneg {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (hN1 : 0 < N1) :
    0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target := by
  rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_target]
  exact (Real.rpow_pos_of_pos hN1 _).le

/-- The initial blend leaf for the first stage. -/
private theorem initB_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists}
    (hW : W.Valid) (hP : P.Admissible) (hL1 : 1 ≤ logGain P N1 k 1) (hN1 : 0 < N1)
    (hRgC : R.growthC (protocolData W.CS P N1 k) 0 = growthArcOne (protocolData W.CS P N1 k))
    (hRb : R.blend (protocolData W.CS P N1 k) 0 = [])
    (hRbC : R.blendC (protocolData W.CS P N1 k) 0 = blendArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    (∀ t ∈ Icc Sset.tin Sset.thor, (R.gBoxes pd 0).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    (R.bBoxes pd 0).InRecovered (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) := by
  intro pd _
  have hn : (R.bBoxes pd 0).n = 0 := by
    change (R.blend pd 0).length = 0
    rw [hRb]; rfl
  exact Stage1Leaves.initB_head (growthData_one (W := W) (k := k) hP hN1) hRgC hn hRbC
      (ta_mem_one hW hP hL1)
    (target_one_nonneg hN1) (horizon_one_facts (k := k) hW hP hL1).2.2.2

/-- The blend list of the first stage is empty, so no recovery leaf has an index. -/
private theorem recoverB_noIndex {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hRb : R.blend (protocolData W.CS P N1 k) 0 = []) (n : ℕ)
    (hn : n < (R.blend (protocolData W.CS P N1 k) 0).length) : False := by grind

/-- The compact blend recovery for the first stage. -/
private theorem recoverB_compact_inst {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {R : StageBoxLists} (hW : W.Valid) (hP : P.Admissible)
    (hL1 : 1 ≤ logGain P N1 k 1) (hN1 : 0 < N1)
    (hRgC : R.growthC (protocolData W.CS P N1 k) 0 = growthArcOne (protocolData W.CS P N1 k))
    (hRbC : R.blendC (protocolData W.CS P N1 k) 0 = blendArcOne (protocolData W.CS P N1 k)) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd 0
    (∀ t ∈ Icc Sset.tin Sset.thor, (R.gBoxes pd 0).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    (R.bBoxes pd 0).RecoverCompact (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th)
      (Sset.t1 pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) := by
  intro pd _
  exact Stage1Leaves.recoverB_compact_head (growthData_one (W := W) (k := k) hP hN1) hRgC hRbC
    (ta_mem_one hW hP hL1) (target_one_nonneg hN1)

/-- In `OneStanding`, `N1 > 0`. -/
private theorem N1_pos_of_oneStanding {d : LeafData} (h : OneStanding d) : 0 < d.N1 :=
  zero_lt_one.trans h.hN1

/-- The length leaf of the first stage in `OneStanding`. -/
theorem firstStage_lengths {d : LeafData} (h : OneStanding d) : AtStage.Lengths d 0 :=
  lengths_inst (W := d.W) (N1 := d.N1) (k := d.k) h.hP

/-- The regular inputs leaf of the first stage in `OneStanding`. -/
theorem firstStage_regularInputs {d : LeafData} (h : OneStanding d) : AtStage.RegularInputs d 0 :=
  regularInputs_inst (W := d.W) (k := d.k) h.hW h.hP h.hL1 (N1_pos_of_oneStanding h)

/-- The fit leaf of the first stage in `OneStanding`. -/
theorem firstStage_fit {d : LeafData} {R : LeafData → StageBoxLists} (h : OneStanding d)
    (hRt : (R d).taMax d.pd 0 =
      Real.log ((Readout.stageSetup d.pd 0).inp.target / -(Readout.stageSetup d.pd 0).inp.seed) /
        (Readout.stageSetup d.pd 0).inp.Gam) : AtStage.Fit R d 0 :=
  fit_inst (W := d.W) (k := d.k) h.hW h.hP (N1_pos_of_oneStanding h) h.hL1 hRt

/-- The growth well-formedness leaf of the first stage, for the empty list on the growth arc. -/
theorem firstStage_growthWellFormed {d : LeafData} {R : LeafData → StageBoxLists}
    (h : OneStanding d)
    (hRg : (R d).growth d.pd 0 = [])
    (hRgC : (R d).growthC d.pd 0 = growthArcOne d.pd) : AtStage.WfG R d 0 :=
  wfG_inst (W := d.W) (N1 := d.N1) (k := d.k) h.hP hRg hRgC

/-- The blend well-formedness leaf of the first stage, for the empty list on the blend arc. -/
theorem firstStage_blendWellFormed {d : LeafData} {R : LeafData → StageBoxLists} (h : OneStanding d)
    (hRb : (R d).blend d.pd 0 = [])
    (hRbC : (R d).blendC d.pd 0 = blendArcOne d.pd) :
    AtStage.WfB R d 0 :=
  wfB_inst (W := d.W) (N1 := d.N1) (k := d.k) h.hP hRb hRbC

/-- The initial growth leaf of the first stage in `OneStanding`. -/
theorem firstStage_initGrowth {d : LeafData} {R : LeafData → StageBoxLists} (h : OneStanding d)
    (hRg : (R d).growth d.pd 0 = [])
    (hRgC : (R d).growthC d.pd 0 = growthArcOne d.pd) : AtStage.InitG R d 0 :=
  initG_inst (W := d.W) (k := d.k) h.hW h.hP h.hL1 (N1_pos_of_oneStanding h) hRg hRgC

/-- The lower growth recovery leaves of the first stage hold vacuously. -/
theorem firstStage_recoverGrowthLower {d : LeafData} {R : LeafData → StageBoxLists} (n : ℕ)
    (hRg : (R d).growth d.pd 0 = []) : AtStage.RecoverGLower R n d 0 :=
  fun hn ↦ (recoverG_noIndex hRg n hn).elim

/-- The upper growth recovery leaves of the first stage hold vacuously. -/
theorem firstStage_recoverGrowthUpper {d : LeafData} {R : LeafData → StageBoxLists} (n : ℕ)
    (hRg : (R d).growth d.pd 0 = []) : AtStage.RecoverGUpper R n d 0 :=
  fun hn ↦ (recoverG_noIndex hRg n hn).elim

/-- The compact growth recovery leaf of the first stage in `OneStanding`. -/
theorem firstStage_recoverGrowthCompact {d : LeafData} {R : LeafData → StageBoxLists}
    (h : OneStanding d)
    (hRgC : (R d).growthC d.pd 0 = growthArcOne d.pd) : AtStage.RecoverGCompact R d 0 :=
  recoverG_compact_inst (W := d.W) (k := d.k) h.hP (N1_pos_of_oneStanding h) hRgC

/-- The hit leaf of the first stage in `OneStanding`. -/
theorem firstStage_hits {d : LeafData} {R : LeafData → StageBoxLists} (h : OneStanding d)
    (hRt : (R d).taMax d.pd 0 =
      Real.log ((Readout.stageSetup d.pd 0).inp.target / -(Readout.stageSetup d.pd 0).inp.seed) /
        (Readout.stageSetup d.pd 0).inp.Gam) : AtStage.Hits R d 0 :=
  hits_inst (W := d.W) (k := d.k) h.hW h.hP h.hL1 (N1_pos_of_oneStanding h) hRt

/-- The initial blend leaf of the first stage in `OneStanding`. -/
theorem firstStage_initBlend {d : LeafData} {R : LeafData → StageBoxLists} (h : OneStanding d)
    (hRgC : (R d).growthC d.pd 0 = growthArcOne d.pd)
    (hRb : (R d).blend d.pd 0 = [])
    (hRbC : (R d).blendC d.pd 0 = blendArcOne d.pd) :
    AtStage.InitB R d 0 :=
  fun hrec _ ↦ initB_inst (W := d.W)
    (k := d.k) h.hW h.hP h.hL1 (N1_pos_of_oneStanding h) hRgC hRb hRbC hrec

/-- The lower blend recovery leaves of the first stage hold vacuously. -/
theorem firstStage_recoverBlendLower {d : LeafData} {R : LeafData → StageBoxLists} (n : ℕ)
    (hRb : (R d).blend d.pd 0 = []) : AtStage.RecoverBLower R n d 0 :=
  fun hn ↦ (recoverB_noIndex hRb n hn).elim

/-- The upper blend recovery leaves of the first stage hold vacuously. -/
theorem firstStage_recoverBlendUpper {d : LeafData} {R : LeafData → StageBoxLists} (n : ℕ)
    (hRb : (R d).blend d.pd 0 = []) : AtStage.RecoverBUpper R n d 0 :=
  fun hn ↦ (recoverB_noIndex hRb n hn).elim

/-- The compact blend recovery leaf of the first stage in `OneStanding`. -/
theorem firstStage_recoverBlendCompact {d : LeafData} {R : LeafData → StageBoxLists}
    (h : OneStanding d)
    (hRgC : (R d).growthC d.pd 0 = growthArcOne d.pd)
    (hRbC : (R d).blendC d.pd 0 = blendArcOne d.pd) :
    AtStage.RecoverBCompact R d 0 :=
  fun hrec _ ↦ recoverB_compact_inst (W := d.W)
    (k := d.k) h.hW h.hP h.hL1 (N1_pos_of_oneStanding h) hRgC hRbC hrec

end Stage1LeavesHeads
end StageAux
end Skeleton
end AffineCore
