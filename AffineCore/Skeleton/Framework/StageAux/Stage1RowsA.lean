/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.InstanceFacts
public import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
public import AffineCore.Skeleton.Framework.StageAux.Stage1GrowthExists
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerFrame
import AffineCore.Skeleton.Framework.StageAux.Stage1Isometry
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerRecover
import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
import AffineCore.Skeleton.Framework.StageAux.Stage1Arcsin
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.Stage1Cores
public import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Skeleton.Framework.StageAux.Stage2GrowthExists
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAux.Junction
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
# Propositions 4.6, 4.7 and 4.8 for the first stage

Under the growth hypotheses `GrowthHyps` the first stage is explicit: its trajectory up to `t1` is
the growth curve `run` from the seed with rate `sigma0 sin s*` and slope `N1 / sqrt A0`, it hits the
target at `ta = 1 + logGain 1 / Gam`, and the readout satisfies Proposition 4.7
(`firstStageGrowth_of_growthHyps`). Along every run the first flow map is the rotation by `psi`
(`traj_rot_branch`), which gives Proposition 4.6 on the first window
(`firstStageFrame_before_landing_of_solvesOn`) and, with the explicit second growth, up to `tA 2`
(`firstStageFrame_of_conclusions`). Under the steer hypotheses `SteerHyps` the record of a steer
run, `RecordOnSteer`, gives Proposition 4.8 (`firstStageSteerAt_of_recordOnSteer`,
`firstStageSteer_of_conclusions`). Both hypothesis bundles follow from the letters
(`growthHyps_of_letters`, `steerHyps_of_letters`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1RowsA

/-- The hypotheses of the explicit first growth: `A0 > 0`, `0 < s* ≤ π/2` with `sin s* > 0` and
`cos s* > 1/2`, `Lambda1 > 0`, `N1 > 1`, `CS ≥ 1`, first log gain at least `1`, the profile facts
and `eta = 1` on `[1, ∞)`. -/
structure GrowthHyps (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : Prop where
  /-- `A0 > 0`. -/
  A0_pos : 0 < P.A0
  /-- `s* > 0`. -/
  sStar_pos : 0 < P.sStar
  /-- `s* ≤ π/2`. -/
  sStar_le : P.sStar ≤ Real.pi / 2
  /-- `sin s* > 0`. -/
  sin_pos : 0 < Real.sin P.sStar
  /-- `cos s* > 1/2`. -/
  half_lt_cos : (1 : ℝ) / 2 < Real.cos P.sStar
  /-- `Lambda1 > 0`. -/
  Lambda1_pos : 0 < P.Lambda1
  /-- `N1 > 1`. -/
  one_lt_N1 : 1 < N1
  /-- `CS ≥ 1`. -/
  one_le_CS : 1 ≤ W.CS
  /-- The first log gain is at least `1`. -/
  one_le_L : 1 ≤ logGain P N1 k 1
  /-- The steer profiles satisfy `ProfileFacts`. -/
  profiles : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr
  /-- `eta = 1` on `[1, ∞)`. -/
  eta_one : ∀ y : ℝ, 1 ≤ y → P.eta y = 1

namespace GrowthHyps

/-- Under the growth hypotheses, `N1 > 0`. -/
private theorem N1_pos {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    0 < N1 := zero_lt_one.trans h.one_lt_N1

/-- Under the growth hypotheses, `sigma0 > 0`. -/
private theorem sigma0_pos {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    0 < P.sigma0 := Real.sqrt_pos.mpr h.A0_pos

/-- Under the growth hypotheses, the first rate `sigma0 sin s*` is positive. -/
theorem gam_pos {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    0 < P.sigma0 * Real.sin P.sStar := mul_pos h.sigma0_pos h.sin_pos

/-- Under the growth hypotheses, the first stage has the explicit growth data with slope
`N1 / sqrt A0`. -/
private theorem existsData {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    Stage1GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) P.sStar
      (P.sigma0 * Real.sin P.sStar)
      (N1 / Real.sqrt P.A0) := by
  obtain ⟨hp, hN, -, -, hA0⟩ := Stage1Readout.P_zero W P N1 k
  exact
    { p_eq := hp
      A0_pos := by rw [hA0]; exact h.A0_pos
      N_ne := by rw [hN]; exact h.N1_pos.ne'
      gam_eq := by rw [hA0]; rfl
      u0_eq := by rw [hN, hA0]
      x0_eq := Stage1Readout.x0_zero W P N1 k h.A0_pos h.N1_pos.le h.sin_pos.ne'
      detLo_lt := (Stage1Readout.th_facts W P N1 k).2.1
      lenLo_lt := (Stage1Readout.th_facts W P N1 k).2.2.1
      z2Lo_lt := (Stage1Readout.th_facts W P N1 k).2.2.2.trans_lt h.half_lt_cos }

/-- Under the growth hypotheses, the first stage has regular inputs. -/
theorem regularInputs {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) := by
  obtain ⟨-, hN, -, -, -⟩ := Stage1Readout.P_zero W P N1 k
  refine
    { profiles := h.profiles
      thresholds := (Stage1Readout.th_facts W P N1 k).1
      freq := fun i ↦ ?_
      Gam_nonneg := ?_
      Lam_nonneg := ?_
      blend_nonneg := ?_ }
  · have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    rw [hN]; exact h.N1_pos.ne'
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam
    rw [Stage1Readout.inputs_zero_Gam]; exact h.gam_pos.le
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Lam
    rw [Stage1Readout.inputs_zero_Lam]; exact h.Lambda1_pos.le
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).blendLen /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam
    rw [Stage1Readout.inputs_zero_blendLen, Stage1Readout.inputs_zero_Gam]
    exact div_nonneg zero_le_one h.gam_pos.le

end GrowthHyps

/-- The explicit growth run of the first stage from time `1`. -/
@[expose] def run (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) : StageState 1 :=
  Stage1GrowthExists.growthCurve (N1 / Real.sqrt P.A0) (thetaSeed P N1 k 1)
    (P.sigma0 * Real.sin P.sStar) 1 t

/-- The run has angle `0`. -/
private theorem run_psi (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    (run P N1 k t).psi = 0 := rfl

/-- The run has the identity flow map. -/
private theorem run_M (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    (run P N1 k t).M 0 = ContinuousLinearMap.id ℝ R2 := rfl

/-- Along the run, `Theta = thetaSeed 1 · e^{sigma0 sin s* (t - 1)}`. -/
private theorem run_Theta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    (run P N1 k t).Theta 0 = thetaSeed P N1 k 1 *
      Real.exp (P.sigma0 * Real.sin P.sStar * (t - 1)) := rfl

/-- Along the run, `Omega = (N1 / sqrt A0) Theta`. -/
private theorem run_Omega (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    (run P N1 k t).Omega 0 =
      N1 / Real.sqrt P.A0 * (thetaSeed P N1 k 1 *
        Real.exp (P.sigma0 * Real.sin P.sStar * (t - 1))) := rfl

/-- Under the growth hypotheses, the trajectory of the first stage is the run up to `t1`. -/
theorem traj_eq_run {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    ∀ t ∈ Icc (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t =
      run P N1 k t :=
  Stage1GrowthExists.traj_eq h.existsData h.regularInputs

/-- Under the growth hypotheses, the virtual growth run is the run. -/
private theorem virtualGrowth_eq_run {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) {T : ℝ} :
    ∀ t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin T,
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).virtualGrowth
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t =
      run P N1 k t :=
  Stage1GrowthExists.virtualGrowth_eq h.existsData h.regularInputs

/-- Under the growth hypotheses, the first seed is negative. -/
private theorem thetaSeed_neg {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    thetaSeed P N1 k 1 < 0 := by
  unfold thetaSeed
  exact neg_neg_of_pos (Real.rpow_pos_of_pos h.N1_pos _)

/-- `-thetaSeed 1 · e^{logGain 1} = N1^{β - 1}`, the target. -/
private theorem seed_exp_logGain {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    -thetaSeed P N1 k 1 * Real.exp (logGain P N1 k 1) = N1 ^ (beta - 1) := by
  unfold thetaSeed logGain seedSlack
  rw [neg_neg, show N P N1 1 = N1 from rfl, mul_comm (((k 1 : ℕ) : ℝ) + 5 + beta) (Real.log N1),
    ← Real.rpow_def_of_pos h.N1_pos, ← Real.rpow_add h.N1_pos]
  congr 1
  ring

/-- Minus the first seed is below the target. -/
private theorem seed_lt_target {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    -thetaSeed P N1 k 1 < N1 ^ (beta - 1) := by
  unfold thetaSeed seedSlack beta
  rw [neg_neg, show N P N1 1 = N1 from rfl]
  apply (Real.rpow_lt_rpow_left_iff h.one_lt_N1).mpr
  have : (0 : ℝ) ≤ (k 1 : ℕ) := Nat.cast_nonneg _
  linarith

/-- The growth amplitude of the first stage is `-thetaSeed 1 · e^{sigma0 sin s* (t - 1)}`. -/
private theorem growthAmp_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k)
    {T t : ℝ}
    (ht : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin T) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).growthAmp
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t =
      -thetaSeed P N1 k 1 * Real.exp (P.sigma0 * Real.sin P.sStar * (t - 1)) := by
  unfold Protocol.StageSetup.growthAmp Readings.Pamp
  rw [virtualGrowth_eq_run h t ht, show (Fin.last 0 : Fin 1) = 0 from rfl, run_Theta, neg_mul]

/-- The first hit time is `1 + logGain 1 / (sigma0 sin s*)`. -/
private theorem ta_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      1 + logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) := by
  have hγ := h.gam_pos
  have hL : 0 ≤ logGain P N1 k 1 := zero_le_one.trans h.one_le_L
  have hthor : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).thor =
      1 + W.CS * (logGain P N1 k 1 + 1 + (1 + 1 / P.Lambda1)) /
      (P.sigma0 * Real.sin P.sStar) := by rfl
  have hmem : 1 + logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) ∈
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).thor := by
    rw [hthor]
    refine ⟨le_add_of_nonneg_right (div_nonneg hL hγ.le), ?_⟩
    have h1 : logGain P N1 k 1 ≤ W.CS * (logGain P N1 k 1 + 1 + (1 + 1 / P.Lambda1)) := by
      have : 0 ≤ 1 + (1 + 1 / P.Lambda1) := by have := h.Lambda1_pos; positivity
      nlinarith [h.one_le_CS]
    simpa using div_le_div_of_nonneg_right h1 hγ.le
  unfold Protocol.StageSetup.ta
  apply ODE.hitTime_eq_of_first_hit (t₁ := 1 + logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar))
  · have hsol := Stage1GrowthExists.virtualGrowth_solvesOn
        (pr := (Protocol.protocolData W.CS P N1 k).pr) h.existsData h.regularInputs
      (T := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).thor)
        (hmem.1.trans hmem.2)
    exact StageAux.continuousOn_Pamp_of_solvesOn hsol (Fin.last 0)
  · rw [growthAmp_eq h
        (T := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).thor)
        ⟨le_rfl, hmem.1.trans hmem.2⟩]
    change -thetaSeed P N1 k 1 * Real.exp (P.sigma0 * Real.sin P.sStar * ((1 : ℝ) - 1)) <
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).target
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, Stage1Readout.inputs_zero_target]
    exact seed_lt_target h
  · exact hmem
  · rw [growthAmp_eq h hmem]
    change -thetaSeed P N1 k 1 * Real.exp (P.sigma0 * Real.sin P.sStar *
        (1 + logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) - 1)) =
          (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).target
    rw [Stage1Readout.inputs_zero_target, add_sub_cancel_left, mul_div_cancel₀ _ hγ.ne']
    exact seed_exp_logGain h
  · intro t ht
    rw [growthAmp_eq h
        (T := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).thor) ⟨ht.1,
          ht.2.le.trans hmem.2⟩]
    change _ < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).target
    rw [Stage1Readout.inputs_zero_target, ← seed_exp_logGain h]
    apply mul_lt_mul_of_pos_left _ (by have := thetaSeed_neg h; linarith)
    apply Real.exp_lt_exp.mpr
    have ht2 := ht.2
    have : P.sigma0 * Real.sin P.sStar * (t - 1) < P.sigma0 * Real.sin P.sStar *
        (logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar)) :=
      mul_lt_mul_of_pos_left (by linarith) hγ
    rwa [mul_div_cancel₀ _ hγ.ne'] at this

/-- The first blend ends one clock unit after the hit. -/
private theorem t1_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      1 + (logGain P N1 k 1 + 1) / (P.sigma0 * Real.sin P.sStar) := by
  rw [Stage1Readout.t1_zero_eq, ta_eq h, add_div, add_assoc]

/-- `tin ≤ ta ≤ t1` in the first stage. -/
theorem tin_le_ta_le_t1 {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [Stage1Readout.tin_zero, ta_eq h, Stage1Readout.t1_zero_eq, ta_eq h]
  have hγ := h.gam_pos
  exact ⟨le_add_of_nonneg_right (div_nonneg (zero_le_one.trans h.one_le_L) hγ.le),
    le_add_of_nonneg_right (div_nonneg zero_le_one hγ.le)⟩

/-- The amplitude of the run is the target at `ta` and `e` times the target at `t1`. -/
private theorem Pamp_run_ta_t1 {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    -(run P N1 k ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).Theta 0 =
      N1 ^ (beta - 1) ∧
      -(run P N1 k ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).Theta 0 =
        Real.exp 1 * N1 ^ (beta - 1) := by
  have hγ := h.gam_pos.ne'
  rw [run_Theta, run_Theta, ta_eq h, t1_eq h, add_sub_cancel_left, add_sub_cancel_left,
    mul_div_cancel₀ _ hγ, mul_div_cancel₀ _ hγ, Real.exp_add, ← seed_exp_logGain h]
  constructor <;> ring

/-- Proposition 4.7 for the readout, under the growth hypotheses and the stage index on the first
growth and blend. -/
theorem firstStageGrowth_of_growthHyps {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k)
    (hidx : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tOne 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k) := by
  have hγ := h.gam_pos
  have htin : (Protocol.readout W P N1 k).tIn 1 = 1 := Bridge.readout_tIn_one W P N1 k
  have ht1R : (Protocol.readout W P N1 k).tOne 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tOne_one W P N1 k
  have htaR : (Protocol.readout W P N1 k).tA 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tA_one W P N1 k
  have hΓ : (Protocol.readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar :=
    Stage1Readout.Gam_one W P N1 k
  have hσ : (Protocol.readout W P N1 k).sigma 0 = Real.sqrt P.A0 :=
    Stage1Readout.sigma_zero W P N1 k
  obtain ⟨hp, hNl, -, -, hA0⟩ := Stage1Readout.P_zero W P N1 k
  have hA' : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA0]; exact h.A0_pos
  have hN' : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.Nlay 0 ≠ 0 := by
    rw [hNl]; exact h.N1_pos.ne'
  have hN0 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.Nlay 0 := by
    rw [hNl]; exact h.N1_pos.le
  have hθ : ∀ t : ℝ, thetaSeed P N1 k 1 * Real.exp (P.sigma0 * Real.sin P.sStar * (t - 1)) ≠ 0 :=
    fun t ↦ mul_ne_zero (thetaSeed_neg h).ne (Real.exp_pos _).ne'
  have hrun : ∀ t : ℝ, (Protocol.readout W P N1 k).tIn 1 ≤ t →
      t ≤ (Protocol.readout W P N1 k).tOne 1 →
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t =
      run P N1 k t := by
    intro t h1 h2
    rw [htin] at h1
    rw [ht1R] at h2
    exact traj_eq_run h t ⟨h1, h2⟩
  obtain ⟨hta1, hta2⟩ := tin_le_ta_le_t1 h
  have hwin : (Protocol.readout W P N1 k).tIn 1 ≤ (Protocol.readout W P N1 k).tOne 1 := by
    rw [htin, ht1R]; exact le_trans hta1 hta2
  have htaI : (Protocol.readout W P N1 k).tA 1 ∈
      Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tOne 1) := by
    rw [htin, ht1R, htaR]; exact ⟨hta1, hta2⟩
  refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hidx_t := hidx t ht
    have hx := hrun t ht.1 ht.2
    obtain ⟨hf0, hf1⟩ := Stage1Readout.feedback_zero_one (Protocol.readout W P N1 k) P N1 k t
    refine ⟨hf0, hf1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hΓ0 :
          0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam := by
        exact hγ.le
      have hΛ0 :
          0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam := by
        change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Lam
        rw [Stage1Readout.inputs_zero_Lam]; exact h.Lambda1_pos.le
      have ht1' : t ≤ ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).t1 := by
        change t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        rw [← ht1R]; exact ht.2
      rw [Stage1Readout.psidot_eq W P N1 k ht.1 hidx_t, Stage1Controls.control_one_eq,
        Regularity.Zdot_eq_zero h.profiles hΓ0 hΛ0 ht1', zero_div, neg_zero]
    · rw [Stage1Readout.psi_eq W P N1 k ht.1 hidx_t, hx]
      rfl
    · rw [Stage1Readout.phi_one_eq W P N1 k hidx_t, hx]
      unfold Readings.ehat run Stage1GrowthExists.growthCurve
      rw [Stage1GrowthSet.zeta_arcState, hp, Mat2.unitVec_unitAt, (Mat2.unitAt_coord _).1,
        Real.arcsin_sin (by linarith [h.sStar_pos, Real.pi_pos]) h.sStar_le]
    · rw [Stage1Readout.acoef_one_eq W P N1 k ht.1 hidx_t,
          Stage1Readout.bcoef_one_eq W P N1 k hidx_t, hx, hΓ,
        Stage1Controls.acoef_mul_bcoef t hp (run_psi P N1 k t) (run_M P N1 k t) hN', hA0]
      change P.A0 * Real.sin P.sStar ^ 2 = (Real.sqrt P.A0 * Real.sin P.sStar) ^ 2
      rw [mul_pow, Real.sq_sqrt h.A0_pos.le]
    · rw [Stage1Readout.acoef_one_eq W P N1 k ht.1 hidx_t,
          Stage1Readout.bcoef_one_eq W P N1 k hidx_t, hx, hσ,
        Construction.Cascade.OrderChoice.N_one]
      have hu := Stage1Controls.ustar_eq (eta := P.eta) t hp (run_psi P N1 k t)
          (run_M P N1 k t) hA' hN0
        h.sin_pos.ne'
      unfold Readings.ustar at hu
      rw [hu, hNl, hA0]
    · rw [Stage1Readout.Theta_one_eq W P N1 k hidx_t,
          Stage1Readout.Theta_one_eq W P N1 k (hidx _ ⟨le_rfl, hwin⟩),
        hx, hrun _ le_rfl hwin, run_Theta, run_Theta, hΓ, htin, sub_self, mul_zero,
          Real.exp_zero, mul_one,
        mul_comm]
    · rw [Stage1Readout.Omega_one_eq W P N1 k hidx_t,
          Stage1Readout.Omega_one_eq W P N1 k (hidx _ ⟨le_rfl, hwin⟩),
        hx, hrun _ le_rfl hwin, run_Omega, run_Omega, hΓ, htin, sub_self, mul_zero,
          Real.exp_zero, mul_one]
      ring
    · rw [(Stage1Readout.derived_one_eq W P N1 k hidx_t).2.1]
      unfold Readings.Pamp
      rw [hx, run_Theta, hΓ, htin]
      ring
    · rw [(Stage1Readout.derived_one_eq W P N1 k hidx_t).2.2.1]
      unfold Readings.slope
      rw [hx, run_Omega, run_Theta, hσ, Construction.Cascade.OrderChoice.N_one,
          mul_div_cancel_right₀ _ (hθ t)]
  · rw [htaR, htin, hΓ, ta_eq h]
  · rw [(Stage1Readout.derived_one_eq W P N1 k (hidx _ htaI)).2.1]
    unfold Readings.Pamp
    rw [hrun _ htaI.1 htaI.2, htaR, (Pamp_run_ta_t1 h).1,
        Construction.Cascade.OrderChoice.N_one, neg_add_eq_sub]
  · rw [(Stage1Readout.derived_one_eq W P N1 k (hidx _ ⟨hwin, le_rfl⟩)).2.1]
    unfold Readings.Pamp
    rw [hrun _ hwin le_rfl, ht1R, (Pamp_run_ta_t1 h).2,
        Construction.Cascade.OrderChoice.N_one, neg_add_eq_sub]
  · rw [htin, hΓ, htaR, ta_eq h, inv_eq_one_div]
    have := div_le_div_of_nonneg_right h.one_le_L hγ.le
    linarith
  · intro t ht
    rw [Stage1Readout.ramp_one]
    apply h.eta_one
    rw [htin, hΓ, inv_eq_one_div] at ht
    have h1 : 1 / (P.sigma0 * Real.sin P.sStar) ≤ t - 1 := by linarith [ht.1]
    calc (1 : ℝ) = P.sigma0 * Real.sin P.sStar * (1 / (P.sigma0 * Real.sin P.sStar)) :=
        (mul_one_div_cancel hγ.ne').symm
      _ ≤ P.sigma0 * Real.sin P.sStar * (t - 1) := mul_le_mul_of_nonneg_left h1 hγ.le

/-- Proposition 4.6 at a time where the first flow map is `rot psi` and `|s* - psi| ≤ π/2`, for any
readout with the first-stage planting, scale and rate. -/
private theorem firstStageFrame_of_rot (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (t : ℝ)
    (hp : S.p 1 = Mat2.unitAt P.sStar)
    (hMinv : S.Minv 1 t = Mat2.transpose (Mat2.cotrans (S.M 1 t)))
    (hζ : S.zeta 1 t = Mat2.cotrans (S.M 1 t) (S.p 1))
    (hφ : S.phi 1 t = Real.arcsin ((Mat2.unitVec (S.zeta 1 t)) 0))
    (hσ : S.sigma 0 = Real.sqrt P.A0) (hΓ : S.Gam P N1 k 1 = Real.sqrt P.A0 * Real.sin P.sStar)
    (hM : S.M 1 t = Mat2.rot (S.psi t)) (hbr : |P.sStar - S.psi t| ≤ Real.pi / 2) :
    StageAnalysis.FirstStageFrame P N1 k S t := by
  obtain ⟨hb1, hb2⟩ := abs_le.mp hbr
  have hzrot : S.zeta 1 t = Mat2.rot (S.psi t) (S.p 1) := by rw [hζ, hM, Stage1Basics.cotrans_rot]
  have hz : S.zeta 1 t = Mat2.unitAt (P.sStar - S.psi t) := by
    rw [hzrot, hp, Stage1Basics.rot_unitAt]
  have hnorm : ‖S.zeta 1 t‖ = 1 := by rw [hz, Stage1Basics.norm_unitAt]
  have hphi : S.phi 1 t = P.sStar - S.psi t := by
    rw [hφ, hz, Mat2.unitVec_unitAt, (Mat2.unitAt_coord _).1, Real.arcsin_sin hb1 hb2]
  have hth : S.thetaPair 0 1 t = P.sStar := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, StageAux.Bridge.thetaPair_zero_succ, hphi]; ring
  have hcalG : S.calG P N1 k 1 t = P.A0 * Real.sin P.sStar := by rw [Stage1Readout.calG_one, hth]
  have hin : inner ℝ (Mat2.perp (Mat2.unitAt (P.sStar - S.psi t))) (Mat2.unitAt (-S.psi t)) =
      Real.sin P.sStar := by
    rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2,
      (Mat2.unitAt_coord (P.sStar - S.psi t)).1, (Mat2.unitAt_coord (P.sStar - S.psi t)).2,
      (Mat2.unitAt_coord (-S.psi t)).1, (Mat2.unitAt_coord (-S.psi t)).2,
        Real.sin_neg, Real.cos_neg]
    have : Real.sin P.sStar = Real.sin ((P.sStar - S.psi t) + S.psi t) := by rw [sub_add_cancel]
    rw [this, Real.sin_add]
    ring
  refine ⟨hM, ?_, ?_, ?_, hzrot, hz, hnorm, ?_, hphi, hth, hcalG, ?_, ?_, ?_, ?_⟩
  · rw [hMinv, hM, Stage1Isometry.transpose_cotrans_rot]
  · rw [hM, Stage1Isometry.opNorm_rot]
  · rw [hMinv, hM, Stage1Isometry.transpose_cotrans_rot, Stage1Isometry.opNorm_rot]
  · unfold SkeletonReadout.rho; rw [hnorm, Real.log_one]
  · unfold SkeletonReadout.acoef SkeletonReadout.Gbelow
    rw [Finset.sum_range_one, ReadoutDict.readout_ramp_zero, one_mul]
    unfold SkeletonReadout.Aamp SkeletonReadout.ehat
    rw [ite_eq_left rfl, ite_eq_left rfl, hz, Stage1Basics.norm_unitAt, inner_neg_right,
        inner_smul_right, hin]
    ring
  · unfold SkeletonReadout.bcoef; rw [hz, (Mat2.unitAt_coord _).1, hphi]
  · rw [(Stage1Readout.ahat_bhat_one S P N1 k t).1, hcalG, hnorm, hσ, hΓ, one_mul,
        mul_div_right_comm,
      Real.div_sqrt]
  · rw [(Stage1Readout.ahat_bhat_one S P N1 k t).2, hz, (Mat2.unitAt_coord _).1, hphi]

/-- Proposition 4.6 for the protocol readout at such a time. -/
private theorem firstStageFrame_readout_of_rot (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (t : ℝ)
    (hM : (Protocol.readout W P N1 k).M 1 t = Mat2.rot ((Protocol.readout W P N1 k).psi t))
    (hbr : |P.sStar - (Protocol.readout W P N1 k).psi t| ≤ Real.pi / 2) :
    StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t :=
  firstStageFrame_of_rot P N1 k (Protocol.readout W P N1 k) t (Stage1Readout.p_one W P N1 k) rfl rfl
    rfl (Stage1Readout.sigma_zero W P N1 k) (Stage1Readout.Gam_one W P N1 k) hM hbr

/-- Along the first-stage trajectory, the flow map is `rot psi` and `|s* - psi| ≤ π/2`. -/
private theorem traj_rot_branch {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :
    ∀ t ∈ Icc (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).M 0 =
        Mat2.rot ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∧
        |P.sStar - ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi| <
        Real.pi / 2 := by
  obtain ⟨hp, -, -, -, -⟩ := Stage1Readout.P_zero W P N1 k
  have hx0 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin =
      Stage1GrowthSet.arcState (N1 / Real.sqrt P.A0) (thetaSeed P N1 k 1) := by
    rw [Protocol.traj_tin]; exact Stage1Readout.x0_zero W P N1 k h.A0_pos h.N1_pos.le h.sin_pos.ne'
  have hψa :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin).psi =
      0 := by rw [hx0]; rfl
  have hMa :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin).M 0 =
      ContinuousLinearMap.id ℝ R2 := by rw [hx0]; rfl
  have hframe := Stage1SteerFrame.frame (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      hp hsol hψa hMa
  have hs : |P.sStar| < Real.pi / 2 := by
    rw [abs_of_pos h.sStar_pos]
    rcases lt_or_eq_of_le h.sStar_le with hlt | heq
    · exact hlt
    · exfalso
      have hc := h.half_lt_cos
      rw [heq, Real.cos_pi_div_two] at hc
      norm_num at hc
  obtain ⟨hbr, -⟩ := Stage1SteerFrame.branch_of_Uopen (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (th := (Protocol.protocolData W.CS P N1 k).th) hp hsol hψa hMa subset_rfl
      (Stage1Readout.th_facts W P N1 k).1.z2 hs
  exact fun t ht ↦ ⟨(hframe t ht).1, hbr t ht⟩

/-- Proposition 4.6 on the whole window `[tIn 1, tB 1]` of the first layer. -/
private theorem firstStageFrame_before_landing_of_solvesOn {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} (h : GrowthHyps W P N1 k)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t := by
  have htin : (Protocol.readout W P N1 k).tIn 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin :=
    Stage1Readout.tIn_one_eq_tin W P N1 k
  have htB : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tB_one W P N1 k
  have hrb := traj_rot_branch h hsol
  intro t ht
  have ht' : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [← htin, ← htB]; exact ht
  obtain ⟨hMx, hbx⟩ := hrb t ht'
  rcases eq_or_lt_of_le ht.2 with heq | hlt
  · have htb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th := ht'.1.trans ht'.2
    obtain ⟨hψ, -, -, hM, -⟩ := Stage1Readout.at_tB_one W P N1 k hidxB htb
    obtain ⟨hMb, hbb⟩ := hrb _ ⟨htb, le_rfl⟩
    rw [heq, htB]
    exact firstStageFrame_readout_of_rot W P N1 k _ (by rw [hM, hψ, hMb]) (by rw [hψ]; exact hbb.le)
  · have hidx_t := hidx t ⟨ht.1, hlt⟩
    have hψ := Stage1Readout.psi_eq W P N1 k ht.1 hidx_t
    have hM := Stage1Readout.M_one_eq W P N1 k hidx_t
    exact firstStageFrame_readout_of_rot W P N1 k t (by rw [hM, hψ, hMx]) (by rw [hψ]; exact hbx.le)

/-- The hypotheses of the first steer: `sin s* ≤ zPlus ≤ 1/4`, `zeta2Lo ≤ sqrt (1 - zPlus^2)`,
`s* ≤ 1/8` and the support of `eta2` in `(0, 1)`. -/
structure SteerHyps (W : StageWindows) (P : DesignParams) : Prop where
  /-- `sin s* ≤ zPlus`. -/
  sin_le_zPlus : Real.sin P.sStar ≤ P.zPlus
  /-- `zPlus ≤ 1/4`. -/
  zPlus_le : P.zPlus ≤ 1 / 4
  /-- `zeta2Lo ≤ sqrt (1 - zPlus^2)`. -/
  zeta2Lo_le : W.zeta2Lo ≤ Real.sqrt (1 - P.zPlus ^ 2)
  /-- `s* ≤ 1/8`. -/
  sStar_le_eighth : P.sStar ≤ 1 / 8
  /-- The kick bump is supported in `(0, 1)`. -/
  eta2_support : tsupport P.eta2 ⊆ Ioo 0 1

/-- A readout `R` records the first-stage run with kick `l` during the steer: its times, scale and
rate are those of the stage, and its angle, amplitudes, covector, tilt, `bcoef` and stirring rate
are those of the run. -/
structure RecordOnSteer (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout) (l : ℝ) : Prop where
  /-- Readout time tOne 1 is the protocol stage-zero start of steer. -/
  tOne : R.tOne 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
  /-- Readout time tB 1 is the protocol stage-zero end of steer. -/
  tB : R.tB 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
  /-- The base gradient scale agrees with the protocol readout scale σ₀. -/
  sigma : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0
  /-- The first growth-clock rate is σ₀ sin s_*. -/
  Gam : R.Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar
  /-- On the closed steer interval, the readout angle equals the protocol family angle at kick
  l. -/
  psi : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th), R.psi t =
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi
  /-- On the closed steer interval, readout layer 1 temperature equals family component 0 at
  kick l. -/
  Theta : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th), R.Theta 1 t =
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Theta 0
  /-- On the closed steer interval, readout layer 1 vorticity equals family component 0 at kick
  l. -/
  Omega : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th), R.Omega 1 t =
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Omega 0
  /-- On the closed steer interval, readout covector 1 equals the covector read from family
  component 0. -/
  zeta : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th), R.zeta 1 t =
    Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0
  /-- On the closed steer interval, readout angle φ₁ is arcsin of the horizontal coordinate of
  the family unit covector. -/
  phi : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
    R.phi 1 t =
      Real.arcsin
      ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0) 0)
  /-- On the closed steer interval, readout coefficient b₁ equals the family coefficient of
  component 0. -/
  bcoef : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
    R.bcoef P N1 1 t = Readings.bcoef
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0
  /-- On the open steer interval, the readout stirring rate equals the feedback control
  evaluated along family kick l. -/
  psidot : ∀ t ∈ Ioo ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
    R.psidot t = StageField.control (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)

/-- The family readout with kick `l` records the run with kick `l`. -/
private theorem recordOnSteer_family (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℝ) (h1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    RecordOnSteer W P N1 k (Protocol.familyReadout W P N1 k 1 l) l := by
  have hI : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).tIn 1 ≤ t ∧ t ≤ (Protocol.readout W P N1 k).tB 1 := fun t ht ↦
    ⟨by rw [Stage1Readout.tIn_one_eq_tin]; exact h1.trans ht.1,
      by rw [Stage1Readout.tB_one]; exact ht.2⟩
  obtain ⟨hG, -, _⟩ := Stage1Readout.family_Gam_one W P N1 k l
  exact
    { tOne := (Stage1Readout.family_tOne_sigma W P N1 k l).1
      tB := by
        rw [(Stage1Readout.family_times W P N1 k l).2.2.2.1]; exact Stage1Readout.tB_one W P N1 k
      sigma := (Stage1Readout.family_tOne_sigma W P N1 k l).2
      Gam := hG
      psi := fun t ht ↦ (Stage1Readout.family_fields W P N1 k l (hI t ht).1 (hI t ht).2).1
      Theta := fun t ht ↦ (Stage1Readout.family_fields W P N1 k l (hI t ht).1 (hI t ht).2).2.1
      Omega := fun t ht ↦ (Stage1Readout.family_fields W P N1 k l (hI t ht).1 (hI t ht).2).2.2.1
      zeta := fun t ht ↦ (Stage1Readout.family_fields W P N1 k l (hI t ht).1 (hI t ht).2).2.2.2.2.1
      phi := fun t ht ↦ (Stage1Readout.family_fields W P N1 k l (hI t ht).1 (hI t ht).2).2.2.2.2.2
      bcoef := fun t ht ↦ (Stage1Readout.family_derived W P N1 k l (hI t ht).1 (hI t ht).2).2.2.2
      psidot := fun t ht ↦ Stage1Readout.family_psidot W P N1 k l (hI t ⟨ht.1.le, ht.2.le⟩).1
        (hI t ⟨ht.1.le, ht.2.le⟩).2 }

/-- With the stage index facts, the protocol readout records the run at the landing root. -/
theorem recordOnSteer_readout (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (h1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (h2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1) :
    RecordOnSteer W P N1 k (Protocol.readout W P N1 k)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
  have htin := Stage1Readout.tIn_one_eq_tin W P N1 k
  have htB := Stage1Readout.tB_one W P N1 k
  have key : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).psi t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∧
        (Protocol.readout W P N1 k).Theta 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta 0 ∧
        (Protocol.readout W P N1 k).Omega 1 t =
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
            (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th t).Omega 0 ∧
        (Protocol.readout W P N1 k).zeta 1 t =
          Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 := by
    intro t ht
    have hlo : (Protocol.readout W P N1 k).tIn 1 ≤ t := by rw [htin]; exact h1.trans ht.1
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · obtain ⟨hψ, hΘ, hΩ, -, hζ⟩ := Stage1Readout.at_tB_one W P N1 k hidxB (h1.trans h2)
      rw [heq]; exact ⟨hψ, hΘ, hΩ, hζ⟩
    · have hi := hidx t ⟨hlo, by rw [htB]; exact hlt⟩
      exact ⟨Stage1Readout.psi_eq W P N1 k hlo hi, Stage1Readout.Theta_one_eq W P N1 k hi,
        Stage1Readout.Omega_one_eq W P N1 k hi, Stage1Readout.zeta_one_eq W P N1 k hi⟩
  exact
    { tOne := Stage1Readout.tOne_one W P N1 k
      tB := htB
      sigma := rfl
      Gam := Stage1Readout.Gam_one W P N1 k
      psi := fun t ht ↦ (key t ht).1
      Theta := fun t ht ↦ (key t ht).2.1
      Omega := fun t ht ↦ (key t ht).2.2.1
      zeta := fun t ht ↦ (key t ht).2.2.2
      phi := fun t ht ↦ by
        change Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta 1 t)) 0) = _
        rw [(key t ht).2.2.2]; rfl
      bcoef := fun t ht ↦ by
        change N P N1 1 * ((Protocol.readout W P N1 k).zeta 1 t) 0 = _
        rw [(key t ht).2.2.2, Construction.Cascade.OrderChoice.N_one,
            ← (Stage1Readout.P_zero W P N1 k).2.1]; rfl
      psidot := fun t ht ↦ by
        have hlo : (Protocol.readout W P N1 k).tIn 1 ≤ t := by rw [htin]; exact h1.trans ht.1.le
        exact Stage1Readout.psidot_eq W P N1 k hlo (hidx t ⟨hlo, by rw [htB]; exact ht.2⟩) }

/-- The stage-1 steer coefficient vanishes on a final stretch of the stage window. -/
private theorem Zsteer_zero_near_tb {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} (h : GrowthHyps W P N1 k) (hS : SteerHyps W P) (l : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th - δ ≤ t →
        StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t =
          0 := by
  have hγ := h.gam_pos
  have hs := h.sin_pos
  have hcl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock =
      ⟨P.sigma0 * Real.sin P.sStar, P.Lambda1⟩ := Stage1Readout.clock_zero W P N1 k
  have he : (Protocol.protocolData W.CS P N1 k).pr.eta = P.eta := rfl
  have he' : (Protocol.protocolData W.CS P N1 k).pr.eta2 = P.eta2 := rfl
  have htbeq := Stage1Run.tb0_eq W P N1 k
  obtain ⟨δ₀, hδ₀, hvan⟩ := Junction.eta2_right_vanish_of_tsupport hS.eta2_support
  have hΛ := h.Lambda1_pos
  refine ⟨min δ₀ 1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)),
    div_pos (lt_min hδ₀ one_pos) (mul_pos hΛ hγ), fun t ht ↦ ?_⟩
  rw [htbeq] at ht
  have hmin1 : min δ₀ 1 ≤ 1 := min_le_right _ _
  have hmin0 : min δ₀ 1 ≤ δ₀ := min_le_left _ _
  have h1 : (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) -
      min δ₀ 1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) ≤
        t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
        linarith [ht]
  have hσ0 : P.sigma0 ≠ 0 := h.sigma0_pos.ne'
  have hsn : Real.sin P.sStar ≠ 0 := hs.ne'
  have hΛne : P.Lambda1 ≠ 0 := hΛ.ne'
  have e1 : P.sigma0 * Real.sin P.sStar * ((1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) -
      min δ₀ 1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) =
        1 + (1 - min δ₀ 1) / P.Lambda1 := by
    cas
  have h2 : 1 + (1 - min δ₀ 1) / P.Lambda1 ≤
      P.sigma0 * Real.sin P.sStar *
      (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [← e1]; exact mul_le_mul_of_nonneg_left h1 hγ.le
  have h3 : 0 ≤ (1 - min δ₀ 1) / P.Lambda1 := div_nonneg (by linarith) hΛ.le
  have hA : 1 ≤ P.sigma0 * Real.sin P.sStar *
      (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    linarith
  have hB : 1 - δ₀ ≤ P.Lambda1 *
      (P.sigma0 * Real.sin P.sStar *
        (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) -
        1) := by
    have h4 : (1 - min δ₀ 1) / P.Lambda1 ≤
        P.sigma0 * Real.sin P.sStar *
        (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) - 1 := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hΛ.le
    have e2 : P.Lambda1 * ((1 - min δ₀ 1) / P.Lambda1) = 1 - min δ₀ 1 := by field_simp
    rw [e2] at h5
    linarith
  unfold StageField.Zsteer
  simp only [hcl, Protocol.StageSetup.frozenAt, Protocol.StageSetup.frozenWith, he, he']
  rw [h.eta_one _ hA, hvan _ hB]
  ring

/-- The derivative laws of Proposition 4.8 inside the steer window, for a readout that records
a steer run. -/
private theorem firstStageSteerAt_of_recordOnSteer_derivs {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} (h : GrowthHyps W P N1 k) (hS : SteerHyps W P) {R : SkeletonReadout}
    {l : ℝ}
    (SR : Stage1SteerRecover.SteerRun (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
        (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) P.sStar
        (P.sigma0 * Real.sin P.sStar)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax P.H2
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (hR : RecordOnSteer W P N1 k R l)
    (hz1R : (R.zeta 1 (R.tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hchi1R : ‖R.zeta 1 (R.tOne 1)‖ =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    ∀ t ∈ Ioo (R.tOne 1) (R.tB 1),
      R.psidot t = -(R.ZdotAt P N1 k 1 l t) / Real.cos (P.sStar - R.psi t) ∧
      (R.Theta 1 t ≠ 0 → HasDerivAt (R.Pamp 1)
        (R.Gam P N1 k 1 * StageAnalysis.firstStageSlope P N1 R t * R.Pamp 1 t) t) ∧
      HasDerivAt (R.Theta 1) (R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) * R.Omega 1 t) t ∧
      HasDerivAt (fun r ↦ R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) * R.Omega 1 r)
        (R.Gam P N1 k 1 ^ 2 * StageAnalysis.firstStagePrescription P N1 k R l t * R.Theta 1 t) t ∧
      (R.Theta 1 t ≠ 0 → HasDerivAt (StageAnalysis.firstStageSlope P N1 R)
        (R.Gam P N1 k 1 * (StageAnalysis.firstStagePrescription P N1 k R l t -
          StageAnalysis.firstStageSlope P N1 R t ^ 2)) t) := by
  have hγ := h.gam_pos
  have hs := h.sin_pos
  obtain ⟨hp, hNl, -, -, hA0⟩ := Stage1Readout.P_zero W P N1 k
  have hσ : P.sigma0 = Real.sqrt P.A0 := rfl
  have hA0σ : P.A0 = P.sigma0 ^ 2 := (Real.sq_sqrt h.A0_pos.le).symm
  have hsq : Real.sqrt P.A0 ≠ 0 := (Real.sqrt_pos.mpr h.A0_pos).ne'
  have hN1 : N1 ≠ 0 := h.N1_pos.ne'
  have hcZl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax *
      P.H2 ≤ P.zPlus := by
    change P.cLam * P.Lambda1 * Real.sin P.sStar * P.H2 ≤ P.zPlus
    unfold DesignParams.zPlus; exact le_of_eq (by ring)
  have RZd := fun t ↦ Stage1Readout.ZdotAt_one_eq W P N1 k R l t h.profiles hγ.ne' hR.tOne
    hR.sigma hz1R hchi1R
  have Rz := fun t ↦ Stage1Readout.firstStagePrescription_eq W P N1 k R l t hγ.ne' hR.tOne
    hR.sigma hz1R hchi1R
  have Rv := Stage1Readout.firstStageSlope_eq W P N1 k R hR.sigma
  have hfol := SR.follow
  have hpw := SR.psi_window (cZ := P.zPlus)
      (psiPlus := P.psiPlus) hS.sin_le_zPlus hcZl hS.zPlus_le le_rfl
  have hframe := Stage1SteerFrame.frame (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) hp SR.sol
      SR.psi_init SR.M_init
  have hsolW :
      ODE.SolvesOn (StageField.fieldWith (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)))
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
          (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) := SR.sol
  intro t ht
  rw [hR.tOne, hR.tB] at ht
  have htI : t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨ht.1.le, ht.2.le⟩
  obtain ⟨_, -, -⟩ := hpw t htI
  obtain ⟨_, -, -, -, hb⟩ := hfol t htI
  obtain ⟨-, -, -, hζ1c, -, hac, -⟩ := hframe t htI
  have hbZ : Readings.bcoef (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 =
      N1 * StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
        rw [hb, hNl]
  rw [hNl, hA0] at hac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hR.psidot t ht, Stage1Controls.control_one_eq, hζ1c, hR.psi t htI, RZd, neg_div]
  · intro hΘR
    have hΘ :
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Theta
        0 ≠ 0 := by rwa [hR.Theta t htI] at hΘR
    have hg := Along.hasDerivAt_Pamp hsolW ht 0
    have heq : ∀ s ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        R.Pamp 1 s = Readings.Pamp
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th l s) 0 := by
      intro s hs'; unfold SkeletonReadout.Pamp Readings.Pamp; rw [hR.Theta s hs']
    refine (ReadoutAlong.hasDerivAt_of_eqOn_Icc heq ht hg).congr_deriv ?_
    rw [hac, hR.Gam, Rv, heq t htI]
    unfold SkeletonReadout.slope Readings.Pamp
    rw [hR.Omega t htI, hR.Theta t htI, ← hσ, hA0σ]
    field_simp
  · have hg := Along.hasDerivAt_Theta hsolW ht 0
    refine (ReadoutAlong.hasDerivAt_of_eqOn_Icc hR.Theta ht hg).congr_deriv ?_
    rw [hac, hR.Gam, hR.sigma, Stage1Readout.sigma_zero, Construction.Cascade.OrderChoice.N_one,
        hR.Omega t htI, ← hσ, hA0σ]
    ring
  · have hg := (Along.hasDerivAt_Omega hsolW ht 0).const_mul
      (R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1))
    have heq : ∀ s ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) * R.Omega 1 s =
          R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
              (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th l s).Omega 0 := by
      intro s hs'; rw [hR.Omega s hs']
    refine (ReadoutAlong.hasDerivAt_of_eqOn_Icc heq ht hg).congr_deriv ?_
    rw [hbZ, hR.Gam, hR.sigma, Stage1Readout.sigma_zero,
        Construction.Cascade.OrderChoice.N_one, Rz,
        hR.Theta t htI, ← hσ]
    field_simp
  · intro hΘR
    have hΘ :
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Theta
        0 ≠ 0 := by rwa [hR.Theta t htI] at hΘR
    have hg := ((Along.hasDerivAt_slope hsolW ht 0 hΘ).const_mul (Real.sqrt P.A0)).div_const N1
    have heq : ∀ s ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        StageAnalysis.firstStageSlope P N1 R s =
          Real.sqrt P.A0 * Readings.slope
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) 0 /
          N1 := by
      intro s hs'
      rw [Rv]
      unfold SkeletonReadout.slope Readings.slope
      rw [hR.Omega s hs', hR.Theta s hs']
    refine (ReadoutAlong.hasDerivAt_of_eqOn_Icc heq ht hg).congr_deriv ?_
    rw [hbZ, hac, hR.Gam, Rz, heq t htI, ← hσ, hA0σ]
    field_simp

/-- Proposition 4.8 for a readout that records a steer run, under the growth and steer
hypotheses. -/
private theorem firstStageSteerAt_of_recordOnSteer {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} (h : GrowthHyps W P N1 k) (hS : SteerHyps W P) {R : SkeletonReadout} {l : ℝ}
    (SR : Stage1SteerRecover.SteerRun (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
        (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) P.sStar
        (P.sigma0 * Real.sin P.sStar)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax P.H2
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (hR : RecordOnSteer W P N1 k R l) :
    StageAnalysis.FirstStageSteerAt W P N1 k R l := by
  have hγ := h.gam_pos
  have hs := h.sin_pos
  have hcl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock =
      ⟨P.sigma0 * Real.sin P.sStar, P.Lambda1⟩ := Stage1Readout.clock_zero W P N1 k
  have hclG : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam =
      P.sigma0 * Real.sin P.sStar := by rw [hcl]
  have hclL : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 := by rw [hcl]
  have hΓ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam := by
    rw [hclG]; exact hγ
  have hΛ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam := by
    rw [hclL]; exact h.Lambda1_pos
  obtain ⟨hp, hNl, -, -, hA0⟩ := Stage1Readout.P_zero W P N1 k
  have hσ : P.sigma0 = Real.sqrt P.A0 := rfl
  have hA0σ : P.A0 = P.sigma0 ^ 2 := (Real.sq_sqrt h.A0_pos.le).symm
  have hsq : Real.sqrt P.A0 ≠ 0 := (Real.sqrt_pos.mpr h.A0_pos).ne'
  have hN1 : N1 ≠ 0 := h.N1_pos.ne'
  have he : (Protocol.protocolData W.CS P N1 k).pr.eta = P.eta := rfl
  have he' : (Protocol.protocolData W.CS P N1 k).pr.eta2 = P.eta2 := rfl
  have hz1 := SR.z1_eq
  have hchi := SR.chi1_eq
  have htbeq := Stage1Run.tb0_eq W P N1 k
  have ht1tb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [htbeq]; exact le_add_of_nonneg_right
        (div_nonneg (by have := h.Lambda1_pos; positivity) hγ.le)
  have hcZl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax *
      P.H2 ≤ P.zPlus := by
    change P.cLam * P.Lambda1 * Real.sin P.sStar * P.H2 ≤ P.zPlus
    unfold DesignParams.zPlus; exact le_of_eq (by ring)
  have hz0 : 0 ≤ P.zPlus := hs.le.trans hS.sin_le_zPlus
  have hz1R : (R.zeta 1 (R.tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [hR.tOne, hR.zeta _ ⟨le_rfl, ht1tb⟩, Stage1Controls.zeta_eq_unitAt hp SR.M_init,
      (Mat2.unitAt_coord _).1]
    exact hz1.symm
  have hchi1R : ‖R.zeta 1 (R.tOne 1)‖ =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [hR.tOne, hR.zeta _ ⟨le_rfl, ht1tb⟩, Stage1Controls.zeta_eq_unitAt hp SR.M_init,
        Stage1Basics.norm_unitAt]
    exact hchi.symm
  have RZ := fun t ↦ Stage1Readout.ZsteerAt_one_eq W P N1 k R l t hγ.ne' hR.tOne hR.sigma
    hz1R hchi1R
  have Rτ := Stage1Readout.firstStageClock_eq W P N1 k R hR.tOne hR.sigma
  have Rz := fun t ↦ Stage1Readout.firstStagePrescription_eq W P N1 k R l t hγ.ne' hR.tOne
    hR.sigma hz1R hchi1R
  have Rv := Stage1Readout.firstStageSlope_eq W P N1 k R hR.sigma
  have hfol := SR.follow
  have hpw := SR.psi_window (cZ := P.zPlus)
      (psiPlus := P.psiPlus) hS.sin_le_zPlus hcZl hS.zPlus_le le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hR.tOne] at ht
    rw [RZ, Regularity.Zsteer_eq_z1 h.profiles hΓ0.le hΛ0.le
        (F := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) ht, hz1]
  · obtain ⟨δ, hδ, hv⟩ := Zsteer_zero_near_tb h hS l
    exact ⟨δ, hδ, fun t ht ↦ by rw [RZ]; exact hv t (by rwa [hR.tB] at ht)⟩
  · intro t ht
    rw [hR.tOne, hR.Gam] at ht
    have ht' : t ≤ ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l).t1 +
        1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam := by
      rw [hclG, ← inv_eq_one_div]; exact ht.2
    obtain ⟨e0, e1⟩ :=
      SR.prof.eta_range (P.sigma0 * Real.sin P.sStar *
          (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    have e0' :
        0 ≤
        P.eta (P.sigma0 * Real.sin P.sStar *
          (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) := e0
    have e1' :
        P.eta (P.sigma0 * Real.sin P.sStar *
          (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ≤
        1 := e1
    rw [Rz, Rτ, Stage1SteerMass.Zsteer_eq_first SR.prof hΓ0 hΛ0 _ ht', hz1, hclG]
    simp only [Protocol.StageSetup.frozenAt, Protocol.StageSetup.frozenWith, he]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ hs.ne']
    · exact div_nonneg (mul_nonneg hs.le (by linarith)) hs.le
    · rw [mul_div_cancel_left₀ _ hs.ne']; linarith
  · intro t ht
    rw [hR.tOne, hR.tB, hR.Gam] at ht
    have ht' :
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l).t1 +
        1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam ≤ t := by
      rw [hclG, ← inv_eq_one_div]; exact ht.1
    rw [Rz, Rτ, Stage1Readout.Lam_one,
        Stage1SteerMass.Zsteer_eq_dip SR.prof hΓ0 _ ht', hchi, hclG, hclL]
    change -((l : ℝ) * 1 * P.eta2
        (P.Lambda1 * (P.sigma0 * Real.sin P.sStar *
          (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) - 1))) /
        Real.sin P.sStar = _
    ring
  · intro t ht
    rw [hR.tOne, hR.tB] at ht
    obtain ⟨hsin, hζ0, hψ, hζ1, hb⟩ := hfol t ht
    obtain ⟨hM, hψI, hfloor⟩ := hpw t ht
    obtain ⟨habs, hle⟩ := Stage1SteerBridge.Zsteer_abs_le SR.prof SR.eta2_bound hΓ0 hΛ0
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      hz1 hs.le hchi SR.lam_nonneg SR.lam_le t
    have hZb := habs.trans (max_le hS.sin_le_zPlus hcZl)
    obtain ⟨hZl, hZu⟩ := abs_le.mp hZb
    have hφ : R.phi 1 t = Real.arcsin
        (StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
            (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th l) t) := by
      rw [hR.phi t ht, (Stage1Angles.ehat_coord hp hM).1, hsin]
    refine ⟨by rw [RZ]; exact hZb, by rw [RZ]; exact hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR.psi t ht, hψ, RZ]
    · rw [hR.psi t ht]; exact hψI.1
    · rw [hR.psi t ht]; exact hψI.2
    · rw [hφ, RZ]
    · rw [hφ]
      calc _ ≤ Real.arcsin P.zPlus := by
            rw [abs_le]
            constructor
            · rw [← Real.arcsin_neg]; exact Real.arcsin_le_arcsin hZl
            · exact Real.arcsin_le_arcsin hZu
        _ ≤ 6 / 5 * P.zPlus := Stage1Arcsin.arcsin_le_six_fifths_mul hz0 hS.zPlus_le
    · rw [hR.zeta t ht, hφ, Real.sin_arcsin (by linarith [hS.zPlus_le]) (by linarith [hS.zPlus_le])]
      exact hζ0
    · rw [hR.zeta t ht, RZ]; exact hζ0
    · rw [hR.zeta t ht, RZ]; exact hζ1
    · rw [hR.zeta t ht]; exact hS.zeta2Lo_le.trans hfloor
    · rw [hR.bcoef t ht, hb, hNl, Construction.Cascade.OrderChoice.N_one, RZ]
  · rw [hR.tOne, hR.psi _ ⟨le_rfl, ht1tb⟩]; exact SR.psi_init
  · have hΘ := SR.Theta_init.ne
    rw [Rv, hR.tOne]
    unfold SkeletonReadout.slope
    rw [hR.Omega _ ⟨le_rfl, ht1tb⟩, hR.Theta _ ⟨le_rfl, ht1tb⟩, SR.Omega_init, hNl, hA0,
      mul_div_cancel_right₀ _ hΘ]
    field_simp
  · exact firstStageSteerAt_of_recordOnSteer_derivs h hS SR hR hz1R hchi1R

/-- `cos s > 1/2` for `0 ≤ s ≤ 1/8`. -/
private theorem half_lt_cos_of_le_eighth {s : ℝ} (hs : s ≤ 1 / 8) (hs0 : 0 ≤ s) :
    (1 : ℝ) / 2 < Real.cos s := by
  cas

/-- For valid windows, an admissible compatible design and the schedule facts, the growth hypotheses
hold. -/
theorem growthHyps_of_letters (W : StageWindows) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ)
    (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hεs : εs ≤ 1)
    (hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) : GrowthHyps W P N1 k := by
  obtain ⟨hN1, -, h5, -, -⟩ := Stage1Run.schedule_at_one W P εs N1 k hSF
  obtain ⟨hL0, hLε, -, -, -, -⟩ := h5.1 1 le_rfl le_rfl
  have hs8 := hPW.sStar_le
  have hpi := Real.pi_gt_three
  exact
    { A0_pos := zero_lt_one.trans_le hP.one_le_A0
      sStar_pos := hP.sStar_pos
      sStar_le := by linarith
      sin_pos := Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith)
      half_lt_cos := half_lt_cos_of_le_eighth hs8 hP.sStar_pos.le
      Lambda1_pos := hP.Lambda1_pos
      one_lt_N1 := hN1
      one_le_CS := hW.CS_gt.le
      one_le_L := by nlinarith
      profiles := Protocol.profileFacts_of_admissible hP
      eta_one := hP.eta_one }

/-- For valid windows and an admissible compatible design, the steer hypotheses hold. -/
theorem steerHyps_of_letters (W : StageWindows) (P : DesignParams) (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) : SteerHyps W P := by
  have hcLam : 3 / 2 < P.cLam := hW.vbar_gt.trans hPW.vbar_lt_cLam
  have hH2 := hP.one_le_H2
  have hΛ := hPW.Lambda1_ge
  have hs8 := hPW.sStar_le
  have hpi := Real.pi_gt_three
  have hsin : 0 ≤ Real.sin P.sStar :=
    (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith [hP.sStar_pos])).le
  have hc1 : 1 ≤ P.cLam := by linarith
  have hcH : 1 ≤ P.cLam * P.H2 := one_le_mul_of_one_le_of_one_le hc1 hH2
  have hΛ1 : 1 ≤ P.Lambda1 := by nlinarith
  have hprod : 1 ≤ P.cLam * P.Lambda1 * P.H2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hΛ1) hH2
  have hz0 : 0 ≤ P.zPlus := by unfold DesignParams.zPlus; exact mul_nonneg (by nlinarith) hsin
  exact
    { sin_le_zPlus := by
        unfold DesignParams.zPlus
        nlinarith
      zPlus_le := hPW.zPlus_le
      zeta2Lo_le := by
        have h1 : W.zeta2Lo ≤ 15 / 16 := hW.zeta2Lo_lt.le
        have h2 : P.zPlus ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hz0 hPW.zPlus_le 2
        have h3 : (15 / 16 : ℝ) ≤ Real.sqrt (1 - P.zPlus ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith
        exact h1.trans h3
      sStar_le_eighth := hs8
      eta2_support := hP.eta2_support }

/-- Proposition 4.6 on the first window from the conclusions of the first stage. -/
theorem firstStageFrame_before_landing {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t :=
  firstStageFrame_before_landing_of_solvesOn h (StageAux.traj_solves hC) hidx hidxB

/-- Proposition 4.8 for the readout from the conclusions of the first stage. -/
theorem firstStageSteer_of_conclusions {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) (hS : SteerHyps W P) (hP : P.Admissible)
    {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1))
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1) :
    StageAnalysis.FirstStageSteer W P N1 k (Protocol.readout W P N1 k) := by
  obtain ⟨h01, h12, h23, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  have hsel := firstStageSteerAt_of_recordOnSteer h hS
    (Stage1Run.steerRun_of_conclusions W P hP hS.sStar_le_eighth N1 h.one_lt_N1.le k D hC _ hlam
      (hbox _ hlam))
    (recordOnSteer_readout W P N1 k (h01.le.trans h12) h23 hidx hidxB)
  refine ⟨Stage1Cores.steerArcsinStatement, ?_, fun lam hl ↦ ?_⟩
  · rw [Stage1Readout.lam_one]; exact hsel
  · rw [Stage1Readout.lamMax_one_eq_inputs] at hl
    exact firstStageSteerAt_of_recordOnSteer h hS
      (Stage1Run.steerRun_of_conclusions W P hP hS.sStar_le_eighth N1 h.one_lt_N1.le k D hC
        lam hl (hbox lam hl))
      (recordOnSteer_family W P N1 k lam (h01.le.trans h12))

/-- The first steer ends after it starts. -/
theorem t1_le_tb {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [Stage1Run.tb0_eq]
  exact le_add_of_nonneg_right (div_nonneg (by have := h.Lambda1_pos; positivity) h.gam_pos.le)

/-- Proposition 4.6 on `(tB 1, tA 2]` from the explicit second growth. -/
private theorem firstStageFrame_after_landing {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} (h : GrowthHyps W P N1 k) {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    {u γ : ℝ} (hE : Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1))
    (hidx : ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 1) :
    ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
      StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t := by
  intro t ht
  have htB : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tB_one W P N1 k
  have htA : (Protocol.readout W P N1 k).tA 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    StageAux.Bridge.readout_tA_succ W P N1 k 1
  have htin2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := rfl
  have hta1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    le_add_of_nonneg_right H.blend_nonneg
  have ht' : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨by rw [htin2, ← htB]; exact ht.1.le, by rw [htA] at ht; exact ht.2.trans hta1⟩
  have hq := Stage2GrowthExists.traj_eq hE H t ht'
  obtain ⟨htin1, ht1⟩ := tin_le_ta_le_t1 h
  obtain ⟨hMb, hbb⟩ := traj_rot_branch h (StageAux.traj_solves hC)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ⟨htin1.trans (ht1.trans (t1_le_tb h)), le_rfl⟩
  have hx0M : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0.M 0 =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M 0 := by
    rfl
  have hx0ψ : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0.psi =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi := by
    rfl
  have hidx_t := hidx t ht
  have ht0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := by
    change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤ t
    exact (htin1.trans (ht1.trans (t1_le_tb h))).trans (by rw [← htB]; exact ht.1.le)
  have hM : (Protocol.readout W P N1 k).M 1 t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).M 0 :=
    StageAux.Bridge.readout_M_eq W P N1 k hidx_t 0
  have hψ : (Protocol.readout W P N1 k).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi :=
    StageAux.Bridge.readout_psi_eq W P N1 k ht0 hidx_t
  apply firstStageFrame_readout_of_rot W P N1 k t
  · rw [hM, hψ, hq, Stage2GrowthExists.quietCurve_M_zero,
        Stage2GrowthExists.quietCurve_psi, hx0M, hx0ψ, hMb]
  · rw [hψ, hq, Stage2GrowthExists.quietCurve_psi, hx0ψ]; exact hbb.le

/-- Proposition 4.6 on `[tIn 1, tA 2]`. -/
theorem firstStageFrame_of_conclusions {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : GrowthHyps W P N1 k)
    {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    {u γ : ℝ} (hE : Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1))
    (hidx0 : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (hidx1 : ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 1) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tA 2),
      StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t := by
  intro t ht
  by_cases hle : t ≤ (Protocol.readout W P N1 k).tB 1
  · exact firstStageFrame_before_landing h hC hidx0 hidxB t ⟨ht.1, hle⟩
  · exact firstStageFrame_after_landing h hC hE H hidx1 t ⟨lt_of_not_ge hle, ht.2⟩

end Stage1RowsA
end StageAux
end Skeleton
end AffineCore
