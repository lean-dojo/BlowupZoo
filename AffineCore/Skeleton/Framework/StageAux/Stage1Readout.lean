/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge

import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Framework.InstanceFacts
public import AffineCore.Skeleton.Framework.StageAux.Stage1Plant
public import AffineCore.Skeleton.Statement.LemmaS.Stage1
import AffineCore.Skeleton.Construction.OrderChoice
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The readout of the first stage

We read the first stage of the protocol off its definitions. Its inputs are the tilt `s*`, the rate
`sigma0 sin s*`, the steering rate `Lambda1`, the kick range `cLam Lambda1 sin s*`, the seed and
target `N1^{β - 1}`, blend length `1`, steer length `1 + 1/Lambda1` and the horizon
`CS (logGain 1 + 1 + (1 + 1/Lambda1)) / (sigma0 sin s*)`. While the stage index is `0` the readout
quantities of layer `1` are those of the trajectory of stage `0`, and the family readout with kick
`l` reads the run with that kick. The first-stage variables of Lemma S (`stage1Tau`, `stage1V`,
`stage1Z`) are identified with the clock, the normalised slope and the prescribed horizontal
covector of the stage.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Readout

/-- The planting angle of the first stage is `s*`. -/
private theorem inputs_zero_sAngle (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).sAngle = P.sStar := by rfl

/-- The rate of the first stage is `sigma0 sin s*`. -/
theorem inputs_zero_Gam (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam =
      P.sigma0 * Real.sin P.sStar := by
  rfl

/-- The steering rate of the first stage is `Lambda1`. -/
theorem inputs_zero_Lam (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Lam = P.Lambda1 := by rfl

/-- The kick range of the first stage is `cLam Lambda1 sin s*`. -/
theorem inputs_zero_lamMax (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).lamMax =
      P.cLam * P.Lambda1 * Real.sin P.sStar := by
  rfl

/-- The seed of the first stage is `thetaSeed 1`. -/
theorem inputs_zero_seed (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).seed = thetaSeed P N1 k 1 := by
  rfl

/-- The target of the first stage is `N1^{β - 1}`. -/
theorem inputs_zero_target (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).target = N1 ^ (beta - 1) := by
  rfl

/-- The first blend has length `1`. -/
theorem inputs_zero_blendLen (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).blendLen = 1 := by rfl

/-- The first steer has length `1 + 1/Lambda1`. -/
theorem inputs_zero_steerLen (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).steerLen =
      1 + 1 / P.Lambda1 := by
  rfl

/-- The setup of the first stage carries its inputs. -/
theorem stageSetup_zero_inp (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp =
      Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0 := by rfl

/-- The clock of the first stage is `(sigma0 sin s*, Lambda1)`. -/
theorem clock_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock =
      ⟨P.sigma0 * Real.sin P.sStar, P.Lambda1⟩ := by
  rfl

/-- The readout scale `sigma 0` is `sqrt A0`. -/
theorem sigma_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).sigma 0 = Real.sqrt P.A0 :=
  StageAux.Bridge.readout_sigma_zero W P N1 k

/-- The readout rate of layer `1` is `sigma0 sin s*`. -/
theorem Gam_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by rfl

/-- The steering rate of layer `1` is `Lambda1`. -/
theorem Lam_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : SkeletonReadout.Lam P N1 k 1 =
    P.Lambda1 := by
  rfl

/-- The kick range of layer `1` is `cLam Lambda1 sin s*`. -/
theorem lamMax_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).lamMax P N1 k 1 = P.cLam * P.Lambda1 * Real.sin P.sStar := by rfl

/-- The readout kick range of layer `1` is that of the first stage inputs. -/
theorem lamMax_one_eq_inputs (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).lamMax P N1 k 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
  ReadoutDict.readout_lamMax_succ W P N1 k 0

/-- The tilt of layer `1` is `s*`. -/
theorem sTilt_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k 1 = P.sStar := by rfl

/-- Layer `1` is planted at the start of the first stage. -/
theorem tIn_one_eq_tin (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin :=
      StageAux.Bridge.readout_tIn_succ W P N1 k 0

/-- The first stage starts at time `1`. -/
theorem tin_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin = 1 := by rfl

/-- Layer `1` is planted at the planting time of stage `0`. -/
theorem tIn_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 1 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 :=
      StageAux.Bridge.readout_tIn_succ W P N1 k 0

/-- The hit time of layer `1` is that of the first stage. -/
theorem tA_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tA 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      StageAux.Bridge.readout_tA_succ W P N1 k 0

/-- The blend of layer `1` ends at `t1` of the first stage. -/
theorem tOne_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tOne 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      StageAux.Bridge.readout_tOne_succ W P N1 k 0

/-- The steer of layer `1` ends at `tb` of the first stage. -/
theorem tB_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      StageAux.Bridge.readout_tB_succ W P N1 k 0

/-- Layer `2` is planted at the end `tb` of the first stage. -/
theorem tIn_two (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      StageAux.Bridge.readout_tIn_succ W P N1 k 1

/-- Layer `2` is planted at the planting time of stage `1`. -/
theorem tIn_two_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 2 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 :=
      StageAux.Bridge.readout_tIn_succ W P N1 k 1

/-- The kick of layer `1` is the landing root of the first stage. -/
theorem lam_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).lam 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      StageAux.Bridge.readout_lam_succ W P N1 k 0

/-- The first blend ends one clock unit after the hit. -/
theorem t1_zero_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      1 / (P.sigma0 * Real.sin P.sStar) := by
  rfl

/-- The planting of the first stage: direction `unitAt s*`, frequency `N1`, time `1`, rate
`sigma0 sin s*` and amplitude `A0`. -/
theorem P_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.p 0 =
      Mat2.unitAt P.sStar ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.Nlay 0 = N1 ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.tin 0 = 1 ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.Gam 0 =
        P.sigma0 * Real.sin P.sStar ∧
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.A0 = P.A0 := by
  rw [Protocol.stageSetup_zero_P]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    Stage1Plant.planting_plant_zero (Protocol.protocolData W.CS P N1 k).H0.P
        (Mat2.unitAt (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.sAngle)
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Nlay
      (Protocol.protocolData W.CS P N1 k).H0.tin
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam
  refine ⟨?_, ?_, h3, ?_, h5⟩
  · rw [h1, stageSetup_zero_inp, inputs_zero_sAngle]
  · rw [h2]; rfl
  · rw [h4, stageSetup_zero_inp, inputs_zero_Gam]

/-- The planting direction of layer `1` is `unitAt s*`. -/
theorem p_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).p 1 = Mat2.unitAt P.sStar := by rfl

/-- For `A0 > 0`, the planted state of the first stage is the arc state with slope `N1 / sqrt A0`
and the seed. -/
theorem x0_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hA : 0 < P.A0)
    (hN : 0 ≤ N1) (hs : Real.sin P.sStar ≠ 0) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).x0 =
      Stage1GrowthSet.arcState (N1 / Real.sqrt P.A0) (thetaSeed P N1 k 1) := by
  obtain ⟨hp, hNl, -, -, hA0⟩ := P_zero W P N1 k
  rw [Protocol.stageSetup_zero_x0]
  have h := Stage1Plant.plantState_initial_eq_arcState (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp
      (P := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P) 1 1
      P.A0 P.sigma0 hp
    (by rw [hA0]; exact hA) (by rw [hNl]; exact hN) hs
  rw [hNl, hA0] at h
  exact h

/-- After the first planting, the protocol has started. -/
theorem H0_tin_le (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t) :
      (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := by
  rwa [Bridge.readout_tIn_one] at h1

/-- While the stage index is `0`, the readout angle is that of the first-stage trajectory. -/
theorem psi_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi :=
  StageAux.Bridge.readout_psi_eq W P N1 k (H0_tin_le W P N1 k h1) hidx

/-- While the stage index is `0`, `Theta 1` is that of the trajectory. -/
theorem Theta_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).Theta 1 t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta 0 :=
  StageAux.Bridge.readout_Theta_eq W P N1 k hidx 0

/-- While the stage index is `0`, `Omega 1` is that of the trajectory. -/
theorem Omega_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).Omega 1 t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Omega 0 :=
  StageAux.Bridge.readout_Omega_eq W P N1 k hidx 0

/-- While the stage index is `0`, the flow map of layer `1` is that of the trajectory. -/
theorem M_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).M 1 t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).M 0 :=
  StageAux.Bridge.readout_M_eq W P N1 k hidx 0

/-- While the stage index is `0`, the covector of layer `1` is that of the trajectory. -/
theorem zeta_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).zeta 1 t =
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 :=
  StageAux.Bridge.readout_zeta_eq W P N1 k hidx 0

/-- While the stage index is `0`, the tilt of layer `1` is the arcsine of the horizontal unit
covector of the trajectory. -/
theorem phi_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).phi 1 t =
      Real.arcsin
      ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0) 0) :=
  StageAux.Bridge.readout_phi_eq W P N1 k hidx 0

/-- While the stage index is `0`, `rho`, `Pamp`, `slope` and `Aamp` of layer `1` are those of the
trajectory. -/
theorem derived_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).rho 1 t =
      Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 ∧
      (Protocol.readout W P N1 k).Pamp 1 t =
        Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 ∧
      (Protocol.readout W P N1 k).slope 1 t =
        Readings.slope ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 ∧
      (Protocol.readout W P N1 k).Aamp P N1 1 t =
        Readings.Aamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 :=
  ⟨StageAux.Bridge.readout_rho_eq W P N1 k hidx 0, StageAux.Bridge.readout_Pamp_eq W P N1 k hidx 0,
    StageAux.Bridge.readout_slope_eq W P N1 k hidx 0,
      StageAux.Bridge.readout_Aamp_eq_Aamp W P N1 k hidx 0⟩

/-- While the stage index is `0` after the start, the stirring rate is the control of the first
stage. -/
theorem psidot_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).psidot t =
      StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) :=
  ReadoutDict.readout_psidot_eq_control W P N1 k (H0_tin_le W P N1 k h1) hidx

/-- The ramp of layer `1` is `eta (sigma0 sin s* (t - 1))`. -/
theorem ramp_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    (Protocol.readout W P N1 k).ramp P N1 k 1 t =
      P.eta (P.sigma0 * Real.sin P.sStar * (t - 1)) := by
  rfl

/-- The feedbacks indexed by `0` and `1` vanish. -/
theorem feedback_zero_one (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    S.feedback P N1 k 0 t = 0 ∧ S.feedback P N1 k 1 t = 0 := by
  unfold SkeletonReadout.feedback
  rw [Finset.Ico_eq_empty_of_le (Nat.zero_le _), Finset.Ico_self]
  simp only [Finset.sum_empty, neg_zero, zero_div, and_self]

/-- While the stage index is `0`, `bcoef 1` is that of the trajectory. -/
theorem bcoef_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).bcoef P N1 1 t =
      Readings.bcoef (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 :=
  ReadoutDict.readout_bcoef_succ W P N1 k hidx 0

/-- While the stage index is `0` after the start, `acoef 1` is that of the trajectory. -/
theorem acoef_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (Protocol.readout W P N1 k).acoef P N1 k 1 t =
      Readings.acoef P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P t
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 :=
  ReadoutDict.readout_acoef_succ W P N1 k (H0_tin_le W P N1 k h1) hidx 0 (fun i hi ↦
    absurd hi (Fin.not_lt_zero i))

/-- The effective gradient on layer `1` is `A0 sin (thetaPair 0 1)`. -/
theorem calG_one (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    S.calG P N1 k 1 t = P.A0 * Real.sin (S.thetaPair 0 1 t) := by
  unfold SkeletonReadout.calG
  rw [Finset.sum_range_one, ReadoutDict.readout_ramp_zero, one_mul]
  unfold SkeletonReadout.Aamp
  rw [ite_eq_left rfl]

/-- The normalised coefficients of layer `1`: `ahat = calG / (‖ζ‖ sigma 0)` and
`bhat = sigma 0 ζ_0`. -/
theorem ahat_bhat_one (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    S.ahat P N1 k 1 t = S.calG P N1 k 1 t / (‖S.zeta 1 t‖ * S.sigma 0) ∧
      S.bhat 1 t = S.sigma 0 * (S.zeta 1 t) 0 :=
  ⟨rfl, rfl⟩

/-- When the stage index at `tB 0` is `1`, the readout of layer `1` at the end of the first stage is
the trajectory's final state. -/
theorem at_tB_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
      (htb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    (Protocol.readout W P N1 k).psi
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi ∧
      (Protocol.readout W P N1 k).Theta 1
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).Theta 0 ∧
      (Protocol.readout W P N1 k).Omega 1
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).Omega 0 ∧
      (Protocol.readout W P N1 k).M 1
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M 0 ∧
      (Protocol.readout W P N1 k).zeta 1
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) 0 := by
  have ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 := htb
  exact ⟨StageAux.Bridge.readout_psi_at_tB W P N1 k ht hidx,
      StageAux.Bridge.readout_Theta_at_tB W P N1 k hidx 0,
    StageAux.Bridge.readout_Omega_at_tB W P N1 k hidx 0,
      StageAux.Bridge.readout_M_at_tB W P N1 k hidx 0,
    StageAux.Bridge.readout_zeta_at_tB W P N1 k hidx 0⟩

/-- The family readout of the first stage with kick `l` has the stage times, `T*`, scales and
planting vectors of the readout, and kick `l` for layer `1`. -/
theorem family_times (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) :
    (Protocol.familyReadout W P N1 k 1 l).tIn = (Protocol.readout W P N1 k).tIn ∧
      (Protocol.familyReadout W P N1 k 1 l).tA = (Protocol.readout W P N1 k).tA ∧
      (Protocol.familyReadout W P N1 k 1 l).tOne = (Protocol.readout W P N1 k).tOne ∧
      (Protocol.familyReadout W P N1 k 1 l).tB = (Protocol.readout W P N1 k).tB ∧
      (Protocol.familyReadout W P N1 k 1 l).Tstar = (Protocol.readout W P N1 k).Tstar ∧
      (Protocol.familyReadout W P N1 k 1 l).sigma = (Protocol.readout W P N1 k).sigma ∧
      (Protocol.familyReadout W P N1 k 1 l).p = (Protocol.readout W P N1 k).p ∧
      (Protocol.familyReadout W P N1 k 1 l).lam 1 = l := by
  obtain ⟨hp, h1, h2, h3, h4, h5, h6⟩ := Protocol.familyReadout_times W P N1 k 1 l
  exact ⟨h1, h2, h3, h4, h5, h6, hp, Protocol.familyReadout_lam_self W P N1 k Nat.one_pos l⟩

/-- The family readout has rate `sigma0 sin s*`, kick range `cLam Lambda1 sin s*` and
`sigma 0 = sqrt A0`. -/
theorem family_Gam_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) :
    (Protocol.familyReadout W P N1 k 1 l).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar ∧
      (Protocol.familyReadout W P N1 k 1 l).lamMax P N1 k 1 =
        P.cLam * P.Lambda1 * Real.sin P.sStar ∧
      (Protocol.familyReadout W P N1 k 1 l).sigma 0 = Real.sqrt P.A0 := by
  have hs : (Protocol.familyReadout W P N1 k 1 l).sigma = (Protocol.readout W P N1 k).sigma :=
    (family_times W P N1 k l).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold SkeletonReadout.Gam; rw [hs]; exact Gam_one W P N1 k
  · unfold SkeletonReadout.lamMax; rw [hs]; exact lamMax_one W P N1 k
  · rw [hs]; exact sigma_zero W P N1 k

/-- A time in `[tIn 1, tB 1]` lies in the window of stage `0`. -/
private theorem window_of (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t) (h2 : t ≤ (Protocol.readout W P N1 k).tB 1) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t ∧
    t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 := ⟨h1, h2⟩

/-- On the window of the first stage, the family readout of layer `1` reads the run with kick
`l`. -/
theorem family_fields (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t) (h2 : t ≤ (Protocol.readout W P N1 k).tB 1) :
    (Protocol.familyReadout W P N1 k 1 l).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∧
      (Protocol.familyReadout W P N1 k 1 l).Theta 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th l t).Theta 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).Omega 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th l t).Omega 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).M 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).M 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).zeta 1 t =
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).phi 1 t =
        Real.arcsin
          ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
              (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th l t) 0) 0) :=
  ⟨StageAux.Bridge.familyReadout_psi_eq W P N1 k l (window_of W P N1 k h1 h2),
    StageAux.Bridge.familyReadout_Theta_eq W P N1 k l (window_of W P N1 k h1 h2) 0,
    StageAux.Bridge.familyReadout_Omega_eq W P N1 k l (window_of W P N1 k h1 h2) 0,
    StageAux.Bridge.familyReadout_M_eq W P N1 k l (window_of W P N1 k h1 h2) 0,
    StageAux.Bridge.familyReadout_zeta_eq W P N1 k l (window_of W P N1 k h1 h2) 0,
    StageAux.Bridge.familyReadout_phi_eq W P N1 k l (window_of W P N1 k h1 h2) 0⟩

/-- On the window, the stirring rate of the family readout is the control of the first stage at kick
`l`. -/
theorem family_psidot (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t) (h2 : t ≤ (Protocol.readout W P N1 k).tB 1) :
    (Protocol.familyReadout W P N1 k 1 l).psidot t =
      StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) := by
  rw [StageAux.Bridge.familyReadout_psidot_eq W P N1 k l (window_of W P N1 k h1 h2)]
  rfl

/-- On the window, `rho`, `Pamp`, `slope` and `bcoef` of the family readout are those of the run. -/
theorem family_derived (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) {t : ℝ}
    (h1 : (Protocol.readout W P N1 k).tIn 1 ≤ t) (h2 : t ≤ (Protocol.readout W P N1 k).tB 1) :
    (Protocol.familyReadout W P N1 k 1 l).rho 1 t =
      Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).Pamp 1 t =
        Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).slope 1 t =
        Readings.slope ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).bcoef P N1 1 t =
        Readings.bcoef (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) 0 := by
  obtain ⟨-, hΘ, hΩ, -, hζ, -⟩ := family_fields W P N1 k l h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SkeletonReadout.rho Readings.rho; rw [hζ]
  · unfold SkeletonReadout.Pamp Readings.Pamp; rw [hΘ]
  · unfold SkeletonReadout.slope Readings.slope; rw [hΘ, hΩ]
  · unfold SkeletonReadout.bcoef Readings.bcoef; rw [hζ, (P_zero W P N1 k).2.1,
        Construction.Cascade.OrderChoice.N_one]

/-- With the frozen values of the first stage, the readout `ZsteerAt` of layer `1` is the stage
`Zsteer`. -/
theorem ZsteerAt_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout) (l t : ℝ) (hΓ : P.sigma0 * Real.sin P.sStar ≠ 0)
    (htOne : R.tOne 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hsig : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0)
    (hz1 : (R.zeta 1 (R.tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hchi1 : ‖R.zeta 1 (R.tOne 1)‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    R.ZsteerAt P N1 k 1 l t =
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
  have hG : R.Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by
    unfold SkeletonReadout.Gam
    rw [hsig, StageAux.Bridge.readout_sigma_zero]
    unfold stageRate stageTilt
    rw [ite_eq_left le_rfl]
  unfold SkeletonReadout.ZsteerAt StageField.Zsteer
  rw [hz1, hchi1, hG, Lam_one, htOne, clock_zero, ReadoutDict.steer_dip_arg hΓ]
  rfl

/-- With the frozen values of the first stage, the readout `ZdotAt` of layer `1` is the stage
`Zdot`. -/
theorem ZdotAt_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout) (l t : ℝ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hΓ : P.sigma0 * Real.sin P.sStar ≠ 0)
    (htOne : R.tOne 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hsig : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0)
    (hz1 : (R.zeta 1 (R.tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hchi1 : ‖R.zeta 1 (R.tOne 1)‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    R.ZdotAt P N1 k 1 l t = StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
  have hG : R.Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by
    unfold SkeletonReadout.Gam
    rw [hsig, StageAux.Bridge.readout_sigma_zero]
    unfold stageRate stageTilt
    rw [ite_eq_left le_rfl]
  rw [Regularity.Zdot_eq hpr, clock_zero]
  unfold SkeletonReadout.ZdotAt
  rw [hz1, hchi1, hG, Lam_one, htOne, ReadoutDict.steer_dip_arg hΓ]
  have he : (Protocol.protocolData W.CS P N1 k).pr.eta = P.eta := rfl
  have he' : (Protocol.protocolData W.CS P N1 k).pr.eta2 = P.eta2 := rfl
  simp only [Protocol.StageSetup.frozenAt, Protocol.StageSetup.frozenWith, he, he']
  ring

/-- The family readout has `tOne 1 = t1` of the first stage and `sigma 0` of the readout. -/
theorem family_tOne_sigma (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) :
    (Protocol.familyReadout W P N1 k 1 l).tOne 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.familyReadout W P N1 k 1 l).sigma 0 = (Protocol.readout W P N1 k).sigma 0 := by
  obtain ⟨-, -, h3, -, -, h5, -, -⟩ := family_times W P N1 k l
  rw [h3, h5]
  exact ⟨tOne_one W P N1 k, rfl⟩

/-- The first-stage clock of Lemma S is `sigma0 sin s* (t - t1)`. -/
theorem firstStageClock_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout)
    (htOne : R.tOne 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hsig : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0) (t : ℝ) :
    LemmaS.firstStageClock P N1 k R t =
      P.sigma0 * Real.sin P.sStar *
      (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
  unfold LemmaS.firstStageClock SkeletonReadout.Gam
  rw [hsig, StageAux.Bridge.readout_sigma_zero, htOne]
  unfold stageRate stageTilt
  rw [ite_eq_left le_rfl]

/-- The first-stage normalised slope of Lemma S is `sqrt A0 · slope / N1`. -/
theorem firstStageSlope_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout)
    (hsig : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0) (t : ℝ) :
    LemmaS.firstStageSlope P N1 R t = Real.sqrt P.A0 * R.slope 1 t / N1 := by
  unfold LemmaS.firstStageSlope
  rw [hsig, sigma_zero]
  rfl

/-- The first-stage horizontal covector variable of Lemma S is the prescribed `Zsteer`. -/
theorem firstStagePrescription_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout)
    (l t : ℝ) (hΓ : P.sigma0 * Real.sin P.sStar ≠ 0)
    (htOne : R.tOne 1 = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hsig : R.sigma 0 = (Protocol.readout W P N1 k).sigma 0)
    (hz1 : (R.zeta 1 (R.tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hchi1 : ‖R.zeta 1 (R.tOne 1)‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    LemmaS.firstStagePrescription P N1 k R l t =
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t /
        Real.sin P.sStar := by
  unfold LemmaS.firstStagePrescription
  rw [ZsteerAt_one_eq W P N1 k R l t hΓ htOne hsig hz1 hchi1]

/-- The thresholds of the protocol are nonnegative with `detLo < 1`, `lenLo < 1` and
`z2Lo ≤ 1/2`. -/
theorem th_facts (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.protocolData W.CS P N1 k).th.Nonneg ∧ (Protocol.protocolData W.CS P N1 k).th.detLo <
      1 ∧ (Protocol.protocolData W.CS P N1 k).th.lenLo < 1 ∧
      (Protocol.protocolData W.CS P N1 k).th.z2Lo ≤ 1 / 2 := by
  refine ⟨Protocol.thresholdsOfRecord_nonneg, ?_, ?_, ?_⟩
  · change (1 : ℝ) / 2 < 1; norm_num
  · change (1 : ℝ) / 4 < 1; norm_num
  · change (1 : ℝ) / 8 ≤ 1 / 2; norm_num

end Stage1Readout
end StageAux
end Skeleton
end AffineCore
