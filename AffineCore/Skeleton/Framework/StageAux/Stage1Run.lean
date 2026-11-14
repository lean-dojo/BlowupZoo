/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics

public import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.Bridge
public import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.PlantBridge
public import AffineCore.Skeleton.Framework.StageAux.Stage1Plant
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerRecover
import AffineCore.Skeleton.Framework.StageAux.Stage1Landing
public import AffineCore.Design.Statement.LemmaS
public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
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
# The run of the first stage from its conclusions

We read the first stage off its inputs and its stage conclusions. The growth run is the arc state
`arcState (N1 / sigma0)` with `Theta = -N1^{-(k 1 + 6)} e^{sigma0 sin s* (t - tin)}`
(`virtualGrowth0_eq`), so the hit time satisfies `Gam (ta - tin) = logGain 1`. Every steer run is a
`SteerRun` (`steerRun_of_conclusions`). For valid windows and a compatible design the kick is small
(`dip_small`) and the normalised slope stays below `cv1 Gam` (`absw_bound_le`), and the log gain of
`Pamp` over the steer lies in `[1 + log 2, 2 + 1/Lambda1]` (`landing_gain_of_conclusions`).
-/

public section

noncomputable section

open Real Set MeasureTheory
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Run

open Protocol Protocol.StageSetup

/-- The rate of the first stage is `sigma0 sin s*`. -/
theorem inp0_Gam (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam = P.sigma0 * Real.sin P.sStar := by
  rfl

/-- The planting angle of the first stage is `s*`. -/
theorem inp0_sAngle (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.sAngle = P.sStar := by rfl

/-- The steering rate of the first stage is `Lambda1`. -/
theorem inp0_Lam (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Lam = P.Lambda1 := by rfl

/-- The kick range of the first stage is `cLam Lambda1 sin s*`. -/
theorem inp0_lamMax (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax =
      P.cLam * P.Lambda1 * Real.sin P.sStar := by rfl

/-- The first seed is `-N1^{-(k 1 + seedSlack)}`, the target `N1^{β - 1}` and the frequency `N1`. -/
theorem inp0_seed_target (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.seed =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target = N1 ^ (beta - 1) ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Nlay = N1 :=
  ⟨rfl, rfl, rfl⟩

/-- The first planting has direction `unitAt s*`, frequency `N1` and amplitude `A0`. -/
theorem P0_facts (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.p 0 = Mat2.unitAt P.sStar ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 = N1 ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 = P.A0 := by
  obtain ⟨hp, hN, -, -, hA⟩ := Stage1Plant.planting_plant_zero (protocolData W.CS P N1 k).H0.P
    (Mat2.unitAt (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.sAngle)
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Nlay (protocolData W.CS P N1 k).H0.tin
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam
  rw [inp0_sAngle] at hp
  exact ⟨hp, hN, hA⟩

/-- The first steer lasts `(1 + 1/Lambda1) / (sigma0 sin s*)`. -/
theorem tb0_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th +
        (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) := by rfl

/-- For an admissible design, `sin s* > 0`, `sigma0 > 0` and the first rate is positive. -/
theorem rate_pos {P : DesignParams} (hP : P.Admissible) :
    0 < Real.sin P.sStar ∧ 0 < P.sigma0 ∧ 0 < P.sigma0 * Real.sin P.sStar := by
  have h2 : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
  have h1 : 0 < P.sigma0 := by
    unfold DesignParams.sigma0
    exact Real.sqrt_pos.mpr (by linarith [hP.one_le_A0])
  exact ⟨h2, h1, mul_pos h1 h2⟩

/-- An arc state has zero angle, identity flow map, slope `u`, covector `unitAt s` of length `1`
with horizontal component `sin s`. -/
theorem pins_of_arcState (P : Planting 1) {s : ℝ} (hp : P.p 0 = Mat2.unitAt s) (u θ : ℝ) :
    (Stage1GrowthSet.arcState u θ).psi = 0 ∧
      (Stage1GrowthSet.arcState u θ).M 0 = ContinuousLinearMap.id ℝ R2 ∧
      (Stage1GrowthSet.arcState u θ).Theta 0 = θ ∧
      (Stage1GrowthSet.arcState u θ).Omega 0 = u * θ ∧
      Readings.zeta P (Stage1GrowthSet.arcState u θ) 0 = Mat2.unitAt s ∧
      (Readings.zeta P (Stage1GrowthSet.arcState u θ) 0) 0 = Real.sin s ∧
      ‖Readings.zeta P (Stage1GrowthSet.arcState u θ) 0‖ = 1 := by
  have hz : Readings.zeta P (Stage1GrowthSet.arcState u θ) 0 = Mat2.unitAt s := by
    rw [Stage1GrowthSet.zeta_arcState, hp]
  refine ⟨rfl, rfl, rfl, rfl, hz, ?_, ?_⟩
  · rw [hz]; exact (Mat2.unitAt_coord s).1
  · rw [hz]; exact Stage1Basics.norm_unitAt s

/-- The first growth run is the arc state `arcState (N1 / sigma0)` with
`Theta = -N1^{-(k 1 + seedSlack)} e^{sigma0 sin s* (t - tin)}`. -/
theorem virtualGrowth0_eq (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor,
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).virtualGrowth (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t =
        Stage1GrowthSet.arcState (N1 / P.sigma0)
          (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
            Real.exp (P.sigma0 * Real.sin P.sStar *
              (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))) := by
  intro t ht
  obtain ⟨hp, hN, hA⟩ := P0_facts W P N1 k
  obtain ⟨hseed, -, -⟩ := inp0_seed_target W P N1 k
  have hA0 : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA]; linarith [hP.one_le_A0]
  have hNne : (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 ≠ 0 := by
    rw [hN]; exact (one_pos.trans_le hN1).ne'
  have hN0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 := by
    rw [hN]; linarith
  have hsin : Real.sin P.sStar ≠ 0 := (rate_pos hP).1.ne'
  have hγ : Real.sqrt (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar =
      P.sigma0 * Real.sin P.sStar := by rw [hA]; rfl
  have hu : (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 /
      Real.sqrt (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 = N1 / P.sigma0 := by rfl
  have hx0 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).virtualGrowth
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin =
      Stage1GrowthSet.arcState
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 /
          Real.sqrt (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0)
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.seed := by
    rw [Protocol.StageSetup.virtualGrowth, ODE.flow_self, Protocol.stageSetup_zero_x0]
    exact Stage1Plant.plantState_initial_eq_arcState _ _ _ 1 P.A0 P.sigma0 hp hA0 hN0 hsin
  have h := Stage1Plant.run_eq_arcState (protocolData W.CS P N1 k).pr
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P hp hA0 hNne hγ hu
      hC.growth_solves _ hx0 t ht
  rw [h, hseed]

/-- The first growth amplitude is `N1^{-(k 1 + seedSlack)} e^{sigma0 sin s* (t - tin)}`. -/
private theorem growthAmp0_eq (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor,
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).growthAmp (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t =
        N1 ^ (-((k 1 : ℝ) + seedSlack)) *
          Real.exp (P.sigma0 * Real.sin P.sStar *
            (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
  intro t ht
  change Readings.Pamp _ (Fin.last 0) = _
  rw [Readings.Pamp, virtualGrowth0_eq W P hP N1 hN1 k D hC t ht, Stage1GrowthSet.Theta_arcState]
  ring

/-- `Gam (ta - tin) = logGain 1` in the first stage. -/
theorem Gam_mul_ta_sub_tin (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    P.sigma0 * Real.sin P.sStar *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin) =
      logGain P N1 k 1 := by
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hta := concl_ta_mem_Icc hC
  have h := growthAmp0_eq W P hP N1 hN1 k D hC _ hta
  rw [hC.hit, (inp0_seed_target W P N1 k).2.1, Real.rpow_def_of_pos hN1pos,
    Real.rpow_def_of_pos hN1pos, ← Real.exp_add, Real.exp_eq_exp] at h
  unfold logGain seedSlack at *
  unfold beta at *
  have hN : N P N1 1 = N1 := rfl
  rw [hN]
  linarith

/-- At `t1`, every run of the first stage is the arc state with the grown amplitude. -/
private theorem family0_t1_eq (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) =
      Stage1GrowthSet.arcState (N1 / P.sigma0)
        (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
          Real.exp (P.sigma0 * Real.sin P.sStar *
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th -
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))) := by
  obtain ⟨-, -, hΓ⟩ := rate_pos hP
  have hta := concl_ta_mem_Icc hC
  have ht1a : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    change _ ≤ _ + _ / _
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen = 1 from rfl,
      show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam = _ from inp0_Gam W P N1 k]
    have : 0 < 1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have ht1b : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := by
    have h1 := tb0_eq W P N1 k
    have h2 := hC.tb_le_thor
    have : 0 < (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) := by
      have := hP.Lambda1_pos
      positivity
    linarith
  have ht1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := ⟨hta.1.trans ht1a, ht1b⟩
  rw [hC.family_eq_pre l hl ⟨hta.1.trans ht1a, le_rfl⟩, Stage1Controls.preSteer_eq_virtualGrowth]
  exact virtualGrowth0_eq W P hP N1 hN1 k D hC _ ht1

/-- The times of the first stage are ordered `tin ≤ ta ≤ t1 ≤ tb ≤ thor`. -/
theorem times0 (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin <
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := by
  obtain ⟨-, -, hΓ⟩ := rate_pos hP
  have ht1a : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    change _ ≤ _ + _ / _
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen = 1 from rfl,
      show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam = _ from inp0_Gam W P N1 k]
    have : 0 < 1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have htb : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    rw [tb0_eq W P N1 k]
    have : 0 < (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) := by
      have := hP.Lambda1_pos
      positivity
    linarith
  exact ⟨tin_lt_ta hC, ht1a, htb, hC.tb_le_thor⟩

/-- From the conclusions of the first stage and `s* ≤ 1/8`, every steer run of the first stage is a
`SteerRun`. -/
theorem steerRun_of_conclusions (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (hs8 : P.sStar ≤ 1 / 8) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
    (hbox : ∀ t ∈ Icc
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    Stage1SteerRecover.SteerRun (protocolData W.CS P N1 k).pr
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).U (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l)
      P.sStar (P.sigma0 * Real.sin P.sStar)
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax P.H2
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
  obtain ⟨hp, hN, hA⟩ := P0_facts W P N1 k
  obtain ⟨hsin, _, hΓ⟩ := rate_pos hP
  obtain ⟨htin, hta, ht1, htb⟩ := times0 W P hP N1 k D hC
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have ht1mem : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor :=
    ⟨htin.le.trans hta, ht1.trans htb⟩
  have hfam := family0_t1_eq W P hP N1 hN1 k D hC l hl
  have hpre : (Readout.stageSetup (protocolData W.CS P N1 k) 0).preSteer
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) =
      Stage1GrowthSet.arcState (N1 / P.sigma0)
        (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
          Real.exp (P.sigma0 * Real.sin P.sStar *
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th -
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))) := by
    rw [Stage1Controls.preSteer_eq_virtualGrowth]
    exact virtualGrowth0_eq W P hP N1 hN1 k D hC _ ht1mem
  have hθneg : -(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
      Real.exp (P.sigma0 * Real.sin P.sStar *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) < 0 := by cas
  obtain ⟨pψ, pM, pΘ, pΩ, -, pz0, pnorm⟩ := pins_of_arcState
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P hp (N1 / P.sigma0)
    (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
      Real.exp (P.sigma0 * Real.sin P.sStar *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)))
  exact
    { hp := hp
      sol := (hC.family_solves l hl).mono (htin.le.trans hta) le_rfl
      psi_init := by rw [hfam]; exact pψ
      M_init := by rw [hfam]; exact pM
      Theta_init := by rw [hfam, pΘ]; exact hθneg
      Omega_init := by rw [hfam, pΩ, pΘ, hN, hA]; rfl
      prof := Stage1SteerMass.ProfileFacts.of_admissible hP
      eta_diff := hP.eta_smooth.differentiable (by simp)
      eta2_diff := hP.eta2_smooth.differentiable (by simp)
      eta2_bound := hP.eta2_bound
      A0_pos := by rw [hA]; linarith [hP.one_le_A0]
      N_pos := by rw [hN]; exact hN1pos
      sin_pos := hsin
      s_nonneg := hP.sStar_pos.le
      s_le := hs8
      rate := by rw [hA]; rfl
      Gam_eq := inp0_Gam W P N1 k
      Gam_pos := hΓ
      Lam_pos := by
        change 0 < (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Lam
        rw [inp0_Lam]; exact hP.Lambda1_pos
      t1_eq := rfl
      z1_eq := by
        change (Readings.zeta _ ((Readout.stageSetup (protocolData W.CS P N1 k) 0).preSteer
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th _) (Fin.last 0)) 0 = _
        rw [hpre]; exact pz0
      chi1_eq := by
        change ‖Readings.zeta _ ((Readout.stageSetup (protocolData W.CS P N1 k) 0).preSteer
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th _) (Fin.last 0)‖ = _
        rw [hpre]; exact pnorm
      lam_nonneg := hl.1
      lam_le := hl.2
      c_le := by rfl
      psi_box := hbox }

/-- For valid windows and a compatible design, the smallness quantity of the first kick is
bounded. -/
theorem dip_small_le (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar *
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax * P.H2 *
        (1 + (P.sigma0 * Real.sin P.sStar) *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
            (P.sigma0 * Real.sin P.sStar)))) *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
            (P.sigma0 * Real.sin P.sStar))) ^ 2 ≤ 2 / 3 := by
  rw [(P0_facts W P N1 k).2.2, inp0_lamMax,
    show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 from inp0_Lam W P N1 k]
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hσ2 : P.sigma0 ^ 2 = P.A0 := by
    unfold DesignParams.sigma0
    exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hcH : 3 / 2 ≤ P.cLam * P.H2 := by
    have h1 := hW.vbar_gt
    have h2 := hComp.vbar_lt_cLam
    have h3 := hP.one_le_H2
    nlinarith
  have hΛ3 : 3 ≤ P.Lambda1 := by linarith [hComp.Lambda1_ge]
  have e : P.A0 * Real.sin P.sStar * (P.cLam * P.Lambda1 * Real.sin P.sStar) * P.H2 *
        (1 + P.sigma0 * Real.sin P.sStar * (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))) *
        (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) ^ 2 =
      P.cLam * P.H2 / P.Lambda1 * (1 + 1 / P.Lambda1) := by
    rw [← hσ2]
    field_simp
  rw [e]
  have h1 : P.cLam * P.H2 / P.Lambda1 ≤ 1 / 2 := by
    rw [div_le_iff₀ hΛ]
    linarith [hComp.Lambda1_ge]
  have h2 : 1 + 1 / P.Lambda1 ≤ 4 / 3 := by
    have : 1 / P.Lambda1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hΛ3
    linarith
  have h0 : 0 ≤ P.cLam * P.H2 / P.Lambda1 := by positivity
  nlinarith

/-- For valid windows and a compatible design, the first kick satisfies the smallness condition of
the dip. -/
theorem dip_small (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar *
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax * P.H2 *
        (1 + (P.sigma0 * Real.sin P.sStar) *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
            (P.sigma0 * Real.sin P.sStar)))) *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
            (P.sigma0 * Real.sin P.sStar))) ^ 2 < 2 :=
  (dip_small_le W hW P hP hComp N1 k).trans_lt (by norm_num)

/-- The log gain of `Pamp` over the first steer lies in `[1 + log 2, 2 + 1/Lambda1]`. -/
theorem landing_gain_of_conclusions (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (beta - 1) ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 < 0 ∧
      Real.log
        (-((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 /
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) ∈
        Icc (1 + Real.log 2) (2 + 1 / P.Lambda1) := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hl := lam_mem_Icc hC
  have R := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl hbox
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have first := R.first_record
  obtain ⟨htd, hτ⟩ := R.td_facts hc
  obtain ⟨-, -, hlog2, hlog1⟩ := first.at_unit_time rfl htd hτ
  obtain ⟨hdip, ⟨_, hwhi⟩, -⟩ := R.dip_record hc
  have hsmall := dip_small W hW P hP hComp N1 k
  have hchi := R.dip_chi_window hc hsmall
  have hδ :
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0 < 0 := by
    intro t ht
    rw [hδ] at ht
    exact (hchi t ht).1
  have hroot :
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))))).Omega 0 = 0 := by
    rw [hδ]
    exact hC.lam_root
  obtain ⟨hmono, hup⟩ := Stage1Landing.P_window_at_root hdip hneg hroot
  rw [hδ] at hmono hup
  have hδlen : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) =
      1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by
    rw [htbeq]; ring
  have hxle :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) *
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) ≤ 1 / P.Lambda1 := by
    rw [hδlen]
    calc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) *
          (1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar)) ≤
          (P.sigma0 * Real.sin P.sStar) * (1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar)) :=
          mul_le_mul_of_nonneg_right hwhi (by positivity)
      _ = 1 / P.Lambda1 := by field_simp
  have hP1 :
      0 < -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 := by linarith [R.Theta_init]
  have hPd :
      0 < -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 := by
    have := (first.neg _ htd).1
    beta_reduce at this
    linarith
  have hup' :
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 ≤
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 *
      (1 + 1 / P.Lambda1) :=
    hup.trans (mul_le_mul_of_nonneg_left (by linarith [hxle]) hPd.le)
  obtain ⟨hglo, -, hghi⟩ := Stage1Landing.gain_at_root _ _ _ (1 / P.Lambda1) (Real.log 2) 1 hP1 hPd
    (by rw [neg_div_neg_eq]; exact hlog2) (by rw [neg_div_neg_eq]; exact hlog1) hmono hup'
    (by positivity)
  have hta_mem : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := concl_ta_mem_Icc hC
  have hΘa : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
        Real.exp ((P.sigma0 * Real.sin P.sStar) *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    rw [traj_ta hC, virtualGrowth0_eq W P hP N1 hN1 k D hC _ hta_mem,
        Stage1GrowthSet.Theta_arcState]
  have hΘ1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
        Real.exp ((P.sigma0 * Real.sin P.sStar) *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    rw [family0_t1_eq W P hP N1 hN1 k D hC _ hl, Stage1GrowthSet.Theta_arcState]
  have ht1ta : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) := by
    rw [show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) +
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam from rfl,
      show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen = 1 from rfl,
        show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam = _ from inp0_Gam W P N1 k]
  have hexp :
      Real.exp ((P.sigma0 * Real.sin P.sStar) *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) =
      Real.exp ((P.sigma0 * Real.sin P.sStar) *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) *
        Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    rw [ht1ta]
    field_simp
    ring
  have hblend :
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 =
      Real.exp 1 * -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 := by
    rw [hΘ1, hΘa, hexp]
    ring
  have hPa : -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (beta - 1) := by
    have h := traj_hit hC
    rw [(inp0_seed_target W P N1 k).2.1] at h
    exact h
  have htraj := hC.traj_eq
  refine ⟨hPa, ?_, ?_⟩
  · rw [htraj]; linarith [hmono]
  · have hPe :
        0 < -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 := hPd.trans_le hmono
    have hTb : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) := by rw [htraj]
    have hq : -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 /
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 =
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 /
          -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)).Theta 0 * Real.exp 1 := by
      rw [hTb, hblend]
      field_simp
    rw [hq, Real.log_mul (div_pos hPe hP1).ne' (Real.exp_pos 1).ne', Real.log_exp]
    constructor
    · linarith
    · linarith

/-- For valid windows and a compatible design, the bound on the normalised slope of the first kick
is at most `cv1 · sigma0 sin s*`. -/
theorem absw_bound_le (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (k : ℕ → ℕ) :
    max (P.sigma0 * Real.sin P.sStar)
      (((1 + (P.sigma0 * Real.sin P.sStar) *
        (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
          (P.sigma0 * Real.sin P.sStar)))) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar *
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
            (P.sigma0 * Real.sin P.sStar)))) -
          (P.sigma0 * Real.sin P.sStar) / 2) / (1 / 2)) ≤
            P.cv1 * (P.sigma0 * Real.sin P.sStar) := by
  rw [(P0_facts W P N1 k).2.2, inp0_lamMax,
    show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 from inp0_Lam W P N1 k]
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hσ2 : P.sigma0 ^ 2 = P.A0 := by
    unfold DesignParams.sigma0
    exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hc32 : 3 / 2 ≤ P.cLam := by linarith [hW.vbar_gt, hComp.vbar_lt_cLam]
  have hcH : 3 / 2 ≤ P.cLam * P.H2 := by nlinarith [hP.one_le_H2]
  have hΛ3 : 3 ≤ P.Lambda1 := by linarith [hComp.Lambda1_ge]
  unfold DesignParams.cv1
  have e1 : 1 + P.sigma0 * Real.sin P.sStar * (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) =
      1 + 1 / P.Lambda1 := by field_simp
  have e2 : P.A0 * Real.sin P.sStar * (P.cLam * P.Lambda1 * Real.sin P.sStar) *
      (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) =
        P.cLam * (P.sigma0 * Real.sin P.sStar) := by
    grind
  rw [e1, e2]
  have hinv : 1 / P.Lambda1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hΛ3
  apply max_le
  · nlinarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right hinv (mul_nonneg (by linarith : (0 : ℝ) ≤ P.cLam) hΓ.le)]

/-- The schedule facts at the first stage. -/
theorem schedule_at_one (W : LemmaSWindows) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ)
    (hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) :
    1 < N1 ∧ 1 ≤ εs * Real.log N1 ∧ SchedS5 W P εs N1 k 1 ∧
      SchedS7 W P εs N1 (Protocol.readout W P N1 k).sigma
        (rateAlong P N1 k (Protocol.readout W P N1 k).sigma) 1 ∧
      SchedS8 W P εs N1 (Protocol.readout W P N1 k).sigma
        (tiltAlong P N1 k (Protocol.readout W P N1 k).sigma)
        (rateAlong P N1 k (Protocol.readout W P N1 k).sigma) (steerRateAlong P N1 k) 1 := by
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (1 - 1) :=
    ⟨Bridge.readout_sigma_zero W P N1 k, fun j hj hj0 ↦ absurd hj0 (by omega)⟩
  obtain ⟨-, -, -, -, h5, -, h7, h8, -, -, -, -, -, -, h15⟩ := hSF 1 hclk
  obtain ⟨hN, hlog, -⟩ := h15 1 le_rfl le_rfl
  exact ⟨hN, hlog, h5, h7, h8⟩

/-- For every kick, the run has `-Theta = N1^{β - 1}` at `ta` and `e · N1^{β - 1}` at `t1`. -/
theorem member_blend (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax) :
    -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th l
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (beta - 1) ∧
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 = Real.exp 1 * N1 ^ (beta - 1) := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  obtain ⟨htin, _, _, _⟩ := times0 W P hP N1 k D hC
  have hta_mem : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := concl_ta_mem_Icc hC
  have hfa : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th l
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).virtualGrowth (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) :=
    hC.family_eq_growth l hl ⟨htin.le, le_rfl⟩
  have hPa :
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (beta - 1) := by
    rw [hfa, ← (inp0_seed_target W P N1 k).2.1, ← hC.hit]
    rfl
  refine ⟨hPa, ?_⟩
  have hΘa : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th l
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
        Real.exp ((P.sigma0 * Real.sin P.sStar) *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    rw [hfa, virtualGrowth0_eq W P hP N1 hN1 k D hC _ hta_mem, Stage1GrowthSet.Theta_arcState]
  have hΘ1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th l
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
        Real.exp ((P.sigma0 * Real.sin P.sStar) *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    rw [family0_t1_eq W P hP N1 hN1 k D hC _ hl, Stage1GrowthSet.Theta_arcState]
  have ht1ta : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) := by
    rfl
  have hexp :
      Real.exp ((P.sigma0 * Real.sin P.sStar) *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) =
      Real.exp ((P.sigma0 * Real.sin P.sStar) *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) *
        Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    rw [ht1ta]
    field_simp
    ring
  rw [← hPa, hΘ1, hΘa, hexp]
  ring

/-- For every kick, the run keeps `Theta < 0` during the steer. -/
theorem member_Theta_neg (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).Theta 0 < 0 := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC l hl hbox
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [tb0_eq W P N1 k, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have first := Rr.first_record
  rw [min_eq_right hc.le] at first
  have hchi := Rr.dip_chi_window hc (dip_small W hW P hP hComp N1 k)
  intro t ht
  rcases le_or_gt t
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) with hle | hgt
  · have := (first.neg t ⟨ht.1, hle⟩).1
    exact this
  · exact (hchi t ⟨hgt.le, ht.2⟩).1

/-- Along a steer run, during the dip the kick coefficient `Q = -a b` is `A0 sin s lam eta2` on the
kick clock. -/
theorem dip_Q_eq {pr : SteerProfiles} {Q : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : Stage1SteerRecover.SteerRun pr Q cl F U x s Γ lamMax H2 t1 c) :
    ∀ τ ∈ Icc (t1 + 1 / Γ) c,
      -(Q.A0 * Real.sin s / Q.Nlay 0 * Readings.bcoef Q (x τ) 0) =
        Q.A0 * Real.sin s * F.lam * pr.eta2 (cl.Lam * Γ * (τ - (t1 + 1 / Γ))) := by
  intro τ hτ
  have hG := R.Gam_pos
  have hτc : τ ∈ Icc t1 c := ⟨le_trans (le_add_of_nonneg_right (one_div_pos.mpr hG).le) hτ.1, hτ.2⟩
  obtain ⟨_, _, _, _, hb⟩ := R.follow τ hτc
  have hZ := Stage1SteerMass.Zsteer_eq_dip R.prof R.Gam_pos' F (t := τ)
    (by rw [R.t1_eq, R.Gam_eq]; exact hτ.1)
  have harg : cl.Lam * (cl.Gam * (τ - F.t1) - 1) = cl.Lam * Γ * (τ - (t1 + 1 / Γ)) := by
    rw [R.Gam_eq, R.t1_eq]; field_simp; ring
  rw [hb, hZ, R.chi1_eq, mul_one, harg]
  have hN := R.N_pos.ne'
  field_simp

/-- For an admissible design and `N1 ≥ 1`, the first stage has regular inputs. -/
theorem regularInputs0 (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) :
    Protocol.StageSetup.RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  refine ReadoutAlong.regularInputs_protocolData W hP N1 k 0 (fun j _ ↦ ?_) ?_ ?_ ?_
  · have := ScheduleAux.one_le_N P N1 (ScheduleAux.one_le_N0 P hP.one_le_A0) hN1 j
    linarith
  · rw [inp0_Gam]; exact hΓ.le
  · rw [inp0_Lam]; exact hP.Lambda1_pos.le
  · rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.blendLen =
        1 from rfl, inp0_Gam]; positivity

end Stage1Run
end StageAux
end Skeleton
end AffineCore
