/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.Stage1ExactLanding
import AffineCore.Skeleton.Framework.StageAux.Stage2Blend

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts
public import AffineCore.Skeleton.Framework.StageAux.Stage1Terminal
public import AffineCore.Skeleton.Framework.StageAux.Stage2GrowthExists
public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# The second stage, row by row

The second stage (stage index `1`, readout layer `2`) starts from the end state of the first stage:
the first layer is copied over and the new layer starts at the identity flow map, on the growing
mode `Omega = ustar · seed`, with covector `unitAt sAngle`. We read these start values off the
protocol, and with the conclusions of the first stage and the `TrajPsiBox` window we pin them down:
angle `sStar`, first covector `e 1`, first flow map `rot sStar`, `Omega_0 = 0` and the first ramp
equal to `1`.

`existsData_two` turns this into the `Stage2GrowthExists.ExistsData` of the explicit growth, and
`window_facts` reads the quiet curve on the readout over `[tIn 2, tOne 2]`. With the inputs
`SecondStageInputs` we prove the exact description `secondStageGrowth_of_conclusions` of the second
growth, and `holdFacts_two`, `ahat_one_hold` and `firstHoldMass_of_conclusions` give Proposition
4.12 (g), the mass of the hold of the first layer between `tB 1` and `tA 2`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Rows

open Protocol Protocol.StageSetup

/-- The second stage setup starts at the planting time `Readout.tIn pd 1`. -/
theorem tin_one_eq (pd : ProtocolData) : (Readout.stageSetup pd 1).tin = Readout.tIn pd 1 := by rfl

/-- The second stage starts at the stirring angle where the first stage ended. -/
private theorem x0_one_psi (pd : ProtocolData) :
    (Readout.stageSetup pd 1).x0.psi =
      ((Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Readout.stageSetup pd 0).tb pd.pr pd.th)).psi := by
  rfl

/-- The first flow map at the start of the second stage is the one at the end of the first stage. -/
private theorem x0_one_M_zero (pd : ProtocolData) :
    (Readout.stageSetup pd 1).x0.M 0 =
      ((Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Readout.stageSetup pd 0).tb pd.pr pd.th)).M 0 := by
  rfl

/-- `Omega_0` at the start of the second stage is its value at the end of the first stage. -/
private theorem x0_one_Omega_zero (pd : ProtocolData) :
    (Readout.stageSetup pd 1).x0.Omega 0 =
      ((Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Readout.stageSetup pd 0).tb pd.pr pd.th)).Omega 0 := by
  rfl

/-- The first covector at the start of the second stage is the one at the end of the first stage. -/
private theorem zeta_one_zero (pd : ProtocolData) :
    Readings.zeta (Readout.stageSetup pd 1).P (Readout.stageSetup pd 1).x0 0 =
      Readings.zeta (Readout.stageSetup pd 0).P
        ((Readout.stageSetup pd 0).traj pd.pr pd.th
          ((Readout.stageSetup pd 0).tb pd.pr pd.th)) 0 := by
  rfl

/-- The new layer starts with the identity flow map. -/
private theorem x0_one_M_one (pd : ProtocolData) :
    (Readout.stageSetup pd 1).x0.M 1 = ContinuousLinearMap.id ℝ R2 := by rfl

/-- The new layer starts with temperature amplitude equal to the seed. -/
theorem x0_one_Theta_one (pd : ProtocolData) :
    (Readout.stageSetup pd 1).x0.Theta 1 = (Readout.stageSetup pd 1).inp.seed := by rfl

/-- The covector of the new layer starts at `unitAt sAngle`. -/
private theorem zeta_one_one (pd : ProtocolData) :
    Readings.zeta (Readout.stageSetup pd 1).P (Readout.stageSetup pd 1).x0 1 =
      Mat2.unitAt (Readout.stageSetup pd 1).inp.sAngle := by
  rw [stageSetup_succ_x0]
  have h := zeta_plantState_last pd.pr (Readout.stageSetup pd 1).inp (Readout.stageSetup pd 1).P
    (Readout.tIn pd 1)
    ((Readout.stageSetup pd 0).traj pd.pr pd.th ((Readout.stageSetup pd 0).tb pd.pr pd.th))
  rw [show (Fin.last 1 : Fin 2) = 1 from rfl] at h
  rw [h, stageSetup_succ_P]
  exact Planting.p_plant_last _ _ _ _ _

/-- The coefficient `b` of the new layer at the start is `N sin(sAngle)`. -/
theorem bcoef_one_one (pd : ProtocolData) :
    Readings.bcoef (Readout.stageSetup pd 1).P (Readout.stageSetup pd 1).x0 1 =
      (Readout.stageSetup pd 1).inp.Nlay * Real.sin (Readout.stageSetup pd 1).inp.sAngle := by
  unfold Readings.bcoef
  rw [zeta_one_one, (Mat2.unitAt_coord _).1, stageSetup_succ_P]
  congr 1

/-- The ramp of the first layer in the second stage is the same function of time as in the first. -/
private theorem ramp_one_zero (pd : ProtocolData) (t : ℝ) :
    Readings.ramp pd.pr.eta (Readout.stageSetup pd 1).P t 0 =
      Readings.ramp pd.pr.eta (Readout.stageSetup pd 0).P t 0 := by rfl

/-- With the conclusions of the first stage, `Omega_0 = 0` at the end `tb` of its steer. -/
private theorem xend_Omega_zero {pd : ProtocolData} {D : StageRunData 0}
    (hC : StageConclusions pd.pr pd.th (Readout.stageSetup pd 0) D) :
    ((Readout.stageSetup pd 0).traj pd.pr pd.th ((Readout.stageSetup pd 0).tb pd.pr pd.th)).Omega
      0 = 0 := by
  have h := hC.lam_root
  unfold landing at h
  rw [← hC.traj_eq] at h
  exact h

/-- With the conclusions of the first stage, the second stage starts with `Omega_0 = 0`. -/
private theorem x0_one_Omega_zero_eq_zero {pd : ProtocolData} {D : StageRunData 0}
    (hC : StageConclusions pd.pr pd.th (Readout.stageSetup pd 0) D) :
    (Readout.stageSetup pd 1).x0.Omega 0 = 0 := by
  rw [x0_one_Omega_zero]
  exact xend_Omega_zero hC

/-- For an admissible design, `N1 ≥ 1`, `logGain 1 ≥ 1` and the conclusions of the first stage, the
ramp of the first layer equals `1` from the second planting on. -/
private theorem ramp_one_two (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (hN1 : 1 ≤ N1)
    (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ t : ℝ, Readout.tIn (protocolData W.CS P N1 k) 1 ≤ t →
      Readings.ramp (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P t 0 = 1 := by
  intro t ht
  rw [ramp_one_zero]
  exact Stage1Terminal.ramp_zero_eq_one_of_tb_le W P hP N1 hN1 k hL1 D hC ht

/-- With the conclusions of the first stage and `TrajPsiBox`, the second stage starts at angle
`sStar`. -/
private theorem x0_two_psi (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.psi = P.sStar := by
  rw [x0_one_psi]
  exact Stage1Terminal.psi_tb W P hP hPW N1 hN1 k D hC hbox

/-- With the conclusions of the first stage and `TrajPsiBox`, the first covector at the start of the
second stage is the vertical unit vector `e 1`. -/
private theorem zeta_two_zero (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 = e 1 := by
  rw [zeta_one_zero]
  exact Stage1Terminal.zeta_tb W P hP hPW N1 hN1 k D hC hbox

/-- With the conclusions of the first stage and `TrajPsiBox`, the first flow map at the start of the
second stage is the rotation `rot sStar`. -/
private theorem x0_two_M_zero (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.M 0 = Mat2.rot P.sStar := by
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  rw [x0_one_M_zero, Stage1Terminal.traj_M_eq_rot W P hP N1 hN1 k D hC _
    ⟨(htin.le.trans hta).trans ht1, le_rfl⟩, Stage1Terminal.psi_tb W P hP hPW N1 hN1 k D hC hbox]

/-- The protocol thresholds `detLo`, `lenLo` and `z2Lo` are all below `1`. -/
private theorem thresholds_lt_one (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (protocolData CS P N1 k).th.detLo < 1 ∧ (protocolData CS P N1 k).th.lenLo < 1 ∧
      (protocolData CS P N1 k).th.z2Lo < 1 := by
  rw [show (protocolData CS P N1 k).th = thresholdsOfRecord from rfl]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [thresholdsOfRecord]

/-- With the conclusions of the first stage, `TrajPsiBox` and `z2Lo < cos sAngle`, the start state
of the second stage lies in the set `U th`. -/
private theorem x0_two_mem (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 ∈
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).U (protocolData W.CS P N1 k).th := by
  have hz := zeta_two_zero W P hP hPW N1 hN1 k D hC hbox
  obtain ⟨hdet, hlen, hz2⟩ := thresholds_lt_one W.CS P N1 k
  simp only [Protocol.StageSetup.U, StageField.Uopen, Set.mem_ofPred_eq]
  refine Fin.forall_fin_two.2 ⟨⟨?_, ?_, fun _ ↦ ?_⟩, ⟨?_, ?_, fun _ ↦ ?_⟩⟩
  · rw [x0_two_M_zero W P hP hPW N1 hN1 k D hC hbox, Mat2.det_rot]
    exact hdet
  · rw [hz, ← Stage1ExactLanding.unitAt_zero, Stage1Basics.norm_unitAt]
    exact hlen
  · rw [hz, ← Stage1ExactLanding.unitAt_zero, (Mat2.unitAt_coord 0).2, Real.cos_zero]
    exact hz2
  · rw [x0_one_M_one, Mat2.det_id]
    exact hdet
  · rw [zeta_one_one, Stage1Basics.norm_unitAt]
    exact hlen
  · rw [zeta_one_one, (Mat2.unitAt_coord _).2]
    exact hcos

/-- With the conclusions of the first stage, `TrajPsiBox`, `z2Lo < cos sAngle`, `a > 0` and `b ≥ 0`
for the new layer, the second stage has the explicit growth data with slope `u = ustar` and rate
`γ = a · ustar`. -/
theorem existsData_two (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle)
    (ha : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (hb : 0 ≤ Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) :
    Stage2GrowthExists.ExistsData (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1)
      (Readings.ustar (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
      (Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.ustar (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) where
  landed := by
    rw [zeta_two_zero W P hP hPW N1 hN1 k D hC hbox, ← Stage1ExactLanding.unitAt_zero,
      (Mat2.unitAt_coord 0).1, Real.sin_zero]
  Omega_zero := x0_one_Omega_zero_eq_zero hC
  ramp_one := ramp_one_two W P hP N1 hN1 k hL1 D hC
  slope := by rfl
  a_mul_u := rfl
  u_mul_gam := by
    have hu := Real.mul_self_sqrt (div_nonneg hb ha.le)
    unfold Readings.ustar
    rw [mul_comm, mul_assoc, hu, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']
  x0_mem := x0_two_mem W P hP hPW N1 hN1 k D hC hbox hcos

/-- Under the explicit growth data and regular inputs, the trajectory of the second stage is the
quiet curve on `[tIn pd 1, tOne pd 1]`. -/
private theorem traj_one_eq {pd : ProtocolData} {u γ : ℝ}
    (h : Stage2GrowthExists.ExistsData pd.pr pd.th (Readout.stageSetup pd 1) u γ)
    (H : RegularInputs pd.pr pd.th (Readout.stageSetup pd 1)) :
    ∀ t ∈ Icc (Readout.tIn pd 1) (Readout.tOne pd 1),
      (Readout.stageOut pd 1).traj t =
        Stage2GrowthExists.quietCurve (Readout.stageSetup pd 1).x0 u γ (Readout.tIn pd 1) t :=
  Stage2GrowthExists.traj_eq h H

/-- The readout during the second growth and blend. Under the explicit growth data and regular
inputs, with the stage index `1` on `[tIn 2, tOne 2]`, the readout there has `psidot = 0`, constant
angle, the first layer frozen at its start values, `M 2` and `zeta 2` frozen, and
`Theta 2 = Theta_1(x0) e^{γ (t - tIn)}`, `Omega 2 = u Theta 2`. -/
private theorem window_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {u γ : ℝ}
    (h : Stage2GrowthExists.ExistsData (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1) u γ)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1)
    (hidx : ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1) :
    ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      (readout W P N1 k).psidot t = 0 ∧
      (readout W P N1 k).psi t = (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.psi ∧
      (readout W P N1 k).M 1 t = (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.M 0 ∧
      (readout W P N1 k).Theta 1 t = (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 0 ∧
      (readout W P N1 k).Omega 1 t = (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Omega 0 ∧
      (readout W P N1 k).zeta 1 t =
        Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 ∧
      (readout W P N1 k).M 2 t = (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.M 1 ∧
      (readout W P N1 k).zeta 2 t =
        Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ∧
      (readout W P N1 k).Theta 2 t =
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 *
          Real.exp (γ * (t - Readout.tIn (protocolData W.CS P N1 k) 1)) ∧
      (readout W P N1 k).Omega 2 t =
        u * ((Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 *
          Real.exp (γ * (t - Readout.tIn (protocolData W.CS P N1 k) 1))) := by
  intro t ht
  have ht0 : (protocolData W.CS P N1 k).H0.tin ≤ t := h0.trans ht.1
  have htr := traj_one_eq h H t ht
  have hψdot := Bridge.readout_psidot_eq W P N1 k ht0 (hidx t ht)
  have hψ := Bridge.readout_psi_eq W P N1 k ht0 (hidx t ht)
  have hM1 : (readout W P N1 k).M 1 t = _ := Bridge.readout_M_eq W P N1 k (hidx t ht) 0
  have hΘ1 : (readout W P N1 k).Theta 1 t = _ := Bridge.readout_Theta_eq W P N1 k (hidx t ht) 0
  have hΩ1 : (readout W P N1 k).Omega 1 t = _ := Bridge.readout_Omega_eq W P N1 k (hidx t ht) 0
  have hζ1 : (readout W P N1 k).zeta 1 t = _ := Bridge.readout_zeta_eq W P N1 k (hidx t ht) 0
  have hM2 : (readout W P N1 k).M 2 t = _ := Bridge.readout_M_eq W P N1 k (hidx t ht) 1
  have hΘ2 : (readout W P N1 k).Theta 2 t = _ := Bridge.readout_Theta_eq W P N1 k (hidx t ht) 1
  have hΩ2 : (readout W P N1 k).Omega 2 t = _ := Bridge.readout_Omega_eq W P N1 k (hidx t ht) 1
  have hζ2 : (readout W P N1 k).zeta 2 t = _ := Bridge.readout_zeta_eq W P N1 k (hidx t ht) 1
  rw [htr] at hψdot hψ hM1 hΘ1 hΩ1 hζ1 hM2 hΘ2 hΩ2 hζ2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψdot]
    have e := congrArg StageState.psi (Stage2GrowthExists.fieldAt_quietCurve h H
      ((Readout.stageSetup (protocolData W.CS P N1 k) 1).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) (t := t) ht.2)
    rw [Stage2Growth.growthField_psi] at e
    exact e
  · rw [hψ]
    rfl
  · rw [hM1]
    rfl
  · rw [hΘ1]
    rfl
  · rw [hΩ1]
    rfl
  · rw [hζ1]
    exact Stage2GrowthExists.zeta_quietCurve _ _ _ _ _ _ 0
  · rw [hM2]
    rfl
  · rw [hζ2]
    exact Stage2GrowthExists.zeta_quietCurve _ _ _ _ _ _ 1
  · rw [hΘ2]
    rfl
  · rw [hΩ2]
    rfl

/-- The hold of the first layer between the end `tB 1` of its steer and the hit time `tA 2` of the
second layer: on `[tB 1, tA 2]` the readout has `psidot = 0`, `psi = sStar`, `zeta 1 = unitAt 0`,
`Omega 1 = 0` and `Theta 1` equal to its value at `tB 1`. -/
theorem holdFacts_two (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle)
    (ha : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (hb : 0 ≤ Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (hhor : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon)
    (hidx : ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1) :
    (∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).psidot t = 0) ∧
    (∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).psi t = P.sStar) ∧
    (∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).zeta 1 t = Mat2.unitAt 0) ∧
    (∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).Omega 1 t = 0) ∧
    (∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).Theta 1 t = (readout W P N1 k).Theta 1 ((readout W P N1 k).tB 1)) := by
  have hE := existsData_two W P hP hPW N1 hN1 k hL1 D hC hbox hcos ha hb
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
    (htin.le.trans hta).trans ht1
  have hF := window_facts W P N1 k hE H h0 hidx
  have htB : (readout W P N1 k).tB 1 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tB_succ W P N1 k 0
  have htA : (readout W P N1 k).tA 2 = Readout.tA (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tA_succ W P N1 k 1
  have hAle : Readout.tA (protocolData W.CS P N1 k) 1 ≤ Readout.tOne (protocolData W.CS P N1 k) 1 :=
    ta_le_t1_of H
  have hsub : Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2) ⊆
      Icc (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.tOne (protocolData W.CS P N1 k) 1) := by
    rw [htB, htA]
    exact Icc_subset_Icc le_rfl hAle
  have hInA : Readout.tIn (protocolData W.CS P N1 k) 1 ≤ Readout.tA (protocolData W.CS P N1 k) 1 :=
    (ODE.hitTime_mem (show (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).thor from le_add_of_nonneg_right hhor)).1
  have hBmem : (readout W P N1 k).tB 1 ∈
      Icc (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.tOne (protocolData W.CS P N1 k) 1) := by
    rw [htB]
    exact ⟨le_rfl, hInA.trans hAle⟩
  refine ⟨fun t ht ↦ (hF t (hsub ht)).1, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨-, hps, -⟩ := hF t (hsub ht)
    rw [hps]
    exact x0_two_psi W P hP hPW N1 hN1 k D hC hbox
  · obtain ⟨-, -, -, -, -, hz, -⟩ := hF t (hsub ht)
    rw [hz, zeta_two_zero W P hP hPW N1 hN1 k D hC hbox]
    exact Stage1ExactLanding.unitAt_zero.symm
  · obtain ⟨-, -, -, -, hO, -⟩ := hF t (hsub ht)
    rw [hO]
    exact x0_one_Omega_zero_eq_zero hC
  · obtain ⟨-, -, -, hT, -⟩ := hF t (hsub ht)
    obtain ⟨-, -, -, hTB, -⟩ := hF _ hBmem
    rw [hT, hTB]

/-- The transpose of the identity is the identity. -/
private theorem transpose_id :
    Mat2.transpose (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ R2 :=
  Mat2.ext_entry fun i k ↦ by
    rw [Mat2.entry_transpose, Mat2.entry_id, Mat2.entry_id]
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_left hik.symm]
    · rw [ite_eq_right hik, ite_eq_right (fun h ↦ hik h.symm)]

/-- The planting covector of the new layer is `unitAt sAngle`. -/
private theorem P_one_p_one (pd : ProtocolData) :
    (Readout.stageSetup pd 1).P.p 1 = Mat2.unitAt (Readout.stageSetup pd 1).inp.sAngle := by rfl

/-- The second planting keeps the base amplitude `A0` of the first. -/
private theorem P_one_A0 (pd : ProtocolData) : (Readout.stageSetup pd 1).P.A0 =
    (Readout.stageSetup pd 0).P.A0 := by
  rfl

/-- The frequency of the new layer is the input frequency `inp.Nlay`. -/
private theorem P_one_Nlay_one (pd : ProtocolData) :
    (Readout.stageSetup pd 1).P.Nlay 1 = (Readout.stageSetup pd 1).inp.Nlay := by rfl

/-- Under the explicit growth data, regular inputs and a nonnegative horizon, the growth solution of
the second stage is a `Stage2Growth.GrowthRun` on `[tIn pd 1, tOne pd 1]`. -/
private theorem growthRun_two {pd : ProtocolData} {u γ : ℝ}
    (h : Stage2GrowthExists.ExistsData pd.pr pd.th (Readout.stageSetup pd 1) u γ)
    (H : RegularInputs pd.pr pd.th (Readout.stageSetup pd 1))
    (hhor : 0 ≤ (Readout.stageSetup pd 1).inp.horizon) :
    Stage2Growth.GrowthRun pd.pr (Readout.stageSetup pd 1).P ((Readout.stageSetup pd 1).U pd.th)
      (Readout.tIn pd 1) (Readout.tOne pd 1)
        ((Readout.stageSetup pd 1).virtualGrowth pd.pr pd.th) := by
  have hInA : Readout.tIn pd 1 ≤ Readout.tA pd 1 :=
    (ODE.hitTime_mem (show (Readout.stageSetup pd 1).tin ≤ (Readout.stageSetup pd 1).thor from
      le_add_of_nonneg_right hhor)).1
  have hle : Readout.tIn pd 1 ≤ Readout.tOne pd 1 := hInA.trans (ta_le_t1_of H)
  have h0 : (Readout.stageSetup pd 1).virtualGrowth pd.pr pd.th (Readout.tIn pd 1) =
      (Readout.stageSetup pd 1).x0 := ODE.flow_self
  exact
    { solves := Stage2GrowthExists.virtualGrowth_solvesOn h H hle
      landed := by rw [h0]; exact h.landed
      Omega_init := by rw [h0]; exact h.Omega_zero }

/-- On `[tIn pd 1, tOne pd 1]` the coefficient `a` of the new layer along the quiet curve is
`(A0 sin(sAngle + sStar) + Aamp_0 sin(sAngle)) / N`. -/
private theorem acoef_two_window (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    {u γ : ℝ}
    (h : Stage2GrowthExists.ExistsData (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1) u γ)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (hhor : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon) :
    ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P t
        (Stage2GrowthExists.quietCurve (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 u γ
          (Readout.tIn (protocolData W.CS P N1 k) 1) t) 1 =
      (P.A0 * Real.sin ((Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle + P.sStar) +
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
          Real.sin (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle) /
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Nlay := by
  intro t ht
  have hG := growthRun_two h H hhor
  have h0 : (Readout.stageSetup (protocolData W.CS P N1 k) 1).virtualGrowth
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th (Readout.tIn (protocolData W.CS P N1 k) 1) =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 := ODE.flow_self
  have hz : 0 < (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) 1).virtualGrowth (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.tIn (protocolData W.CS P N1 k) 1)) 0) 1 := by
    rw [h0, zeta_two_zero W P hP hPW N1 hN1 k D hC hbox, ← Stage1ExactLanding.unitAt_zero,
      (Mat2.unitAt_coord 0).2, Real.cos_zero]
    exact one_pos
  have hval := Stage2Growth.GrowthRun.acoef_one_val hG (sStar := P.sStar)
      (fun s hs ↦ h.ramp_one s hs.1)
    (by rw [h0]; exact x0_one_M_one _) (P_one_p_one _) hz
    (by rw [h0]; exact x0_two_psi W P hP hPW N1 hN1 k D hC hbox) t ht
  rw [Stage2GrowthExists.virtualGrowth_eq h H t ht, h0, P_one_A0, (Stage1Run.P0_facts W P N1 k).2.2,
    P_one_Nlay_one] at hval
  exact hval

/-- The inputs of the second stage that its growth needs: `z2Lo < cos sAngle`,
`sAngle ∈ [-π/2, π/2]`, `a, b > 0` for the new layer, a nonnegative horizon, a negative seed, a
positive log gain `L_2` with target `e^{L_2} (-seed)`, the hit time `tIn + L_2 / (a ustar)` below
the horizon, and `a b` within `1 ± ε` of `Gam 2 ^ 2`. -/
structure SecondStageInputs (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (ε : ℝ) : Prop where

  /-- The new covector stays above the threshold, `z2Lo < cos sAngle`. -/
  cos_sAngle : (protocolData W.CS P N1 k).th.z2Lo <
    Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle

  /-- The planting angle lies in `[-π/2, π/2]`. -/
  sAngle_mem : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle ∈
    Icc (-(Real.pi / 2)) (Real.pi / 2)

  /-- The coefficient `a` of the new layer is positive at planting. -/
  acoef_pos : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1

  /-- The coefficient `b` of the new layer is positive at planting. -/
  bcoef_pos : 0 < Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1

  /-- The horizon is nonnegative. -/
  horizon_nonneg : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon

  /-- The seed is negative. -/
  seed_neg : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.seed < 0

  /-- The log gain `L_2` is positive. -/
  logGain_pos : 0 < logGain P N1 k 2

  /-- The target is `e^{L_2}` times the absolute value of the seed. -/
  target_eq : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.target =
    Real.exp (logGain P N1 k 2) * -(Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.seed

  /-- The growth would hit the target before the horizon. -/
  fit : Readout.tIn (protocolData W.CS P N1 k) 1 + logGain P N1 k 2 /
      (Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.ustar (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) ≤
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).thor

  /-- `(1 - ε) Gam 2 ^ 2 ≤ a b`. -/
  tol_lower : (1 - ε) * (readout W P N1 k).Gam P N1 k 2 ^ 2 ≤
    Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1

  /-- `a b ≤ (1 + ε) Gam 2 ^ 2`. -/
  tol_upper : Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ≤
    (1 + ε) * (readout W P N1 k).Gam P N1 k 2 ^ 2

/-- The exact description `SecondStageGrowth` of the second growth, from the conclusions of the
first stage, `TrajPsiBox`, the inputs `SecondStageInputs`, regular inputs and the stage index `1` on
`[tIn 2, tOne 2]`. -/
theorem secondStageGrowth_of_conclusions (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (ε N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (I : SecondStageInputs W P N1 k ε)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (hidx : ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1) :
    StageAnalysis.SecondStageGrowth P ε N1 k (readout W P N1 k) := by
  have hE := existsData_two W P hP hPW N1 hN1 k hL1 D hC hbox I.cos_sAngle
      I.acoef_pos I.bcoef_pos.le
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
    (htin.le.trans hta).trans ht1
  have hF := window_facts W P N1 k hE H h0 hidx
  have hInA : Readout.tIn (protocolData W.CS P N1 k) 1 ≤ Readout.tA (protocolData W.CS P N1 k) 1 :=
    (ODE.hitTime_mem (show (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).thor from le_add_of_nonneg_right
        I.horizon_nonneg)).1
  have hmem0 : Readout.tIn (protocolData W.CS P N1 k) 1 ∈
      Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne (protocolData W.CS P N1 k) 1) :=
    ⟨le_rfl, hInA.trans (ta_le_t1_of H)⟩
  have htIn2 : (readout W P N1 k).tIn 2 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tIn_succ W P N1 k 1
  have htOne2 : (readout W P N1 k).tOne 2 = Readout.tOne (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tOne_succ W P N1 k 1
  have htB1 : (readout W P N1 k).tB 1 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tB_succ W P N1 k 0
  have htA2 : (readout W P N1 k).tA 2 = Readout.tA (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tA_succ W P N1 k 1
  have hsTilt : (readout W P N1 k).sTilt P N1 k 2 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle :=
    ReadoutDict.readout_sTilt_succ W P N1 k 1
  have hN2 : N P N1 2 = (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Nlay := by rfl
  have hp2 : (readout W P N1 k).p 2 =
      Mat2.unitAt (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle := by
    rfl
  have hψ0 := x0_two_psi W P hP hPW N1 hN1 k D hC hbox
  have hζ0 := zeta_two_zero W P hP hPW N1 hN1 k D hC hbox
  have hΩ0 : (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Omega 0 = 0 :=
    x0_one_Omega_zero_eq_zero hC
  have hsign :
      ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
        (protocolData W.CS P N1 k) 1),
      ∀ i : Fin 2, i < 1 →
        0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) 1).P
          ((Readout.stageOut (protocolData W.CS P N1 k) 1).traj t) i) 1 := by
    intro t ht i hi
    have hi0 : i = 0 := Fin.ext (by have := Fin.lt_def.1 hi; simpa using this)
    rw [hi0, traj_one_eq hE H t ht, Stage2GrowthExists.zeta_quietCurve]
    change 0 < (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0) 1
    rw [hζ0, ← Stage1ExactLanding.unitAt_zero, (Mat2.unitAt_coord 0).2, Real.cos_zero]
    exact one_pos
  have hacoef :
      ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
        (protocolData W.CS P N1 k) 1),
      (readout W P N1 k).acoef P N1 k 2 t =
        Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
    intro t ht
    have h1 : (readout W P N1 k).acoef P N1 k 2 t = _ :=
      ReadoutDict.readout_acoef_succ W P N1 k (h0.trans ht.1) (hidx t ht) 1 (hsign t ht)
    rw [h1, traj_one_eq hE H t ht, Stage2GrowthExists.acoef_one_quietCurve]
    exact Stage2GrowthExists.acoef_one_of_ramp_eq _ _ _ (hE.ramp_eq t ht.1)
  have hbcoef :
      ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
        (protocolData W.CS P N1 k) 1),
      (readout W P N1 k).bcoef P N1 2 t =
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
    intro t ht
    have h1 : (readout W P N1 k).bcoef P N1 2 t = _ :=
      ReadoutDict.readout_bcoef_succ W P N1 k (hidx t ht) 1
    rw [h1, traj_one_eq hE H t ht, Stage2GrowthExists.bcoef_quietCurve]
    rfl
  have haval : Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      (P.A0 * Real.sin ((Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle + P.sStar) +
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
          Real.sin (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle) /
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Nlay := by
    have := acoef_two_window W P hP hPW N1 hN1 k D hC hbox hE H I.horizon_nonneg _ hmem0
    rwa [Stage2GrowthExists.quietCurve_self hE.slope] at this
  have hAamp : (readout W P N1 k).Aamp P N1 1 ((readout W P N1 k).tB 1) =
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 := by
    rw [htB1]
    have h1 : (readout W P N1 k).Aamp P N1 1 (Readout.tIn (protocolData W.CS P N1 k) 1) = _ :=
      Bridge.readout_Aamp_eq_Aamp W P N1 k (hidx _ hmem0) 0
    rw [h1, traj_one_eq hE H _ hmem0, Stage2GrowthExists.quietCurve_self hE.slope]
    rfl
  have hγ : Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      Real.sqrt (Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) :=
    (Stage2GrowthExists.slope_rate_of_sqrt I.acoef_pos I.bcoef_pos.le).1
  have hexp0 : Real.exp ((Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) *
        (Readout.tIn (protocolData W.CS P N1 k) 1 -
          Readout.tIn (protocolData W.CS P N1 k) 1)) = 1 := by
    norm_num
  obtain ⟨-, -, -, -, -, -, -, -, hT20, hO20⟩ := hF _ hmem0
  rw [hexp0, mul_one] at hT20
  rw [hexp0, mul_one] at hO20
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [htIn2, htOne2] at ht
    have htr := traj_one_eq hE H t ht
    obtain ⟨hpd, hps, -, hT1, hO1, -, hM2, hz2, hT2, hO2⟩ := hF t ht
    refine ⟨hpd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hps]; exact hψ0
    · have h1 : (readout W P N1 k).feedback P N1 k 1 t = _ :=
        (ReadoutDict.readout_feedback_succ W P N1 k (hidx t ht) 0 (fun i hi ↦
          absurd hi (Fin.not_lt_zero i))).1
      rw [h1]
      exact Stage2Growth.feedbackIdx_eq_zero_of_val_eq_zero _ _ _ _ _ rfl
    · have h1 : (readout W P N1 k).feedback P N1 k 2 t = _ :=
        (ReadoutDict.readout_feedback_succ W P N1 k (hidx t ht) 1 (hsign t ht)).1
      rw [h1, htr, Stage2Blend.feedbackIdx_one,
          Stage2GrowthExists.quietCurve_Omega_zero, hΩ0, mul_zero,
        zero_mul]
    · have h1 : (readout W P N1 k).phi 1 t = _ := Bridge.readout_phi_eq W P N1 k (hidx t ht) 0
      rw [h1, htr]
      unfold Readings.ehat
      rw [Stage2GrowthExists.zeta_quietCurve]
      change Real.arcsin
          ((Mat2.unitVec (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0)) 0) = 0
      rw [hζ0, ← Stage1ExactLanding.unitAt_zero, Mat2.unitVec_unitAt, (Mat2.unitAt_coord 0).1,
        Real.sin_zero, Real.arcsin_zero]
    · rw [hO1]; exact hΩ0
    · obtain ⟨-, -, -, hT1B, -⟩ := hF _ hmem0
      rw [hT1, htB1, hT1B]
    · rw [ReadoutDict.readout_Dbelow_eq W P N1 k (hidx t ht) (jn := 2) (by omega)
        (fun i hi ↦ hsign t ht i (Fin.lt_def.2 (by simpa using hi))), hpd, htr,
          Stage2Growth.Dbelow_two,
        Stage2GrowthExists.quietCurve_Omega_zero, hΩ0, mul_zero,
        show (0 : ℝ) • Mat2.rotGen = 0 from zero_smul ℝ (_ : Mat2), zero_add]
      exact zero_smul ℝ (_ : Mat2)
    · rw [hM2]; exact x0_one_M_one _
    · have h1 : (readout W P N1 k).Minv 2 t = _ := Bridge.readout_Minv_eq W P N1 k (hidx t ht) 1
      rw [h1, htr, Stage2GrowthExists.quietCurve_M_one, x0_one_M_one, Mat2.cotrans_id, transpose_id]
    · rw [hz2, hp2]; exact zeta_one_one _
    · have h1 : (readout W P N1 k).phi 2 t = _ := Bridge.readout_phi_eq W P N1 k (hidx t ht) 1
      rw [h1, htr, hsTilt]
      unfold Readings.ehat
      rw [Stage2GrowthExists.zeta_quietCurve]
      change Real.arcsin
          ((Mat2.unitVec (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)) 0) = _
      rw [zeta_one_one, Mat2.unitVec_unitAt, (Mat2.unitAt_coord _).1,
        Real.arcsin_sin I.sAngle_mem.1 I.sAngle_mem.2]
    · rw [hacoef t ht, haval, hsTilt, hAamp, hN2]
    · rw [hacoef t ht]; exact I.acoef_pos
    · rw [hbcoef t ht, bcoef_one_one, hN2, hsTilt]
    · rw [hbcoef t ht]; exact I.bcoef_pos
    · rw [hT2, htIn2, hacoef _ hmem0, hbcoef _ hmem0, hT20, ← hγ]
      ring
    · rw [hO2, htIn2, hacoef _ hmem0, hbcoef _ hmem0, hO20, ← hγ]
      ring
  · rw [htIn2, hacoef _ hmem0, hbcoef _ hmem0, hT20, hO20]
    rfl
  · have hseed : (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 < 0 := by
      rw [x0_one_Theta_one]; exact I.seed_neg
    have hu : 0 < Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
      unfold Readings.ustar
      exact Real.sqrt_pos.2 (div_pos I.bcoef_pos I.acoef_pos)
    have htarget : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.target =
        Real.exp (logGain P N1 k 2) *
          -(Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 := by
      rw [x0_one_Theta_one]; exact I.target_eq
    obtain ⟨hta2, -, -⟩ := Stage2GrowthExists.ta_eq_of_fit hE H hseed (mul_pos I.acoef_pos hu)
      I.logGain_pos htarget I.fit
    rw [htA2, htIn2, hacoef _ hmem0, hbcoef _ hmem0, ← hγ]
    exact hta2
  · rw [htIn2, hacoef _ hmem0, hbcoef _ hmem0]; exact I.tol_lower
  · rw [htIn2, hacoef _ hmem0, hbcoef _ hmem0]; exact I.tol_upper

/-- At planting the coefficient `a` of the new layer is
`(A0 sin(sAngle + sStar) + Aamp_0 sin(sAngle)) / N`. -/
theorem acoef_two_planting (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle) :
    Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      (P.A0 * Real.sin ((Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle + P.sStar) +
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
          Real.sin (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle) /
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Nlay := by
  have hζ0 := zeta_two_zero W P hP hPW N1 hN1 k D hC hbox
  have hQ : Stage2Growth.QuietRun (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (StageField.growthControl (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 1).U (protocolData W.CS P N1 k).th)
      (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tIn (protocolData W.CS P N1 k) 1)
      (fun _ ↦ (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0) :=
    { solves :=
        { cont := continuousOn_const
          derivAt := fun t ht ↦ (lt_irrefl _ (ht.1.trans ht.2)).elim
          mem := fun _ _ ↦ x0_two_mem W P hP hPW N1 hN1 k D hC hbox hcos }
      quiet := fun t _ ↦ Stage2Growth.growthControl_two_eq_zero _ _ _ _
      landed := by
        rw [hζ0, ← Stage1ExactLanding.unitAt_zero, (Mat2.unitAt_coord 0).1, Real.sin_zero]
      Omega_init := x0_one_Omega_zero_eq_zero hC }
  have hz : 0 < (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0) 1 := by
    rw [hζ0, ← Stage1ExactLanding.unitAt_zero, (Mat2.unitAt_coord 0).2, Real.cos_zero]
    exact one_pos
  have hval := hQ.acoef_one_val (sStar := P.sStar)
    (fun s hs ↦ ramp_one_two W P hP N1 hN1 k hL1 D hC s hs.1) (x0_one_M_one _) (P_one_p_one _) hz
    (x0_two_psi W P hP hPW N1 hN1 k D hC hbox) _ ⟨le_rfl, le_rfl⟩
  rw [P_one_A0, (Stage1Run.P0_facts W P N1 k).2.2, P_one_Nlay_one] at hval
  exact hval

/-- On the hold `[tB 1, tA 2]` the normalized coefficient `ahat 1` of the first layer equals
`Gam 1`. -/
private theorem ahat_one_hold (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle)
    (ha : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (hb : 0 ≤ Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (hidx : ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1) :
    ∀ t ∈ Icc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2),
      (readout W P N1 k).ahat P N1 k 1 t = (readout W P N1 k).Gam P N1 k 1 := by
  have hE := existsData_two W P hP hPW N1 hN1 k hL1 D hC hbox hcos ha hb
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
    (htin.le.trans hta).trans ht1
  have hF := window_facts W P N1 k hE H h0 hidx
  have htB : (readout W P N1 k).tB 1 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tB_succ W P N1 k 0
  have htA : (readout W P N1 k).tA 2 = Readout.tA (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tA_succ W P N1 k 1
  have hζ0 := zeta_two_zero W P hP hPW N1 hN1 k D hC hbox
  intro t ht
  rw [htB, htA] at ht
  have ht' : t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.tOne (protocolData W.CS P N1 k) 1) :=
    ⟨ht.1, ht.2.trans (ta_le_t1_of H)⟩
  obtain ⟨-, hps, -, -, -, hz1, -⟩ := hF t ht'
  have hzeta : (readout W P N1 k).zeta 1 t = Mat2.unitAt 0 := by
    rw [hz1, hζ0]
    exact Stage1ExactLanding.unitAt_zero.symm
  have hphi : (readout W P N1 k).phi 1 t = 0 := by
    have h1 : (readout W P N1 k).phi 1 t = _ := Bridge.readout_phi_eq W P N1 k (hidx t ht') 0
    rw [h1, traj_one_eq hE H t ht']
    unfold Readings.ehat
    rw [Stage2GrowthExists.zeta_quietCurve]
    change Real.arcsin
        ((Mat2.unitVec (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0)) 0) = 0
    rw [hζ0, ← Stage1ExactLanding.unitAt_zero, Mat2.unitVec_unitAt, (Mat2.unitAt_coord 0).1,
      Real.sin_zero, Real.arcsin_zero]
  have hth : (readout W P N1 k).thetaPair 0 1 t = P.sStar := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Bridge.thetaPair_zero_succ, hphi, hps,
      x0_two_psi W P hP hPW N1 hN1 k D hC hbox, zero_add]
  rw [(Stage1Readout.ahat_bhat_one _ P N1 k t).1, Stage1Readout.calG_one, hth, hzeta,
    Stage1Basics.norm_unitAt, Stage1Readout.sigma_zero, Stage1Readout.Gam_one, one_mul,
    mul_div_right_comm, Real.div_sqrt]
  rfl

/-- Proposition 4.12 (g), the mass of the first hold, from the conclusions of the first stage and
the two bounds `Gam 1 (tA 2 - tB 1) ≤ (1 + kHoldMass εs) sin sStar` and `≤ Ch`. -/
theorem firstHoldMass_of_conclusions (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams)
    (hP : P.Admissible) (hPW : P.Compatible W) (εs N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle)
    (ha : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (hb : 0 ≤ Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1))
    (hhor : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon)
    (hidx : ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1)
    (hmass₁ : (readout W P N1 k).Gam P N1 k 1 *
      ((readout W P N1 k).tA 2 - (readout W P N1 k).tB 1) ≤
      (1 + L.kHoldMass * εs) * Real.sin P.sStar)
    (hmass₂ : (readout W P N1 k).Gam P N1 k 1 *
      ((readout W P N1 k).tA 2 - (readout W P N1 k).tB 1) ≤ W.Ch) :
    StageAnalysis.FirstHoldMass W L P εs N1 k (readout W P N1 k) := by
  have hhold := ahat_one_hold W P hP hPW N1 hN1 k hL1 D hC hbox hcos ha hb H hidx
  have htB : (readout W P N1 k).tB 1 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tB_succ W P N1 k 0
  have htA : (readout W P N1 k).tA 2 = Readout.tA (protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tA_succ W P N1 k 1
  have hle : (readout W P N1 k).tB 1 ≤ (readout W P N1 k).tA 2 := by
    rw [htB, htA]
    exact (ODE.hitTime_mem (show (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).thor from le_add_of_nonneg_right hhor)).1
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  have hΓ' : 0 < (readout W P N1 k).Gam P N1 k 1 := by rw [Stage1Readout.Gam_one]; exact hΓ
  have heq : EqOn (fun t ↦ |(readout W P N1 k).ahat P N1 k 1 t|) (fun _ ↦
      (readout W P N1 k).Gam P N1 k 1)
      (uIcc ((readout W P N1 k).tB 1) ((readout W P N1 k).tA 2)) := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    change |(readout W P N1 k).ahat P N1 k 1 t| = (readout W P N1 k).Gam P N1 k 1
    rw [hhold t ht, abs_of_pos hΓ']
  have hint : (∫ t in ((readout W P N1 k).tB 1)..((readout W P N1 k).tA 2),
      |(readout W P N1 k).ahat P N1 k 1 t|) =
      (readout W P N1 k).Gam P N1 k 1 * ((readout W P N1 k).tA 2 - (readout W P N1 k).tB 1) := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨?_, hint, ?_, ?_⟩
  · exact (continuousOn_const.congr heq).intervalIntegrable
  · rw [hint]; exact hmass₁
  · rw [hint]; exact hmass₂

end Stage2Rows
end StageAux
end Skeleton
end AffineCore
