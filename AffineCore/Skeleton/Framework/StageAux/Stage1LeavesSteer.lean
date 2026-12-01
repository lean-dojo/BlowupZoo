/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics

public import AffineCore.Skeleton.Framework.StageAux.BoxesStage1
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerRecover
import AffineCore.Skeleton.Framework.StageAux.Stage1Landing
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
# The steer leaves of the first stage

The steer box of the first stage is a box `Stage1SteerSet.box` in the angle and the two amplitudes,
assumed in the angle window `[s - 1, s + 1]`. `Ties` records how the box constants are tied to the
stage (planting direction, rates, lengths, profiles), and `Letters` the inequalities on the letters
that make the box recover: the horizontal covector bound `cZ`, the angle cap `psiPlus`, the kick
integral against `cQ > 1`, and the amplitude edges. From them come the initial steer state
(`initS`), the recovery of the steer box (`recoverS`) and the signs of the landing function at `0`
and `lamMax` (`signs_one`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1LeavesSteer

open Protocol Protocol.StageSetup BoxesStage1

/-- The ties between the first-stage box constants and the stage: planting direction `unitAt s`,
signs, `s ≤ 1/8`, slope and rate, blend and steer lengths, a positive target and the profile
facts. -/
structure Ties (pr : SteerProfiles) (S : Protocol.StageSetup 0) (c : FirstStageBoxConsts) (H2 : ℝ) :
    Prop where
  /-- The first planted direction is the unit vector at angle s. -/
  hp : S.P.p 0 = Mat2.unitAt c.s
  /-- The base amplitude A₀ is positive. -/
  A0_pos : 0 < S.P.A0
  /-- The first layer frequency is positive. -/
  N_pos : 0 < S.P.Nlay 0
  /-- The planting angle has positive sine. -/
  sin_pos : 0 < Real.sin c.s
  /-- The planting angle s is nonnegative. -/
  s_nonneg : 0 ≤ c.s
  /-- The planting angle s is at most 1/8. -/
  s_le : c.s ≤ 1 / 8
  /-- The blend-arc slope u₀ is the first layer frequency divided by sqrt A₀. -/
  u0_eq : c.u0 = S.P.Nlay 0 / Real.sqrt S.P.A0
  /-- The first growth rate is sqrt A₀ times sin s. -/
  rate : Real.sqrt S.P.A0 * Real.sin c.s = S.inp.Gam
  /-- The first growth-clock rate Γ is positive. -/
  Gam_pos : 0 < S.inp.Gam
  /-- The first steering rate Λ is positive. -/
  Lam_pos : 0 < S.inp.Lam
  /-- The blend occupies one unit of growth clock. -/
  blendLen : S.inp.blendLen = 1
  /-- The steer occupies 1 + 1/Λ units of growth clock. -/
  steerLen : S.inp.steerLen = 1 + 1 / S.inp.Lam
  /-- The temperature magnitude target is positive. -/
  target_pos : 0 < c.target
  /-- The blend exponent gam*hB is nonnegative. -/
  gamhB_nonneg : 0 ≤ c.gam * c.hB
  /-- The step is continuous, monotone and constant outside [0,1]; the kick is a continuous
  nonnegative unit-mass bump supported in (0,1). -/
  prof : Stage1SteerMass.ProfileFacts pr
  /-- The time step is differentiable on the real line. -/
  eta_diff : Differentiable ℝ pr.eta
  /-- The kick bump is differentiable on the real line. -/
  eta2_diff : Differentiable ℝ pr.eta2
  /-- The absolute kick bump is bounded by H₂ everywhere. -/
  eta2_bound : ∀ y : ℝ, |pr.eta2 y| ≤ H2

/-- The inequalities on the letters that make the first-stage steer box recover: bounds on `sin s`
and the kick against `cZ ≤ 1/4`, the angle cap `psiPlus`, the kick integral, the smallness of the
dip, and the amplitude edges. -/
structure Letters (S : Protocol.StageSetup 0) (c : FirstStageBoxConsts)
    (H2 cZ χlo cQ : ℝ) : Prop where
  /-- The horizontal component sin s of the initial covector is at most cZ. -/
  sin_le_cZ : Real.sin c.s ≤ cZ
  /-- The largest kick times its bump height H₂ is at most cZ. -/
  lam_le_cZ : S.inp.lamMax * H2 ≤ cZ
  /-- The horizontal covector cap cZ is at most 1/4. -/
  cZ_le : cZ ≤ 1 / 4
  /-- The angle cap covers s + (6/5)cZ. -/
  psiPlus_ge : c.s + 6 / 5 * cZ ≤ c.psiPlus
  /-- The upper recovered steering angle is nonnegative. -/
  psiPlus_nonneg : 0 ≤ c.psiPlus
  /-- The recovered upper angle lies below the assumed edge s+1. -/
  psiPlus_le : c.psiPlus ≤ c.s + 1
  /-- The searched kick interval [0, lamMax] is nonempty. -/
  lamMax_nonneg : 0 ≤ S.inp.lamMax
  /-- The kick-integral comparison constant cQ is strictly larger than one. -/
  cLam_gt : 1 < cQ
  /-- At maximum kick, the integrated forcing scale A₀ sin s lamMax/(ΛΓ) is at least Γ cQ. -/
  intQ_ge : S.inp.Gam * cQ ≤ S.P.A0 * Real.sin c.s * S.inp.lamMax * (1 / (S.inp.Lam * S.inp.Gam))
  /-- With δ = 1/(ΛΓ), the kick displacement bound A₀ sin s lamMax H₂ (1+Γδ)δ² is strictly less
  than two. -/
  small : S.P.A0 * Real.sin c.s * S.inp.lamMax * H2 *
    (1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
      (1 / (S.inp.Lam * S.inp.Gam)) ^ 2 < 2
  /-- The recovered covector-length floor χlo is positive. -/
  χlo_pos : 0 < χlo
  /-- The covector-length floor is below one minus half the kick displacement bound. -/
  χlo_le : χlo ≤ 1 - S.P.A0 * Real.sin c.s * S.inp.lamMax * H2 *
      (1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) * (1 / (S.inp.Lam * S.inp.Gam)) ^ 2 / 2
  /-- The lower temperature edge contains the worst blend magnitude enlarged by exp(1) and the
  factor 1+Γ/(ΛΓ). -/
  thetaLo_le : c.thetaLo ≤ (1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
      (-(c.target * Real.exp (c.gam * c.hB)) * Real.exp 1)
  /-- The lower temperature edge contains the initial blend value -target*exp(gam*hB). -/
  thetaLo_le' : c.thetaLo ≤ -(c.target * Real.exp (c.gam * c.hB))
  /-- The upper temperature edge is at least the negative target. -/
  thetaHi_ge : -c.target ≤ c.thetaHi
  /-- The upper temperature edge covers -2χlo times the target. -/
  thetaHi_ge' : 2 * χlo * (-c.target) ≤ c.thetaHi
  /-- The lower vorticity edge contains the negative product of the maximum dip slope and
  enlarged blend magnitude, divided by A₀ sin s/Nlay. -/
  omegaLo_le : c.omegaLo ≤ -(max S.inp.Gam (((1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
      (S.P.A0 * Real.sin c.s * S.inp.lamMax * (1 / (S.inp.Lam * S.inp.Gam))) -
        S.inp.Gam / 2) / χlo) *
      ((1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
        (-(-(c.target * Real.exp (c.gam * c.hB))) * Real.exp 1)) / (S.P.A0 *
          Real.sin c.s / S.P.Nlay 0))
  /-- The lower vorticity edge contains the initial arc value -u₀ target exp(gam*hB). -/
  omegaLo_le' : c.omegaLo ≤ c.u0 * (-(c.target * Real.exp (c.gam * c.hB)))
  /-- The upper vorticity edge covers the product of the maximum dip slope and enlarged blend
  magnitude, divided by A₀ sin s/Nlay. -/
  omegaHi_ge : max S.inp.Gam (((1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
      (S.P.A0 * Real.sin c.s * S.inp.lamMax * (1 / (S.inp.Lam * S.inp.Gam))) -
        S.inp.Gam / 2) / χlo) *
      ((1 + S.inp.Gam * (1 / (S.inp.Lam * S.inp.Gam))) *
        (-(-(c.target * Real.exp (c.gam * c.hB))) * Real.exp 1)) / (S.P.A0 *
          Real.sin c.s / S.P.Nlay 0) ≤
      c.omegaHi
  /-- The upper vorticity edge is nonnegative. -/
  omegaHi_nonneg : 0 ≤ c.omegaHi

/-- A state is in the recovered steer box exactly when it lies in the box and
`psi ∈ [0, psiPlus]`. -/
theorem st_recovered_iff (c : FirstStageBoxConsts) (taMax : ℝ) (y : StageState 1) :
    (runData1 c taMax).St.Recovered y ↔
      y ∈ Stage1SteerSet.box 0 c.psiPlus c.thetaLo c.thetaHi c.omegaLo c.omegaHi ∧
        y.psi ∈ Icc 0 c.psiPlus := by
  change (steerBoxes1 c).toRunData.Recovered y ↔ _
  rw [Boxes.toRunData_recovered, steerBoxes1_inRecovered]

/-- A state is in the assumed steer box exactly when `psi ∈ [s - 1, s + 1]`. -/
private theorem st_assumed_iff (c : FirstStageBoxConsts) (taMax : ℝ) (y : StageState 1) :
    (runData1 c taMax).St.Assumed y ↔ y.psi ∈ Icc (c.s - 1) (c.s + 1) := by
  change (steerBoxes1 c).toRunData.Assumed y ↔ _
  rw [Boxes.toRunData_assumed, steerBoxes1_inAssumed]

/-- A state is in the recovered blend box exactly when it lies on the blend arc. -/
private theorem B_recovered_iff (c : FirstStageBoxConsts) (taMax : ℝ) (y : StageState 1) :
    (runData1 c taMax).B.Recovered y ↔ y ∈ Stage1GrowthSet.arc c.u0 (-c.target) c.gam c.hB := by
  change (blendBoxes1 c).toRunData.Recovered y ↔ _
  rw [Boxes.toRunData_recovered, blendBoxes1_inRecovered]

/-- A state in the steer box is in the recovered steer box. -/
private theorem st_recovered_of_mem_box (c : FirstStageBoxConsts) (taMax : ℝ) {y : StageState 1}
    (hy : y ∈ Stage1SteerSet.box 0 c.psiPlus c.thetaLo c.thetaHi c.omegaLo c.omegaHi) :
    (runData1 c taMax).St.Recovered y :=
  (st_recovered_iff c taMax y).2 ⟨hy, (Stage1SteerSet.components_of_mem_box hy).2.1⟩

/-- A state on the blend arc has zero angle, identity flow map, slope `u0`, `Theta` in its interval,
and unit covector with horizontal component `sin s`. -/
private theorem arc_state_facts {P : Planting 1} {c : FirstStageBoxConsts}
    (hp : P.p 0 = Mat2.unitAt c.s)
    {y : StageState 1} (hy : y ∈ Stage1GrowthSet.arc c.u0 (-c.target) c.gam c.hB) :
    y.psi = 0 ∧ y.M 0 = ContinuousLinearMap.id ℝ R2 ∧ y.Omega 0 = c.u0 * y.Theta 0 ∧
      y.Theta 0 ∈ Icc (-c.target * Real.exp (c.gam * c.hB)) (-c.target) ∧
      (Readings.zeta P y 0) 0 = Real.sin c.s ∧ ‖Readings.zeta P y 0‖ = 1 := by
  obtain ⟨θ, hθ, rfl⟩ := hy
  refine ⟨rfl, rfl, rfl, hθ, ?_, ?_⟩
  · rw [Stage1GrowthSet.zeta_arcState, hp, (Mat2.unitAt_coord _).1]
  · rw [Stage1GrowthSet.zeta_arcState, hp, Stage1Basics.norm_unitAt]

/-- The initial steer leaf: after a recovered blend, the state at `t1` is in the recovered steer
box. -/
theorem initS (pr : SteerProfiles) (th : StageField.Thresholds) {S : Protocol.StageSetup 0}
    {c : FirstStageBoxConsts} {H2 cZ χlo cQ : ℝ} (T : Ties pr S c H2) (L : Letters S c H2 cZ χlo cQ)
    (taMax : ℝ) :
    (∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), (runData1 c taMax).B.Recovered (S.preSteer pr th t)) →
      (runData1 c taMax).St.Recovered (S.preSteer pr th (S.t1 pr th)) := by
  intro hB
  have ht1 : S.t1 pr th ∈ Icc (S.ta pr th) (S.t1 pr th) := by
    refine ⟨?_, le_rfl⟩
    change S.ta pr th ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
    rw [T.blendLen]
    exact le_add_of_nonneg_right (one_div_pos.mpr T.Gam_pos).le
  have hy := (B_recovered_iff c taMax _).1 (hB _ ht1)
  obtain ⟨hψ, hM, hΩ, hΘ, _, _⟩ := arc_state_facts T.hp hy
  apply st_recovered_of_mem_box
  apply Stage1SteerSet.mem_box_of_components
  · rw [hM, hψ, Stage1Basics.rot_zero]
  · rw [hψ]; exact ⟨le_rfl, L.psiPlus_nonneg⟩
  · have h1 := hΘ.1
    rw [neg_mul] at h1
    exact ⟨L.thetaLo_le'.trans h1, hΘ.2.trans L.thetaHi_ge⟩
  · rw [hΩ]
    have hu0 : 0 ≤ c.u0 := by
      rw [T.u0_eq]; exact div_nonneg T.N_pos.le (Real.sqrt_nonneg _)
    refine ⟨L.omegaLo_le'.trans ?_, le_trans ?_ L.omegaHi_nonneg⟩
    · have := mul_le_mul_of_nonneg_left hΘ.1 hu0
      rwa [neg_mul] at this
    · have hneg : (S.preSteer pr th (S.t1 pr th)).Theta 0 ≤ 0 :=
        hΘ.2.trans (neg_nonpos.mpr T.target_pos.le)
      exact mul_nonpos_of_nonneg_of_nonpos hu0 hneg

/-- A steer run from the state at `t1` that stays in the assumed steer box is a `SteerRun` of the
first stage, starting with `Theta` in its blend interval. -/
private theorem steerRun_of_leaf (pr : SteerProfiles) (th : StageField.Thresholds)
    {S : Protocol.StageSetup 0}
    {c : FirstStageBoxConsts} {H2 : ℝ} (T : Ties pr S c H2) (taMax : ℝ)
    (hB : ∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), (runData1 c taMax).B.Recovered (S.preSteer pr th t))
    {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) {c' : ℝ} (hc' : c' ∈ Icc (S.t1 pr th) (S.tb pr th))
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c' x)
    (hx0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hass : ∀ t ∈ Icc (S.t1 pr th) c', (runData1 c taMax).St.Assumed (x t)) :
    Stage1SteerRecover.SteerRun pr S.P S.clock (S.frozenAt pr th l) (S.U th) x c.s S.inp.Gam
      S.inp.lamMax H2 (S.t1 pr th) c' ∧
      (x (S.t1 pr th)).Theta 0 ∈ Icc (-c.target * Real.exp (c.gam * c.hB)) (-c.target) := by
  have ht1 : S.t1 pr th ∈ Icc (S.ta pr th) (S.t1 pr th) := by
    refine ⟨?_, le_rfl⟩
    change S.ta pr th ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
    rw [T.blendLen]
    exact le_add_of_nonneg_right (one_div_pos.mpr T.Gam_pos).le
  have hy := (B_recovered_iff c taMax _).1 (hB _ ht1)
  obtain ⟨hψ, hM, hΩ, hΘ, hz1, hchi⟩ := arc_state_facts T.hp hy
  have hΘneg : (S.preSteer pr th (S.t1 pr th)).Theta 0 < 0 :=
    lt_of_le_of_lt hΘ.2 (neg_neg_of_pos T.target_pos)
  refine ⟨?_, by rw [hx0]; exact hΘ⟩
  exact
    { hp := T.hp
      sol := hsol
      psi_init := by rw [hx0]; exact hψ
      M_init := by rw [hx0]; exact hM
      Theta_init := by rw [hx0]; exact hΘneg
      Omega_init := by rw [hx0, hΩ, T.u0_eq]
      prof := T.prof
      eta_diff := T.eta_diff
      eta2_diff := T.eta2_diff
      eta2_bound := T.eta2_bound
      A0_pos := T.A0_pos
      N_pos := T.N_pos
      sin_pos := T.sin_pos
      s_nonneg := T.s_nonneg
      s_le := T.s_le
      rate := T.rate
      Gam_eq := rfl
      Gam_pos := T.Gam_pos
      Lam_pos := T.Lam_pos
      t1_eq := rfl
      z1_eq := hz1
      chi1_eq := hchi
      lam_nonneg := hl.1
      lam_le := hl.2
      c_le := by
        have h2 := hc'.2
        have h3 : S.tb pr th = S.t1 pr th + (1 + 1 / S.inp.Lam) / S.inp.Gam := by
          change S.t1 pr th + S.inp.steerLen / S.inp.Gam = _
          rw [T.steerLen]
        rw [h3] at h2
        exact h2
      psi_box := fun t ht ↦ (st_assumed_iff c taMax (x t)).1 (hass t ht) }

/-- Recovery of the steer box of the first stage. -/
theorem recoverS (pr : SteerProfiles) (th : StageField.Thresholds) {S : Protocol.StageSetup 0}
    {c : FirstStageBoxConsts} {H2 cZ χlo cQ : ℝ} (T : Ties pr S c H2) (L : Letters S c H2 cZ χlo cQ)
    (taMax : ℝ) :
    (∀ t ∈ Icc S.tin (S.thor), (runData1 c taMax).G.Recovered (S.virtualGrowth pr th t)) →
    (∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), (runData1 c taMax).B.Recovered (S.preSteer pr th t)) →
    ∀ l ∈ Icc 0 S.inp.lamMax, ∀ c' ∈ Icc (S.t1 pr th) (S.tb pr th), ∀ x : ℝ → StageState 1,
      ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c' x →
      x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th) →
      (∀ t ∈ Icc (S.t1 pr th) c', (runData1 c taMax).St.Assumed (x t)) →
      ∀ t ∈ Icc (S.t1 pr th) c', (runData1 c taMax).St.Recovered (x t) := by
  intro _ hB l hl c' hc' x hsol hx0 hass t ht
  obtain ⟨R, hΘ⟩ := steerRun_of_leaf pr th T taMax hB hl hc' hsol hx0 hass
  apply st_recovered_of_mem_box
  have hTlo : -(c.target * Real.exp (c.gam * c.hB)) ≤ (x (S.t1 pr th)).Theta 0 := by
    have h := hΘ.1; rwa [neg_mul] at h
  exact R.recover_box L.sin_le_cZ L.lam_le_cZ L.cZ_le L.psiPlus_ge L.small L.χlo_pos L.χlo_le
    hTlo hΘ.2 L.thetaLo_le L.thetaHi_ge L.thetaHi_ge' L.omegaLo_le L.omegaHi_ge t ht

/-- The recovered steer box lies inside the assumed one. -/
private theorem assumed_of_recovered {S : Protocol.StageSetup 0} {c : FirstStageBoxConsts}
    {H2 cZ χlo cQ : ℝ}
    {pr : SteerProfiles} (T : Ties pr S c H2) (L : Letters S c H2 cZ χlo cQ) (taMax : ℝ)
    {y : StageState 1} (hy : (runData1 c taMax).St.Recovered y) :
      (runData1 c taMax).St.Assumed y := by
  obtain ⟨_, hψ⟩ := (st_recovered_iff c taMax y).1 hy
  rw [st_assumed_iff]
  exact ⟨by linarith [hψ.1, T.s_le], hψ.2.trans L.psiPlus_le⟩

/-- The signs leaf of the first stage: after recovered runs, the landing function is negative at `0`
and nonnegative at `lamMax`. -/
theorem signs_one (pr : SteerProfiles) (th : StageField.Thresholds) {S : Protocol.StageSetup 0}
    {c : FirstStageBoxConsts} {H2 cZ χlo cQ : ℝ} (T : Ties pr S c H2) (L : Letters S c H2 cZ χlo cQ)
    (taMax : ℝ)
    (hsolves : ∀ l ∈ Icc 0 S.inp.lamMax,
      ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) (S.tb pr th) (S.family pr th l))
    (hstart : ∀ l ∈ Icc 0 S.inp.lamMax, S.family pr th l (S.t1 pr th) =
      S.preSteer pr th (S.t1 pr th))
    (hB : ∀ t ∈ Icc (S.ta pr th) (S.t1 pr th),
      (runData1 c taMax).B.Recovered (S.preSteer pr th t)) :
    (∀ l ∈ Icc 0 S.inp.lamMax, ∀ t ∈ Icc (S.t1 pr th) (S.tb pr th),
        (runData1 c taMax).St.Recovered (S.family pr th l t)) →
      S.landing pr th 0 < 0 ∧ 0 ≤ S.landing pr th S.inp.lamMax := by
  intro hrec
  have hlam0 : (0 : ℝ) ∈ Icc 0 S.inp.lamMax := ⟨le_rfl, L.lamMax_nonneg⟩
  have hlamM : S.inp.lamMax ∈ Icc 0 S.inp.lamMax := ⟨L.lamMax_nonneg, le_rfl⟩
  have hG := T.Gam_pos
  have hΛ := T.Lam_pos
  have htb : S.tb pr th = S.t1 pr th + 1 / S.inp.Gam + 1 / (S.inp.Lam * S.inp.Gam) := by
    change S.t1 pr th + S.inp.steerLen / S.inp.Gam = _
    rw [T.steerLen]; field_simp; ring
  have htbI : S.tb pr th ∈ Icc (S.t1 pr th) (S.tb pr th) := by
    refine ⟨?_, le_rfl⟩
    rw [htb]
    have := one_div_pos.mpr hG
    have := one_div_pos.mpr (mul_pos hΛ hG)
    linarith
  have htd_lt : S.t1 pr th + 1 / S.inp.Gam < S.tb pr th := by
    rw [htb]; exact lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos hΛ hG))
  have hR := fun l (hl : l ∈ Icc 0 S.inp.lamMax) ↦
    steerRun_of_leaf pr th T taMax hB hl htbI (hsolves l hl) (hstart l hl)
      (fun t ht ↦ assumed_of_recovered T L taMax (hrec l hl t ht))
  constructor
  · obtain ⟨R, _⟩ := hR 0 hlam0
    obtain ⟨h, _, _⟩ := R.dip_record htd_lt
    have hcδ : S.t1 pr th + 1 / S.inp.Gam + (S.tb pr th - (S.t1 pr th + 1 / S.inp.Gam)) =
        S.tb pr th := by
      ring
    have hfirst := R.first_record
    have htdI : S.t1 pr th + 1 / S.inp.Gam ∈
        Icc (S.t1 pr th) (min (S.tb pr th) (S.t1 pr th + 1 / S.inp.Gam)) :=
      (R.td_facts htd_lt).1
    have hΩd : (S.family pr th 0 (S.t1 pr th + 1 / S.inp.Gam)).Omega 0 < 0 := (hfirst.neg _ htdI).2
    have hΩc := h.Ω_cont
    have hΩder := h.Ω_deriv
    rw [hcδ] at hΩc hΩder
    have hb0 : ∀ t ∈ Ioo (S.t1 pr th + 1 / S.inp.Gam) (S.tb pr th),
        Readings.bcoef S.P (S.family pr th 0 t) 0 = 0 := by
      intro t ht
      obtain ⟨_, _, _, _, hb⟩ :=
        R.follow t ⟨le_trans (le_add_of_nonneg_right (one_div_pos.mpr hG).le)
        ht.1.le, ht.2.le⟩
      have hZ := Stage1SteerMass.Zsteer_eq_dip R.prof R.Gam_pos' (S.frozenAt pr th 0) (t := t)
        (by rw [R.t1_eq, R.Gam_eq]; exact ht.1.le)
      rw [hb, hZ]
      change S.P.Nlay 0 * -(0 * (S.frozenAt pr th 0).chi1 * _) = 0
      ring
    change (S.family pr th 0 (S.tb pr th)).Omega 0 < 0
    exact Stage1Landing.landing_neg_of_b_zero (Ω := fun t ↦ (S.family pr th 0 t).Omega 0)
      htd_lt.le hΩc hΩder hb0 hΩd
  · obtain ⟨R, _⟩ := hR S.inp.lamMax hlamM
    obtain ⟨h, ⟨_, hwd⟩, _⟩ := R.dip_record htd_lt
    obtain hwin := R.dip_chi_window htd_lt L.small
    have hcδ : S.t1 pr th + 1 / S.inp.Gam + (S.tb pr th - (S.t1 pr th + 1 / S.inp.Gam)) =
        S.tb pr th := by
      ring
    have hneg : ∀ t ∈ Icc (S.t1 pr th + 1 / S.inp.Gam)
        (S.t1 pr th + 1 / S.inp.Gam + (S.tb pr th - (S.t1 pr th + 1 / S.inp.Gam))),
        (S.family pr th S.inp.lamMax t).Theta 0 < 0 := by
      rw [hcδ]; exact fun t ht ↦ (hwin t ht).1
    have hQ := Stage1SteerRecover.SteerRun.dip_intQ_eq_of_end R htb
    have hlam : (S.frozenAt pr th S.inp.lamMax).lam = S.inp.lamMax := rfl
    rw [hlam] at hQ
    have hpos := Stage1Landing.landing_pos_at_max h hneg hG hwd L.cLam_gt
        (by rw [hQ]; exact L.intQ_ge)
    rw [hcδ] at hpos
    change 0 ≤ (S.family pr th S.inp.lamMax (S.tb pr th)).Omega 0
    exact hpos.le

end Stage1LeavesSteer
end StageAux
end Skeleton
end AffineCore
