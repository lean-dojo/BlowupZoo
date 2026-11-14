/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.Conclusions

public import AffineCore.Skeleton.Framework.StageAux.BaseCase
public import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.Stage1Clock
import AffineCore.Skeleton.Framework.StageAux.Stage1ExactLanding
import AffineCore.Skeleton.Framework.StageAux.Stage1Isometry
import AffineCore.Skeleton.Framework.StageAux.Stage1Rigidity
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Init

/-!
# The end state of the first stage

From the conclusions of the first stage, describes its trajectory at `tb`: the ramp of the first
layer is complete, the flow map is `rot psi`, the trajectory is a steer run, `psi = s*` and the
covector is `e 1` (`psi_tb`, `zeta_tb`), and the log gain of `-Theta` from `ta` to `tb` lies in
`[1 + log 2, 2 + 1/Lambda1]` (`traj_gain`). `firstStageTerminal_of_conclusions` packages these as
the terminal facts `BaseCase.FirstStageTerminal` that start the induction of Lemma S.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Terminal

open Protocol Protocol.StageSetup

/-- The first growth lasts at least `1 / (sigma0 sin s*)`. -/
theorem ta_ge (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ) (hN1 : 1 ≤ N1)
    (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin + (P.sigma0 * Real.sin P.sStar)⁻¹ ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  have h := Stage1Run.Gam_mul_ta_sub_tin W P hP N1 hN1 k D hC
  have h2 : (P.sigma0 * Real.sin P.sStar)⁻¹ ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin := by
    rw [inv_eq_one_div, div_le_iff₀ hΓ]
    linarith
  linarith

/-- The stage one ramp of the bottom layer equals one from the end of stage one on. -/
theorem ramp_zero_eq_one_of_tb_le (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) {t : ℝ}
    (ht : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ≤ t) :
    Readings.ramp (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      t 0 = 1 := by
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨-, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨-, -, htin, hGam, -⟩ := Stage1Plant.planting_plant_zero (protocolData W.CS P N1 k).H0.P
    (Mat2.unitAt (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.sAngle)
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Nlay (protocolData W.CS P N1 k).H0.tin
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam
  have h := Stage1Run.Gam_mul_ta_sub_tin W P hP N1 hN1 k D hC
  unfold Readings.ramp
  rw [← stageSetup_zero_P] at htin hGam
  rw [htin, hGam, Stage1Run.inp0_Gam, ← stageSetup_zero_tin]
  apply hP.eta_one
  have hmono := mul_le_mul_of_nonneg_left (by linarith :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ≤
      t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin) hΓ.le
  linarith

/-- At `tb` the ramp of the first layer is `1`. -/
theorem ramp_tb (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ) (hN1 : 1 ≤ N1)
    (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    Readings.ramp (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) 0 = 1 :=
  ramp_zero_eq_one_of_tb_le W P hP N1 hN1 k hL1 D hC le_rfl

/-- The first trajectory starts with zero angle and the identity flow map. -/
private theorem traj_tin_pins (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin).psi = 0 ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin).M 0 =
        ContinuousLinearMap.id ℝ R2 := by
  obtain ⟨hp, -, -⟩ := Stage1Run.P0_facts W P N1 k
  have htin : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨le_rfl, (tin_lt_ta hC).le⟩
  rw [traj_eq_growth hC htin,
    Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ ⟨le_rfl, concl_tin_le_thor hC⟩]
  obtain ⟨h1, h2, -⟩ :=
    Stage1Run.pins_of_arcState (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
    hp (N1 / P.sigma0)
    (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) * Real.exp (P.sigma0 * Real.sin P.sStar *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tin -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)))
  exact ⟨h1, h2⟩

/-- Along the first trajectory, the flow map is `rot psi`. -/
theorem traj_M_eq_rot (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).M 0 =
        Mat2.rot ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).psi := by
  obtain ⟨hψ, hM⟩ := traj_tin_pins W P hP N1 hN1 k D hC
  exact Stage1Rigidity.M_eq_rot_psi_field (protocolData W.CS P N1 k).pr
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th))
    (traj_solves hC) (by rw [hM, hψ, Stage1Basics.rot_zero])

/-- The stage one trajectory keeps its angle within one of `sStar` from `t1` to `tb`. -/
@[expose] def TrajPsiBox (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : Prop :=
  ∀ t ∈ Icc
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)

/-- The first trajectory on the steer is a `SteerRun`, given the angle box. -/
theorem traj_steerRun (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : TrajPsiBox W P N1 k) :
    Stage1SteerRecover.SteerRun (protocolData W.CS P N1 k).pr
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th))
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).U (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      P.sStar (P.sigma0 * Real.sin P.sStar)
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax P.H2
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
  rw [hC.traj_eq]
  refine Stage1Run.steerRun_of_conclusions W P hP hPW.sStar_le N1 hN1 k D hC _ (lam_mem_Icc hC) ?_
  intro t ht
  rw [← traj_eq_family hC t]
  exact hbox t ht

/-- At `tb` the first trajectory has `psi = s*`. -/
theorem psi_tb (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : TrajPsiBox W P N1 k) :
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).psi = P.sStar := by
  have R := traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  obtain ⟨-, -, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨-, -, hψ, -⟩ := R.follow _ ⟨ht1, le_rfl⟩
  rw [hψ, Stage1ExactLanding.Zsteer_tb_eq_zero R.prof R.Gam_pos' R.Lam_pos _ ?_, Real.arcsin_zero,
    sub_zero]
  rw [R.t1_eq, R.Gam_eq, show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam =
      P.Lambda1
    from Stage1Run.inp0_Lam W P N1 k]
  exact Stage1Run.tb0_eq W P N1 k

/-- At `tb` the first covector is `e 1`. -/
theorem zeta_tb (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible) (hPW : P.Compatible W)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : TrajPsiBox W P N1 k) :
    Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 0 = e 1 := by
  obtain ⟨hp, -, -⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  exact Stage1ExactLanding.zeta_eq_e1 hp
    (traj_M_eq_rot W P hP N1 hN1 k D hC _ ⟨(htin.le.trans hta).trans ht1, le_rfl⟩)
    (psi_tb W P hP hPW N1 hN1 k D hC hbox)

/-- The log gain of `-Theta` of the first trajectory from `ta` to `tb` lies in
`[1 + log 2, 2 + 1/Lambda1]`. -/
theorem traj_gain (W : LemmaSWindows) (P : DesignParams) (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : TrajPsiBox W P N1 k) :
    -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (beta - 1) ∧
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 < 0 ∧
    Real.log (-((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 /
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0) ∈
      Icc (1 + Real.log 2) (2 + 1 / P.Lambda1) := by
  refine Stage1Run.landing_gain_of_conclusions W hW P hP hPW N1 hN1 k D hC ?_
  intro t ht
  rw [← traj_eq_family hC t]
  exact hbox t ht

/-- From the conclusions of the first stage and the bounds `gainLo ≤ e^{1 + log 2}`,
`e^{2 + 1/Lambda1} ≤ gainHi`, the terminal facts of the first stage. -/
theorem firstStageTerminal_of_conclusions (W : LemmaSWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (C : LemmaS.HypConsts) (D : StageRunData 0)
    (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hN1 : 1 ≤ N1)
    (hL1 : 1 ≤ logGain P N1 k 1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : TrajPsiBox W P N1 k)
    (hA0_anchor : P.A0 ≤ C.aTolLand * (Real.exp (1 + Real.log 2) * N1 ^ beta))
    (hA0_sep : P.A0 ≤ C.sigmaSep ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta))
    (hA0_cube : P.A0 ^ 3 ≤ Real.exp (1 + Real.log 2) * N1 ^ beta)
    (hA0_top : Real.exp (2 + 1 / P.Lambda1) * N1 ^ beta + P.A0 ≤ C.clockHi * N1 ^ beta)
    (hclockLo : C.clockLo ≤ Real.exp (1 + Real.log 2))
    (hgainLo : C.gainLo ≤ Real.exp (1 + Real.log 2))
    (hgainHi : Real.exp (2 + 1 / P.Lambda1) ≤ C.gainHi)
    (haTol : 0 ≤ C.aTolLand) (hsigmaSep : 0 ≤ C.sigmaSep) :
    BaseCase.FirstStageTerminal P N1 C (protocolData W.CS P N1 k) := by
  obtain ⟨hp, hN, hA⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨htin, hta, ht1, htb⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hNb : 0 < N1 ^ beta := Real.rpow_pos_of_pos hN1pos _
  have hM := traj_M_eq_rot W P hP N1 hN1 k D hC
  have hMb := hM _ ⟨(htin.le.trans hta).trans ht1, le_rfl⟩
  have hpsi := psi_tb W P hP hPW N1 hN1 k D hC hbox
  have hzeta := zeta_tb W P hP hPW N1 hN1 k D hC hbox
  have hramp := ramp_tb W P hP N1 hN1 k hL1 D hC
  obtain ⟨hPa, hΘb, hlog⟩ := traj_gain W P hW hP hPW N1 hN1 k D hC hbox
  have hPb : 0 < Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) 0 := by
    unfold Readings.Pamp; linarith
  have hPa' : -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 =
          N1 ^ (-1 + beta) := by
    rw [hPa]; ring_nf
  have hPa0 :
      0 < -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 := by
    rw [hPa]; exact Real.rpow_pos_of_pos hN1pos _
  obtain ⟨hAlo, hAhi⟩ := Stage1Clock.flatAmp_mem_of_logGain hN1pos hPa' hPb hlog
  obtain ⟨hPlo, hPhi⟩ := Stage1Clock.amp_mem_of_logGain hPa0 hPb hlog
  have hcos : 0 ≤ Real.cos P.sStar := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [hP.sStar_pos, Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
    · linarith [hP.sStar_lt_one, Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
  have hA0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA]; linarith [hP.one_le_A0]
  have hN0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 := by
    rw [hN]; exact hN1pos.le
  obtain ⟨hGlo, hGhi⟩ := Stage1Clock.norm_Gbelow_two_sandwich (protocolData W.CS P N1 k).pr.eta
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P _ _ P.sStar hramp hzeta hpsi
      hcos hA0 hN0 hPb.le
  rw [Stage1Clock.Aamp_eq_of_landing _ _ hzeta, hN] at hGlo hGhi
  rw [hA] at hGhi
  have hσ : (Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th =
      Real.sqrt ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 2‖ := rfl
  have hGpos : 0 < ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 2‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hNb) hAlo) hGlo
  have hσsq := Stage1Clock.sqrt_norm_sq (Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 2)
  have hσ0eq : P.sigma0 ^ 2 = P.A0 := by
    unfold DesignParams.sigma0; exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hbeta : beta - 1 = -(7 : ℝ) / 8 := by unfold beta; norm_num
  refine
    { ta_ge := ta_ge W P hP N1 hN1 k hL1 D hC
      rigid := ?_
      psi_tb := hpsi
      det_tb := by rw [hMb, Mat2.det_rot]
      normM_tb := (Stage1Isometry.of_rot hMb).1.le
      normMinv_tb := (Stage1Isometry.of_rot hMb).2.1.le
      Theta_tb := hΘb
      gain_tb := ?_
      sigma_pos := by rw [hσ]; exact Real.sqrt_pos.mpr hGpos
      clock := ?_
      sep := ?_
      Aratio := ?_ }
  · intro t ht
    refine ⟨Stage1Angles.zeta_eq hp (hM t ht), ?_⟩
    rcases le_total t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hle | hle
    · have hpre := traj_eq_pre hC ⟨ht.1, hle⟩
      rw [Stage1Controls.preSteer_eq_virtualGrowth,
        Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ ⟨ht.1,
          (hle.trans ht1).trans htb⟩] at hpre
      rw [hpre]
      obtain ⟨hψ0, -⟩ :=
        Stage1Run.pins_of_arcState (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        hp (N1 / P.sigma0)
        (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) * Real.exp (P.sigma0 * Real.sin P.sStar *
          (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)))
      rw [hψ0, sub_zero, abs_of_pos hP.sStar_pos]
      linarith [hP.sStar_lt_one, Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
    · obtain ⟨h1, h2⟩ := hbox t ⟨hle, ht.2⟩
      have : |P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      linarith [Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
  · rw [← hbeta, ← hPa]
    have h7 : 0 ≤ N1 ^ (beta - 1) := (Real.rpow_pos_of_pos hN1pos _).le
    rw [hPa] at hPlo hPhi ⊢
    unfold Readings.Pamp at hPlo hPhi ⊢
    constructor
    · calc C.gainLo * N1 ^ (beta - 1) ≤ Real.exp (1 + Real.log 2) * N1 ^ (beta - 1) :=
            mul_le_mul_of_nonneg_right hgainLo h7
        _ = N1 ^ (beta - 1) * Real.exp (1 + Real.log 2) := mul_comm _ _
        _ ≤ _ := hPlo
    · calc _ ≤ N1 ^ (beta - 1) * Real.exp (2 + 1 / P.Lambda1) := hPhi
        _ = Real.exp (2 + 1 / P.Lambda1) * N1 ^ (beta - 1) := mul_comm _ _
        _ ≤ C.gainHi * N1 ^ (beta - 1) := mul_le_mul_of_nonneg_right hgainHi h7
  · rw [hσ, hσsq]
    constructor
    · calc C.clockLo * N1 ^ beta ≤ Real.exp (1 + Real.log 2) * N1 ^ beta :=
            mul_le_mul_of_nonneg_right hclockLo hNb.le
        _ ≤ _ := hAlo.trans hGlo
    · linarith
  · rw [hσ]
    constructor
    · have h1 : P.A0 ≤ C.sigmaSep ^ 2 * ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)) 2‖ :=
        hA0_sep.trans (mul_le_mul_of_nonneg_left (hAlo.trans hGlo) (sq_nonneg _))
      unfold DesignParams.sigma0
      calc Real.sqrt P.A0 ≤ Real.sqrt (C.sigmaSep ^ 2 * _) := Real.sqrt_le_sqrt h1
        _ = C.sigmaSep * Real.sqrt _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsigmaSep]
    · refine Stage1Clock.cube_le_sqrt_of_pow_six_le ?_
      have h6 : P.sigma0 ^ 6 = P.A0 ^ 3 := by rw [← hσ0eq]; ring
      rw [h6]
      exact hA0_cube.trans (hAlo.trans hGlo)
  · rw [hσ, hσsq]
    have hA0ε : P.A0 ≤ C.aTolLand *
        (N1 * Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 0) := le_mul_of_le_mul_of_nonneg_left
            hA0_anchor hAlo haTol
    exact (Stage1Clock.windows_of_sandwich hGlo hGhi hA0ε haTol hNb (Real.exp_pos _)
        hAlo hAhi le_rfl
      le_rfl).2

end Stage1Terminal
end StageAux
end Skeleton
end AffineCore
