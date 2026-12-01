/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.Stage1Clock
import AffineCore.Skeleton.Framework.StageAux.Stage1ExactLanding
import AffineCore.Skeleton.Framework.StageAux.Stage1Landing

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
public import AffineCore.Skeleton.Framework.StageAux.Stage1Terminal
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerMass
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerExtras
import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
import AffineCore.Skeleton.Framework.StageAux.Stage1GainFloor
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Proposition 4.12 (a), (c) and (f) for the first stage

From the conclusions of the first stage, proves the parts (a), (c) and (f) of Proposition 4.12 for
the readout. `HoldFacts` describes the hold after the first landing, from `tB 1` to `tA 2`: no
stirring, `psi = s*`, the first covector `unitAt 0`, `Omega 1 = 0` and `Theta 1` frozen. Then the
strain below the second layer vanishes and the gradient below it is
`-A0 unitAt (-s*) - Aamp 1 unitAt 0` (`itemA_at`). Along the first growth the trajectory keeps
`-Theta ≥ N1^{β - 1}` after the hit (`traj_Theta_window`), and `ahat = sigma0 sin s*` on the whole
first stage (`ahat_eq`).
-/

public section

noncomputable section

open Set MeasureTheory
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1RowsC

open Protocol Protocol.StageSetup

/-- On the first stage, the readout angle and the covector, tilt and amplitudes of layer `1` are
those of the trajectory, and the trajectory keeps `|s* - psi| ≤ 1`. -/
private theorem window_facts (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) :
    (Protocol.readout W P N1 k).psi t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).psi ∧
      (Protocol.readout W P N1 k).zeta 1 t =
        Mat2.unitAt (P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi) ∧
      (Protocol.readout W P N1 k).phi 1 t =
        P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi ∧
      (Protocol.readout W P N1 k).Theta 1 t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Theta 0 ∧
      (Protocol.readout W P N1 k).Omega 1 t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Omega 0 ∧
      |P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi| ≤ 1 := by
  obtain ⟨hψ, hζ, -, hΘ, hΩ⟩ := BaseCase.readout_window W P N1 k hidx0 hidx1 ht
  obtain ⟨hp, -, -⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨-, -, ht1, htb⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hz := Stage1Angles.zeta_eq hp (Stage1Terminal.traj_M_eq_rot W P hP N1 hN1 k D hC t ht)
  have hbr : |P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi| ≤ 1 := by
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
      exact hP.sStar_lt_one.le
    · obtain ⟨h1, h2⟩ := hbox t ⟨hle, ht.2⟩
      rw [abs_le]; constructor <;> linarith
  have hζ' : (Protocol.readout W P N1 k).zeta 1 t =
      Mat2.unitAt (P.sStar - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi) := by rw [hζ, hz]
  refine ⟨hψ, hζ', ?_, hΘ, hΩ, hbr⟩
  have hlt := Stage1SteerRecover.SteerRun.one_lt_pi_div_two
  obtain ⟨hl, hr⟩ := abs_le.mp hbr
  change Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta 1 t)) 0) = _
  rw [hζ', Mat2.unitVec, Stage1Basics.norm_unitAt, div_one, one_smul, (Mat2.unitAt_coord _).1,
    Real.arcsin_sin (by linarith) (by linarith)]

/-- On the first stage, the normalised coefficient `ahat` of layer `1` is `sigma0 sin s*`. -/
private theorem ahat_eq (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) :
    (Protocol.readout W P N1 k).ahat P N1 k 1 t = P.sigma0 * Real.sin P.sStar := by
  obtain ⟨hψ, hζ, hφ, -, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 ht
  rw [(Stage1Readout.ahat_bhat_one _ P N1 k t).1, Stage1Readout.calG_one, Stage1Readout.sigma_zero]
  unfold SkeletonReadout.thetaPair SkeletonReadout.tilt
  rw [ite_eq_right one_ne_zero, ite_eq_left rfl, hφ, hψ, hζ, Stage1Basics.norm_unitAt, one_mul,
      sub_neg_eq_add,
    sub_add_cancel]
  have hA0 : 0 ≤ P.A0 := by linarith [hP.one_le_A0]
  unfold DesignParams.sigma0
  rw [div_eq_iff (Real.sqrt_pos.mpr (by linarith [hP.one_le_A0])).ne']
  rw [mul_comm (Real.sqrt P.A0 * Real.sin P.sStar), ← mul_assoc, Real.mul_self_sqrt hA0]

/-- Proposition 4.12 (f) from the conclusions of the first stage and the stage index facts. -/
theorem firstStageMasses_of_conclusions (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    StageAnalysis.FirstStageMasses W P N1 k (Protocol.readout W P N1 k) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨htin, hta, ht1, htb⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨hp, _, _⟩ := Stage1Run.P0_facts W P N1 k
  have R := Stage1Terminal.traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  have eA := Stage1Readout.tA_one W P N1 k
  have eB := Stage1Readout.tB_one W P N1 k
  have eσ : (Protocol.readout W P N1 k).sigma 0 = P.sigma0 := Stage1Readout.sigma_zero W P N1 k
  have eΛ := Stage1Readout.Lam_one P N1 k
  have elamMax := Stage1Readout.lamMax_one W P N1 k
  have hab : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := hta.trans ht1
  have hsub :
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) ⊆
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := Icc_subset_Icc htin.le le_rfl
  have hahat : EqOn (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k 1 t|)
      (fun _ ↦ |P.sigma0 * Real.sin P.sStar|)
      (uIcc ((Protocol.readout W P N1 k).tA 1) ((Protocol.readout W P N1 k).tB 1)) := by
    intro t ht
    rw [eA, eB, uIcc_of_le hab] at ht
    simp only
    rw [ahat_eq W P hP N1 hN1 k D hC hbox hidx0 hidx1 (hsub ht)]
  have hintA : IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k 1 t|) volume
      ((Protocol.readout W P N1 k).tA 1) ((Protocol.readout W P N1 k).tB 1) :=
    (continuousOn_const.congr hahat).intervalIntegrable
  have hIA : (∫ t in ((Protocol.readout W P N1 k).tA 1)..((Protocol.readout W P N1 k).tB 1),
      |(Protocol.readout W P N1 k).ahat P N1 k 1 t|) = 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ := by
    rw [intervalIntegral.integral_congr hahat, Stage1SteerMass.integral_abs_const hΓ.le, eA, eB, eΛ,
      ← Stage1Run.inp0_Gam W P N1 k]
    have h := ReadoutDict.Gam_mul_tb_sub_ta W P N1 k 0
      hΓ.ne'
    rw [show (Readout.inputs (protocolData W.CS P N1 k) 0).Lam =
        _ from Stage1Run.inp0_Lam W P N1 k] at h
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam =
      (Readout.inputs (protocolData W.CS P N1 k) 0).Gam from rfl, h, one_div]
    ring
  have hfc : ContinuousOn (fun t ↦ ((Protocol.readout W P N1 k).zeta 1 t) 0)
      (Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) := by
    refine ContinuousOn.congr (f := fun t ↦ Real.sin (P.sStar -
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi)) ?_ ?_
    · exact Real.continuous_sin.comp_continuousOn ((continuousOn_const.sub
        (StageState.continuous_psi.comp_continuousOn (traj_continuousOn hC))).mono hsub)
    · intro t ht
      obtain ⟨-, hζ, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 (hsub ht)
      simp only
      rw [hζ, (Mat2.unitAt_coord _).1]
  have hf1 :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Protocol.readout W P N1 k).zeta 1 t) 0 = Real.sin P.sStar := by
    intro t ht
    have ht' : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨htin.le.trans ht.1, ht.2.trans ht1⟩
    obtain ⟨-, hζ, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 ht'
    have hpre := traj_eq_pre hC ⟨ht'.1, ht.2⟩
    rw [Stage1Controls.preSteer_eq_virtualGrowth,
      Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ ⟨ht'.1,
        ht.2.trans (ht1.trans htb)⟩] at hpre
    obtain ⟨hψ0, -⟩ :=
      Stage1Run.pins_of_arcState (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      hp (N1 / P.sigma0)
      (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) * Real.exp (P.sigma0 * Real.sin P.sStar *
        (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)))
    rw [hζ, hpre, hψ0, sub_zero, (Mat2.unitAt_coord _).1]
  have hf2 :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Protocol.readout W P N1 k).zeta 1 t) 0 =
        StageField.Zsteer (protocolData W.CS P N1 k).pr
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) t := by
    intro t ht
    have ht' : t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 0)
        (Readout.tB (protocolData W.CS P N1 k) 0) :=
      ⟨(htin.le.trans hta).trans ht.1, ht.2⟩
    obtain ⟨-, hζ, -⟩ := BaseCase.readout_window W P N1 k hidx0 hidx1 ht'
    obtain ⟨-, hz, -⟩ := R.follow t ht
    rw [hζ]
    exact hz
  have hcL : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax / Real.sin P.sStar :=
    div_nonneg ((lam_mem_Icc hC).1.trans (lam_mem_Icc hC).2) hsin.le
  have hB := Stage1SteerMass.integral_abs_bhat_le_of_abs_lam R.prof R.Gam_pos' R.Lam_pos
    (F := (Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th))
    (σ₀ := (Protocol.readout W P N1 k).sigma 0) (s := P.sStar)
    (cL := (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax / Real.sin P.sStar)
    (ta := (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
    (by rw [eσ]; exact hσ0) hsin (by rw [eσ]; exact R.Gam_eq) ?_ ?_ ?_ ?_ ?_ hcL hfc hf1 hf2
  rotate_left
  · rw [R.t1_eq, R.Gam_eq]; exact Stage1Readout.t1_zero_eq W P N1 k
  · change (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th = _
    rw [R.t1_eq, R.Gam_eq, show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam =
        P.Lambda1
      from Stage1Run.inp0_Lam W P N1 k]
    exact Stage1Run.tb0_eq W P N1 k
  · rw [R.z1_eq, abs_of_pos hsin]
  · change |(Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th| ≤ _
    rw [abs_of_nonneg (lam_mem_Icc hC).1, div_mul_cancel₀ _ hsin.ne']
    exact (lam_mem_Icc hC).2
  · rw [R.chi1_eq, abs_one]
  have hintB : IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).bhat 1 t|) volume
      ((Protocol.readout W P N1 k).tA 1) ((Protocol.readout W P N1 k).tB 1) := by
    rw [eA, eB]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (continuousOn_const.mul hfc).abs
  have hIB : (∫ t in ((Protocol.readout W P N1 k).tA 1)..((Protocol.readout W P N1 k).tB 1),
      |(Protocol.readout W P N1 k).bhat 1 t|) ≤
      2 + (Protocol.readout W P N1 k).lamMax P N1 k 1 /
          (SkeletonReadout.Lam P N1 k 1 * Real.sin P.sStar) := by
    rw [eA, eB, Stage1Readout.lamMax_one_eq_inputs, eΛ]
    have hq : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax / Real.sin P.sStar /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam =
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax /
          (P.Lambda1 * Real.sin P.sStar) := by
      rw [show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam = P.Lambda1
        from Stage1Run.inp0_Lam W P N1 k, div_div, mul_comm]
    rw [← hq]
    exact hB
  refine ⟨hintA, hintB, hIA, hIB, ?_⟩
  rw [intervalIntegral.integral_add hintA hintB, hIA]
  have hc : (Protocol.readout W P N1 k).lamMax P N1 k 1 /
      (SkeletonReadout.Lam P N1 k 1 * Real.sin P.sStar) =
      P.cLam := by
    rw [elamMax, eΛ, mul_assoc]
    exact mul_div_cancel_right₀ _ (mul_ne_zero hP.Lambda1_pos.ne' hsin.ne')
  rw [hc] at hIB
  rw [eΛ]
  have := hPW.Cst_gt
  linarith

/-- The hold after the first landing, on `[tB 1, tA 2]`: no stirring, `psi = s*`, first covector
`unitAt 0`, `Omega 1 = 0` and `Theta 1` equal to its landed value. -/
structure HoldFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : Prop where
  /-- The stirring rate is zero. -/
  psidot : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
    (Protocol.readout W P N1 k).psidot t = 0
  /-- The angle is `s*`. -/
  psi : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
    (Protocol.readout W P N1 k).psi t = P.sStar
  /-- The first covector is `unitAt 0`. -/
  zeta : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
    (Protocol.readout W P N1 k).zeta 1 t = Mat2.unitAt 0
  /-- The first vorticity is zero. -/
  Omega : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
    (Protocol.readout W P N1 k).Omega 1 t = 0
  /-- The first temperature amplitude keeps its landed value. -/
  Theta : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2),
    (Protocol.readout W P N1 k).Theta 1 t =
      (Protocol.readout W P N1 k).Theta 1 ((Protocol.readout W P N1 k).tB 1)

/-- Where the steer term vanishes, the strain below the second layer is zero and its gradient below
is `-A0 unitAt (-s*) - Aamp 1 (tB 1) unitAt 0`. -/
private theorem itemA_at (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (hZ : (Protocol.readout W P N1 k).Zsteer P N1 k 1 t = 0)
    (hd : (Protocol.readout W P N1 k).psidot t = 0)
    (hψ : (Protocol.readout W P N1 k).psi t = P.sStar)
    (hζ : (Protocol.readout W P N1 k).zeta 1 t = Mat2.unitAt 0)
    (hΩ : (Protocol.readout W P N1 k).Omega 1 t = 0)
    (hΘ : (Protocol.readout W P N1 k).Theta 1 t =
      (Protocol.readout W P N1 k).Theta 1 ((Protocol.readout W P N1 k).tB 1))
    (hramp : (Protocol.readout W P N1 k).ramp P N1 k 1 t = 1)
    (hζb : ‖(Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tB 1)‖ = 1) :
    (Protocol.readout W P N1 k).Zsteer P N1 k 1 t = 0 ∧ (Protocol.readout W P N1 k).psidot t = 0 ∧
      (Protocol.readout W P N1 k).psi t = P.sStar ∧ (Protocol.readout W P N1 k).phi 1 t = 0 ∧
      (Protocol.readout W P N1 k).zeta 1 t = Mat2.unitAt 0 ∧
      ((Protocol.readout W P N1 k).zeta 1 t) 0 = 0 ∧
      (Protocol.readout W P N1 k).bcoef P N1 1 t = 0 ∧ (Protocol.readout W P N1 k).Omega 1 t = 0 ∧
      (Protocol.readout W P N1 k).Pamp 1 t =
        (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) ∧
      (Protocol.readout W P N1 k).Dbelow P N1 k 2 t = 0 ∧
      (Protocol.readout W P N1 k).Gbelow P N1 k 2 t =
        -(P.A0 • Mat2.unitAt (-P.sStar)) -
          (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) •
            Mat2.unitAt 0 := by
  have hsin0 : (Mat2.unitAt 0 : R2) 0 = 0 := by rw [(Mat2.unitAt_coord 0).1, Real.sin_zero]
  have hζ0 : ((Protocol.readout W P N1 k).zeta 1 t) 0 = 0 := by rw [hζ, hsin0]
  have hφ : (Protocol.readout W P N1 k).phi 1 t = 0 := by
    change Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta 1 t)) 0) = 0
    rw [hζ, Mat2.unitVec, Stage1Basics.norm_unitAt, div_one, one_smul, hsin0, Real.arcsin_zero]
  have hP1 : (Protocol.readout W P N1 k).Pamp 1 t =
      (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) := by
    unfold SkeletonReadout.Pamp; rw [hΘ]
  have hA1 : (Protocol.readout W P N1 k).Aamp P N1 1 t =
      (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) := by
    unfold SkeletonReadout.Aamp
    rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hζ, Stage1Basics.norm_unitAt, hζb, hP1]
  refine ⟨hZ, hd, hψ, hφ, hζ, hζ0, ?_, hΩ, hP1, ?_, ?_⟩
  · unfold SkeletonReadout.bcoef; rw [hζ0, mul_zero]
  · unfold SkeletonReadout.Dbelow
    rw [hd, Nat.Ico_succ_singleton, Finset.sum_singleton, hΩ, mul_zero, zero_smul ℝ Mat2.rotGen,
      zero_smul ℝ (Mat2.outer _ _), add_zero]
  · unfold SkeletonReadout.Gbelow
    rw [Finset.sum_range_succ, Finset.sum_range_one, ReadoutDict.readout_ramp_zero, hramp,
        one_mul, one_mul,
      hA1]
    unfold SkeletonReadout.ehat
    rw [ite_eq_left rfl, ite_eq_right one_ne_zero, hψ, hφ]
    have hA0 : (Protocol.readout W P N1 k).Aamp P N1 0 t = P.A0 := by rfl
    rw [hA0, neg_add, sub_eq_add_neg]

/-- After the first hit the ramp of layer `1` is `1`. -/
private theorem ramp_one_of_ge (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) {t : ℝ}
    (ht : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ≤ t) :
    (Protocol.readout W P N1 k).ramp P N1 k 1 t = 1 := by
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  rw [Stage1Readout.ramp_one]
  apply hP.eta_one
  have h := Stage1Run.Gam_mul_ta_sub_tin W P hP N1 hN1 k D hC
  rw [Stage1Readout.tin_zero] at h
  nlinarith

/-- The readout steer term of layer `1` is the stage `Zsteer` at the landing root. -/
private theorem Zsteer_record_eq (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (t : ℝ) :
    (Protocol.readout W P N1 k).Zsteer P N1 k 1 t =
      StageField.Zsteer (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ((Protocol.readout W P N1 k).lam 1)) t := by
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have ht1w : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 0)
        (Readout.tB (protocolData W.CS P N1 k) 0) := ⟨htin.le.trans hta, ht1⟩
  obtain ⟨-, hζ, -⟩ := BaseCase.readout_window W P N1 k hidx0 hidx1 ht1w
  have htr := traj_t1 hC (htin.le.trans hta)
  unfold SkeletonReadout.Zsteer
  refine Stage1Readout.ZsteerAt_one_eq W P N1 k _ _ t hΓ.ne'
      (Stage1Readout.tOne_one W P N1 k) rfl ?_ ?_
  · rw [Stage1Readout.tOne_one, hζ, htr]; rfl
  · rw [Stage1Readout.tOne_one, hζ, htr]; rfl

/-- Proposition 4.12 (a) from the conclusions of the first stage, the stage index facts and the hold
facts. -/
theorem firstLandingHold_of_conclusions (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (hH : HoldFacts W P N1 k) :
    StageAnalysis.FirstLandingHold P N1 k (Protocol.readout W P N1 k) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨htin, hta, ht1, _⟩ := Stage1Run.times0 W P hP N1 k D hC
  have R := Stage1Terminal.traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  have eB := Stage1Readout.tB_one W P N1 k
  obtain ⟨δ, hδ, hvan⟩ := Stage1SteerExtras.Zsteer_Zdot_zero_left_of_tb
      (pr := (protocolData W.CS P N1 k).pr)
    hP.eta_one hP.eta2_support (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0)
    (by rw [Stage1Run.inp0_Gam]; exact hΓ) (by rw [Stage1Run.inp0_Lam]; exact hP.Lambda1_pos)
    (by rw [Stage1Run.inp0_Lam]; exact Stage1Readout.inputs_zero_steerLen W P N1 k)
  have hc : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) <
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    rw [Stage1Run.tb0_eq W P N1 k, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by
      have := hP.Lambda1_pos
      positivity
    linarith
  obtain ⟨hdip, -, -⟩ := R.dip_record hc
  set δ₁ : ℝ :=
    min δ ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th -
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar)))
  have hδ₁pos : 0 < δ₁ := lt_min hδ (by linarith)
  have hδ₁le : δ₁ ≤ δ := min_le_left _ _
  have hδ₁le' : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁ := by
    have :=
      min_le_right δ ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
          (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th -
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar)))
    linarith
  have htd1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) :=
    le_add_of_nonneg_right (one_div_pos.mpr hΓ).le
  have hbzero :
      ∀ s ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th s) 0 = 0 ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th s).psi = P.sStar := by
    intro s hs
    have hs1 :
        s ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) := ⟨(htd1.trans hδ₁le').trans
          hs.1, hs.2⟩
    obtain ⟨-, -, hψ, -, hb⟩ := R.follow s hs1
    obtain ⟨hZ0, -⟩ :=
      hvan ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) s (by linarith [hs.1])
    rw [hb, hψ, hZ0, mul_zero, Real.arcsin_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  have hcδ : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) +
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th -
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar))) =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by ring
  have hΩc := hdip.Ω_cont
  have hΘc := hdip.Θ_cont
  have hΩd := hdip.Ω_deriv
  have hΘd := hdip.Θ_deriv
  rw [hcδ] at hΩc hΘc hΩd hΘd
  have hsubI :
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) ⊆
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar))
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := Icc_subset_Icc hδ₁le' le_rfl
  have hΩconst := ODE.eq_of_hasDerivAt_zero (hΩc.mono hsubI) (fun s hs ↦ by
    have h := hΩd s ⟨hδ₁le'.trans_lt hs.1, hs.2⟩
    rwa [(hbzero s (Ioo_subset_Icc_self hs)).1, zero_mul] at h)
  have hΩb : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Omega 0 = 0 := traj_landing hC
  have hΩzero :
      ∀ s ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th s).Omega 0 = 0 := by
    intro s hs
    have h1 := hΩconst s hs
    have h2 := hΩconst _ ⟨by linarith, le_rfl⟩
    rw [h1, ← h2, hΩb]
  have hΘconst := ODE.eq_of_hasDerivAt_zero (hΘc.mono hsubI) (fun s hs ↦ by
    have h := hΘd s ⟨hδ₁le'.trans_lt hs.1, hs.2⟩
    rwa [hΩzero s (Ioo_subset_Icc_self hs), mul_zero] at h)
  have hΘeq :
      ∀ s ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th s).Theta 0 =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 := by
    intro s hs
    have h1 := hΘconst s hs
    have h2 := hΘconst _ ⟨by linarith, le_rfl⟩
    rw [h1, ← h2]
  have htbw : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨(htin.le.trans hta).trans ht1, le_rfl⟩
  have hζb : ‖(Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tB 1)‖ = 1 := by
    obtain ⟨-, hζ, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htbw
    rw [eB, hζ, Stage1Basics.norm_unitAt]
  refine ⟨δ₁, hδ₁pos, fun t ht ↦ ?_⟩
  rw [eB] at ht
  have htZ : (Protocol.readout W P N1 k).Zsteer P N1 k 1 t = 0 := by
    rw [Zsteer_record_eq W P hP N1 k D hC hidx0 hidx1 t]
    exact (hvan _ t (by linarith [ht.1])).1
  have hta_t : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ≤ t := ((hta.trans htd1).trans hδ₁le').trans ht.1
  have hramp := ramp_one_of_ge W P hP N1 hN1 k hL1 D hC hta_t
  rcases lt_or_ge t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) with hlt | hge
  · have htI :
        t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - δ₁) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) := ⟨ht.1, hlt.le⟩
    have htw : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨htin.le.trans hta_t, hlt.le⟩
    obtain ⟨hψr, hζr, -, hΘr, hΩr, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htw
    obtain ⟨-, -, -, hΘrb, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htbw
    obtain ⟨-, hψs⟩ := hbzero t htI
    have hidx := hidx0 t htw.1 hlt
    have hd : (Protocol.readout W P N1 k).psidot t = 0 := by
      rw [Stage1Readout.psidot_eq W P N1 k (by rw [Stage1Readout.tIn_one_eq_tin]; exact htw.1) hidx,
        Stage1Controls.control_one_eq, (hvan _ t (by linarith [ht.1])).2, zero_div, neg_zero]
    refine itemA_at W P N1 k htZ hd (by rw [hψr, hψs]) (by rw [hζr, hψs, sub_self])
        (by rw [hΩr, hΩzero t htI])
      (by rw [hΘr, eB, hΘrb, hΘeq t htI]) hramp hζb
  · have htH : t ∈ Icc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tA 2) := by
      rw [eB]; exact ⟨hge, ht.2⟩
    exact itemA_at W P N1 k htZ (hH.psidot t htH) (hH.psi t htH) (hH.zeta t htH) (hH.Omega t htH)
      (hH.Theta t htH) hramp hζb

/-- Along the first trajectory, `Theta` stays negative and `-Theta ≥ N1^{β - 1}` after the hit. -/
private theorem traj_Theta_window (W : StageWindows) (P : DesignParams) (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) :
    ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 < 0 ∧
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 ≤ Real.exp (2 + 1 / P.Lambda1) * N1 ^ (beta - 1) ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤ t →
        N1 ^ (beta - 1) ≤ -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).Theta 0) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨htin, hta, ht1, htb⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨hp, _, _⟩ := Stage1Run.P0_facts W P N1 k
  have hΛ := hP.Lambda1_pos
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have R := Stage1Terminal.traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  obtain ⟨hPa, -, -⟩ := Stage1Terminal.traj_gain W P hW hP hPW N1 hN1 k D hC hbox
  have hNb : 0 < N1 ^ (beta - 1) := Real.rpow_pos_of_pos hN1pos _
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 1 * Real.exp 1 ≤ Real.exp (2 + 1 / P.Lambda1) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [one_div_pos.mpr hΛ])
  have ht1eq := Stage1Readout.t1_zero_eq W P N1 k
  have hexpl : ∀ s ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th s).Theta 0 =
      -(N1 ^ (-((k 1 : ℝ) + seedSlack))) * Real.exp (P.sigma0 * Real.sin P.sStar *
        (s - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    intro s hs
    have hpre := traj_eq_pre hC hs
    rw [Stage1Controls.preSteer_eq_virtualGrowth,
      Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ ⟨hs.1, hs.2.trans (ht1.trans htb)⟩] at hpre
    rw [hpre]
    exact (Stage1Run.pins_of_arcState _ hp _ _).2.2.1
  have hgrow : ∀ s ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th s).Theta 0 =
      N1 ^ (beta - 1) * Real.exp (P.sigma0 * Real.sin P.sStar *
        (s - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) := by
    intro s hs
    have h0 := hexpl _ ⟨htin.le, hta⟩
    rw [← hPa, h0, hexpl s hs]
    have hexp : Real.exp (P.sigma0 * Real.sin P.sStar *
        (s - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) =
        Real.exp (P.sigma0 * Real.sin P.sStar *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) *
        Real.exp (P.sigma0 * Real.sin P.sStar *
          (s - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  by_cases hs1 : t ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
  · have hg := hgrow t ⟨ht.1, hs1⟩
    have hexp1 : Real.exp (P.sigma0 * Real.sin P.sStar *
        (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [ht1eq] at hs1
      have : t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤ 1 / (P.sigma0 * Real.sin P.sStar) := by linarith
      calc P.sigma0 * Real.sin P.sStar * (t - _) ≤ P.sigma0 * Real.sin P.sStar *
            (1 / (P.sigma0 * Real.sin P.sStar)) := mul_le_mul_of_nonneg_left this hΓ.le
        _ = 1 := mul_one_div_cancel hΓ.ne'
    have hpos := mul_pos hNb (Real.exp_pos (P.sigma0 * Real.sin P.sStar *
        (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)))
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hg, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hexp1.trans ((le_mul_of_one_le_right (Real.exp_pos 1).le he1).trans he2)) hNb.le
    · intro hat
      rw [hg]
      exact le_mul_of_one_le_right hNb.le (Real.one_le_exp (mul_nonneg hΓ.le (by linarith)))
  · push Not at hs1
    have hΘ1 :
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 =
        N1 ^ (beta - 1) * Real.exp 1 := by grind
    have hc : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) <
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th := by
      rw [Stage1Run.tb0_eq W P N1 k, add_div]
      have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
      linarith
    have hfirst := R.first_windows
    have hθ1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).Theta 0 =
        -(N1 ^ (beta - 1) * Real.exp 1) := by linarith
    have hNe : 0 < N1 ^ (beta - 1) * Real.exp 1 := mul_pos hNb (Real.exp_pos 1)
    have hNe1 : N1 ^ (beta - 1) ≤ N1 ^ (beta - 1) * Real.exp 1 := le_mul_of_one_le_right hNb.le he1
    by_cases hs2 : t ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar)
    · obtain ⟨hlo, hhi, -, -⟩ := hfirst t ⟨hs1.le, le_min ht.2 hs2⟩
      rw [hθ1] at hlo hhi
      refine ⟨by linarith, ?_, fun _ ↦ by linarith⟩
      calc -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0 ≤
              N1 ^ (beta - 1) * Real.exp 1 * Real.exp 1 := by linarith
        _ = Real.exp 1 * Real.exp 1 * N1 ^ (beta - 1) := by ring
        _ ≤ Real.exp (2 + 1 / P.Lambda1) * N1 ^ (beta - 1) := mul_le_mul_of_nonneg_right he2 hNb.le
    · push Not at hs2
      obtain ⟨hlo1, hhi1, -, -⟩ := hfirst _ (R.td_facts hc).1
      rw [hθ1] at hlo1 hhi1
      have hsmall := Stage1Run.dip_small W hW P hP hPW N1 k
      have hfac : 1 + P.sigma0 * Real.sin P.sStar *
          (1 / (((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam *
            (P.sigma0 * Real.sin P.sStar))) =
          1 + 1 / P.Lambda1 := by
        rw [show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock).Lam = P.Lambda1
          from Stage1Run.inp0_Lam W P N1 k]
        field_simp
      have hwin := R.dip_chi_window hc hsmall
      obtain ⟨hneg, -, hup⟩ := hwin t ⟨hs2.le, ht.2⟩
      rw [hfac] at hup
      obtain ⟨hdip, -, -⟩ := R.dip_record hc
      have hcδ : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) +
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th -
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar))) =
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th := by ring
      have hmono := Stage1Landing.P_monotoneOn_at_root hdip (fun s hs ↦ by
        grind) (by rw [hcδ]; exact traj_landing hC)
      rw [hcδ] at hmono
      have hPt := hmono ⟨le_rfl, hc.le⟩ ⟨hs2.le, ht.2⟩ hs2.le
      simp only at hPt
      have hΘd_neg :
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th +
              1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 < 0 := by linarith
      refine ⟨hneg, ?_, fun _ ↦ by linarith⟩
      rw [div_le_iff_of_neg hΘd_neg] at hup
      have hΛ1 : 1 + 1 / P.Lambda1 ≤ Real.exp (1 / P.Lambda1) := by
        linarith [Real.add_one_le_exp (1 / P.Lambda1)]
      have hPd :
          -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th +
              1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 ≤
                N1 ^ (beta - 1) * (Real.exp 1 * Real.exp 1) := by
        linarith
      have hexp3 : Real.exp (1 / P.Lambda1) * (Real.exp 1 * Real.exp 1) =
          Real.exp (2 + 1 / P.Lambda1) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0
          ≤ (1 + 1 / P.Lambda1) * -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar))).Theta
                  0 := by linarith
        _ ≤ Real.exp (1 / P.Lambda1) * (N1 ^ (beta - 1) * (Real.exp 1 * Real.exp 1)) :=
            mul_le_mul hΛ1 hPd (by linarith) (Real.exp_pos _).le
        _ = Real.exp (2 + 1 / P.Lambda1) * N1 ^ (beta - 1) := by rw [← hexp3]; ring

/-- Proposition 4.12 (c) from the conclusions of the first stage, `A0 ≤ ε cSig N1^β` and the hold
facts. -/
theorem firstLandingScale_of_conclusions (W : StageWindows) (P : DesignParams) (hW : W.Valid)
    (hP : P.Admissible) (hPW : P.Compatible W) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (hL1 : 1 ≤ logGain P N1 k 1) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (hA0_anchor : P.A0 ≤ ε * (W.cSig * N1 ^ beta)) (hH : HoldFacts W P N1 k) :
    StageAnalysis.FirstLandingScale W P ε N1 k (Protocol.readout W P N1 k) := by
  obtain ⟨htin, hta, ht1, _⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨_, hN, hA⟩ := Stage1Run.P0_facts W P N1 k
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hNb : 0 < N1 ^ beta := Real.rpow_pos_of_pos hN1pos _
  have eA := Stage1Readout.tA_one W P N1 k
  have eB := Stage1Readout.tB_one W P N1 k
  have eIn := Stage1Readout.tIn_one_eq_tin W P N1 k
  have eΛ := Stage1Readout.Lam_one P N1 k
  have eσ1 : (Protocol.readout W P N1 k).sigma 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := ReadoutNumbering.readout_sigma_setup W P N1 k one_pos
  have hNN : N P N1 1 = N1 := rfl
  have htbw : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨(htin.le.trans hta).trans ht1, le_rfl⟩
  have hpsi := Stage1Terminal.psi_tb W P hP hPW N1 hN1 k D hC hbox
  have hzeta := Stage1Terminal.zeta_tb W P hP hPW N1 hN1 k D hC hbox
  have hramp := Stage1Terminal.ramp_tb W P hP N1 hN1 k hL1 D hC
  obtain ⟨hPa, hΘb, hlog⟩ := Stage1Terminal.traj_gain W P hW hP hPW N1 hN1 k D hC hbox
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
  obtain ⟨hAlo, hAhi⟩ := Stage1Clock.flatAmp_mem_of_logGain hN1pos hPa' hPb hlog
  have hA1 : (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) =
      N1 * Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 0 := by
    obtain ⟨-, hζ, -, hΘ, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htbw
    unfold SkeletonReadout.Aamp SkeletonReadout.Pamp Readings.Pamp
    rw [ite_eq_right one_ne_zero, eB, hζ, Stage1Basics.norm_unitAt, hΘ, hNN, mul_one]
  have hcos : 0 ≤ Real.cos P.sStar := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [hP.sStar_pos, Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
    · linarith [hP.sStar_lt_one, Stage1SteerRecover.SteerRun.one_lt_pi_div_two]
  have hA0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA]; linarith [hP.one_le_A0]
  have hN0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 := by
    rw [hN]; exact hN1pos.le
  have hσsq : (Protocol.readout W P N1 k).sigma 1 ^ 2 =
      ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 2‖ := by
    rw [eσ1]
    exact Stage1Clock.sqrt_norm_sq _
  obtain ⟨hGlo, hGhi⟩ := Stage1Clock.norm_Gbelow_two_sandwich (protocolData W.CS P N1 k).pr.eta
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).P _ _ P.sStar hramp hzeta hpsi
      hcos hA0 hN0 hPb.le
  rw [Stage1Clock.Aamp_eq_of_landing _ _ hzeta, hN, ← hA1, ← hσsq] at hGlo hGhi
  rw [hA] at hGhi
  obtain ⟨hGlo', hGhi'⟩ := Stage1GainFloor.firstStage_gain_bracket hW hPW hP
  have hcS : W.cSig * N1 ^ beta ≤
      (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) := by
    rw [hA1]
    refine le_trans ?_ hAlo
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hGlo') hNb.le
  have haHi : (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) ≤
      Real.exp W.Ghi * N1 ^ beta := by
    rw [hA1]
    exact hAhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hGhi') hNb.le)
  have htop : Real.exp W.Ghi + ε * W.cSig ≤ W.CSig :=
    Stage1Clock.exp_add_eps_mul_exp_le hε2 (by grind) hW.zetaHi_gt
  obtain ⟨h1, h2, h3, h4⟩ :=
    Stage1Clock.clockClause_of_sandwich hGlo hGhi hε.le hNb.le hcS haHi hA0_anchor htop
  have hg : 0 < (Protocol.readout W P N1 k).sigma 1 ^ 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hNb) hcS) h4
  refine ⟨?_, h4, hGhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσsq, Stage1Clock.norm_Gbelow_two_eq_of_landing _ _ _ _ P.sStar hramp hzeta hpsi, hA,
        hN, ← hA1,
      Stage1ExactLanding.unitAt_zero]
  · rw [hNN]; exact h1
  · rw [hNN]; exact h2
  · rw [le_div_iff₀ hg]; exact h3
  · exact (div_le_one hg).mpr h4
  · intro t ht
    rw [hNN]
    rcases le_or_gt t ((Protocol.readout W P N1 k).tB 1) with hle | hgt
    · have htw : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) := by grind
      obtain ⟨-, hζ, -, hΘ, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htw
      obtain ⟨-, -, hlow⟩ := traj_Theta_window W P hW hP hPW N1 hN1 k D hC hbox htw
      unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
      rw [ite_eq_right one_ne_zero, hζ, Stage1Basics.norm_unitAt, hΘ, hNN, mul_one,
        ← Stage1Clock.mul_rpow_sub_one beta hN1pos]
      exact mul_le_mul_of_nonneg_left (hlow (by rw [eA] at ht; exact ht.1)) hN1pos.le
    · have htH : t ∈ Icc ((Protocol.readout W P N1 k).tB 1)
          ((Protocol.readout W P N1 k).tA 2) := ⟨hgt.le, ht.2⟩
      obtain ⟨-, hζb, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htbw
      have hAt : (Protocol.readout W P N1 k).Aamp P N1 1 t =
          (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) := by
        unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
        rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hH.zeta t htH,
            hH.Theta t htH, eB, hζb,
          Stage1Basics.norm_unitAt, Stage1Basics.norm_unitAt]
      rw [hAt, hA1]
      refine le_trans ?_ hAlo
      have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact le_mul_of_one_le_left hNb.le (Real.one_le_exp (by linarith))
  · intro t ht
    rw [hNN, eΛ, show (-1 + beta) = beta - 1 from by ring, ← one_div]
    rcases le_or_gt t ((Protocol.readout W P N1 k).tB 1) with hle | hgt
    · have htw : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) := by grind
      obtain ⟨-, -, -, hΘ, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htw
      obtain ⟨hneg, hup, -⟩ := traj_Theta_window W P hW hP hPW N1 hN1 k D hC hbox htw
      rw [hΘ, abs_of_neg hneg]
      exact hup
    · have htH : t ∈ Icc ((Protocol.readout W P N1 k).tB 1)
          ((Protocol.readout W P N1 k).tA 2) := ⟨hgt.le, ht.2⟩
      obtain ⟨-, -, -, hΘ, -, -⟩ := window_facts W P hP N1 hN1 k D hC hbox hidx0 hidx1 htbw
      obtain ⟨hneg, hup, -⟩ := traj_Theta_window W P hW hP hPW N1 hN1 k D hC hbox htbw
      rw [hH.Theta t htH, eB, hΘ, abs_of_neg hneg]
      exact hup

end Stage1RowsC
end StageAux
end Skeleton
end AffineCore
