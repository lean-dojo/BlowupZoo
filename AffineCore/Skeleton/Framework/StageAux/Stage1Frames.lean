/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.FrameBelow
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.PlantBridge
public import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage1Slots
import AffineCore.Skeleton.Framework.StageAux.Stage2Slots
import AffineCore.Skeleton.Framework.StageAux.Stage2Letters
import AffineCore.Skeleton.Framework.StageAux.Stage1UpTo
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.InstanceFacts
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
import Mathlib.Topology.Sheaves.Init

/-!
# The readout at the end of the first stage

The readout at the planting of the second layer agrees with the end of the first stage
(`readout_tb_agrees_zero`). In standing, the stirring rate is continuous on the window of the first
layer (`psidot_continuousOn_one`) and the flow map facts `FramesUpTo` hold up to `tB 1`
(`framesUpTo_one_at`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Frames

open Leaves Protocol Protocol.StageSetup StageAnalysis

/-- When the stage index at the second planting is `1`, the readout there has the first layer of the
final first-stage state, the seed as the new `Theta`, the final angle, and stirring rate equal to
the first-stage feedback. -/
theorem readout_tb_agrees_zero (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hidxB : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) 1) = 1)
    (ht : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1)
    (hpr : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr)
    (hΓ : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Gam)
    (hΛ : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Lam)
    (hh : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).horizon) :
    (∀ i : Fin 1,
      (readout W P N1 k).M (i.val + 1) (Readout.tIn (protocolData W.CS P N1 k) 1) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).M i ∧
      (readout W P N1 k).Theta (i.val + 1) (Readout.tIn (protocolData W.CS P N1 k) 1) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta i ∧
      (readout W P N1 k).Omega (i.val + 1) (Readout.tIn (protocolData W.CS P N1 k) 1) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Omega i) ∧
    (readout W P N1 k).M (0 + 1 + 1) (Readout.tIn (protocolData W.CS P N1 k) 1) =
      ContinuousLinearMap.id ℝ _ ∧
    (readout W P N1 k).Theta (0 + 1 + 1) (Readout.tIn (protocolData W.CS P N1 k) 1) =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.seed ∧
    (readout W P N1 k).psi (Readout.tIn (protocolData W.CS P N1 k) 1) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).psi ∧
    (readout W P N1 k).psidot (Readout.tIn (protocolData W.CS P N1 k) 1) =
      Readings.feedback P.eta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 1 := by
  have hx : (Readout.stageOut (protocolData W.CS P N1 k) 1).traj
      (Readout.tIn (protocolData W.CS P N1 k) 1) =
      Protocol.plantState (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
    Protocol.traj_tin (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1)
  refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := Bridge.readout_M_eq W P N1 k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.M_plantState_castSucc]
  · have h := Bridge.readout_Theta_eq W P N1 k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.Theta_plantState_castSucc]
  · have h := Bridge.readout_Omega_eq W P N1 k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.Omega_plantState_castSucc]
  · have h := Bridge.readout_M_eq W P N1 k hidxB (Fin.last 1)
    rw [Fin.val_last] at h
    rw [h, hx, Protocol.M_plantState_last]
  · have h := Bridge.readout_Theta_eq W P N1 k hidxB (Fin.last 1)
    rw [Fin.val_last] at h
    rw [h, hx, Protocol.Theta_plantState_last]
  · rw [Bridge.readout_psi_eq W P N1 k ht hidxB, hx, Protocol.psi_plantState]
  · rw [ReadoutDict.readout_psidot_eq_control W P N1 k ht hidxB, hx]
    exact ReadoutDict.control_at_tin_succ W P N1 k 0 hpr hΓ hΛ hh _

/-- In standing, the readout stirring rate is continuous on `[tIn 1, tB 1]`. -/
theorem psidot_continuousOn_one {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    ContinuousOn (readout W P N1 k).psidot
      (Icc ((readout W P N1 k).tIn 1) ((readout W P N1 k).tB 1)) := by
  obtain ⟨D, hC, hbox⟩ := Stage2Slots.conclusions_of_standing s
  have hG := s.growthHyps
  have hreg : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) := hG.regularInputs
  obtain ⟨-, -, h12, h23⟩ := Stage2Slots.secondStageTimesSlot_of_standing W L P ε εs N1 k s
  have hidxB := Stage1Closed.hidxB_of_local hG (h12.trans h23)
  have hsol := traj_solves hC
  have hpr : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr :=
    profileFacts_of_admissible s.hP
  obtain ⟨hΓ2, -⟩ := Stage2Slots.rates_pos s hC hbox
  obtain ⟨-, -, hL2, -⟩ := Stage2Letters.two_facts s hC hbox
  obtain ⟨-, -, hLam2, hhor2, -⟩ := Stage2Letters.inp_one_fields W P N1 k
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le s.hP.one_le_A0)
  have hΓ' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Gam := hΓ2.le
  have hΛ' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Lam := hL2.le
  have hh' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).horizon := by
    change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon; rw [hhor2];
        exact (div_pos (zero_lt_one.trans s.hW.CS_gt) hσ0).le
  have hgc : ContinuousOn (fun t : ℝ ↦
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t)).psi)
      (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) := by
    have hF :=
      (smooth_fieldAt hreg ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).continuousOn
    have hpair : ContinuousOn (fun t : ℝ ↦
        (t, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t))
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      continuousOn_id.prodMk hsol.cont
    have hmaps : MapsTo (fun t : ℝ ↦
        (t, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t))
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th))
        ((univ : Set ℝ) ×ˢ (Readout.stageSetup (protocolData W.CS P N1 k) 0).U
          (protocolData W.CS P N1 k).th) :=
      fun t ht ↦ ⟨mem_univ _, hsol.mem t ht⟩
    have h1 : ContinuousOn (fun t : ℝ ↦
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t))
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      ContinuousOn.comp (g := fun p : ℝ × StageState 1 ↦
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) p.1 p.2)
        (f := fun t : ℝ ↦
          (t, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)) hF hpair hmaps
    exact (StageState.continuous_psi (m := 1)).comp_continuousOn h1
  have heq : EqOn (readout W P N1 k).psidot
      (fun t : ℝ ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).psi)
      (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) := by
    intro t ht
    have ht' : (readout W P N1 k).tIn 1 ≤ t := ht.1
    by_cases hlt : t < Readout.tB (protocolData W.CS P N1 k) 0
    · have hidx := Stage1Closed.hidx0_of_local W P N1 k t ⟨ht', hlt⟩
      exact Bridge.readout_psidot_eq W P N1 k (Stage1Readout.H0_tin_le W P N1 k ht') hidx
    · have htb : t = Readout.tB (protocolData W.CS P N1 k) 0 := le_antisymm ht.2 (not_lt.1 hlt)
      subst htb
      have hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) 0).Gam := by
        rw [Stage1Readout.inputs_zero_Gam]; exact hG.gam_pos
      have hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) 0).Lam := by
        rw [Stage1Readout.inputs_zero_Lam]; exact hG.Lambda1_pos
      have hle : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
        Stage1Readout.H0_tin_le W P N1 k ht'
      obtain ⟨-, -, -, -, hpsidot⟩ :=
        readout_tb_agrees_zero W P N1 k hidxB hle hpr hΓ' hΛ' hh'
      have e1 : (readout W P N1 k).psidot (Readout.tB (protocolData W.CS P N1 k) 0) =
          Readings.feedback P.eta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th)) 1 := hpsidot
      rw [e1]
      change _ = StageField.control (protocolData W.CS P N1 k).pr
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th))
        (Readout.tB (protocolData W.CS P N1 k) 0)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (Readout.tB (protocolData W.CS P N1 k) 0))
      have hc := ReadoutDict.control_at_tb W P N1 k 0 hpr s.hP.eta_one s.hP.eta2_support hΓ hΛ
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th))
      exact hc.symm
  exact hgc.congr heq

/-- In standing, the flow map facts `FramesUpTo` hold up to `tB 1`. -/
theorem framesUpTo_one_at {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    Leaves.FramesUpTo (readout W P N1 k) P N1 k 1 ((readout W P N1 k).tB 1) := by
  obtain ⟨D, hC, hbox⟩ := Stage2Slots.conclusions_of_standing s
  have hG := s.growthHyps
  have hP := s.hP
  have hN1 : 1 ≤ N1 := hG.one_lt_N1.le
  obtain ⟨-, -, h12, h23⟩ := Stage2Slots.secondStageTimesSlot_of_standing W L P ε εs N1 k s
  have hidxB := Stage1Closed.hidxB_of_local hG (h12.trans h23)
  have hidx0 := Stage1Closed.hidx0_of_local W P N1 k
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hwin' : (readout W P N1 k).tIn 1 < (readout W P N1 k).tB 1 := htin.trans_le (hta.trans ht1)
  have hpr : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr := profileFacts_of_admissible hP
  obtain ⟨hΓ2, -⟩ := Stage2Slots.rates_pos s hC hbox
  obtain ⟨-, -, hL2, -⟩ := Stage2Letters.two_facts s hC hbox
  obtain ⟨-, -, hLam2, hhor2, -⟩ := Stage2Letters.inp_one_fields W P N1 k
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hΓ' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Gam := hΓ2.le
  have hΛ' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Lam := hL2.le
  have hh' : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).horizon := by
    change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon; rw [hhor2];
        exact (div_pos (zero_lt_one.trans s.hW.CS_gt) hσ0).le
  have hsol := traj_solves hC
  rw [hC.traj_eq] at hsol
  refine FrameBelow.framesUpTo_one_tB W P N1 k
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) hP.eta_smooth.continuous hsol
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (psidot_continuousOn_one s) hwin'.le ?_
  · obtain ⟨-, -, -, hM, -⟩ := Stage1Readout.family_fields W P N1 k
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) ht.1 ht.2
    rw [hM, ← traj_eq_family hC t]
    rcases lt_or_eq_of_le ht.2 with hlt | heqB
    · exact (Stage1Readout.M_one_eq W P N1 k (hidx0 t ⟨ht.1, hlt⟩)).symm
    · subst heqB
      have hle : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
        Stage1Readout.H0_tin_le W P N1 k ht.1
      obtain ⟨hlay, -⟩ := readout_tb_agrees_zero W P N1 k hidxB hle hpr hΓ' hΛ' hh'
      exact ((hlay ⟨0, Nat.one_pos⟩).1).symm
  · rw [Stage1Readout.family_psidot W P N1 k
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) ht.1 ht.2.le,
      Stage1Readout.psidot_eq W P N1 k ht.1 (hidx0 t ht), traj_eq_family hC t]
  · rw [Stage1Readout.M_one_eq W P N1 k (hidx0 _ ⟨le_rfl, hwin'⟩)]
    change ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin).M 0 = _
    rw [Stage1UpTo.traj_pre_explicit W P N1 k D hP hN1 hC
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ⟨le_rfl, htin.le.trans hta⟩]
    exact (Stage1Run.pins_of_arcState (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        (Stage1Run.P0_facts W P N1 k).1 _ _).2.1

end Stage1Frames
end StageAux
end Skeleton
end AffineCore
