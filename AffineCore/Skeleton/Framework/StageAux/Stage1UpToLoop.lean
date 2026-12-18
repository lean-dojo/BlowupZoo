/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageAux.Stage1Clock
import AffineCore.Skeleton.Framework.StageAux.Stage1UpTo
import AffineCore.Skeleton.Framework.StageAux.Stage2Growth
import AffineCore.Skeleton.Framework.StageAux.Stage2Slots

import AffineCore.Skeleton.Statement.StageAnalysis.Induction
public import AffineCore.Skeleton.Framework.StageAux.Stage1Frames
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
# The loop equations up to the second planting

`loop_upTo_two_of_standing` proves the loop equations of Lemma S up to `tIn 2`: the readout scale
satisfies `sigma 1^2 = ‖Gbelow 2 (tB 1)‖`, the stirring rate is the feedback blend in growth and
blend and the feedback minus the steer term in the steer (`steering_laws`), and the flow map and
amplitudes of layer `1` obey the layer laws (`layer_laws`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpToLoop

open Leaves Protocol Protocol.StageSetup StageAnalysis

/-- Transposing twice gives back the matrix. -/
private theorem transpose_transpose (A : Mat2) : Mat2.transpose (Mat2.transpose A) = A :=
  ContinuousLinearMap.adjoint_adjoint A

/-- In standing, the first stage has its conclusions, the angle window, the stage index at `tB 0`
and nonnegative inputs of the second stage. -/
theorem stage_one_data {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    ∃ D : StageRunData 0, StageConclusions (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0) D ∧
      (∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) ∧
      Readout.stageIndex (protocolData W.CS P N1 k) (Readout.tB (protocolData W.CS P N1 k) 0) = 1 ∧
      (0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Gam ∧
        0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).Lam ∧
        0 ≤ (Readout.inputs (protocolData W.CS P N1 k) 1).horizon) := by
  obtain ⟨D, hC, hbox⟩ := Stage2Slots.conclusions_of_standing s
  have hG := s.growthHyps
  obtain ⟨-, -, h12, h23⟩ := Stage2Slots.secondStageTimesSlot_of_standing W L P ε εs N1 k s
  have hidxB := Stage1Closed.hidxB_of_local hG (h12.trans h23)
  obtain ⟨hΓ2, -⟩ := Stage2Slots.rates_pos s hC hbox
  obtain ⟨-, -, hL2, -⟩ := Stage2Letters.two_facts s hC hbox
  obtain ⟨-, -, hLam2, hhor2, -⟩ := Stage2Letters.inp_one_fields W P N1 k
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le s.hP.one_le_A0)
  refine ⟨D, hC, hbox, hidxB, hΓ2.le, ?_, ?_⟩
  · change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Lam; rw [hLam2]; exact hL2.le
  · change 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon; rw [hhor2];
        exact (div_pos (zero_lt_one.trans s.hW.CS_gt) hσ0).le

/-- In standing, `sigma 1^2 = ‖Gbelow 2 (tB 1)‖`. -/
private theorem sigma_one_sq {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    (readout W P N1 k).sigma 1 ^ 2 =
      ‖(readout W P N1 k).Gbelow P N1 k 2 ((readout W P N1 k).tB 1)‖ := by
  obtain ⟨D, hC, hbox, hidxB, -⟩ := stage_one_data s
  have hN1 : 1 ≤ N1 := s.growthHyps.one_lt_N1.le
  have hζtb := Stage1Terminal.zeta_tb W P s.hP s.hPW N1 hN1 k D hC hbox
  have eσ : (readout W P N1 k).sigma 1 =
      Real.sqrt ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 2‖ := rfl
  rw [eσ, Stage1Clock.sqrt_norm_sq]
  have ht : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tB (protocolData W.CS P N1 k) 0 :=
    Stage1Readout.H0_tin_le W P N1 k (le_of_lt ((Stage1Run.times0 W P s.hP N1 k D hC).1.trans_le
      ((Stage1Run.times0 W P s.hP N1 k D hC).2.1.trans
        (Stage1Run.times0 W P s.hP N1 k D hC).2.2.1)))
  have htraj1 : (Readout.stageOut (protocolData W.CS P N1 k) 1).traj
      (Readout.tB (protocolData W.CS P N1 k) 0) =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 := ODE.flow_self
  have hsign : ∀ i : Fin 2, i.val + 1 < 2 →
      0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) 1).P
        ((Readout.stageOut (protocolData W.CS P N1 k) 1).traj
          (Readout.tB (protocolData W.CS P N1 k) 0)) i) 1 := by
    intro i hi
    obtain ⟨iv, hiv⟩ := i
    have hiv0 : iv = 0 := by simp at hi; omega
    subst hiv0
    rw [htraj1]
    change 0 < (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 (Fin.castSucc (0 : Fin 1))) 1
    rw [ReadoutDict.zeta_junction (protocolData W.CS P N1 k) 0 (0 : Fin 1), hζtb]
    simp [Mat2.e_apply]
  have hG := ReadoutDict.readout_Gbelow_eq W P N1 k ht hidxB (jn := 2) (by norm_num)
      (by norm_num) hsign
  change _ = ‖(readout W P N1 k).Gbelow P N1 k 2 (Readout.tB (protocolData W.CS P N1 k) 0)‖
  rw [hG, htraj1]
  change _ = ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 2‖
  rw [ReadoutDict.Gbelow_junction (protocolData W.CS P N1 k) 0 le_rfl]

/-- In standing, the readout stirring rate is the feedback blend before the steer and the feedback
minus `Zdot / ζ_1` during the steer. -/
theorem steering_laws {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) (t : ℝ) :
    (t ∈ (readout W P N1 k).Gwin 1 → (readout W P N1 k).psidot t =
      (readout W P N1 k).feedback P N1 k (1 - 1) t) ∧
    (t ∈ (readout W P N1 k).Blwin 1 → (readout W P N1 k).psidot t =
      (1 - (readout W P N1 k).etaBlend P N1 k 1 t) * (readout W P N1 k).feedback P N1 k (1 - 1) t +
        (readout W P N1 k).etaBlend P N1 k 1 t * (readout W P N1 k).feedback P N1 k 1 t) ∧
    (t ∈ (readout W P N1 k).Swin 1 → (readout W P N1 k).psidot t =
      (readout W P N1 k).feedback P N1 k 1 t - (readout W P N1 k).Zdot P N1 k 1 t /
        ((readout W P N1 k).zeta 1 t) 1) := by
  obtain ⟨D, hC, _, hidxB, hΓ', hΛ', hh'⟩ := stage_one_data s
  have hP := s.hP
  have hG := s.growthHyps
  have hidx0 := Stage1Closed.hidx0_of_local W P N1 k
  obtain ⟨htin, hta, _, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hpr : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr := profileFacts_of_admissible hP
  obtain ⟨-, -, -, -, -, etraj, -⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have hΓ0 : 0 < (Readout.inputs (protocolData W.CS P N1 k) 0).Gam := by
    rw [Stage1Readout.inputs_zero_Gam]; exact hG.gam_pos
  have hΛ0 : 0 < (Readout.inputs (protocolData W.CS P N1 k) 0).Lam := by
    rw [Stage1Readout.inputs_zero_Lam]; exact hG.Lambda1_pos
  have hF0 : ∀ u : ℝ, (readout W P N1 k).feedback P N1 k (1 - 1) u = 0 := fun u ↦
    ReadoutDict.readout_feedback_zero _ P N1 k u
  have hF1 : ∀ u, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ u →
      u < Readout.tB (protocolData W.CS P N1 k) 0 → (readout W P N1 k).feedback P N1 k 1 u = 0 := by
    intro u h1 h2
    have h := (ReadoutDict.readout_feedback_succ W P N1 k (hidx0 u ⟨h1, h2⟩) (0 : Fin 1)
      (fun i hi ↦ absurd hi (Fin.not_lt_zero _))).2
    rw [etraj] at h
    exact h.trans (Stage1Controls.feedback_one_eq_zero _ _ _ _)
  have hpd : ∀ u, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ u →
      u < Readout.tB (protocolData W.CS P N1 k) 0 →
      (readout W P N1 k).psidot u =
        -(StageField.Zdot (protocolData W.CS P N1 k).pr
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)) u /
        (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u) 0) 1) := by
    intro u h1 h2
    rw [Stage1Readout.psidot_eq W P N1 k h1 (hidx0 u ⟨h1, h2⟩), Stage1Controls.control_one_eq]
  have hZ0 : ∀ u, u ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th →
      StageField.Zdot (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) u = 0 :=
    fun u hu ↦ Regularity.Zdot_eq_zero hpr hΓ0.le hΛ0.le hu
  obtain ⟨_, -, -, -, hdip⟩ := Stage1UpTo.times_one W P N1 k D hP hC
  have ht1b : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th <
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th :=
    lt_trans (lt_add_of_pos_right _ (by positivity)) hdip
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hle : t ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := ht.2.trans hta
    have h2 : t < Readout.tB (protocolData W.CS P N1 k) 0 := lt_of_le_of_lt hle ht1b
    rw [hF0, hpd t ht.1 h2, hZ0 t hle, zero_div, neg_zero]
  · have hle : t ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := ht.2
    have h1 : Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t := (htin.le.trans ht.1)
    have h2 : t < Readout.tB (protocolData W.CS P N1 k) 0 := lt_of_le_of_lt hle ht1b
    rw [hF0, hF1 t h1 h2, hpd t h1 h2, hZ0 t hle, zero_div, neg_zero, mul_zero, mul_zero, add_zero]
  · have h1 : Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t := (htin.le.trans hta).trans ht.1
    have hpre : (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) =
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).preSteer (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) :=
      traj_eq_pre hC ⟨htin.le.trans hta, le_rfl⟩
    obtain ⟨hz1, hchi1⟩ := ReadoutDict.readout_zeta_tOne W P N1 k
      (hidx0 _ ⟨htin.le.trans hta, ht1b⟩) hpre
    have hZrec : (readout W P N1 k).Zdot P N1 k 1 t =
        StageField.Zdot (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) t :=
      ReadoutDict.readout_Zdot_eq W P N1 k 0 t hpr hΓ0.ne' hz1 hchi1
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have hζ : (readout W P N1 k).zeta 1 t =
          Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t) 0 := by
        have h := Bridge.readout_zeta_eq W P N1 k (hidx0 t ⟨h1, hlt⟩) (0 : Fin 1)
        rw [etraj] at h
        exact h
      rw [hF1 t h1 hlt, hpd t h1 hlt, hZrec, hζ, zero_sub]
    · subst heq
      have hle : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
        Stage1Readout.H0_tin_le W P N1 k h1
      obtain ⟨-, -, -, -, hpsidot⟩ :=
        Stage1Frames.readout_tb_agrees_zero W P N1 k hidxB hle hpr hΓ' hΛ' hh'
      have e1 : (readout W P N1 k).psidot ((readout W P N1 k).tB 1) = 0 :=
        hpsidot.trans (Stage1Controls.feedback_one_eq_zero _ _ _ _)
      have hZtb : (readout W P N1 k).Zdot P N1 k 1 ((readout W P N1 k).tB 1) = 0 :=
        hZrec.trans (ReadoutDict.Zdot_at_tb W P N1 k 0 hpr hP.eta_one hP.eta2_support hΓ0 hΛ0 _)
      have hF1tb : (readout W P N1 k).feedback P N1 k 1 ((readout W P N1 k).tB 1) = 0 := by
        have h := (ReadoutDict.readout_feedback_succ W P N1 k hidxB (0 : Fin 2)
          (fun i hi ↦ absurd hi (Fin.not_lt_zero _))).2
        exact h.trans (Stage2Growth.feedback_one_eq_zero_allStages _ _ _ _)
      rw [e1, hZtb, hF1tb, zero_div, sub_zero]

/-- On `[tin, tb]` of the first stage, `Theta 0` and `Omega 0` of the trajectory have the
matching field components as derivatives. -/
private theorem traj_one_hasDerivWithinAt (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hreg : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0)) {t : ℝ}
    (htI : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) :
    HasDerivWithinAt (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u).Theta 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Theta 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) t ∧
    HasDerivWithinAt (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u).Omega 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Omega 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) t := by
  have hsol := traj_solves hC
  have hfc : ContinuousOn (fun u : ℝ ↦
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) u
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th u))
      (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) := by
    have hF :=
      (smooth_fieldAt hreg ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)).continuousOn
    have hpair : ContinuousOn (fun u : ℝ ↦
        (u, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u))
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      continuousOn_id.prodMk hsol.cont
    have hmaps : MapsTo (fun u : ℝ ↦
        (u, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u))
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th))
        ((univ : Set ℝ) ×ˢ (Readout.stageSetup (protocolData W.CS P N1 k) 0).U
          (protocolData W.CS P N1 k).th) :=
      fun u hu ↦ ⟨mem_univ _, hsol.mem u hu⟩
    exact ContinuousOn.comp (g := fun p : ℝ × StageState 1 ↦
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) p.1 p.2)
      (f := fun u : ℝ ↦
        (u, (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u)) hF hpair hmaps
  constructor
  · have hgc : ContinuousOn (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u).Theta 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      (StageState.continuous_Theta (0 : Fin 1)).comp_continuousOn hsol.cont
    have hgd :
        ∀ u ∈ Ioo (Readout.stageSetup
          (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
        HasDerivAt (fun u ↦
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u).Theta 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) u
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u)).Theta 0) u :=
      fun u hu ↦ StageState.hasDerivAt_Theta (hsol.derivAt u hu) 0
    have hg'c : ContinuousOn (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) u
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u)).Theta 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      (StageState.continuous_Theta (0 : Fin 1)).comp_continuousOn hfc
    exact ReadoutDict.hasDerivWithinAt_Icc_of_continuousOn_deriv hgc hgd hg'c t htI
  · have hgc : ContinuousOn (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th u).Omega 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      (StageState.continuous_Omega (0 : Fin 1)).comp_continuousOn hsol.cont
    have hgd :
        ∀ u ∈ Ioo (Readout.stageSetup
          (protocolData W.CS P N1 k) 0).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
        HasDerivAt (fun u ↦
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u).Omega 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) u
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u)).Omega 0) u :=
      fun u hu ↦ StageState.hasDerivAt_Omega (hsol.derivAt u hu) 0
    have hg'c : ContinuousOn (fun u ↦
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) u
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th u)).Omega 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) :=
      (StageState.continuous_Omega (0 : Fin 1)).comp_continuousOn hfc
    exact ReadoutDict.hasDerivWithinAt_Icc_of_continuousOn_deriv hgc hgd hg'c t htI

/-- In standing, on `[tIn 1, tIn 2)` the flow map and amplitudes of layer `1` obey the layer
laws. -/
theorem layer_laws {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k)
    (t : ℝ) (ht : t ∈ Ico ((readout W P N1 k).tIn 1) ((readout W P N1 k).tIn 2)) :
    HasDerivWithinAt ((readout W P N1 k).M 1)
      (((readout W P N1 k).Dbelow P N1 k 1 t).comp ((readout W P N1 k).M 1 t))
        (Ico ((readout W P N1 k).tIn 1) ((readout W P N1 k).tIn 2)) t ∧
      (readout W P N1 k).zeta 1 t =
        Mat2.transpose ((readout W P N1 k).Minv 1 t) ((readout W P N1 k).p 1) ∧
      HasDerivWithinAt ((readout W P N1 k).Theta 1)
        ((readout W P N1 k).acoef P N1 k 1 t * (readout W P N1 k).Omega 1 t)
        (Ico ((readout W P N1 k).tIn 1) ((readout W P N1 k).tIn 2)) t ∧
      HasDerivWithinAt ((readout W P N1 k).Omega 1)
        ((readout W P N1 k).bcoef P N1 1 t * (readout W P N1 k).Theta 1 t)
        (Ico ((readout W P N1 k).tIn 1) ((readout W P N1 k).tIn 2)) t := by
  obtain ⟨D, hC, _, hidxB, hΓ', hΛ', hh'⟩ := stage_one_data s
  have hP := s.hP
  have hG := s.growthHyps
  have hreg : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) := hG.regularInputs
  have hidx0 := Stage1Closed.hidx0_of_local W P N1 k
  obtain ⟨h1, h2⟩ := Stage1UpTo.mem_window_of_mem_cut W P N1 k ht
  have hidx := hidx0 t ⟨h1, h2⟩
  obtain ⟨_, -, -, _, etIn2, -, -⟩ := Stage1UpTo.readout_times_one W P N1 k
  obtain ⟨-, -, -, -, -, etraj, eP⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  obtain ⟨hp0, -, -⟩ := Stage1Run.P0_facts W P N1 k
  have hpr : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr := profileFacts_of_admissible hP
  have htI : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨h1, h2.le⟩
  have eT : (readout W P N1 k).tIn 2 = (readout W P N1 k).tB 1 := etIn2
  have hHt : (protocolData W.CS P N1 k).H0.tin ≤ t := Stage1Readout.H0_tin_le W P N1 k ht.1
  obtain ⟨hwΘ, hwΩ⟩ := traj_one_hasDerivWithinAt W P N1 k D hC hreg htI
  have hle : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) 1 :=
    Stage1Readout.H0_tin_le W P N1 k (ht.1.trans h2.le)
  obtain ⟨hlay, -⟩ :=
    Stage1Frames.readout_tb_agrees_zero W P N1 k hidxB hle hpr hΓ' hΛ' hh'
  obtain ⟨_, hΘtb, hΩtb⟩ := hlay ⟨0, Nat.one_pos⟩
  have eqΘ :
      ∀ u ∈ Icc (Readout.stageSetup
        (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), (readout W P N1 k).Theta 1 u =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th u).Theta 0 := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · have h := Bridge.readout_Theta_eq W P N1 k (hidx0 u ⟨hu.1, hlt⟩) (0 : Fin 1)
      rw [etraj] at h; exact h
    · subst heq; exact hΘtb
  have eqΩ :
      ∀ u ∈ Icc (Readout.stageSetup
        (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), (readout W P N1 k).Omega 1 u =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th u).Omega 0 := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · have h := Bridge.readout_Omega_eq W P N1 k (hidx0 u ⟨hu.1, hlt⟩) (0 : Fin 1)
      rw [etraj] at h; exact h
    · subst heq; exact hΩtb
  have hΘt : (readout W P N1 k).Theta 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 := eqΘ t htI
  have hΩt : (readout W P N1 k).Omega 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Omega 0 := eqΩ t htI
  have hat : (readout W P N1 k).acoef P N1 k 1 t =
      Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P t
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t) 0 := by
    have h := ReadoutDict.readout_acoef_succ W P N1 k hHt hidx (0 : Fin 1)
      (fun i hi ↦ absurd hi (Fin.not_lt_zero _))
    rw [etraj, eP] at h; exact h
  have hbt : (readout W P N1 k).bcoef P N1 1 t =
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t) 0 := by
    have h := ReadoutDict.readout_bcoef_succ W P N1 k hidx (0 : Fin 1)
    rw [etraj, eP] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨-, hD, hM, hder, -⟩ := Stage1Frames.framesUpTo_one_at s 1 le_rfl le_rfl
    have hg' : ContinuousOn (fun u ↦
        ((readout W P N1 k).Dbelow P N1 k 1 u).comp ((readout W P N1 k).M 1 u))
        (Icc ((readout W P N1 k).tIn 1) ((readout W P N1 k).tB 1)) := hD.clm_comp hM
    have h := ReadoutDict.hasDerivWithinAt_Icc_of_continuousOn_deriv hM hder hg' t
      ⟨ht.1, (eT ▸ ht.2).le⟩
    rw [eT]
    exact h.mono Ico_subset_Icc_self
  · have hz := Bridge.readout_zeta_eq W P N1 k hidx (0 : Fin 1)
    have hMi := Bridge.readout_Minv_eq W P N1 k hidx (0 : Fin 1)
    rw [etraj, eP] at hz
    rw [etraj] at hMi
    rw [show (readout W P N1 k).zeta 1 t = _ from hz, show (readout W P N1 k).Minv 1 t = _ from hMi,
        transpose_transpose,
      Stage1Readout.p_one, ← hp0]
    rfl
  · have hw' : HasDerivWithinAt ((readout W P N1 k).Theta 1)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Theta 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) t := hwΘ.congr_of_mem eqΘ htI
    have hval :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Theta 0 =
        (readout W P N1 k).acoef P N1 k 1 t * (readout W P N1 k).Omega 1 t := by
      rw [hat, hΩt]; rfl
    rw [← hval]
    change HasDerivWithinAt ((readout W P N1 k).Theta 1) _
        (Ico (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ((readout W P N1 k).tIn 2)) t
    rw [eT]
    exact hw'.mono Ico_subset_Icc_self
  · have hw' : HasDerivWithinAt ((readout W P N1 k).Omega 1)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Omega 0)
        (Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) t := hwΩ.congr_of_mem eqΩ htI
    have hval :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).fieldAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t)).Omega 0 =
        (readout W P N1 k).bcoef P N1 1 t * (readout W P N1 k).Theta 1 t := by
      rw [hbt, hΘt]; rfl
    rw [← hval]
    change HasDerivWithinAt ((readout W P N1 k).Omega 1) _
        (Ico (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ((readout W P N1 k).tIn 2)) t
    rw [eT]
    exact hw'.mono Ico_subset_Icc_self

/-- In standing, the loop equations hold up to `tIn 2`. -/
theorem loop_upTo_two_of_standing {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    LoopEquationsUpTo P N1 k (readout W P N1 k) ((readout W P N1 k).tIn 2) := by
  obtain ⟨D, hC, _⟩ := Stage2Slots.conclusions_of_standing s
  have hG := s.growthHyps
  have hP := s.hP
  have hN1 : 1 ≤ N1 := hG.one_lt_N1.le
  obtain ⟨-, -, _, _⟩ := Stage2Slots.secondStageTimesSlot_of_standing W L P ε εs N1 k s
  have hidx0 := Stage1Closed.hidx0_of_local W P N1 k
  obtain ⟨htin, hta, ht1, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  obtain ⟨_, _, _, _, etIn2, -, -⟩ := Stage1UpTo.readout_times_one W P N1 k
  obtain ⟨-, -, -, -, -, etraj, _⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have hwin' : (readout W P N1 k).tIn 1 < (readout W P N1 k).tB 1 := htin.trans_le (hta.trans ht1)
  have eT : (readout W P N1 k).tIn 2 = (readout W P N1 k).tB 1 := etIn2
  have hexpl := Stage1UpTo.traj_pre_explicit W P N1 k D hP hN1 hC
  have htinI : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨le_rfl, htin.le.trans hta⟩
  obtain ⟨hp0, -, -⟩ := Stage1Run.P0_facts W P N1 k
  have hM1 : (readout W P N1 k).M 1 ((readout W P N1 k).tIn 1) = ContinuousLinearMap.id ℝ R2 := by
    rw [Stage1Readout.M_one_eq W P N1 k (hidx0 _ ⟨le_rfl, hwin'⟩)]
    change ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin).M 0 = _
    rw [hexpl _ htinI]
    exact (Stage1Run.pins_of_arcState
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P hp0 _ _).2.1
  have hF := Stage1Frames.framesUpTo_one_at s 1 le_rfl le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hpb
    have hj1 : j = 1 := le_antisymm (Stage1UpTo.plantedBefore_tIn_two_le hpb) hj
    subst hj1
    refine ⟨hM1, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact layer_laws s t ht
    · have h := Bridge.readout_Theta_eq W P N1 k (hidx0 _ ⟨le_rfl, hwin'⟩) (0 : Fin 1)
      rw [etraj] at h
      refine h.trans ?_
      change ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin).Theta 0 = _
      rw [hexpl _ htinI, Stage1GrowthSet.Theta_arcState, sub_self, mul_zero, Real.exp_zero, mul_one]
      rfl
    · rw [Stage1Readout.p_one, Stage1Readout.sTilt_one]
    · rw [eT]; exact hF
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact Bridge.readout_psi_eq_of_lt W P N1 k (by rw [Bridge.protocolData_tin]; exact hlt)
    · subst heq
      have e1 : (1 : ℝ) = (readout W P N1 k).tIn 1 := (Bridge.readout_tIn_one W P N1 k).symm
      have h := Bridge.readout_psi_eq W P N1 k (t := 1) (by rw [Bridge.protocolData_tin])
        (hidx0 1 ⟨e1.le, e1 ▸ hwin'⟩)
      rw [etraj] at h
      rw [h]
      have : (1 : ℝ) = (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin := e1
      rw [this, hexpl _ htinI]
      exact (Stage1Run.pins_of_arcState
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P hp0 _ _).1
  · intro m hm hpb
    have hm1 : m = 1 := le_antisymm (Stage1UpTo.plantedBefore_tIn_two_le hpb) hm
    subst hm1
    refine ⟨?_, ?_, ?_, fun hpb2 ↦ absurd (Stage1UpTo.plantedBefore_tIn_two_le hpb2) (by omega), ?_⟩
    · intro t ht; exact (steering_laws s t).1 ht
    · intro t ht; exact (steering_laws s t).2.1 ht
    · intro t ht; exact (steering_laws s t).2.2 ht
    · exact sigma_one_sq s

end Stage1UpToLoop
end StageAux
end Skeleton
end AffineCore
