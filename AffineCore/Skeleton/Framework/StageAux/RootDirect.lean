/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.RootRow
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.SelectedSteer
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerExtras

import AffineCore.Skeleton.Framework.StageAux.RootClosed
import AffineCore.Skeleton.Framework.StageAux.GenModelHyp
import AffineCore.Skeleton.Framework.StageAux.GenDict
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Framework.ODE.Root
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
public import AffineCore.Skeleton.Leaves.R05Assembly
public import AffineCore.Skeleton.Leaves.R05Standing
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# The landing root of a later stage

We prove `StageAnalysis.RootClosed`, the clause of Lemma S that the landing root of every later
stage exists with the stated properties, from the leaf families (`GenHeadsRec`, `BoxFactsAtRec`,
`GenSchedSlotRec`, `ConstsFactsOfLetters`) and the continuity of the landing function
(`LandingContinuousSlot`). On the way it shows that the family readouts of a stage agree with the
protocol before the kick (`familyAtLam_direct`, `family_head_agree_direct`), satisfy the hypotheses
`hypH` and the hypothesis of Lemma 4.14 (`steerReductionHyp_of_standing`), and fills the slots
`GenSteerHypSlot` and `GenModelHypSlot`.
-/

public section

noncomputable section

open Real Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RootDirect

open Protocol Protocol.StageSetup StageAnalysis

/-- A stage without default branch and with `lamMax ≥ 0` ends no sooner than it starts. -/
private theorem tin_le_tb_of_noDefault {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (hnd : S.NoDefault pr th) (hmax : 0 ≤ S.inp.lamMax) :
    S.tin ≤ S.tb pr th :=
  (hnd.2.2.2.1 0 ⟨le_rfl, hmax⟩).1

/-- With the stage index facts on the window of stage `n`, the family readout at the landing root
agrees with the protocol readout on that window, the property `FamilyAtLam` at layer `n + 1`. -/
private theorem familyAtLam_direct (W : StageWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (htin : (protocolData W.CS P N1 k).H0.tin ≤ (Readout.tIn (protocolData W.CS P N1 k) n))
    (hidx0 : ∀ t ∈ Ico (Readout.tIn (protocolData W.CS P N1 k) n) (Readout.tB
      (protocolData W.CS P N1 k) n), Readout.stageIndex (protocolData W.CS P N1 k) t = n)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) n) = n + 1) :
    StageAnalysis.FamilyAtLam W P N1 k (n + 1) := by
  have htraj : (Readout.stageOut (protocolData W.CS P N1 k) n).traj =
      (Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th (Readout.lam (protocolData W.CS P N1 k) n) := by
    rfl
  constructor
  · intro t ht
    rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ] at ht
    rw [Bridge.readout_lam_succ]
    have hw : (Readout.tIn (protocolData W.CS P N1 k) n) ≤ t ∧
        t ≤ (Readout.tB (protocolData W.CS P N1 k) n) := ⟨ht.1, ht.2.le⟩
    rw [Bridge.familyReadout_psidot_eq W P N1 k _ hw,
        Bridge.readout_psidot_eq W P N1 k (htin.trans ht.1)
      (hidx0 t ht), htraj]
    rfl
  intro t ht
  rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ] at ht
  rw [Bridge.readout_lam_succ]
  have hw : (Readout.tIn (protocolData W.CS P N1 k) n) ≤ t ∧
      t ≤ (Readout.tB (protocolData W.CS P N1 k) n) := ht
  have htt : (protocolData W.CS P N1 k).H0.tin ≤ t := htin.trans ht.1
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have hidx := hidx0 t ⟨ht.1, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [Bridge.familyReadout_psi_eq W P N1 k _ hw, Bridge.readout_psi_eq W P N1 k htt hidx, htraj]
    · intro j hj1 hjn
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < n + 1 := by omega
      have e1 :=
        Bridge.familyReadout_M_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e2 := Bridge.readout_M_eq W P N1 k hidx ⟨i, hi⟩
      have e3 :=
        Bridge.familyReadout_Minv_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e4 := Bridge.readout_Minv_eq W P N1 k hidx ⟨i, hi⟩
      have e5 :=
        Bridge.familyReadout_zeta_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e6 := Bridge.readout_zeta_eq W P N1 k hidx ⟨i, hi⟩
      have e7 :=
        Bridge.familyReadout_phi_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e8 := Bridge.readout_phi_eq W P N1 k hidx ⟨i, hi⟩
      have e9 :=
        Bridge.familyReadout_Theta_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e10 := Bridge.readout_Theta_eq W P N1 k hidx ⟨i, hi⟩
      have e11 :=
        Bridge.familyReadout_Omega_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e12 := Bridge.readout_Omega_eq W P N1 k hidx ⟨i, hi⟩
      rw [htraj] at e2 e4 e6 e8 e10 e12
      exact ⟨by rw [e1, e2], by rw [e3, e4], by rw [e5, e6], by rw [e7, e8], by rw [e9, e10],
        by rw [e11, e12]⟩
  · subst heq
    refine ⟨?_, ?_⟩
    · rw [Bridge.familyReadout_psi_eq W P N1 k _ hw,
          Bridge.readout_psi_at_tB W P N1 k htt hidx1, htraj]
    · intro j hj1 hjn
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < n + 1 := by omega
      have e1 :=
        Bridge.familyReadout_M_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e2 := Bridge.readout_M_at_tB W P N1 k hidx1 ⟨i, hi⟩
      have e3 :=
        Bridge.familyReadout_Minv_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e4 := RootRow.readout_Minv_at_tB W P N1 k hidx1 ⟨i, hi⟩
      have e5 :=
        Bridge.familyReadout_zeta_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e6 := Bridge.readout_zeta_at_tB W P N1 k hidx1 ⟨i, hi⟩
      have e7 :=
        Bridge.familyReadout_phi_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e8 := RootRow.readout_phi_at_tB W P N1 k hidx1 ⟨i, hi⟩
      have e9 :=
        Bridge.familyReadout_Theta_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e10 := Bridge.readout_Theta_at_tB W P N1 k hidx1 ⟨i, hi⟩
      have e11 :=
        Bridge.familyReadout_Omega_eq W P N1 k (Readout.lam (protocolData W.CS P N1 k) n) hw ⟨i, hi⟩
      have e12 := Bridge.readout_Omega_at_tB W P N1 k hidx1 ⟨i, hi⟩
      rw [htraj] at e2 e4 e6 e8 e10 e12
      exact ⟨by rw [e1, e2], by rw [e3, e4], by rw [e5, e6], by rw [e7, e8], by rw [e9, e10],
        by rw [e11, e12]⟩

/-- When every run of stage `n` solves its field, the family readouts with any two kicks in
`[0, lamMax]` agree on the layers up to `n + 1` from `tIn` to one clock unit after `tOne`. -/
private theorem family_head_agree_direct (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (hsol : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.lamMax,
      ODE.SolvesOn ((Readout.stageSetup (protocolData W.CS P N1 k) n).fieldAt
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l)
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).U (protocolData W.CS P N1 k).th)
        (Readout.stageSetup (protocolData W.CS P N1 k) n).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l))
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) n))
    (hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) n).Gam)
    (hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) n).Lam) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
      ∀ lam' ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tOne
        (n + 1) + ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹),
        (Protocol.familyReadout W P N1 k (n + 1) lam).psi t =
          (Protocol.familyReadout W P N1 k (n + 1) lam').psi t ∧
          (Protocol.familyReadout W P N1 k (n + 1) lam).psidot t =
          (Protocol.familyReadout W P N1 k (n + 1) lam').psidot t ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
            (Protocol.familyReadout W P N1 k (n + 1) lam).M j t =
              (Protocol.familyReadout W P N1 k (n + 1) lam').M j t ∧
              (Protocol.familyReadout W P N1 k (n + 1) lam).zeta j t =
              (Protocol.familyReadout W P N1 k (n + 1) lam').zeta j t ∧
              (Protocol.familyReadout W P N1 k (n + 1) lam).phi j t =
                (Protocol.familyReadout W P N1 k (n + 1) lam').phi j t ∧
                (Protocol.familyReadout W P N1 k (n + 1) lam).Theta j t =
                (Protocol.familyReadout W P N1 k (n + 1) lam').Theta j t ∧
              (Protocol.familyReadout W P N1 k (n + 1) lam).Omega j t =
                (Protocol.familyReadout W P N1 k (n + 1) lam').Omega j t := by
  intro lam hlam lam' hlam' t ht
  rw [ReadoutDict.readout_lamMax_succ] at hlam hlam'
  rw [Bridge.readout_tIn_succ, Bridge.readout_tOne_succ,
      ReadoutDict.readout_Gam_succ, ← one_div] at ht
  have hlen : 1 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen := by
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen =
        (Readout.inputs (protocolData W.CS P N1 k) n).steerLen from rfl,
        ReadoutDict.inputs_steerLen]
    have : 0 < 1 / (Readout.inputs (protocolData W.CS P N1 k) n).Lam := by positivity
    linarith
  have hI8 := Stage1SteerExtras.family_eq_upto_td' (l := lam) H hΓ hlen (hsol lam' hlam')
  have ht' : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) n).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        1 / (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam) := ht
  have hstate := hI8 ht'
  have htb : (Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th +
      1 / (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) n).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := by
    change (Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        1 / (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam
    have := div_le_div_of_nonneg_right hlen (show (0 : ℝ) ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam from hΓ.le)
    linarith
  have hw : (Readout.tIn (protocolData W.CS P N1 k) n) ≤ t ∧
      t ≤ (Readout.tB (protocolData W.CS P N1 k) n) := ⟨ht.1, ht.2.trans htb⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Bridge.familyReadout_psi_eq W P N1 k _ hw,
        Bridge.familyReadout_psi_eq W P N1 k _ hw, hstate]
  · rw [Bridge.familyReadout_psidot_eq W P N1 k _ hw,
        Bridge.familyReadout_psidot_eq W P N1 k _ hw, hstate,
      Stage1SteerExtras.fieldAt_eq_of_le_td H hΓ lam lam' ht.2]
  · intro j hj1 hjn
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < n + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Bridge.familyReadout_M_eq W P N1 k lam hw ⟨i, hi⟩,
          Bridge.familyReadout_M_eq W P N1 k lam' hw ⟨i, hi⟩,
        hstate]
    · rw [Bridge.familyReadout_zeta_eq W P N1 k lam hw ⟨i, hi⟩,
        Bridge.familyReadout_zeta_eq W P N1 k lam' hw ⟨i, hi⟩, hstate]
    · rw [Bridge.familyReadout_phi_eq W P N1 k lam hw ⟨i, hi⟩,
        Bridge.familyReadout_phi_eq W P N1 k lam' hw ⟨i, hi⟩, hstate]
    · rw [Bridge.familyReadout_Theta_eq W P N1 k lam hw ⟨i, hi⟩,
        Bridge.familyReadout_Theta_eq W P N1 k lam' hw ⟨i, hi⟩, hstate]
    · rw [Bridge.familyReadout_Omega_eq W P N1 k lam hw ⟨i, hi⟩,
        Bridge.familyReadout_Omega_eq W P N1 k lam' hw ⟨i, hi⟩, hstate]

/-- For an admissible design, `lamMax > 0` when `L sin sTilt > 0`. -/
private theorem lamMax_pos {W : StageWindows} {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hpos : 0 < SkeletonReadout.L P N1 k (n + 2) *
      Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 2))) :
    0 < (Protocol.readout W P N1 k).lamMax P N1 k (n + 2) := by
  change 0 < steerRange P (n + 2) (logGain P N1 k (n + 2))
      ((Protocol.readout W P N1 k).sigma (n + 2 - 2))
    ((Protocol.readout W P N1 k).sigma (n + 2 - 1))
  unfold steerRange
  rw [ite_eq_right (by omega)]
  have hc := hP.cLam_pos
  have : P.cLam * logGain P N1 k (n + 2) *
      Real.sin (stageTilt P (n + 2) (logGain P N1 k (n + 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 1))) =
      P.cLam * (SkeletonReadout.L P N1 k (n + 2) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 2))) := by
    cas
  rw [this]
  exact mul_pos hc hpos

/-- In closed standing at stage `n + 1`, the kick of layer `n + 2` lies in `[0, lamMax]`. -/
theorem lam_mem_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) :
    (Protocol.readout W P N1 k).lam (n + 2) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) := by
  obtain ⟨-, -, -, -, hpos, -, -⟩ := GenDict.genDictSlot_of _ _ _ _ _ _ _ _ s
  have hmax := (lamMax_pos (W := W) s.hP hpos).le
  rw [ReadoutDict.readout_lamMax_succ] at hmax ⊢
  rw [Bridge.readout_lam_succ, (Bridge.stage_times_eq (protocolData W.CS P N1 k) (n + 1)).2.2.2.2.1]
  exact ODE.leastRoot_mem hmax

/-- In closed standing, `FamilyAtLam` holds at layer `n + 2`. -/
private theorem familyAtLam_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) :
    StageAnalysis.FamilyAtLam W P N1 k (n + 2) := by
  obtain ⟨-, htin, -, -, -, -, -⟩ := GenDict.genDictSlot_of _ _ _ _ _ _ _ _ s
  refine familyAtLam_direct W P N1 k (n + 1) htin (fun t ht ↦ s.hidx0 t ?_) ?_
  · rwa [Bridge.readout_tIn_succ, Bridge.readout_tB_succ]
  · rw [← Bridge.readout_tB_succ]; exact s.hidx1

/-- In closed standing, layer `n + 2` is planted strictly before its steer ends. -/
private theorem tIn_lt_tB_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) :
    (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2) := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n s.hsmall s.hschedF s.hH
  exact lt_of_le_of_lt (h1.trans h2) (h3.trans h4)

/-- In closed standing, every family readout of layer `n + 2` satisfies `hypH` at `n + 2`. -/
theorem hypH_family_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) (lam : ℝ) :
    hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) :=
  HypHTransport.hypH_familyReadout_of_readout_of_lt W L P ε εs N1 k lam
    (tIn_lt_tB_of_standing s) s.hH

/-- In closed standing, from the leaf families, the bootstrap clause `BootBJ` holds at layer
`n + 2` up to `tB`. -/
private theorem bootB_J_of_standing (hGH : Leaves.GenHeadsRec) (hBF : Leaves.BoxFactsAtRec)
    (hGS : Leaves.GenSchedSlotRec) (hCF : Leaves.ConstsFactsOfLetters)
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) :
    BootBJ W (Protocol.readout W P N1 k) (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)) := by
  have hst : Leaves.GenStanding (GenStandingOf.genLeafData W L P ε εs N1 k (n + 1)) :=
    GenStandingOf.genStanding_of_pre hBF hGS hCF s.pre
  have hC := Step.conclusions_at Leaves.recordOf hGH
      (GenStandingOf.genLeafData W L P ε εs N1 k (n + 1)) hst
  obtain ⟨hta, hta1, ht1b, hthor, e0, e3⟩ := BootBReadback.ctx_times _ hst hC
  obtain ⟨-, -, -, -, hhor, -⟩ :=
    ClosureGlue.stage_setup_kit W L P ε εs N1 k n s.hW s.hP s.hsmall s.hschedF s.hH
  have eIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin := by rfl
  have eB : (Protocol.readout W P N1 k).tB (n + 2) =
      (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by rfl
  have hthor' : (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin +
        (Protocol.Readout.inputs (protocolData W.CS P N1 k) (n + 1)).horizon := hthor
  have hta' : (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Protocol.Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th :=
    (le_of_lt hta).trans (hta1.trans ht1b)
  rw [hhor] at hthor'
  refine ⟨?_, le_rfl, ?_⟩
  · rw [eIn, eB]; exact hta'
  · rw [eIn, eB, show n + 2 - 2 = n from rfl]; linarith

/-- The Lemma 4.14 hypothesis at stage `n + 2` follows from a closed standing at `n + 1` once the
boot J bound holds at `tB (n + 2)`. -/
theorem steerReductionHyp_of_bootB_J {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1))
    (hJ : BootBJ W (Protocol.readout W P N1 k) (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)))
    {lam : ℝ} (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))) :
    SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) lam
      ((Protocol.readout W P N1 k).tB (n + 2)) := by
  obtain ⟨hσ1, _, hs, _, _, hord1, hord2, hord3, hord4⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n s.hsmall s.hschedF s.hH
  obtain ⟨H, hΓinp, h1b, -, -, -⟩ :=
    ClosureGlue.stage_setup_kit W L P ε εs N1 k n s.hW s.hP s.hsmall s.hschedF s.hH
  have hε4 : ε ≤ 1 / 4 := s.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h1B : (Protocol.readout W P N1 k).tOne (n + 2) ≤ (Protocol.readout W P N1 k).tB (n + 2) :=
    (hord3.trans hord4).le
  obtain ⟨hbootTB, -, -⟩ := s.clos _ hlam
  have hlam' : lam ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    change lam ∈ Icc 0 (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).lamMax
    rw [← ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)]; exact hlam
  have hchart :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      ∀ i : Fin (n + 2), i < Fin.last (n + 1) →
        0 < ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (i.val + 1) t) 1 := by
    intro t ht i hi
    have hti : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2))
        ((Protocol.readout W P N1 k).tB (n + 2)) :=
      ⟨(hord1.trans hord2).trans ht.1, ht.2⟩
    have h := ((hbootTB.2 t hti).2.1 (i.val + 1) (by omega)
      (by have := Fin.lt_def.1 hi; simp at this; omega)).2.2
    exact lt_trans (by norm_num) h
  have hctrl := SelectedSteer.family_steer_control W s.hP N1 k (n + 1) H s.noDefault hΓinp
      h1b hlam' hchart
  exact ClosureGlue.steerReductionHyp_family W L P ε εs N1 k (n + 2) lam _ hlam
    ⟨s.hsmall, hε4, (by omega), hypH_family_of_standing s lam, s.clos,
      s.stepB lam hlam, s.stepS lam,
      s.oldStrain lam hlam, hJ, hctrl, ⟨hord1, hord2, h1B⟩, hs.1.le, hσ1, ⟨h1B, le_rfl⟩⟩

/-- In closed standing, from the leaf families, every family readout with kick in `[0, lamMax]`
satisfies the hypothesis of Lemma 4.14 up to `tB`. -/
private theorem steerReductionHyp_of_standing (hGH : Leaves.GenHeadsRec)
    (hBF : Leaves.BoxFactsAtRec) (hGS : Leaves.GenSchedSlotRec) (hCF : Leaves.ConstsFactsOfLetters)
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1))
    {lam : ℝ} (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))) :
    SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) lam
      ((Protocol.readout W P N1 k).tB (n + 2)) :=
  steerReductionHyp_of_bootB_J s (bootB_J_of_standing hGH hBF hGS hCF s) hlam

/-- The slot `GenSteerHypSlot` from the leaf families. -/
private theorem genSteerHypSlot_direct (hGH : Leaves.GenHeadsRec) (hBF : Leaves.BoxFactsAtRec)
    (hGS : Leaves.GenSchedSlotRec) (hCF : Leaves.ConstsFactsOfLetters) :
      GenSlots.GenSteerHypSlot := by
  intro W L P ε εs N1 k n s lam hlam
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := s.hn; omega⟩
  exact steerReductionHyp_of_standing hGH hBF hGS hCF s hlam

/-- The slot `GenModelHypSlot` from the leaf families. -/
private theorem genModelHypSlot_direct (hGH : Leaves.GenHeadsRec) (hBF : Leaves.BoxFactsAtRec)
    (hGS : Leaves.GenSchedSlotRec) (hCF : Leaves.ConstsFactsOfLetters) :
      GenSlots.GenModelHypSlot :=
  GenModelHyp.genModelHypSlot_of (genSteerHypSlot_direct hGH hBF hGS hCF)

/-- Continuity of the landing function on `[0, lamMax]` for every stage with regular inputs and no
default branch. -/
@[expose] def LandingContinuousSlot : Prop :=
  ∀ (pr : SteerProfiles) (th : StageField.Thresholds) (m : ℕ) (S : StageSetup m),
    RegularInputs pr th S → S.NoDefault pr th → S.tin ≤ S.tb pr th →
      ContinuousOn (S.landing pr th) (Icc 0 S.inp.lamMax)

/-- In closed standing, the landing root clause `StageAnalysis.Root` holds at layer `n + 2`. -/
private theorem root_of_standing_direct (hLand : LandingContinuousSlot) (hGH : Leaves.GenHeadsRec)
    (hBF : Leaves.BoxFactsAtRec) (hGS : Leaves.GenSchedSlotRec)
    (hCF : Leaves.ConstsFactsOfLetters)
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1)) :
    StageAnalysis.Root W L P εs N1 k (n + 2) := by
  have hM := genModelHypSlot_direct hGH hBF hGS hCF
  obtain ⟨H, _, hΓ, hΛ, hpos, hσpos, hNpos⟩ := GenDict.genDictSlot_of _ _ _ _ _ _ _ _ s
  obtain ⟨_, _, hs, _, _, _, _, hord3, hord4⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n s.hsmall s.hschedF s.hH
  have hn2 : 2 ≤ n + 2 := by omega
  have hlamMax : (Protocol.readout W P N1 k).lamMax P N1 k (n + 2) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax :=
    ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)
  have htB : (Protocol.readout W P N1 k).tB (n + 2) =
      (Readout.tB (protocolData W.CS P N1 k) (n + 1)) :=
    Bridge.readout_tB_succ W P N1 k (n + 1)
  have hlam : (Protocol.readout W P N1 k).lam (n + 2) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_lam_succ];
        exact (Bridge.stage_times_eq (protocolData W.CS P N1 k) (n + 1)).2.2.2.2.1
  have hmax0 : 0 ≤ (Protocol.readout W P N1 k).lamMax P N1 k (n + 2) :=
    (lamMax_pos (W := W) s.hP hpos).le
  have hmax0' : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    rw [← hlamMax]; exact hmax0
  have h0mem : (0 : ℝ) ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) :=
    ⟨le_rfl, hmax0⟩
  have hMmem : (Protocol.readout W P N1 k).lamMax P N1 k (n + 2) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) := ⟨hmax0, le_rfl⟩
  have hLmem := lam_mem_of_standing s
  have hle : (Protocol.readout W P N1 k).tOne (n + 2) ≤ (Protocol.readout W P N1 k).tB (n + 2) :=
    (hord3.trans hord4).le
  have hTheta := RootClosed.Theta_tB_neg_of_closure s.clos hle
  have hσR : ∀ lam : ℝ, (Protocol.familyReadout W P N1 k (n + 2) lam).sigma =
      (Protocol.readout W P N1 k).sigma := fun lam ↦
    (Protocol.familyReadout_times W P N1 k (n + 2) lam).2.2.2.2.2.2
  have htime : ∀ lam : ℝ, StageAnalysis.steerTime P N1 k
      (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)
      (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) = (Protocol.readout W P N1 k).tB (n + 2) :=
        fun lam ↦ by
    rw [htB]; exact RootRow.family_steerTime_end W P N1 k (n + 1) lam
  have hB : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    have := s.hL.kRed_pos; have := s.hL.kChi1_pos; have := s.hL.kW0_pos; have := s.hL.kV0_pos
    linarith
  obtain ⟨M0, htau0, hχ0⟩ := hM _ _ _ _ _ _ _ _ s 0 h0mem
  obtain ⟨MM, htauM, hχM⟩ := hM _ _ _ _ _ _ _ _ s _ hMmem
  obtain ⟨K, δ₀, -, -, hrow, -, -, hsm⟩ := s.ml.endSign
  have hmuM : StageAnalysis.muSteer P N1 k
      (Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))) (n + 2)
      ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) = P.cLam := by
    have hLam : SkeletonReadout.Lam P N1 k (n + 2) = SkeletonReadout.L P N1 k (n + 2) := by rfl
    unfold StageAnalysis.muSteer StageAnalysis.sinTilt SkeletonReadout.sTilt SkeletonReadout.lamMax
    rw [hσR, hLam]
    unfold steerRange
    rw [ite_eq_right (by omega)]
    unfold SkeletonReadout.L
    unfold SkeletonReadout.L SkeletonReadout.sTilt at hpos
    rw [mul_assoc, mul_div_assoc, div_self hpos.ne', mul_one]
  have hend := RootRow.slope_signs_of_links hrow hsm s.hεs hB M0 htau0 (htime 0) MM htauM (htime _)
    hmuM (by rw [hσR]; exact hσpos) (by rw [hσR]; exact hσpos) hNpos hχ0 hχM
  have hwB : Readout.tIn (protocolData W.CS P N1 k) (n + 1) ≤
      (Readout.tB (protocolData W.CS P N1 k) (n + 1)) ∧
      (Readout.tB (protocolData W.CS P N1 k) (n + 1)) ≤
      (Readout.tB (protocolData W.CS P N1 k) (n + 1)) := by
    refine ⟨?_, le_rfl⟩
    rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tB_succ]
    exact (tIn_lt_tB_of_standing s).le
  have hland : ∀ lam : ℝ, (Protocol.familyReadout W P N1 k (n + 2) lam).Omega (n + 2)
      ((Protocol.readout W P N1 k).tB (n + 2)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).landing (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th lam := by
    intro lam
    rw [htB]
    have h := Bridge.familyReadout_Omega_eq W P N1 k lam hwB (Fin.last (n + 1))
    rw [Fin.val_last] at h
    exact h
  have hΩ0neg : (Protocol.familyReadout W P N1 k (n + 2) 0).Omega (n + 2)
      ((Protocol.readout W P N1 k).tB (n + 2)) < 0 := by
    have h0 := hTheta 0 h0mem
    have hs0 := hend.1
    unfold SkeletonReadout.slope at hs0
    rcases div_pos_iff.1 hs0 with ⟨_, hΘ⟩ | ⟨hΩ, _⟩
    · exact absurd hΘ (not_lt.2 h0.le)
    · exact hΩ
  have hΩMpos :
      0 <
      (Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))).Omega (n + 2)
      ((Protocol.readout W P N1 k).tB (n + 2)) := by
    have hMx := hTheta _ hMmem
    have hsM := hend.2
    unfold SkeletonReadout.slope at hsM
    rcases div_neg_iff.1 hsM with ⟨hΩ, _⟩ | ⟨_, hΘ⟩
    · exact hΩ
    · exact absurd hΘ (not_lt.2 hMx.le)
  have hcont :
      ContinuousOn ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).landing
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      (Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax) :=
    hLand _ _ _ _ H s.noDefault (tin_le_tb_of_noDefault s.noDefault hmax0')
  have hroot := ODE.leastRoot_spec hmax0' hcont (by rw [← hland]; exact hΩ0neg)
    (by rw [← hland, ← hlamMax]; exact hΩMpos.le)
  have hlamEq :
      ODE.leastRoot ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).landing
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) 0
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax =
        (Protocol.readout W P N1 k).lam (n + 2) := by
    rw [hlam]; rfl
  rw [hlamEq] at hroot
  obtain ⟨_, hzero, hneg⟩ := hroot
  obtain ⟨ML, htauL, -⟩ := hM _ _ _ _ _ _ _ _ s _ hLmem
  obtain ⟨K', δ₀', -, -, hrow', hdom', hsm'⟩ := s.ml.mu
  have hΩ0 :
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).Omega
      (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)) = 0 := by
    rw [hland]; exact hzero
  have hv0 :
      (StageAnalysis.steerSystemOf P N1 k
        (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2))
      ((Protocol.readout W P N1 k).tB (n + 2))).v (StageAnalysis.steerSystemOf P N1 k
        (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2)
      ((Protocol.readout W P N1 k).lam (n + 2))
        ((Protocol.readout W P N1 k).tB (n + 2))).steerEnd = 0 := by
    change StageAnalysis.vsh P N1 (Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2) (StageAnalysis.steerTime P N1 k
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2)
        (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹)) = 0
    rw [htime]
    unfold StageAnalysis.vsh SkeletonReadout.slope
    rw [hΩ0, zero_div, mul_zero, zero_div]
  have hmu := RootRow.lam_window_of_links hn2 (hσR _) hrow' hdom' hsm' s.hεs hB ML htauL hv0 hpos
  unfold StageAnalysis.Root
  refine ⟨family_head_agree_direct W P N1 k (n + 1) (fun l hl ↦
      RunGlue.solvesOn_family H s.noDefault hl) H hΓ hΛ,
    ?_, hTheta,
    ⟨hΩ0neg, hΩMpos⟩, ?_, hmu, familyAtLam_of_standing s⟩
  · rw [hlamMax]
    exact hcont.congr (fun lam _ ↦ hland lam)
  · refine ⟨hLmem, hΩ0, fun lam hl ↦ ?_⟩
    rw [hland]
    exact hneg lam hl

/-- The landing root clause of Lemma S for every later stage, from the continuity slot and the leaf
families. -/
theorem root_closed_of_direct (hLand : LandingContinuousSlot) (hGH : Leaves.GenHeadsRec)
    (hBF : Leaves.BoxFactsAtRec) (hGS : Leaves.GenSchedSlotRec)
    (hCF : Leaves.ConstsFactsOfLetters) :
    StageAnalysis.RootClosed := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall ml hk hschedF m hm hND
      hHb hNDb hH hidx0
    hidx1 hG hHit hB hS h413 h414 hmodel hsigns hclos
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at hND hHb hNDb hidx0
  exact root_of_standing_direct hLand hGH hBF hGS hCF
    { hW := hW, hL := hL, hDom := hDom, hP := hP, hPW := hPW, hε := hε, hεle := hεle, hεs := hεs,
      hsmall := hsmall, ml := ml, hk := hk, hschedF := hschedF, hn := by omega, noDefault := hND,
      hHbelow := hHb, noDefaultBelow := hNDb, hH := hH, hidx0 := hidx0, hidx1 := hidx1, stepG := hG,
      stepGhit := hHit, stepB := hB, stepS := hS, oldStrain := h413, steerReduction :=
        h414, model := hmodel,
      signs := hsigns, clos := hclos }

end RootDirect
end StageAux
end Skeleton
end AffineCore
