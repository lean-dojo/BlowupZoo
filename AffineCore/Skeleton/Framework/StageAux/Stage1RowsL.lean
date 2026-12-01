/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Linear
import AffineCore.Skeleton.Framework.StageAux.Stage1Landing
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout

public import AffineCore.Skeleton.Framework.StageAux.Stage1Rows
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerExtras
import AffineCore.Skeleton.Framework.Regularity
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
# Lemma 4.11 for the first stage

We prove Lemma 4.11 for the first stage (`firstKickChoice_of_conclusions`). The vorticity of the
first layer at `tB` has the sign opposite to the normalised slope (`sign_identity`), is negative
with no kick (`Omega_tB_zero_neg`) and changes sign at the largest kick (`at_lamMax`), so the
landing function has a root in `(0, lamMax)` (`exists_root`). The normalised slope with no kick is
`v₁ / (1 + v₁ / Lam)` (`v_tB_zero_eq`), and at `lamMax` it is below `v₁` minus the kick term
(`v_tB_lamMax_le`).
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1RowsL

open Protocol Protocol.StageSetup Stage1Run

/-- The amplitudes and normalised slope of the family readout at `tB` are those of the run with kick
`l`. -/
private theorem family_at_tB (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) (l : ℝ) :
    (Protocol.familyReadout W P N1 k 1 l).Omega 1 ((Protocol.familyReadout W P N1 k 1 l).tB 1) =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Omega 0 ∧
      (Protocol.familyReadout W P N1 k 1 l).Theta 1 ((Protocol.familyReadout W P N1 k 1 l).tB 1) =
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 ∧
      StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 l)
        ((Protocol.familyReadout W P N1 k 1 l).tB 1) =
        Real.sqrt P.A0 / N P N1 1 *
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th l)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th l)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) := by
  obtain ⟨htin, hta, ht1, _⟩ := times0 W P hP N1 k D hC
  have h1 : (Protocol.readout W P N1 k).tIn 1 ≤ (Protocol.readout W P N1 k).tB 1 := by
    rw [Stage1Readout.tIn_one_eq_tin, Stage1Readout.tB_one]; linarith
  obtain ⟨_, hΘ, hΩ, _⟩ := Stage1Readout.family_fields W P N1 k l h1 le_rfl
  have htB : (Protocol.familyReadout W P N1 k 1 l).tB 1 = (Protocol.readout W P N1 k).tB 1 := by rfl
  have hσ : (Protocol.familyReadout W P N1 k 1 l).sigma 0 = Real.sqrt P.A0 :=
    (Stage1Readout.family_Gam_one W P N1 k l).2.2
  rw [htB]
  rw [Stage1Readout.tB_one] at hΘ hΩ ⊢
  refine ⟨hΩ, hΘ, ?_⟩
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope
  rw [hσ, hΩ, hΘ]
  ring

/-- The first landing root lies in `[0, lamMax]`. -/
private theorem lam_one_mem (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    (Protocol.readout W P N1 k).lam 1 ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1) := by
  rw [Stage1Readout.lam_one, Stage1Readout.lamMax_one_eq_inputs]
  exact ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩

/-- Below the landing root the vorticity of layer `1` at `tB` is negative. -/
private theorem neg_below_one (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ lam ∈ Ico 0 ((Protocol.readout W P N1 k).lam 1),
      (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1) < 0 := by
  intro lam hlam
  rw [(family_at_tB W P hP N1 k D hC lam).1]
  rw [Stage1Readout.lam_one] at hlam
  exact hC.neg_below lam hlam

/-- The vorticity of layer `1` at `tB` is continuous in the kick. -/
private theorem Omega_tB_continuousOn (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ContinuousOn (fun lam ↦ (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1))
      (Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1)) := by
  rw [Stage1Readout.lamMax_one_eq_inputs]
  refine hC.landing_continuous.congr fun lam _ ↦ ?_
  exact (family_at_tB W P hP N1 k D hC lam).1

/-- For every kick, the sign of the vorticity of layer `1` at `tB` is minus the sign of the
normalised slope. -/
private theorem sign_identity (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1),
      Real.sign ((Protocol.familyReadout W P N1 k 1 lam).Omega 1
        ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) =
        -Real.sign (StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
          ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) := by
  intro lam hl
  rw [Stage1Readout.lamMax_one_eq_inputs] at hl
  obtain ⟨hΩ, _, hv⟩ := family_at_tB W P hP N1 k D hC lam
  rw [hΩ, hv]
  obtain ⟨_, _, ht1, _⟩ := times0 W P hP N1 k D hC
  have hΘ := member_Theta_neg W hW P hP hComp N1 hN1 k D hC lam hl (hbox lam hl) _ ⟨ht1, le_rfl⟩
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hc : 0 < Real.sqrt P.A0 / N P N1 1 := by
    rw [show N P N1 1 = N1 from rfl]
    exact div_pos (Real.sqrt_pos.mpr (by linarith [hP.one_le_A0])) hN1pos
  rcases lt_trichotomy
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th lam)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Omega 0) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, Real.sign_of_pos (mul_pos hc (div_pos_of_neg_of_neg hneg hΘ))]
  · rw [hzero, zero_div, mul_zero, Real.sign_zero, neg_zero]
  · rw [Real.sign_of_pos hpos,
        Real.sign_of_neg (mul_neg_of_pos_of_neg hc (div_neg_of_pos_of_neg hpos hΘ)),
      neg_neg]

/-- With no kick the vorticity of layer `1` at `tB` is negative. -/
private theorem Omega_tB_zero_neg (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    (Protocol.familyReadout W P N1 k 1 0).Omega 1
      ((Protocol.familyReadout W P N1 k 1 0).tB 1) < 0 := by
  rw [(family_at_tB W P hP N1 k D hC 0).1]
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have htbeq := tb0_eq W P N1 k
  have hc : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have hδ : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hl0 : (0 : ℝ) ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    refine ⟨le_rfl, ?_⟩; rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC 0 hl0 hbox
  obtain ⟨h, _, _⟩ := Rr.dip_record hc
  have first := Rr.first_record
  have htdI := (Rr.td_facts hc).1
  have hΩd :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 < 0 :=
    (first.neg _ htdI).2
  have hΩc := h.Ω_cont
  have hΩder := h.Ω_deriv
  rw [hδ] at hΩc hΩder
  have hb0 :
      ∀ t ∈ Ioo (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0) t) 0 = 0 := by
    intro t ht
    obtain ⟨_, _, _, _, hb⟩ :=
      Rr.follow t ⟨le_trans (le_add_of_nonneg_right (by positivity)) ht.1.le, ht.2.le⟩
    have hZ := Stage1SteerMass.Zsteer_eq_dip Rr.prof Rr.Gam_pos'
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0) (t := t)
      (by rw [Rr.t1_eq, Rr.Gam_eq]; exact ht.1.le)
    rw [hb, hZ]
    change (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        -(0 * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th 0).chi1 * _) = 0
    ring
  exact Stage1Landing.landing_neg_of_b_zero (Ω := fun t ↦
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t).Omega 0) hc.le hΩc hΩder hb0 hΩd

/-- At the largest kick the normalised slope at `tB` is negative. -/
private theorem at_lamMax (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Protocol.readout W P N1 k).lamMax P N1 k 1)) t).psi ∈
      Icc (P.sStar - 1) (P.sStar + 1)) :
    StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1
      ((Protocol.readout W P N1 k).lamMax P N1 k 1))
      ((Protocol.familyReadout W P N1 k 1 ((Protocol.readout W P N1 k).lamMax P N1 k 1)).tB 1) < 0 ∧
      0 < (Protocol.familyReadout W P N1 k 1 ((Protocol.readout W P N1 k).lamMax P N1 k 1)).Omega 1
      ((Protocol.familyReadout W P N1 k 1 ((Protocol.readout W P N1 k).lamMax P N1 k 1)).tB 1) := by
  rw [Stage1Readout.lamMax_one_eq_inputs] at hbox ⊢
  obtain ⟨hΩeq, _, hveq⟩ :=
    family_at_tB W P hP N1 k D hC (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax
  rw [hΩeq, hveq]
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have htbeq := tb0_eq W P N1 k
  have hc : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have hδ : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hlM : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    refine ⟨?_, le_rfl⟩; rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hlM hbox
  obtain ⟨h, ⟨_, hwd⟩, _⟩ := Rr.dip_record hc
  have hsmall := dip_small W hW P hP hComp N1 k
  have hchi := Rr.dip_chi_window hc hsmall
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) +
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) -
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
        t).Theta 0 < 0 := by
    grind
  have hcend : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar) +
      1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
        (P.sigma0 * Real.sin P.sStar)) := by
    rw [htbeq, show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
        P.Lambda1 from inp0_Lam W P N1 k]
    field_simp
    ring
  have hQ := Stage1SteerRecover.SteerRun.dip_intQ_eq_of_end Rr hcend
  have hcL : 1 < P.cLam := by
    have := hW.vbar_gt; have := hComp.vbar_lt_cLam; linarith
  have hQge : P.sigma0 * Real.sin P.sStar * P.cLam ≤
      ∫ s in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) +
      1 / (P.sigma0 * Real.sin P.sStar))..(((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) +
      1 / (P.sigma0 * Real.sin P.sStar) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax) s) 0) := by
    rw [hQ, show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax).lam =
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax from rfl,
      (P0_facts W P N1 k).2.2, inp0_lamMax,
        show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
        P.Lambda1 from inp0_Lam W P N1 k]
    have hA0σ : P.A0 = P.sigma0 * P.sigma0 := (Real.mul_self_sqrt (by linarith [hP.one_le_A0])).symm
    rw [hA0σ]
    apply le_of_eq
    field_simp
  have hw := Stage1Landing.w_final_neg_at_max h hneg hΓ hwd hcL hQge
  have hpos := Stage1Landing.landing_pos_at_max h hneg hΓ hwd hcL hQge
  rw [hδ] at hw hpos
  refine ⟨?_, hpos⟩
  rw [Stage1Rows.sigma0_div_eq W P hP N1 hN1 k,
    show ∀ a b c g : ℝ, a / g * (b / c) = a * b / c / g from fun a b c g ↦ by ring]
  exact div_neg_of_neg_of_pos hw hΓ

/-- The landing function of the first stage has a root in `(0, lamMax)`. -/
private theorem exists_root (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Protocol.readout W P N1 k).lamMax P N1 k 1)) t).psi ∈
      Icc (P.sStar - 1) (P.sStar + 1)) :
    ∃ lam ∈ Ioo 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1),
      (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1) = 0 := by
  have hM := (at_lamMax W hW P hP hComp N1 hN1 k D hC hbox).2
  refine ⟨(Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th, ⟨hC.lam_mem.1, ?_⟩, ?_⟩
  · rw [Stage1Readout.lamMax_one_eq_inputs]
    rcases lt_or_eq_of_le hC.lam_mem.2 with hlt | heq
    · exact hlt
    · exfalso
      rw [Stage1Readout.lamMax_one_eq_inputs, ← heq, (family_at_tB W P hP N1 k D hC _).1] at hM
      exact hM.ne' hC.lam_root
  · rw [(family_at_tB W P hP N1 k D hC _).1]
    exact hC.lam_root

/-- The normalised slope one clock unit after `tOne` is the same for the readout and for every
member of the kick family. -/
private theorem v1_eq_member (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (hN1 : 1 ≤ N1)
    (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax) :
    StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tOne 1 +
      ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 /
        (P.sigma0 * Real.sin P.sStar)) *
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  obtain ⟨htin, hta, _, _⟩ := times0 W P hP N1 k D hC
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have htdI :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨le_add_of_nonneg_right (by positivity), hc.le⟩
  have htd : (Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹ =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) := by
    rw [Stage1Readout.tOne_one, Stage1Readout.Gam_one, inv_eq_one_div]
  obtain ⟨hΘ, hΩ⟩ := Stage1Rows.readout_amplitudes_on_steer W P N1 k D hC hidx0 hidx1 _ htdI
  have hΓS : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam =
      P.sigma0 * Real.sin P.sStar := inp0_Gam W P N1 k
  have hlen : 1 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.steerLen := by
    change (1 : ℝ) ≤ 1 + 1 / (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Lam
    rw [inp0_Lam]; exact le_add_of_nonneg_right (by positivity)
  have hΓpos : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.Gam := by
    rw [hΓS]; exact hΓ
  have heq := Stage1SteerExtras.family_eq_upto_td' H hΓpos hlen
      (l := (Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) (l' := l)
    (hC.family_solves l hl)
      (x := (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))
      ⟨htin.le.trans (hta.trans htdI.1), by rw [hΓS]⟩
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope
  rw [htd, Stage1Readout.sigma_zero, hΘ, hΩ, heq, ← Stage1Rows.sigma0_div_eq W P hP N1 hN1 k]
  ring

/-- Algebra of the no-kick normalised slope `v₁ / (1 + v₁ / Lam)`. -/
private theorem alg_v_zero (A G Ωd Θd Λ : ℝ) (hG : G ≠ 0) (hΛ : Λ ≠ 0) (hΘd : Θd ≠ 0)
    (hden : Θd + A * Ωd * (1 / Λ / G) ≠ 0) (hden2 : 1 + A / G * (Ωd / Θd) / Λ ≠ 0) :
    A / G * (Ωd / (Θd + A * Ωd * (1 / Λ / G))) =
      A / G * (Ωd / Θd) / (1 + A / G * (Ωd / Θd) / Λ) := by
  grind

/-- With no kick the normalised slope at `tB` is `v₁ / (1 + v₁ / Lam)`. -/
private theorem v_tB_zero_eq (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 0)
      ((Protocol.familyReadout W P N1 k 1 0).tB 1) =
      StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
          ((Protocol.readout W P N1 k).tOne 1 +
        ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) /
      (1 + StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tOne 1 +
        ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) / SkeletonReadout.Lam P N1 k 1) := by
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have hδ :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hδlen : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) =
      1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by rw [htbeq]; ring
  have hl0 : (0 : ℝ) ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    refine ⟨le_rfl, ?_⟩; rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC 0 hl0 hbox
  obtain ⟨h, ⟨hwlo, _⟩, _⟩ := Rr.dip_record hc
  have hchi := Rr.dip_chi_window hc (dip_small W hW P hP hComp N1 k)
  have hΘtb :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 < 0 := (hchi _ ⟨hc.le, le_rfl⟩).1
  have hΘd :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 < 0 := h.Θ_init
  have hΩc := h.Ω_cont
  have hΩder := h.Ω_deriv
  have hΘc := h.Θ_cont
  have hΘder := h.Θ_deriv
  rw [hδ] at hΩc hΩder hΘc hΘder
  have hb0 :
      ∀ t ∈ Ioo (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t) 0 = 0 := by
    intro t ht
    obtain ⟨_, _, _, _, hb⟩ :=
      Rr.follow t ⟨le_trans (le_add_of_nonneg_right (by positivity)) ht.1.le, ht.2.le⟩
    have hZ := Stage1SteerMass.Zsteer_eq_dip Rr.prof Rr.Gam_pos'
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0) (t := t)
      (by rw [Rr.t1_eq, Rr.Gam_eq]; exact ht.1.le)
    rw [hb, hZ]
    change (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        -(0 * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th 0).chi1 * _) = 0
    ring
  have hΩconst := Stage1Landing.Omega_const_of_b_zero (Ω := fun t ↦
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t).Omega 0) hΩc hΩder hb0
  have hΘaff :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 +
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) -
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) := by
    have key := ODE.eq_of_hasDerivAt_zero
      (f := fun t ↦
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0) t).Theta 0 -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 *
        (t -
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))))
      (hΘc.sub (by fun_prop)) (fun t ht ↦ by
        have h1 := hΘder t ht
        rw [hΩconst t (Ioo_subset_Icc_self ht)] at h1
        have h2 :=
          ((hasDerivAt_id t).sub_const
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).const_mul
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family
                (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th 0)
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0)
        rw [mul_one] at h2
        exact (h1.sub h2).congr_deriv (sub_self _))
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) ⟨hc.le, le_rfl⟩
    have key' :
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) -
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 -
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 *
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) -
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) := key
    rw [sub_self, mul_zero, sub_zero] at key'
    linarith
  have hv1 := v1_eq_member W P hP N1 hN1 k D hC H hidx0 hidx1 0 hl0
  rw [(family_at_tB W P hP N1 k D hC 0).2.2, Stage1Rows.sigma0_div_eq W P hP N1 hN1 k, hv1,
    Stage1Readout.Lam_one, hΩconst
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ⟨hc.le, le_rfl⟩, hΘaff, hδlen]
  obtain ⟨_, hN, hA⟩ := P0_facts W P N1 k
  rw [hN, hA]
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hΘdne := hΘd.ne
  have hwd : 0 ≤ P.A0 * Real.sin P.sStar / N1 *
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 := by
    rw [hN, hA] at hwlo; exact le_trans (by positivity) hwlo
  have hden : 0 < 1 + P.A0 * Real.sin P.sStar / N1 / (P.sigma0 * Real.sin P.sStar) *
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
        P.Lambda1 := by
    have : 0 ≤ P.A0 * Real.sin P.sStar / N1 / (P.sigma0 * Real.sin P.sStar) *
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) := by
      rw [show P.A0 * Real.sin P.sStar / N1 / (P.sigma0 * Real.sin P.sStar) *
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) =
        (P.A0 * Real.sin P.sStar / N1 *
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
          (P.sigma0 * Real.sin P.sStar) by ring]
      positivity
    have := div_nonneg this hΛ.le
    linarith
  have hΘtb' :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 +
      P.A0 * Real.sin P.sStar / N1 *
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 *
      (1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar)) ≠ 0 := by grind
  exact alg_v_zero _ _ _ _ _ hΓ.ne' hΛ.ne' hΘdne hΘtb' hden.ne'

/-- With no kick the normalised slope at `tB` is positive. -/
private theorem v_tB_zero_pos (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    0 < StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 0)
      ((Protocol.familyReadout W P N1 k 1 0).tB 1) := by
  obtain ⟨hsin, _, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  obtain ⟨_, _, ht1, _⟩ := times0 W P hP N1 k D hC
  have hΩ := Omega_tB_zero_neg W P hP hComp N1 hN1 k D hC hbox
  rw [(family_at_tB W P hP N1 k D hC 0).1] at hΩ
  have hl0 : (0 : ℝ) ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    refine ⟨le_rfl, ?_⟩; rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have hΘ := member_Theta_neg W hW P hP hComp N1 hN1 k D hC 0 hl0 hbox _ ⟨ht1, le_rfl⟩
  rw [(family_at_tB W P hP N1 k D hC 0).2.2]
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hc : 0 < Real.sqrt P.A0 / N P N1 1 := div_pos (rate_pos hP).2.1 hN1pos
  exact mul_pos hc (div_pos_of_neg_of_neg hΩ hΘ)

/-- At the largest kick the normalised slope at `tB` is at most `v₁` minus the kick term. -/
private theorem v_tB_lamMax_le (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Protocol.readout W P N1 k).lamMax P N1 k 1)) t).psi ∈
      Icc (P.sStar - 1) (P.sStar + 1)) :
    StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1
      ((Protocol.readout W P N1 k).lamMax P N1 k 1))
      ((Protocol.familyReadout W P N1 k 1 ((Protocol.readout W P N1 k).lamMax P N1 k 1)).tB 1) ≤
      StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
          ((Protocol.readout W P N1 k).tOne 1 +
        ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) -
        ((Protocol.readout W P N1 k).lamMax P N1 k 1) /
        (Real.sin P.sStar * SkeletonReadout.Lam P N1 k 1) := by
  rw [Stage1Readout.lamMax_one_eq_inputs] at hbox
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have hδ :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hlM : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    refine ⟨?_, le_rfl⟩; rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hlM hbox
  obtain ⟨h, _, _⟩ := Rr.dip_record hc
  have hchi := Rr.dip_chi_window hc (dip_small W hW P hP hComp N1 k)
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
      t).Theta 0 < 0 := by
    rw [hδ]; exact fun t ht ↦ (hchi t ht).1
  have hcend : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
        (P.sigma0 * Real.sin P.sStar)) := by
    rw [htbeq, show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
        P.Lambda1 from inp0_Lam W P N1 k]
    field_simp
    ring
  have hQ := Stage1SteerRecover.SteerRun.dip_intQ_eq_of_end Rr hcend
  have hfin := Stage1Dip.w_final_le h hneg
  rw [hQ] at hfin
  rw [hδ, show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax).lam =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax from rfl,
    show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 from inp0_Lam W P N1 k] at hfin
  have hv1 := v1_eq_member W P hP N1 hN1 k D hC H hidx0 hidx1 _ hlM
  rw [Stage1Readout.lamMax_one_eq_inputs, (family_at_tB W P hP N1 k D hC _).2.2,
    Stage1Rows.sigma0_div_eq W P hP N1 hN1 k, hv1, Stage1Readout.Lam_one]
  obtain ⟨_, hN, hA⟩ := P0_facts W P N1 k
  rw [hN, hA, inp0_lamMax] at hfin ⊢
  have hA0σ : P.A0 = P.sigma0 * P.sigma0 := (Real.mul_self_sqrt (by linarith [hP.one_le_A0])).symm
  have key : P.A0 * Real.sin P.sStar / N1 / (P.sigma0 * Real.sin P.sStar) *
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) =
      (P.A0 * Real.sin P.sStar / N1 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Omega 0 /
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
    ring
  have key2 : P.A0 * Real.sin P.sStar / N1 / (P.sigma0 * Real.sin P.sStar) *
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) -
        P.cLam * P.Lambda1 * Real.sin P.sStar / (Real.sin P.sStar * P.Lambda1) =
      (P.A0 * Real.sin P.sStar / N1 *
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (P.cLam * P.Lambda1 * Real.sin P.sStar))
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 -
        P.A0 * Real.sin P.sStar * (P.cLam * P.Lambda1 * Real.sin P.sStar) *
          (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))) / (P.sigma0 * Real.sin P.sStar) := by
    rw [hA0σ]; field_simp
  rw [key, key2]
  exact div_le_div_of_nonneg_right hfin hΓ.le

/-- Lemma 4.11 for the first stage from its conclusions, the angle window and the stage index
facts. -/
theorem firstKickChoice_of_conclusions (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    StageAnalysis.FirstKickChoice W P N1 k (Protocol.readout W P N1 k) := by
  have H := regularInputs0 W P hP N1 hN1 k
  obtain ⟨hcont, hanti⟩ := Stage1Rows.v_tB_core W hW P hP hComp N1 hN1 k D hC hbox
  obtain ⟨hsin, _, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  obtain ⟨_, hta, _, _⟩ := times0 W P hP N1 k D hC
  have hidx0' :
      ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0 :=
    fun t ht ↦ hidx0 t ⟨hta.trans ht.1, ht.2⟩
  have hlamMax0 : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    rw [inp0_lamMax]; exact (mul_pos (mul_pos hP.cLam_pos hΛ) hsin).le
  have hl0 : (0 : ℝ) ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨le_rfl, hlamMax0⟩
  have hlM : ((Protocol.readout W P N1 k).lamMax P N1 k 1) ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    rw [Stage1Readout.lamMax_one_eq_inputs]; exact ⟨hlamMax0, le_rfl⟩
  have hl1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  obtain ⟨d14, d15, d16, d17, d18, d19, d20, d21, d22, d23⟩ :=
    Stage1Rows.firstStage_landingKick W hW P hP hComp N1 hN1 k D hC (hbox _ hl1) hidx0' hidx1
  obtain ⟨d24, d25, d26, d27⟩ :=
    Stage1Rows.firstStage_landing_logGain W hW P hP hComp N1 hN1 k D hC (hbox _ hl1) hidx0 hidx1
  have hM := at_lamMax W hW P hP hComp N1 hN1 k D hC (hbox _ hlM)
  exact ⟨sign_identity W hW P hP hComp N1 hN1 k D hC hbox,
    Omega_tB_continuousOn W P hP N1 k D hC,
    hcont,
    hanti,
    v_tB_zero_eq W hW P hP hComp N1 hN1 k D hC H hidx0' hidx1 (hbox _ hl0),
    v_tB_zero_pos W hW P hP hComp N1 hN1 k D hC (hbox _ hl0),
    Omega_tB_zero_neg W P hP hComp N1 hN1 k D hC (hbox _ hl0),
    v_tB_lamMax_le W hW P hP hComp N1 hN1 k D hC H hidx0' hidx1 (hbox _ hlM),
    hM.1, hM.2,
    exists_root W hW P hP hComp N1 hN1 k D hC (hbox _ hlM),
    lam_one_mem W P N1 k D hC,
    neg_below_one W P hP N1 k D hC,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27,
    Stage1Rows.firstStage_family_logGain W hW P hP hComp N1 hN1 k D hC hbox⟩

end Stage1RowsL
end StageAux
end Skeleton
end AffineCore
