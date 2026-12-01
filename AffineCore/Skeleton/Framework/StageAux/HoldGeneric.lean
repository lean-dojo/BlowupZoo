/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.PlantBridge

import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
public import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The hold before the next growth

Between the end `tB` of stage `n + 1` and the hit time of stage `n + 2` the landed layer is held:
during the growth of the next stage its tilt and vorticity stay zero and its amplitude constant
(`parent_hold`, `hold_pointwise`), and the control is the feedback of the landed layer
(`psidot_eq_feedback`). `holdAfterLanding_of_parts` assembles the hold step `HoldAfterLanding` of
Lemma S from these facts and the mass bound on `ahat`.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HoldGeneric

open Protocol Protocol.StageSetup

/-- Without default, the hit time lies in `[tin, thor]`. -/
theorem ta_mem {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (hnd : S.NoDefault pr th) : S.ta pr th ∈ Icc S.tin S.thor :=
  ODE.hitTime_mem hnd.1.1

/-- With regular inputs and no default, the growth flow solves the growth field on `[tin, ta]`. -/
theorem virtualGrowth_solvesOn_ta {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.virtualGrowth pr th) :=
  (RunGlue.solvesOn_virtualGrowth H hnd).mono le_rfl (ta_mem hnd).2

/-- With regular inputs and no default, the stage trajectory equals the growth flow on
`[tin, ta]`. -/
private theorem traj_eq_virtualGrowth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    ∀ t ∈ Icc S.tin (S.ta pr th), S.traj pr th t = S.virtualGrowth pr th t := by
  have hx : ODE.SolvesOn (S.fieldAt pr th (S.lam pr th)) (S.U th) S.tin (S.ta pr th)
      (S.virtualGrowth pr th) :=
    (virtualGrowth_solvesOn_ta H hnd).congr_field fun t ht ↦ (agree_growth_of H _ t _ ht.2.le).symm
  exact ODE.flow_eqOn (RunGlue.uniqueSolutions_fieldAt H _ _ _) hx ODE.flow_self

/-- With regular inputs and no default, along the growth flow up to `ta` the flow maps are
invertible and the covectors of the top two layers have nonzero vertical component. -/
private theorem virtualGrowth_nonvanishing {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    (∀ s ∈ Icc S.tin (S.ta pr th), ∀ i : Fin (m + 1),
      Mat2.det ((S.virtualGrowth pr th s).M i) ≠ 0) ∧
    (∀ s ∈ Icc S.tin (S.ta pr th), ∀ i : Fin (m + 1), m + 1 ≤ i.val + 2 →
      Readings.zeta S.P (S.virtualGrowth pr th s) i 1 ≠ 0) := by
  have hmem := (virtualGrowth_solvesOn_ta H hnd).mem
  refine ⟨fun s hs i ↦ ?_, fun s hs i hi ↦ ?_⟩
  · have h := (hmem s hs i).1
    exact (H.thresholds.det.trans_lt h).ne'
  · have h := (hmem s hs i).2.2 hi
    exact (H.thresholds.z2.trans_lt h).ne'

/-- With regular inputs and no default, on `[tin, ta]` the previous layer keeps zero vorticity, a
constant amplitude and a vertical covector. -/
private theorem parent_hold {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) (hm : 1 ≤ m)
    (h1 : Readings.zeta S.P S.x0 ⟨m - 1, by omega⟩ 0 = 0) (hΩ : S.x0.Omega ⟨m - 1, by omega⟩ = 0) :
    ∀ t ∈ Icc S.tin (S.ta pr th),
      Readings.zeta S.P (S.traj pr th t) ⟨m - 1, by omega⟩ 0 = 0 ∧
      (S.traj pr th t).Omega ⟨m - 1, by omega⟩ = 0 ∧
      Readings.Pamp (S.traj pr th t) ⟨m - 1, by omega⟩ = Readings.Pamp S.x0 ⟨m - 1, by omega⟩ ∧
      Readings.ehat S.P (S.traj pr th t) ⟨m - 1, by omega⟩ 0 = 0 := by
  have hx := virtualGrowth_solvesOn_ta H hnd
  obtain ⟨hdet, hζ⟩ := virtualGrowth_nonvanishing H hnd
  have h0 : S.virtualGrowth pr th S.tin = S.x0 := ODE.flow_self
  have hdet' : ∀ s ∈ Icc S.tin (S.ta pr th),
      Mat2.det ((S.virtualGrowth pr th s).M ⟨m - 1, by omega⟩) ≠ 0 :=
    fun s hs ↦ hdet s hs _
  have hζ' : ∀ s ∈ Ioo S.tin (S.ta pr th),
      Readings.zeta S.P (S.virtualGrowth pr th s) ⟨m - 1, by omega⟩ 1 ≠ 0 :=
    fun s hs ↦ hζ s (Ioo_subset_Icc_self hs) _ (by simp; omega)
  have h1' : Readings.zeta S.P (S.virtualGrowth pr th S.tin) ⟨m - 1, by omega⟩ 0 = 0 := by
    rw [h0]; exact h1
  have hΩ' : (S.virtualGrowth pr th S.tin).Omega ⟨m - 1, by omega⟩ = 0 := by rw [h0]; exact hΩ
  intro t ht
  rw [traj_eq_virtualGrowth H hnd t ht]
  refine ⟨GrowthExact.zeta1_prev_eq_zero hx hm hdet' hζ' h1' t ht,
    GrowthExact.Omega_prev_eq_zero hx hm hdet' hζ' h1' hΩ' t ht, ?_,
    GrowthExact.ehat_prev_coord0_eq_zero hx hm hdet' hζ' h1' t ht⟩
  rw [GrowthExact.Pamp_prev_const hx hm hdet' hζ' h1' hΩ' t ht, h0]

/-- Before `ta` the `ψ` component of the field at the selected kick is the feedback of the previous
layer. -/
private theorem psidot_eq_feedback {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) {t : ℝ} (ht : t ≤ S.ta pr th)
    (x : StageState (m + 1)) :
    (S.fieldAt pr th (S.lam pr th) t x).psi = Readings.feedback pr.eta S.P t x m := by
  rw [agree_growth_of H _ t x ht]
  change StageField.growthControl pr S.P t x = _
  unfold StageField.growthControl
  rw [Nat.add_sub_cancel]

/-- On the hold `[tB (n + 1), tA (n + 2)]` the landed layer `n + 1` has zero horizontal covector,
zero vorticity, constant amplitude and `bhat = 0`. -/
theorem hold_pointwise (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)))
    (hnd : NoDefault (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)))
    (h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) (n + 1))
    (hidx : ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      Readout.stageIndex (protocolData W.CS P N1 k) t = n + 1)
    (hland : ((readout W P N1 k).zeta (n + 1) ((readout W P N1 k).tIn (n + 2))) 0 = 0)
    (hΩ : (readout W P N1 k).Omega (n + 1) ((readout W P N1 k).tIn (n + 2)) = 0)
    (hsign : ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      ∀ i : Fin (n + 2), i.val < n →
        0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P
          ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) i) 1) :
    ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      (readout W P N1 k).psidot t = (readout W P N1 k).feedback P N1 k (n + 1) t ∧
      ((readout W P N1 k).zeta (n + 1) t) 0 = 0 ∧ (readout W P N1 k).phi (n + 1) t = 0 ∧
      (readout W P N1 k).Omega (n + 1) t = 0 ∧
      (readout W P N1 k).Pamp (n + 1) t =
        (readout W P N1 k).Pamp (n + 1) ((readout W P N1 k).tB (n + 1)) ∧
      (readout W P N1 k).bhat (n + 1) t = 0 := by
  have htB : (readout W P N1 k).tB (n + 1) = Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by
    rfl
  have htA : (readout W P N1 k).tA (n + 2) = Readout.tA (protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tA_succ W P N1 k (n + 1)
  have htIn : (readout W P N1 k).tIn (n + 2) = Readout.tIn (protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hInA : Readout.tIn (protocolData W.CS P N1 k) (n + 1) ≤
      Readout.tA (protocolData W.CS P N1 k) (n + 1) :=
    (ta_mem hnd).1
  have hmem0 : Readout.tIn (protocolData W.CS P N1 k) (n + 1) ∈
      Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)) := by grind
  have hx0 : (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0 := Protocol.traj_tin _ _ _
  have h1 : Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0 ⟨n, by omega⟩ 0 = 0 := by
    have hz : (readout W P N1 k).zeta (n + 1)
        (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = _ :=
      Bridge.readout_zeta_eq W P N1 k (hidx _ hmem0) ⟨n, by omega⟩
    rw [hx0] at hz
    have h := hland
    rw [htIn, hz] at h
    exact h
  have h2 : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0.Omega ⟨n, by omega⟩ = 0 := by
    have hz : (readout W P N1 k).Omega (n + 1)
        (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = _ :=
      Bridge.readout_Omega_eq W P N1 k (hidx _ hmem0) ⟨n, by omega⟩
    rw [hx0] at hz
    have h := hΩ
    rw [htIn, hz] at h
    exact h
  have hP := parent_hold H hnd (by omega) (h1 := h1) (hΩ := h2)
  intro t ht
  have ht' : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htB, htA] at ht
    exact ht
  have h0t : (protocolData W.CS P N1 k).H0.tin ≤ t := h0.trans ht'.1
  obtain ⟨hz0, hO0, hPa, he0⟩ := hP t ht'
  have hz0' : Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P
      ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) ⟨n, by omega⟩ 0 = 0 := hz0
  have he0' : Readings.ehat (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P
      ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) ⟨n, by omega⟩ 0 = 0 := he0
  obtain ⟨-, -, _, -⟩ := hP _ ⟨le_rfl, hInA⟩
  have hz : (readout W P N1 k).zeta (n + 1) t = _ :=
    Bridge.readout_zeta_eq W P N1 k (hidx t ht) ⟨n, by omega⟩
  have hφ : (readout W P N1 k).phi (n + 1) t = _ :=
    Bridge.readout_phi_eq W P N1 k (hidx t ht) ⟨n, by omega⟩
  have hO : (readout W P N1 k).Omega (n + 1) t = _ :=
    Bridge.readout_Omega_eq W P N1 k (hidx t ht) ⟨n, by omega⟩
  have hPt : (readout W P N1 k).Pamp (n + 1) t = _ :=
    Bridge.readout_Pamp_eq W P N1 k (hidx t ht) ⟨n, by omega⟩
  have hPB : (readout W P N1 k).Pamp (n + 1) ((readout W P N1 k).tB (n + 1)) = _ :=
    Bridge.readout_Pamp_eq W P N1 k (hidx _ (by rw [htB]; exact hmem0)) ⟨n, by omega⟩
  have hψ := Bridge.readout_psidot_eq W P N1 k h0t (hidx t ht)
  have hfb : (readout W P N1 k).feedback P N1 k (n + 1) t =
      Readings.feedback P.eta (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P t
        ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) (n + 1) :=
    (ReadoutDict.readout_feedback_succ W P N1 k (hidx t ht) ⟨n, by omega⟩
      (fun i hi ↦ hsign t ht i (Fin.lt_def.1 hi))).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ, psidot_eq_feedback H ht'.2, hfb]
    rfl
  · rw [hz]; exact hz0
  · rw [hφ, he0', Real.arcsin_zero]
  · rw [hO]; exact hO0
  · rw [hPt, hPB, htB, hx0]; exact hPa
  · unfold SkeletonReadout.bhat
    rw [hz, hz0', mul_zero]

/-- The hold step `HoldAfterLanding` at stage `m` from the hold facts and the bound
`∫ |ahat| ≤ (1 + kHoldMass εs) sin s_m`. -/
theorem holdAfterLanding_of_parts (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (hpt : ∀ t ∈ Icc (S.tB m) (S.tA (m + 1)),
      S.psidot t = S.feedback P N1 k m t ∧ (S.zeta m t) 0 = 0 ∧ S.phi m t = 0 ∧ S.Omega m t = 0 ∧
        S.Pamp m t = S.Pamp m (S.tB m) ∧ S.bhat m t = 0)
    (hint : IntervalIntegrable (fun t ↦ |S.ahat P N1 k m t|) volume (S.tB m) (S.tA (m + 1)))
    (hmass : (∫ t in (S.tB m)..(S.tA (m + 1)), |S.ahat P N1 k m t|) ≤
      (1 + L.kHoldMass * εs) * Real.sin (S.sTilt P N1 k m)) :
    StageAnalysis.HoldAfterLanding L P εs N1 k S m :=
  ⟨hpt, hint, hmass⟩

/-- With regular inputs and no default, every covector along the growth flow is nonzero. -/
private theorem virtualGrowth_zeta_ne_zero {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    ∀ s ∈ Icc S.tin (S.ta pr th), ∀ i : Fin (m + 1),
      Readings.zeta S.P (S.virtualGrowth pr th s) i ≠ 0 := by
  intro s hs i
  have h := ((virtualGrowth_solvesOn_ta H hnd).mem s hs i).2.1
  exact norm_pos_iff.1 (H.thresholds.len.trans_lt h)

/-- `|ahat|` of the landed layer is interval integrable over the hold. -/
theorem ahat_intervalIntegrable (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)))
    (hnd : NoDefault (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)))
    (h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) (n + 1))
    (hidx : ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      Readout.stageIndex (protocolData W.CS P N1 k) t = n + 1)
    (hσ : 0 < (readout W P N1 k).sigma n) :
    ContinuousOn (fun t ↦ (readout W P N1 k).ahat P N1 k (n + 1) t)
        (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) ∧
      IntervalIntegrable (fun t ↦ |(readout W P N1 k).ahat P N1 k (n + 1) t|) volume
        ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)) := by
  have htB : (readout W P N1 k).tB (n + 1) = Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by
    rfl
  have htA : (readout W P N1 k).tA (n + 2) = Readout.tA (protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tA_succ W P N1 k (n + 1)
  have hle : (readout W P N1 k).tB (n + 1) ≤ (readout W P N1 k).tA (n + 2) := by
    rw [htB, htA]; exact (ta_mem hnd).1
  have hx := virtualGrowth_solvesOn_ta H hnd
  obtain ⟨hdet, -⟩ := virtualGrowth_nonvanishing H hnd
  have hζne := virtualGrowth_zeta_ne_zero H hnd
  have hI : Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)) =
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := by rfl
  have htr : ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t =
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).virtualGrowth
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t := by
    intro t ht
    rw [hI] at ht
    exact traj_eq_virtualGrowth H hnd t ht
  have hpsi : ContinuousOn (readout W P N1 k).psi
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    refine (hI ▸ Along.continuousOn_psi hx).congr fun t ht ↦ ?_
    rw [Bridge.readout_psi_eq W P N1 k (h0.trans (htB.ge.trans ht.1)) (hidx t ht), htr t ht]
  have hphi : ∀ j : Fin (n + 2), ContinuousOn (fun t ↦ (readout W P N1 k).phi (j.val + 1) t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    intro j
    refine (hI ▸ Along.continuousOn_tilt hx j (fun s hs ↦ hζne s hs j)).congr fun t ht ↦ ?_
    rw [Bridge.readout_phi_eq W P N1 k (hidx t ht) j, htr t ht]
    rfl
  have htilt : ∀ i : ℕ, i ≤ n + 1 → ContinuousOn (fun t ↦ (readout W P N1 k).tilt i t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0i | hpos
    · subst h0i
      refine hpsi.neg.congr fun t _ ↦ ?_
      exact Bridge.tilt_zero _ t
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      refine (hphi ⟨i', by omega⟩).congr fun t _ ↦ ?_
      exact Bridge.tilt_succ _ i' t
  have hnormζ : ∀ j : Fin (n + 2), ContinuousOn (fun t ↦ ‖(readout W P N1 k).zeta (j.val + 1) t‖)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    intro j
    refine (hI ▸ Along.continuousOn_norm_zeta hx j (fun s hs ↦ hdet s hs j)).congr fun t ht ↦ ?_
    show ‖(readout W P N1 k).zeta (j.val + 1) t‖ = _
    rw [Bridge.readout_zeta_eq W P N1 k (hidx t ht) j, htr t ht]
    rfl
  have hAamp : ∀ j : Fin (n + 2), ContinuousOn (fun t ↦ (readout W P N1 k).Aamp P N1 (j.val + 1) t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    intro j
    have hc : ContinuousOn (fun s ↦
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).virtualGrowth
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th s) j) _ :=
      (continuousOn_const.mul (Along.continuousOn_norm_zeta hx j (fun s hs ↦ hdet s hs j))).mul
        (Along.continuousOn_Pamp hx j)
    refine (hI ▸ hc).congr fun t ht ↦ ?_
    rw [Bridge.readout_Aamp_eq_Aamp W P N1 k (hidx t ht) j, htr t ht]
    rfl
  have hramp : ∀ i : ℕ, ContinuousOn (fun t ↦ (readout W P N1 k).ramp P N1 k i t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0i | hpos
    · subst h0i
      refine (continuousOn_const (c := (1 : ℝ))).congr fun t _ ↦ ?_
      exact ReadoutDict.readout_ramp_zero _ P N1 k t
    · have hc : Continuous fun t : ℝ ↦
          P.eta ((readout W P N1 k).Gam P N1 k i * (t - (readout W P N1 k).tIn i)) :=
        H.profiles.eta_smooth.continuous.comp (by fun_prop)
      refine hc.continuousOn.congr fun t _ ↦ ?_
      show (readout W P N1 k).ramp P N1 k i t = _
      unfold SkeletonReadout.ramp
      rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hpos)]
  have hcalG : ContinuousOn (fun t ↦ (readout W P N1 k).calG P N1 k (n + 1) t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) := by
    unfold SkeletonReadout.calG SkeletonReadout.thetaPair
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine ((hramp i).mul ?_).mul
        (Real.continuous_sin.comp_continuousOn ((htilt (n + 1) le_rfl).sub (htilt i (by omega))))
    rcases Nat.eq_zero_or_pos i with h0i | hpos
    · subst h0i
      refine (continuousOn_const (c := P.A0)).congr fun t _ ↦ ?_
      change (readout W P N1 k).Aamp P N1 0 t = P.A0
      unfold SkeletonReadout.Aamp
      rw [ite_eq_left rfl]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hAamp ⟨i', by omega⟩
  have hden : ContinuousOn (fun t ↦
      ‖(readout W P N1 k).zeta (n + 1) t‖ * (readout W P N1 k).sigma n)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) :=
    (hnormζ ⟨n, by omega⟩).mul continuousOn_const
  have hden_ne : ∀ t ∈ Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2)),
      ‖(readout W P N1 k).zeta (n + 1) t‖ * (readout W P N1 k).sigma n ≠ 0 := by
    intro t ht
    have hz : (readout W P N1 k).zeta (n + 1) t = _ :=
      Bridge.readout_zeta_eq W P N1 k (hidx t ht) ⟨n, by omega⟩
    rw [hz, htr t ht]
    exact mul_ne_zero (norm_ne_zero_iff.2 (hζne t (by rw [hI] at ht; exact ht) _)) hσ.ne'
  have hahat : ContinuousOn (fun t ↦ (readout W P N1 k).ahat P N1 k (n + 1) t)
      (Icc ((readout W P N1 k).tB (n + 1)) ((readout W P N1 k).tA (n + 2))) :=
    hcalG.div hden hden_ne
  refine ⟨hahat, ?_⟩
  have habs := hahat.norm
  rw [← uIcc_of_le hle] at habs
  exact habs.intervalIntegrable

/-- If the stage times are ordered and chained, the first planting time precedes every later one. -/
theorem tIn_one_le_of_times {S : SkeletonReadout} {m : ℕ}
    (htimes : ∀ n, 1 ≤ n → n < m → S.tIn n < S.tA n ∧ S.tA n < S.tOne n ∧ S.tOne n < S.tB n ∧
      S.tB n = S.tIn (n + 1)) :
    ∀ j : ℕ, j + 1 ≤ m → S.tIn 1 ≤ S.tIn (j + 1) := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4⟩ := htimes (j + 1) (by omega) (by omega)
    have := ih (by omega)
    rw [← h4]
    linarith

end HoldGeneric
end StageAux
end Skeleton
end AffineCore
