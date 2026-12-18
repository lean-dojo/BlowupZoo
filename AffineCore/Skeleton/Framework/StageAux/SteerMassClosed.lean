/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefWindow

public import AffineCore.Skeleton.Framework.StageAux.SteerMassRow
public import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.GenDict
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.FamilyDict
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
import Mathlib.Topology.Sheaves.Init

/-!
# The steer masses in the closed standing

`steerMasses_of_standing` proves the steer masses `StageAnalysis.SteerMasses` of stage `n + 1` in
the closed standing. For each kick in `[0, lamMax]` it takes the hypotheses of Lemma 4.14 up to
`tB`, the model hypotheses of the read-off model and the model bounds on `∫ |ksteer|` and `∫ |W|`,
builds the blend bounds from the letters, and applies `SteerMassRow.steerMasses_member`. The lemmas
before it are the chart identity `ζ_0 = ‖ζ‖ sin φ` and the split of `calG` into the previous layer
and the old ones.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerMassClosed

open BoussinesqBlowup SkeletonReadout AffineCore.StageAnalysis SteerMassRow

/-- `v 0 = ‖v‖ sin(arcsin(unitVec v)_0)` for a plane vector `v`. -/
private theorem coord_zero_eq_norm_mul_sin (v : R2) :
    v 0 = ‖v‖ * Real.sin (Real.arcsin (Mat2.unitVec v 0)) := by
  rw [ReadoutDict.unitVec_apply]
  by_cases hv : ‖v‖ = 0
  · have h0 : v = 0 := norm_eq_zero.1 hv
    simp [h0]
  · have habs : |v 0| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v 0
      rwa [Real.norm_eq_abs] at this
    have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    obtain ⟨h1, h2⟩ := abs_le.1 habs
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hpos]; linarith) (by rw [div_le_iff₀ hpos]; linarith)]
    field_simp

/-- On the stage window, the horizontal component of the top covector of a family readout is
`‖ζ‖ sin φ`. -/
private theorem family_chart (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (lam : ℝ) {t : ℝ} (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :
    ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t) 0 =
      ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ *
        Real.sin ((Protocol.familyReadout W P N1 k (n + 1) lam).phi (n + 1) t) := by
  have hz := Bridge.familyReadout_zeta_eq W P N1 k lam hw (Fin.last n)
  have hφ := Bridge.familyReadout_phi_eq W P N1 k lam hw (Fin.last n)
  simp only [Fin.val_last] at hz hφ
  rw [hz, hφ]
  exact coord_zero_eq_norm_mul_sin _

/-- With the ramps of the older layers at `1`,
`calG = Aamp_{m-1} sin ϑ_m + Σ_{i < m-1} Aamp_i sin(thetaPair i m)`. -/
private theorem calG_split_of_ramps {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {t : ℝ} (hm : 1 ≤ m) (hramp : ∀ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t = 1) :
    S.calG P N1 k m t = S.Aamp P N1 (m - 1) t * Real.sin (S.vartheta m t) +
      ∑ i ∈ Finset.range (m - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t) := by
  have hr : ∀ i, i < m → S.ramp P N1 k i t = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; exact ReadoutDict.readout_ramp_zero S P N1 k t
    · exact hramp i (Finset.mem_Ico.2 ⟨hpos, hi⟩)
  unfold SkeletonReadout.calG
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  have e1 : ∑ i ∈ Finset.range m',
      S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i (m' + 1) t) =
      ∑ i ∈ Finset.range m', S.Aamp P N1 i t * Real.sin (S.thetaPair i (m' + 1) t) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hr i ((Finset.mem_range.1 hi).trans (Nat.lt_succ_self _)), one_mul]
  have e2 : S.ramp P N1 k m' t * S.Aamp P N1 m' t * Real.sin (S.thetaPair m' (m' + 1) t) =
      S.Aamp P N1 m' t * Real.sin (S.vartheta (m' + 1) t) := by
    rw [hr m' (Nat.lt_succ_self _), one_mul]
    change S.Aamp P N1 m' t * Real.sin (S.tilt (m' + 1) t - S.tilt m' t) =
      S.Aamp P N1 m' t * Real.sin (S.tilt (m' + 1) t - S.tilt (m' + 1 - 1) t)
    rw [Nat.add_sub_cancel]
  rw [e1, e2, add_comm]

/-- The blend of stage `n + 1` of the family readout lasts `1/Γ`: `tOne - tA = 1/Γ`. -/
private theorem family_tOne_sub_tA (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (lam : ℝ) :
    (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) -
      (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      1 / (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) := by
  have hT := Protocol.familyReadout_times W P N1 k (n + 1) lam
  have htA : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) := by rw [hT.2.2.1]
  have htOne : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) := by rw [hT.2.2.2.1]
  have hσR : (Protocol.familyReadout W P N1 k (n + 1) lam).sigma =
      (Protocol.readout W P N1 k).sigma := hT.2.2.2.2.2.2
  have hGamRS : (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) =
      (Protocol.readout W P N1 k).Gam P N1 k (n + 1) := by
    unfold SkeletonReadout.Gam; rw [hσR]
  rw [htOne, htA, hGamRS, Bridge.readout_tOne_succ, Bridge.readout_tA_succ,
      ReadoutDict.readout_Gam_succ,
    (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.1,
      (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.1]
  change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
    1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam
  rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp =
      Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n from rfl,
    ReadoutDict.inputs_blendLen]
  ring

/-- On the window `[tA, tB]` of stage `n + 1`, the top coefficient of the family readout is
`calG / (N ‖ζ‖)`, and its rescaled form `ahat` is continuous there. -/
private theorem acoef_window {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} {lam : ℝ} (hP : P.Admissible)
    (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam ((Protocol.readout W P N1 k).tB (n + 1)))
    (hRin :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤ t ∧
      t ≤ (Protocol.readout W P N1 k).tB (n + 1)) :
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t =
        (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t /
        (N P N1 (n + 1) * ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖)) ∧
    ContinuousOn (fun t ↦
      (Protocol.familyReadout W P N1 k (n + 1) lam).ahat P N1 k (n + 1) t)
      (Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) := by
  have hT := Protocol.familyReadout_times W P N1 k (n + 1) lam
  have htA : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) := by rw [hT.2.2.1]
  have htB : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      (Protocol.readout W P N1 k).tB (n + 1) := by rw [hT.2.2.2.2.1]
  have hN : N P N1 (n + 1) ≠ 0 := hF.N_ne (n + 1) (by omega)
  have htIn : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := hF.tIn_eq
  have hpr := Stage1SteerMass.ProfileFacts.of_admissible hP
  have hthN : (Protocol.protocolData W.CS P N1 k).th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hth3 : 0 ≤ (Protocol.protocolData W.CS P N1 k).th.detLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.lenLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.z2Lo := ⟨hthN.det, hthN.len, hthN.z2⟩
  have hNlay : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.Nlay
      (Fin.last n) = N P N1 (n + 1) := by
    rw [← (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.2.2.2]
    have := Bridge.stageOut_P_Nlay_eq W P N1 k n 0 (by omega)
    simp only [Nat.add_zero] at this
    exact this
  have hwinR :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
    intro t ht
    obtain ⟨h1, h2⟩ := hRin t ht
    exact ⟨by rw [← htIn]; exact h1, by rw [← Bridge.readout_tB_succ]; exact h2⟩
  have hsolI :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hwinR t ht
    exact ⟨by rw [← (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).1]; exact h1,
        by rw [← (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.1]; exact h2⟩
  have hacoefR :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t =
        Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam t)
          (Fin.last n) ∧
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t =
        (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t /
        (N P N1 (n + 1) * ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖) := by
    intro t ht
    have hw := hwinR t ht
    have hch : ∀ j : ℕ, 1 ≤ j → j ≤ n →
        0 < ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta j t) 1 :=
      hF.chart t ⟨hw.1, by rw [← htB]; exact ht.2⟩
    have hchart : ∀ i' : Fin (n + 1), i'.val + 1 < (Fin.last n).val + 1 →
        0 < (Protocol.familyReadout W P N1 k (n + 1) lam).zeta (i'.val + 1) t 1 :=
      fun i' hi' ↦ hch _ (by omega) (by simp [Fin.val_last] at hi'; omega)
    have h1 := ReadoutAlong.familyReadout_acoef_eq W P N1 k lam hw (Fin.last n) hchart
    simp only [Fin.val_last] at h1
    have hnd := SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth3 (Fin.last n)
        (hsolI t ht) hw
    simp only [Fin.val_last] at hnd
    exact ⟨h1, SteerAcoefWindow.familyReadout_acoef_eq_calG W P N1 k lam hw (hnd.2.2 (by omega))⟩
  have hacoef :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t =
        (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t /
        (N P N1 (n + 1) * ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖) :=
    fun t ht ↦ (hacoefR t (by rwa [htA, htB])).2
  have hacont : ContinuousOn (fun t ↦
      (Protocol.familyReadout W P N1 k (n + 1) lam).ahat P N1 k (n + 1) t)
      (Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) := by
    have hcontA : ContinuousOn (fun t ↦
        Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam t)
          (Fin.last n))
        (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) := by
      refine Along.continuousOn_acoef hF.sol hpr.eta_cont (Fin.last n) ?_ ?_
          (by rw [hNlay]; exact hN)
      · intro j _ t ht
        have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
            t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
          rw [(Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).1,
              (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.1]; exact ht
        have := (SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth3 j ht hw).1
        rwa [Bridge.familyReadout_M_eq W P N1 k lam hw j] at this
      · intro t ht
        have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
            t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
          rw [(Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).1,
              (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.1]; exact ht
        have :=
          (SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol
              hth3 (Fin.last n) ht hw).2.1
        have hz := Bridge.familyReadout_zeta_eq W P N1 k lam hw (Fin.last n)
        simp only [Fin.val_last] at this hz
        rwa [hz, (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.2.2.2] at this
    rw [← htA, ← htB]
    have hsub : Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1))
        ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1)) ⊆
        Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
      fun t ht ↦ hsolI t ht
    have hc2 : ContinuousOn (fun t ↦
        (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t * N P N1 (n + 1) /
        (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1))
        (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1))
          ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))) :=
      (((hcontA.mono hsub).congr (fun t ht ↦ (hacoefR t ht).1)).mul continuousOn_const).div_const _
    refine hc2.congr (fun t ht ↦ ?_)
    obtain ⟨-, hac⟩ := hacoefR t ht
    have hnd := SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth3 (Fin.last n)
        (hsolI t ht) (hwinR t ht)
    simp only [Fin.val_last] at hnd
    have hζ : ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ ≠ 0 :=
      norm_ne_zero_iff.2 hnd.2.1
    change (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t /
        (‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ *
          (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1)) =
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t * N P N1 (n + 1) /
        (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1)
    rw [hac]
    field_simp
  exact ⟨hacoef, hacont⟩

/-- In the closed standing, on the blend `[tA, tOne]` of stage `n + 1` the exponential of the
family readout rate `rho` stays in `[1 - (2 kGrowthDrift + kBlendDrift) εs, 23/12]`. -/
private theorem blend_exp_window
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k n) {K : ℝ}
    (ml : MassLinks L εs K) {lam : ℝ}
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)))
    (hhyp : StageAnalysis.SteerReductionHyp W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
      ((Protocol.readout W P N1 k).tB (n + 1))) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tOne (n + 1)),
      1 - (2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤
        Real.exp ((Protocol.familyReadout W P N1 k (n + 1) lam).rho (n + 1) t) ∧
        Real.exp ((Protocol.familyReadout W P N1 k (n + 1) lam).rho (n + 1) t) ≤ 23 / 12 := by
  have htInA : (Protocol.readout W P N1 k).tIn (n + 1) ≤
      (Protocol.readout W P N1 k).tA (n + 1) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ];
        exact (GenDict.times_order_of_standing s).1
  obtain ⟨Hreg, -⟩ := GenDict.genDictSlot_of _ _ _ _ _ _ _ _ s
  have hF := SteerClosedFacts.facts_of_hyp s.hW s.hP s.hsmall s.hschedF s.noDefault hhyp
  obtain ⟨-, h2m, hHyp, hB, hBJ, -⟩ := hhyp
  have hT := Protocol.familyReadout_times W P N1 k (n + 1) lam
  have htA : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) := by rw [hT.2.2.1]
  have htOne : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) := by rw [hT.2.2.2.1]
  have htB : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      (Protocol.readout W P N1 k).tB (n + 1) := by rw [hT.2.2.2.2.1]
  have hσR : (Protocol.familyReadout W P N1 k (n + 1) lam).sigma =
      (Protocol.readout W P N1 k).sigma := hT.2.2.2.2.2.2
  have hsTilt : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) =
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) := by
    unfold SkeletonReadout.sTilt; rw [hσR]
  have hn1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hGboxRow : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)), ∀ t' : ℝ,
      StageAnalysis.GrowthBox W L P ε εs N1 k
          (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' :=
    fun lam hlam t' ↦ (s.stepG lam hlam t').2
  have hBdriftRow : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)), ∀ t' : ℝ,
      StageAnalysis.BlendDrift W L P ε εs N1 k
          (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' :=
    fun lam hlam t' ↦ (s.stepB lam hlam t').2.1
  have hcontrol :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tA (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).psidot t =
        (Protocol.familyReadout W P N1 k (n + 1) lam).feedback P N1 k (n + 1 - 1) t := by
    intro t ht
    rw [hn1]
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at ht
    have hB' : StageAnalysis.BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) := by
      rw [← Bridge.readout_tB_succ]; exact hB
    exact FamilyDict.fam_growth_control_of_bootB W P ε N1 k lam s.hn Hreg le_rfl hB'
      ⟨ht.1,
        ht.2.trans ((GenDict.times_order_of_standing s).2.1.trans
          (GenDict.times_order_of_standing s).2.2)⟩ ht.2
  have hσ : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) := by
    rw [hn1]; exact hF.sigma_pos
  have hΓ0 := hF.Gam_pos
  have htOneR : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n := hF.tOne_eq
  have htBR : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := hF.tB_eq
  have ht1b : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) := by
    rw [htOneR, htBR]; exact hF.tOne_le.trans hF.le_tB
  have hlen := family_tOne_sub_tA W P N1 k n lam
  have htAle : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) := by
    have : 0 < 1 / (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) := by positivity
    linarith
  have hclos := s.clos lam hlam
  have hs0' : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) := hF.sTilt_pos
  have hbootB : ∀ t', t' ≤ (Protocol.readout W P N1 k).tB (n + 1) →
      StageAnalysis.BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' :=
    fun t' ht' ↦
    ⟨fun t ht ↦ hB.1 t ⟨ht.1, ht.2.trans ht'⟩, fun t ht ↦ hB.2 t ⟨ht.1, ht.2.trans ht'⟩⟩
  have htInR : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) := by
    rw [show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
        (Protocol.readout W P N1 k).tIn from hT.2.1, htA]; exact htInA
  have hbootBJ : ∀ t', (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤ t' →
      t' ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) →
      StageAnalysis.BootBJ W (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
    intro t' h1 h2
    obtain ⟨-, hle, hlen⟩ := hBJ
    refine ⟨h1, by rw [htB] at h2; exact h2, ?_⟩
    rw [← htB] at hle hlen
    linarith
  have hscale : L.kBlendPrev * εs ≤ StageAnalysis.blendScale W := s.hsmall.blend_strict.le
  have hprevB :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tOne (n + 1)),
      |(Protocol.familyReadout W P N1 k (n + 1) lam).phi (n + 1 - 1) t| ≤
          StageAnalysis.blendScale W * (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k
              (n + 1) ∧
      |(Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1 - 1) t| ≤
          StageAnalysis.blendScale W * (Protocol.familyReadout W P N1 k (n + 1) lam).sigma
          (n + 1 - 1) := by
    intro t ht
    have htS : t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1))
        ((Protocol.readout W P N1 k).tOne (n + 1)) := by rwa [htA, htOne] at ht
    obtain ⟨hφ, hΩ, -⟩ := hclos.2.1 t htS
    rw [← hsTilt] at hφ; rw [← hσR] at hΩ
    exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hscale hs0'.le),
      hΩ.trans (mul_le_mul_of_nonneg_right hscale hσ.le)⟩
  have hblend :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1)) ((Protocol.readout W P N1 k).tOne (n + 1)),
      1 - (2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤
        Real.exp ((Protocol.familyReadout W P N1 k (n + 1) lam).rho (n + 1) t) ∧
        Real.exp ((Protocol.familyReadout W P N1 k (n + 1) lam).rho (n + 1) t) ≤ 23 / 12 := by
    intro t htS
    have ht : t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1))
        ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) := by
      rwa [← htA, ← htOne] at htS
    have hGb :=
      ((hGboxRow lam hlam ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1))) h2m
          (hbootBJ _ htInR (htAle.trans ht1b)) hHyp
      (hbootB _ (by rw [htA, ← htB]; exact htAle.trans ht1b))
      (fun t ht ↦
        hcontrol t
        (by rwa [show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
             (Protocol.readout W P N1 k).tIn from hT.2.1, htA] at ht))).1
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ⟨htInR, le_rfl⟩
    have hBd := (hBdriftRow lam hlam ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)))
        h2m (hbootBJ _ (htInR.trans htAle) ht1b) hHyp
      (hbootB _ (by rw [htOne]; exact (by rw [← htOne, ← htB]; exact ht1b))) htAle
        le_rfl hprevB t ht
    have hlo := hGb.2.2.2.2.2.2.2.1
    have hhi := hGb.2.2.2.2.2.2.2.2.1
    have hsm : 2 * (L.kGrowthDrift * εs) + L.kBlendDrift * εs ≤ 1 / 2 := by
      have := ml.small_drift; linarith
    have h := exp_window_of_boxes hlo hhi hBd.1
      (mul_nonneg s.hL.kBlendDrift_pos.le ml.εs_nonneg) hsm
    refine ⟨?_, h.2⟩
    have : 1 - (2 * L.kGrowthDrift + L.kBlendDrift) * εs =
        1 - (2 * (L.kGrowthDrift * εs) + L.kBlendDrift * εs) := by ring
    rw [this]; exact h.1
  exact hblend

/-- In the closed standing, the letters give the blend bounds of stage `n + 1` of the family
readout. -/
private theorem blendBounds_of_closed
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenClosedStanding W L P ε εs N1 k n) {K : ℝ}
    (ml : MassLinks L εs K) {lam : ℝ}
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)))
    (hhyp : StageAnalysis.SteerReductionHyp W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
      ((Protocol.readout W P N1 k).tB (n + 1))) :
    BlendBounds P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      (2 * L.kEpsA + 9 * (2 * L.kGrowthDrift + L.kBlendDrift) + 3 * L.kOldGrad)
        (2 * L.kBlendPrev) εs := by
  have hblend := blend_exp_window s ml hlam hhyp
  have htInA : (Protocol.readout W P N1 k).tIn (n + 1) ≤
      (Protocol.readout W P N1 k).tA (n + 1) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ];
        exact (GenDict.times_order_of_standing s).1
  have hF := SteerClosedFacts.facts_of_hyp s.hW s.hP s.hsmall s.hschedF s.noDefault hhyp
  obtain ⟨-, h2m, hHyp, hB, hBJ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwin⟩ := hhyp
  have hT := Protocol.familyReadout_times W P N1 k (n + 1) lam
  have htA : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) := by rw [hT.2.2.1]
  have htOne : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) := by rw [hT.2.2.2.1]
  have htB : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      (Protocol.readout W P N1 k).tB (n + 1) := by rw [hT.2.2.2.2.1]
  have hσR : (Protocol.familyReadout W P N1 k (n + 1) lam).sigma =
      (Protocol.readout W P N1 k).sigma := hT.2.2.2.2.2.2
  have hsTilt : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) =
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) := by
    unfold SkeletonReadout.sTilt; rw [hσR]
  have hn1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hσ : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) := by
    rw [hn1]; exact hF.sigma_pos
  have hsin := hF.sinTilt_pos
  have hΓ0 := hF.Gam_pos
  have htIn : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := hF.tIn_eq
  have htOneR : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n := hF.tOne_eq
  have htBR : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := hF.tB_eq
  have ht1b : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) := by
    rw [htOneR, htBR]; exact hF.tOne_le.trans hF.le_tB
  have hlen := family_tOne_sub_tA W P N1 k n lam
  have htAle : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) := by
    have : 0 < 1 / (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) := by positivity
    linarith
  have hRin :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤ t ∧
      t ≤ (Protocol.readout W P N1 k).tB (n + 1) := by
    intro t ht
    refine ⟨?_, by rw [← htB]; exact ht.2⟩
    rw [show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
        (Protocol.readout W P N1 k).tIn from hT.2.1]; rw [htA] at ht; exact htInA.trans ht.1
  have hwin' :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      0 ≤ kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t ∧
      kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t ≤
      sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) ∧
        |epsA P N1 (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t| ≤ L.kEpsA * εs := by
    intro t ht
    have h := hwin t (hRin t ht)
    refine ⟨?_, h.2.1, h.2.2⟩
    have hk : L.kKappa * εs ≤ 1 / 2 := s.hsmall.halfKappa
    have : 0 ≤ (1 - L.kKappa * εs) * sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
        (n + 1) := mul_nonneg (by linarith) hsin.le
    exact this.trans h.1
  have hpr := Stage1SteerMass.ProfileFacts.of_admissible s.hP
  have h413b := (s.oldStrain lam hlam ((Protocol.readout W P N1 k).tB (n + 1))).2.1 h2m hBJ hHyp hB
  have hold :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      |(Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t -
          (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 (n + 1 - 1) t *
          Real.sin ((Protocol.familyReadout W P N1 k (n + 1) lam).vartheta (n + 1) t)| ≤
        L.kOldGrad * εs * (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) ^ 2 *
          (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hRin t ht
    have hcl := (h413b t ⟨h1, h2⟩).2.2.2.2.2.2.1
    have hramp := SteerSystemBridge.ramp_eq_one_of_hypH hHyp.1 hpr.eta_one h1
    rw [calG_split_of_ramps (by omega) hramp, add_sub_cancel_left]
    exact hcl
  have hacont := (acoef_window s.hP hF hRin).2
  have hclos := s.clos lam hlam
  have hs0' : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) := hF.sTilt_pos
  have hkA0 : 0 ≤ L.kEpsA * εs := mul_nonneg ml.kEpsA_nonneg ml.εs_nonneg
  have hkρ0 : 0 ≤ (2 * L.kGrowthDrift + L.kBlendDrift) * εs :=
    mul_nonneg ml.kDrift_nonneg ml.εs_nonneg
  have hkO0 : 0 ≤ L.kOldGrad * εs := mul_nonneg ml.kOldGrad_nonneg ml.εs_nonneg
  have hkB0 : 0 ≤ L.kBlendPrev * εs := mul_nonneg ml.kBlendPrev_nonneg ml.εs_nonneg
  have hs0 : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) := hF.sTilt_pos
  have hs12 : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) ≤
      1 / 2 := hF.sTilt_le
  have hnne : n ≠ 0 := by have := s.hn; omega
  have hBB : BlendBounds P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      (2 * L.kEpsA + 9 * (2 * L.kGrowthDrift + L.kBlendDrift) + 3 * L.kOldGrad)
        (2 * L.kBlendPrev) εs := by
    refine blendBounds_of_letters P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      (fun t ↦ (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t -
        (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 (n + 1 - 1) t *
        Real.sin ((Protocol.familyReadout W P N1 k (n + 1) lam).vartheta (n + 1) t))
      htAle hlen hσ hs0 hs12 hkA0 ml.small_epsA hkρ0 ml.small_drift hkO0 hkB0 ?_ ?_ ?_
    · intro t ht
      have htS : t ∈ Icc ((Protocol.readout W P N1 k).tA (n + 1))
          ((Protocol.readout W P N1 k).tOne (n + 1)) := by rwa [htA, htOne] at ht
      have htW : t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1))
          ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1)) := ⟨ht.1, ht.2.trans ht1b⟩
      obtain ⟨hκ0, hκle, hεA⟩ := hwin' t htW
      obtain ⟨h1w, h2w⟩ := hRin t htW
      have hchart := family_chart W P N1 k lam (n := n)
          (t := t) ⟨by rw [← htIn]; exact h1w, by rw [← Bridge.readout_tB_succ]; exact h2w⟩
      have holdt := hold t htW
      have hχ0 : 0 < ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ := by
        have h1 : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤ t := by
          rw [show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
              (Protocol.readout W P N1 k).tIn from hT.2.1]; rw [htA] at ht; exact htInA.trans ht.1
        have h2 : t ≤ (Protocol.readout W P N1 k).tB (n + 1) := by rw [← htB]; exact htW.2
        have : (1 : ℝ) / 2 ≤ ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ :=
          (hB.1 t ⟨h1, h2⟩).2.2.2.2.2.2.2.1
        linarith
      have hχw := hblend t htS
      unfold SkeletonReadout.rho at hχw
      rw [Real.exp_log hχ0] at hχw
      obtain ⟨hχlo', hχhi'⟩ := hχw
      have hεA' := abs_le.1 hεA
      have hA : (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 (n + 1 - 1) t ≤
          (1 + L.kEpsA * εs) * (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) ^ 2 ∧
          0 ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 (n + 1 - 1) t := by
        unfold epsA at hεA'
        have hσ2 : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) ^ 2 := by
          positivity
        constructor
        · have := hεA'.2
          rw [sub_le_iff_le_add, div_le_iff₀ hσ2] at this; linarith
        · have := hεA'.1
          have h2 : 1 - L.kEpsA * εs ≤
              (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 (n + 1 - 1) t /
              (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) ^ 2 := by linarith
          rw [le_div_iff₀ hσ2] at h2
          have : 0 ≤ (1 - L.kEpsA * εs) * (Protocol.familyReadout W P N1 k (n + 1) lam).sigma
              (n + 1 - 1) ^ 2 :=
            mul_nonneg (by linarith [ml.small_epsA]) hσ2.le
          linarith
      refine ⟨by ring, ?_, ?_, hA.2, hA.1, hκ0, hκle, hχlo', hχhi', hchart, ?_, ?_⟩
      · exact holdt
      · unfold kappa SkeletonReadout.rho
        rw [Real.exp_log hχ0]; field_simp
      · unfold SkeletonReadout.vartheta SkeletonReadout.tilt
        rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by rw [hn1]; exact hnne)]; ring
      · have := (hclos.2.1 t htS).1
        rwa [hsTilt]
    · rw [← htA, ← htB] at hacont; exact hacont.mono (Icc_subset_Icc le_rfl ht1b)
    · have h := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hF.sol (Fin.last n)).1
      simp only [Fin.val_last] at h
      refine ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp_continuousOn h).mono ?_
      rw [← htIn, ← htBR, show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
          (Protocol.readout W P N1 k).tIn from hT.2.1]
      exact Icc_subset_Icc (by rw [htA]; exact htInA) ht1b
  exact hBB

/-- The steer masses of stage `n + 1` in the closed standing, given for every kick the model
hypotheses of the read-off model with its end at `tB` and `chiOne > 0`, the hypotheses of Lemma 4.14
up to `tB`, the mass links, and the model row bounding `∫ |ksteer|` by `1 + K δ` and `∫ |W|` by
`1/2 + K δ` for every model at size `δ ≤ δ₀`, with the model size of the letters below `δ₀`. -/
theorem steerMasses_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenClosedStanding W L P ε εs N1 k n)
    (hM : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
      (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
        ((Protocol.readout W P N1 k).tB (n + 1))).ModelHyp
          (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ∧
        (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.readout W P N1 k).tB (n + 1))).tauEnd =
          (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
            ((Protocol.readout W P N1 k).tB (n + 1))).steerEnd ∧
        0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
    (hH : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
      StageAnalysis.SteerReductionHyp W L P ε εs N1 k
        (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
        ((Protocol.readout W P N1 k).tB (n + 1)))
    {K δ₀ : ℝ} (ml : MassLinks L εs K)
    (hrow : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∫ τ in (0 : ℝ)..M.tauEnd, |M.ksteer τ|) ≤ 1 + K * δ ∧
      (∫ τ in (0 : ℝ)..M.tauEnd, |M.W τ|) ≤ 1 / 2 + K * δ)
    (hsm : (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀) :
    StageAnalysis.SteerMasses W L P εs N1 k (n + 1) := by
  intro lam hlam
  obtain ⟨hMH, _, hχ1pos⟩ := hM lam hlam
  have hhyp := hH lam hlam
  have htInA : (Protocol.readout W P N1 k).tIn (n + 1) ≤
      (Protocol.readout W P N1 k).tA (n + 1) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ];
        exact (GenDict.times_order_of_standing s).1
  obtain ⟨Hreg, -⟩ := GenDict.genDictSlot_of _ _ _ _ _ _ _ _ s
  have hF := SteerClosedFacts.facts_of_hyp s.hW s.hP s.hsmall s.hschedF s.noDefault hhyp
  have hBB := blendBounds_of_closed s ml hlam hhyp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsteer, hχ1, -, -, hκ1, -, he4, -, -, hwin⟩ := hhyp
  have hT := Protocol.familyReadout_times W P N1 k (n + 1) lam
  have htA : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) := by rw [hT.2.2.1]
  have htOne : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) := by rw [hT.2.2.2.1]
  have htB : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      (Protocol.readout W P N1 k).tB (n + 1) := by rw [hT.2.2.2.2.1]
  have hσR : (Protocol.familyReadout W P N1 k (n + 1) lam).sigma =
      (Protocol.readout W P N1 k).sigma := hT.2.2.2.2.2.2
  have hsTilt : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) =
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) := by
    unfold SkeletonReadout.sTilt; rw [hσR]
  have hn1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hBpos : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    have := s.hL.kRed_pos; have := s.hL.kChi1_pos; have := s.hL.kW0_pos; have := s.hL.kV0_pos
    linarith
  have hδpos : 0 < (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs := mul_pos hBpos s.hεs
  obtain ⟨hk, hWm⟩ := hrow _ hδpos hsm _ hMH
  have hσ : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) := by
    rw [hn1]; exact hF.sigma_pos
  have hsin := hF.sinTilt_pos
  have hΓ0 := hF.Gam_pos
  have hΛ := hF.Lam_pos
  have hN : N P N1 (n + 1) ≠ 0 := hF.N_ne (n + 1) (by omega)
  have hχlo : 1 - L.kChi1 * εs ≤
      chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) := hχ1.1
  have hχhi : chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) ≤
      1 + L.kChi1 * εs := hχ1.2
  have hδ' : L.kChi1 * εs < 1 := by linarith [ml.small_chi1]
  have htIn : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := hF.tIn_eq
  have htOneR : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n := hF.tOne_eq
  have htBR : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := hF.tB_eq
  have ht1b : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) := by
    rw [htOneR, htBR]; exact hF.tOne_le.trans hF.le_tB
  have htb1 : 1 ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) -
        (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) := by
    rw [hF.tB_eq_tOne]
    have : (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
        ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) +
          (1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹) /
          (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) -
        (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) =
          1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹ := by
      field_simp
      ring
    rw [this]
    have : 0 ≤ (SkeletonReadout.Lam P N1 k (n + 1))⁻¹ := inv_nonneg.2 hΛ.le
    linarith
  have hlen := family_tOne_sub_tA W P N1 k n lam
  have htAle : (Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) := by
    have : 0 < 1 / (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) := by positivity
    linarith
  have hsteer' :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1)),
      ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t) 0 =
        (Protocol.familyReadout W P N1 k (n + 1) lam).ZsteerAt P N1 k (n + 1) lam t := by
    rw [htB]; exact hsteer
  have hRin :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tA (n + 1)) ((Protocol.familyReadout
        W P N1 k (n + 1) lam).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤ t ∧
      t ≤ (Protocol.readout W P N1 k).tB (n + 1) := by
    intro t ht
    refine ⟨?_, by rw [← htB]; exact ht.2⟩
    rw [show (Protocol.familyReadout W P N1 k (n + 1) lam).tIn =
        (Protocol.readout W P N1 k).tIn from hT.2.1]; rw [htA] at ht; exact htInA.trans ht.1
  obtain ⟨hacoef, hacont⟩ := acoef_window s.hP hF hRin
  obtain ⟨hintW, hintB⟩ := integrable_Omega_bhat hF s.hn
  rw [← htOneR, ← htB] at hintW hintB
  have hintA : IntervalIntegrable (fun t ↦
      |(Protocol.familyReadout W P N1 k (n + 1) lam).ahat P N1 k (n + 1) t|) volume
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht1b]
    rw [← htA, ← htB] at hacont
    exact (hacont.mono (Icc_subset_Icc htAle le_rfl)).abs
  have hacoefS :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t =
        (Protocol.familyReadout W P N1 k (n + 1) lam).calG P N1 k (n + 1) t /
        (N P N1 (n + 1) * ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖) :=
    fun t ht ↦ hacoef t (by rw [← htA, ← htB]; exact ⟨htAle.trans ht.1, ht.2⟩)
  have hk' :
      (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
        lam ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))).tauEnd,
      |(steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))).ksteer τ|) ≤
      1 + K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by rw [htB]; exact hk
  have hW' :
      (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
        lam ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))).tauEnd,
      |(steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))).W τ|) ≤
      1 / 2 + K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by rw [htB]; exact hWm
  have hc : 1 ≤ P.cLam := by linarith [s.hW.vbar_gt, s.hPW.vbar_lt_cLam]
  have hAkap : |kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) *
      (1 + e4 (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))| ≤
      sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) * (1 + L.kE4 * εs) := by
    have hκle := (hwin _ (hRin _ ⟨htAle, ht1b⟩)).2.1
    rw [abs_mul, abs_of_pos hκ1]
    have h1 : |1 + e4 (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)| ≤ 1 + L.kE4 * εs :=
      (abs_add_le 1 _).trans (by rw [abs_one]; linarith [he4])
    exact mul_le_mul hκle h1 (abs_nonneg _) hsin.le
  have hBlam : lam * chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) /
      SkeletonReadout.Lam P N1 k (n + 1) ≤
      P.cLam * sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) *
        (1 + L.kChi1 * εs) := by
    rw [div_le_iff₀ hΛ]
    have hl := hF.lam_le_lamMax
    rw [hF.lamMax_eq] at hl
    have h0 : 0 ≤ P.cLam * SkeletonReadout.Lam P N1 k (n + 1) *
        sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) := by
      have : 0 ≤ P.cLam := by linarith
      positivity
    calc lam * chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
        ≤ (P.cLam * SkeletonReadout.Lam P N1 k (n + 1) *
          sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) *
          (1 + L.kChi1 * εs) :=
          mul_le_mul hl hχhi hχ1pos.le h0
      _ = P.cLam * sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) *
          (1 + L.kChi1 * εs) * SkeletonReadout.Lam P N1 k (n + 1) := by ring
  have hdomB := ml.domB hc hsin hAkap hBlam
  exact steerMasses_member L P εs N1 k (Protocol.readout W P N1 k)
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam htA htOne htB hsTilt hBB
    (Stage1SteerMass.ProfileFacts.of_admissible s.hP) hσ hsin hΛ hlam.1 hN hχlo hδ'
      hκ1.ne' htb1 hsteer' hacoefS hintA hintB hintW hk' hW' ml.domA hdomB ml.domW

end SteerMassClosed
end StageAux
end Skeleton
end AffineCore
