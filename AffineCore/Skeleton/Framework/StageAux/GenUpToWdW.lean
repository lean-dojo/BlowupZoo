/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.UpToGlue

public import AffineCore.Skeleton.Framework.StageAux.GenUpToWd
public import AffineCore.Skeleton.Statement.StageAnalysis.Closure

/-!
# Lemma S (d) across a generic stage

Part (d) of Lemma S describes the landed layers: zero vorticity and horizontal covector on the hold,
the later vorticity windows in units of `σ_j`, the clock windows and separation, and the gradient
ratio near one after landing. `dW_continue` extends its induction form `VorticityScaleBoundsUpTo`
from `tIn (j + 1)` to `tB (j + 1)`, and `dW_continue_sched` does the same with the schedule facts as
input.
-/

public section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWdW

open StageAnalysis

/-- The layers `i` with `i + 1 ≤ j` keep their landed vorticity window across stage `j + 1`. -/
private theorem dW_continue_old {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {C : HypConsts} {S : SkeletonReadout} {j : ℕ} (hLv : L.Valid)
    (hεs : 0 ≤ εs) (hsm : SmallEnough W L P ε εs)
    (hs : ∀ i, 2 ≤ i → i ≤ j + 1 → 0 ≤ S.sTilt P N1 k i ∧ S.sTilt P N1 k i ≤ εs)
    (hH : HypH C P N1 k S (j + 1)) (tCLo : 1 / 3 - L.kOmegaLand * εs ≤ C.OmegaLandLo)
    (tCHi : C.OmegaLandHi ≤ 1 + W.vbar + L.kOmegaLand * εs)
    (hII : HoldOlderLayers W L P ε εs N1 k S (j + 1))
    (htB_le : ∀ i, 1 ≤ i → i ≤ j → S.tB i ≤ S.tIn (j + 1)) :
    ∀ i, 1 ≤ i → i + 1 ≤ j → ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      S.Omega i t - S.Omega i (S.tB (i + 1)) ≤ ε * S.sigma i ∧
      (1 / 3 - ε) * S.sigma i ≤ S.Omega i t ∧
      S.Omega i t ≤ (1 + W.vbar + 2 * ε) * S.sigma i ∧
      W.cW * S.sigma i ≤ S.Omega i t ∧ S.Omega i t ≤ W.CW * S.sigma i := by
  unfold HoldOlderLayers at hII
  have hkI : 0 ≤ L.kOmegaIncr := hLv.kOmegaIncr_pos.le
  have hΩL := hsm.omegaLand_eps
  obtain ⟨hwinLo, hwinHi⟩ := hsm.omega_window
  have hkIεs : 0 ≤ L.kOmegaIncr * εs := mul_nonneg hkI hεs
  have hcW' : W.cW ≤ 1 / 3 - L.kOmegaLand * εs := by
    have h1 : (L.kOmegaLand + L.kOmegaIncr) * εs ≤
        max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * εs :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεs
    have h2 : (L.kOmegaLand + L.kOmegaIncr) * εs = L.kOmegaLand * εs + L.kOmegaIncr * εs := by ring
    linarith only [hwinLo, h1, h2, hkIεs]
  intro i hi hij t ht
  have hσi := (hH.sigma_pos i (by omega)).le
  obtain ⟨-, hmonoW, hincW⟩ := hII.1 i hi (by omega)
  obtain ⟨-, hinc2, hinc3⟩ := hincW t ht
  have hmono : MonotoneOn (S.Omega i) (Icc (S.tB (i + 1)) (S.tB (j + 1))) :=
    CloseCarry.monotoneOn_Icc_union (hH.Omega_monotone i hi (by omega)) hmonoW
  have hanc := hH.Omega_anchor i hi (by omega)
  have hbi : S.tB (i + 1) ≤ S.tIn (j + 1) := htB_le (i + 1) (by omega) hij
  have hlow : S.Omega i (S.tB (i + 1)) ≤ S.Omega i t :=
    hmono ⟨le_rfl, hbi.trans (ht.1.trans ht.2)⟩ ⟨hbi.trans ht.1, ht.2⟩ (hbi.trans ht.1)
  have hs1 := hs (i + 1) (by omega) (by omega)
  have h1 : (1 / 3 - L.kOmegaLand * εs) * S.sigma i ≤ S.Omega i (S.tB (i + 1)) :=
    (mul_le_mul_of_nonneg_right tCLo hσi).trans hanc.1
  have h2 : S.Omega i (S.tB (i + 1)) ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma i :=
    hanc.2.trans (mul_le_mul_of_nonneg_right tCHi hσi)
  have h3 :
      L.kOmegaIncr * S.sTilt P N1 k (i + 1) * S.sigma i ≤ L.kOmegaIncr * εs * S.sigma i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1.2 hkI) hσi
  refine ⟨hinc3, ?_, ?_, ?_, ?_⟩
  · have : (1 / 3 - ε) * S.sigma i ≤ (1 / 3 - L.kOmegaLand * εs) * S.sigma i :=
      mul_le_mul_of_nonneg_right (by linarith) hσi
    exact this.trans (h1.trans hlow)
  · have : (1 + W.vbar + L.kOmegaLand * εs) * S.sigma i + ε * S.sigma i ≤
        (1 + W.vbar + 2 * ε) * S.sigma i := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hΩL]) hσi
    linarith only [this, hinc3, h2]
  · exact ((mul_le_mul_of_nonneg_right hcW' hσi).trans h1).trans hlow
  · have : (1 + W.vbar + L.kOmegaLand * εs) * S.sigma i + L.kOmegaIncr * εs * S.sigma i ≤
        W.CW * S.sigma i := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hwinHi]) hσi
    linarith only [this, hinc2, h2, h3]

/-- The new layer `j + 1` meets its clock and amplitude bounds at `tB (j + 1)`. -/
private theorem dW_continue_new {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {j : ℕ} (hLv : L.Valid) (hε : 0 < ε)
    (hεs : 0 ≤ εs) (hsm : SmallEnough W L P ε εs) (hClk : ClockStep W L P ε εs N1 k S (j + 1))
    (hN : 0 ≤ N P N1 (j + 1)) :
    W.cSig * N P N1 (j + 1) ^ beta ≤ S.sigma (j + 1) ^ 2 ∧
    S.sigma (j + 1) ^ 2 ≤ W.CSig * N P N1 (j + 1) ^ beta ∧
    (1 - ε) * S.sigma (j + 1) ^ 2 ≤ S.Aamp P N1 (j + 1) (S.tB (j + 1)) ∧
    S.Aamp P N1 (j + 1) (S.tB (j + 1)) ≤ S.sigma (j + 1) ^ 2 ∧
    (∀ t ∈ Ico (S.tB (j + 1)) (S.tB (j + 1)), (1 - ε) * S.sigma (j + 1) ^ 2 ≤
      S.Aamp P N1 (j + 1) t ∧ S.Aamp P N1 (j + 1) t ≤ (1 + ε) * S.sigma (j + 1) ^ 2) ∧
    ε⁻¹ * S.sigma (j + 1 - 1) ≤ S.sigma (j + 1) ∧ S.sigma (j + 1 - 1) ^ 3 ≤ S.sigma (j + 1) := by
  simp only [ClockStep, Nat.add_sub_cancel] at hClk
  have hkC : 0 ≤ L.kClock := hLv.kClock_pos.le
  obtain ⟨-, -, ⟨hAlo, hAhi⟩, -, ⟨-, hσpos, hAle, hσle, hrlo, -⟩, ⟨-, hsepε, hcube⟩⟩ :=
    hClk
  have hσ2 : 0 < S.sigma (j + 1) ^ 2 := pow_pos hσpos 2
  obtain ⟨hcwLo, hcwHi⟩ := hsm.clock_window
  have hNb : 0 ≤ N P N1 (j + 1) ^ beta := Real.rpow_nonneg hN _
  have h1kC : 0 ≤ 1 + L.kClock * εs := add_nonneg zero_le_one (mul_nonneg hkC hεs)
  refine ⟨?_, ?_, ?_, hAle, ?_, ?_, hcube⟩
  · calc W.cSig * N P N1 (j + 1) ^ beta
        ≤ (1 - L.kAmpLand * εs) * Real.exp (1 + I0) * N P N1 (j + 1) ^ beta :=
          mul_le_mul_of_nonneg_right hcwLo hNb
      _ ≤ S.sigma (j + 1) ^ 2 := hAlo.trans hAle
  · calc S.sigma (j + 1) ^ 2
        ≤ (1 + L.kClock * εs) * S.Aamp P N1 (j + 1) (S.tB (j + 1)) := hσle
      _ ≤ (1 + L.kClock * εs) * ((3 / 2 + L.kAmpLand * εs) *
            Real.exp (1 + W.vbar + L.kAmpLand * εs) * N P N1 (j + 1) ^ beta) :=
          mul_le_mul_of_nonneg_left hAhi h1kC
      _ = (1 + L.kClock * εs) * ((3 / 2 + L.kAmpLand * εs) *
            Real.exp (1 + W.vbar + L.kAmpLand * εs)) * N P N1 (j + 1) ^ beta := by ring
      _ ≤ W.CSig * N P N1 (j + 1) ^ beta := mul_le_mul_of_nonneg_right hcwHi hNb
  · have hkCε := hsm.clock_eps
    have : 1 - ε ≤ S.Aamp P N1 (j + 1) (S.tB (j + 1)) / S.sigma (j + 1) ^ 2 := by linarith
    rw [le_div_iff₀ hσ2] at this
    linarith only [this]
  · intro t ht
    rw [Set.Ico_self] at ht
    exact absurd ht (Set.notMem_empty t)
  · rw [Nat.add_sub_cancel]
    calc ε⁻¹ * S.sigma j ≤ ε⁻¹ * (ε * S.sigma (j + 1)) :=
          mul_le_mul_of_nonneg_left hsepε (inv_pos.2 hε).le
      _ = S.sigma (j + 1) := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- Extends `VorticityScaleBoundsUpTo` across stage `j + 1` from `HypH`, the hold steps, the landing
facts and the gradient ratio bound `kEpsA εs ≤ ε`. -/
private theorem dW_continue {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {C : HypConsts} {S : SkeletonReadout} {j : ℕ} (hj : 1 ≤ j) (hW : W.Valid)
    (hLv : L.Valid) (hε : 0 < ε) (hεs : 0 ≤ εs) (hsm : SmallEnough W L P ε εs)
    (hs : ∀ i, 2 ≤ i → i ≤ j + 1 → 0 ≤ S.sTilt P N1 k i ∧ S.sTilt P N1 k i ≤ εs)
    (hH : HypH C P N1 k S (j + 1)) (tCLo : 1 / 3 - L.kOmegaLand * εs ≤ C.OmegaLandLo)
    (tCHi : C.OmegaLandHi ≤ 1 + W.vbar + L.kOmegaLand * εs)
    (hII : HoldOlderLayers W L P ε εs N1 k S (j + 1))
    (hIII : HoldLayerBelow W L P εs N1 k S (j + 1)) (hIV : HoldTimeline W L P εs N1 k S (j + 1))
    (hLV : LandingValues W L P εs N1 k S (j + 1)) (hClk : ClockStep W L P ε εs N1 k S (j + 1))
    (hSigSum : ∑ i ∈ Finset.Icc 1 (j - 1), S.sigma i ≤ (1 + 2 * ε) * S.sigma (j - 1))
    (hFloorW : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)), -(ε * S.sigma j) ≤ S.Omega j t)
    (hEpsA : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      |S.Aamp P N1 j t / S.sigma j ^ 2 - 1| ≤ L.kEpsA * εs)
    (tEpsA : L.kEpsA * εs ≤ ε) (hN : 0 ≤ N P N1 (j + 1))
    (hprev : VorticityScaleBoundsUpTo W P ε N1 S (S.tIn (j + 1))) :
    VorticityScaleBoundsUpTo W P ε N1 S (S.tB (j + 1)) := by
  simp only [HoldLayerBelow, LandingValues, ClockStep, Nat.add_sub_cancel] at hIII hLV hClk
  unfold HoldOlderLayers at hII
  unfold HoldTimeline at hIV
  obtain ⟨hA1, hA2, hA3, eT1, hΓ, -⟩ := hIV
  have hnew : S.tIn (j + 1) < S.tA (j + 1) ∧ S.tA (j + 1) < S.tOne (j + 1) ∧
      S.tOne (j + 1) < S.tB (j + 1) ∧ S.tB (j + 1) = S.tIn (j + 1 + 1) := ⟨hA1, hA2, hA3, eT1⟩
  have eT0 : S.tB j = S.tIn (j + 1) := (hH.times j hj (by omega)).2.2.2
  have hT01 : S.tIn (j + 1) ≤ S.tB (j + 1) := (hA1.trans (hA2.trans hA3)).le
  have hPB1 : ∀ {n : ℕ}, PlantedBefore S (S.tB (j + 1)) n ↔ n ≤ j + 1 := fun {n} ↦
    UpToGlue.plantedBefore_tB_iff_of_hypH hH hnew
  have hPB0 : ∀ {n : ℕ}, PlantedBefore S (S.tIn (j + 1)) n ↔ n < j + 1 := fun {n} ↦
    UpToGlue.plantedBefore_tIn_iff_of_hypH hH
  have htB_le : ∀ i, 1 ≤ i → i ≤ j → S.tB i ≤ S.tIn (j + 1) := by
    intro i hi hij
    rw [(hH.times i hi (by omega)).2.2.2]
    rcases Nat.lt_or_ge (i + 1) (j + 1) with h | h
    · exact (UpToGlue.tIn_lt_tIn_of_chain
        (fun n hn hnm ↦ CloseCarry.tIn_lt_succ hH n hn hnm) (i + 1) (j + 1) (by omega) h
        le_rfl).le
    · rw [show i + 1 = j + 1 by omega]
  have hσ : ∀ i, i ≤ j → 0 ≤ S.sigma i := fun i hi ↦ (hH.sigma_pos i (by omega)).le
  have hcW0 : 0 ≤ W.cW := hW.cW_pos.le
  have hkI : 0 ≤ L.kOmegaIncr := hLv.kOmegaIncr_pos.le
  have hΩL := hsm.omegaLand_eps
  obtain ⟨-, hwinHi⟩ := hsm.omega_window
  have hkIεs : 0 ≤ L.kOmegaIncr * εs := mul_nonneg hkI hεs
  have hOld := dW_continue_old hLv hεs hsm hs hH tCLo tCHi hII htB_le
  obtain ⟨⟨hParLo, hParHi⟩, hHold, -, -, -⟩ := hIII
  obtain ⟨⟨hLand, -, -⟩, ⟨-, -, hParUp⟩, -⟩ := hLV
  have hσj := hσ j le_rfl
  have hParW : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      -(ε * S.sigma j) ≤ S.Omega j t ∧ S.Omega j t ≤ W.CW * S.sigma j := by
    intro t ht
    exact ⟨hFloorW t ht, (hParUp t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hwinHi, hkIεs]) hσj)⟩
  have hParentA : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j t ∧ S.Aamp P N1 j t ≤ (1 + ε) * S.sigma j ^ 2 := by
    intro t ht
    have hσ2 : 0 < S.sigma j ^ 2 := pow_pos (hH.sigma_pos j (by omega)) 2
    obtain ⟨lo, up⟩ := abs_le.mp ((hEpsA t ht).trans tEpsA)
    constructor
    · have : 1 - ε ≤ S.Aamp P N1 j t / S.sigma j ^ 2 := by linarith only [lo]
      rw [le_div_iff₀ hσ2] at this
      linarith only [this]
    · have : S.Aamp P N1 j t / S.sigma j ^ 2 ≤ 1 + ε := by linarith only [up]
      rw [div_le_iff₀ hσ2] at this
      linarith only [this]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hprev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hPB
    have hn1 := hPB1.mp hPB
    rcases Nat.lt_or_ge n (j + 1) with hlt | hge
    · obtain ⟨hz, hhold⟩ := h1 n hn (hPB0.mpr hlt)
      refine ⟨hz, fun hPB' ↦ ?_⟩
      have hn2 := hPB1.mp hPB'
      rcases Nat.lt_or_ge (n + 1) (j + 1) with hlt' | hge'
      · exact hhold (hPB0.mpr hlt')
      · have en : n = j := by omega
        subst en
        intro t ht
        rw [eT0] at ht
        obtain ⟨a, -, c⟩ := hHold t ht
        exact ⟨a, c⟩
    · have en : n = j + 1 := le_antisymm hn1 hge
      subst en
      exact ⟨hLand, fun hPB' ↦ absurd (hPB1.mp hPB') (by omega)⟩
  · intro i hi hPB
    have hi1 := hPB1.mp hPB
    refine ⟨fun hPB' ↦ ?_, ?_⟩
    · have hij : i ≤ j := by have := hPB1.mp hPB'; omega
      rcases Nat.lt_or_ge i j with hlt | hge
      · obtain ⟨p1, p2, -, -⟩ := (h2 i hi (hPB0.mpr (by omega))).1 (hPB0.mpr (by omega))
        obtain ⟨-, hmonoW, -⟩ := hII.1 i hi (by omega)
        refine ⟨p1, p2, ?_, ?_⟩
        · exact (CloseCarry.monotoneOn_Icc_union (hH.Omega_monotone i hi (by omega)) hmonoW).mono
            Set.Ico_subset_Icc_self
        · exact GenUpToWd.d_forall_Ico_extend
            ((h2 i hi (hPB0.mpr (by omega))).1 (hPB0.mpr (by omega))).2.2.2
            (hOld i hi (by omega))
      · have ei : i = j := le_antisymm hij hge
        subst ei
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_right (by linarith) hσj).trans hParLo
        · exact hParHi.trans (mul_le_mul_of_nonneg_right (by linarith) hσj)
        · rw [Set.Ico_self]
          exact Set.subsingleton_empty.monotoneOn _
        · intro t ht
          rw [Set.Ico_self] at ht
          exact absurd ht (Set.notMem_empty t)
    · rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · refine GenUpToWd.d_forall_Ico_extend (h2 i hi (hPB0.mpr hlt)).2 ?_
        intro t ht
        rcases Nat.lt_or_ge i j with hlt' | hge'
        · obtain ⟨-, -, -, c1, c2⟩ := hOld i hi (by omega) t ht
          have hσi := hσ i (by omega)
          exact ⟨(neg_nonpos.2 (mul_nonneg hε.le hσi)).trans ((mul_nonneg hcW0 hσi).trans c1),
            c2⟩
        · have ei : i = j := by omega
          subst ei
          exact hParW t ht
      · have ei : i = j + 1 := le_antisymm hi1 hge
        subst ei
        intro t ht
        rw [Set.Ico_self] at ht
        exact absurd ht (Set.notMem_empty t)
  · intro n hn2 hPB
    have hn1 := hPB1.mp hPB
    rcases Nat.lt_or_ge n (j + 1) with hlt | hge
    · exact h3 n hn2 (hPB0.mpr hlt)
    · have en : n = j + 1 := le_antisymm hn1 hge
      subst en
      rw [show j + 1 - 2 = j - 1 by omega]
      have hCW0 : 0 ≤ W.CW := by have := hW.CW_gt; have := hW.vbar_gt; linarith
      calc ∑ i ∈ Finset.Icc 1 (j - 1), |S.Omega i (S.tB (j + 1))|
          ≤ ∑ i ∈ Finset.Icc 1 (j - 1), W.CW * S.sigma i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
            obtain ⟨-, -, -, c1, c2⟩ := hOld i hi1 (by omega) (S.tB (j + 1)) ⟨hT01, le_rfl⟩
            rw [abs_of_nonneg ((mul_nonneg hcW0 (hσ i (by omega))).trans c1)]
            exact c2
        _ = W.CW * ∑ i ∈ Finset.Icc 1 (j - 1), S.sigma i := (Finset.mul_sum _ _ _).symm
        _ ≤ W.CW * ((1 + 2 * ε) * S.sigma (j - 1)) := mul_le_mul_of_nonneg_left hSigSum hCW0
        _ = (1 + 2 * ε) * W.CW * S.sigma (j - 1) := by ring
  · intro i hi hPB
    have hi1 := hPB1.mp hPB
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · obtain ⟨c1, c2, a1, a2, hwin, s1, s2⟩ := h4 i hi (hPB0.mpr hlt)
      refine ⟨c1, c2, a1, a2, ?_, s1, s2⟩
      refine GenUpToWd.d_forall_Ico_extend hwin ?_
      intro t ht
      rcases Nat.lt_or_ge i j with hlt' | hge'
      swap
      · have ei : i = j := by omega
        subst ei
        exact hParentA t ht
      have hσi := hH.sigma_pos i hlt
      have hσ2 : 0 < S.sigma i ^ 2 := pow_pos hσi 2
      obtain ⟨-, hr⟩ := hII.2.1 i hi (by omega)
      obtain ⟨-, -, -, -, -, -, -, -, -, hlu⟩ := hr t ht
      obtain ⟨lo, up⟩ := hlu (by omega)
      have hAH := hsm.ampHold_eps
      constructor
      · have : 1 - ε ≤ S.Aamp P N1 i t / S.sigma i ^ 2 := by linarith only [lo, hAH]
        rw [le_div_iff₀ hσ2] at this
        linarith only [this]
      · have : S.Aamp P N1 i t / S.sigma i ^ 2 ≤ 1 + ε := by linarith only [up, hAH]
        rw [div_le_iff₀ hσ2] at this
        linarith only [this]
    · have ei : i = j + 1 := le_antisymm hi1 hge
      subst ei
      exact dW_continue_new hLv hε hεs hsm hClk hN
  · refine ⟨h5.1, fun n hPB ↦ ?_⟩
    have hn1 := hPB1.mp hPB
    rcases Nat.lt_or_ge n (j + 1) with hlt | hge
    · exact hH.sigma_pos n hlt
    · rw [le_antisymm hn1 hge]
      exact hClk.2.2.2.2.1.2.1

/-- `dW_continue` with the schedule facts supplying the tilt and clock size bounds. -/
theorem dW_continue_sched {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {C : HypConsts} {S : SkeletonReadout} {j : ℕ} (hj : 1 ≤ j)
    (hW : W.Valid) (hLv : L.Valid) (hε : 0 < ε) (hεs : 0 ≤ εs) (hsm : SmallEnough W L P ε εs)
    (hschedF : ScheduleFacts W P εs N1 k S.sigma) (hclk : C.clockLo = W.cSig ∧ C.clockHi = W.CSig)
    (hH : HypH C P N1 k S (j + 1)) (tCLo : 1 / 3 - L.kOmegaLand * εs ≤ C.OmegaLandLo)
    (tCHi : C.OmegaLandHi ≤ 1 + W.vbar + L.kOmegaLand * εs)
    (hII : HoldOlderLayers W L P ε εs N1 k S (j + 1))
    (hIII : HoldLayerBelow W L P εs N1 k S (j + 1)) (hIV : HoldTimeline W L P εs N1 k S (j + 1))
    (hLV : LandingValues W L P εs N1 k S (j + 1)) (hClk : ClockStep W L P ε εs N1 k S (j + 1))
    (hFloorW : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)), -(ε * S.sigma j) ≤ S.Omega j t)
    (hEpsA : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      |S.Aamp P N1 j t / S.sigma j ^ 2 - 1| ≤ L.kEpsA * εs)
    (tEpsA : L.kEpsA * εs ≤ ε) (hN : 0 ≤ N P N1 (j + 1))
    (hprev : VorticityScaleBoundsUpTo W P ε N1 S (S.tIn (j + 1))) :
    VorticityScaleBoundsUpTo W P ε N1 S (S.tB (j + 1)) := by
  obtain ⟨hs, hSigSum⟩ := GenUpToWd.d_sched (ε := ε) hj hεs hsm.epss_le_half hsm.epss_le_eps
    hschedF (GenUpToWd.d_clockLaw hH hclk)
  exact dW_continue hj hW hLv hε hεs hsm hs hH tCLo tCHi hII hIII hIV hLV hClk hSigSum
    hFloorW hEpsA tEpsA hN hprev

end GenUpToWdW
end StageAux
end Skeleton
end AffineCore
