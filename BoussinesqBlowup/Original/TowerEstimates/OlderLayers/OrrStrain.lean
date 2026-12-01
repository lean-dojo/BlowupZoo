/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

/-!
# The Orr bound and the strain

Under the inputs of Theorem R the older layers keep their fan shape and stay close to their flat
values in the past stages (`RInputs.past`). The gradient amplitude of every layer stays within a
factor `exp 0.008` of its flat value, with its logarithm bounded by the summed increments
(`RInputs.orr`). The strain of each layer and Hypothesis H2 follow (`RInputs.strainH2`). The
durations, the torque and the feed are in
`BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed`.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset
namespace BoussinesqBlowup
namespace TowerEstimates
open Layer Tower
namespace TowerData
open Tower.TowerData
variable {κ : ℝ} {Pr : Profiles}

/-- The older layers keep their fan shape between consecutive landing times. -/
theorem RInputsCore.past_aux_fan {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hδ : ∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.t (i + 1)) (T.t k),
      0.1735 * T.psi0 (i + 1) ≤ T.delta i s ∧ T.delta i s ≤ 0.3111 * T.psi0 (i + 1)) :
    ∀ j, j + 1 ≤ k → ∀ s ∈ Ico (T.t j) (T.t (j + 1)),
      (∀ i, i ≤ j → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0) ∧
      |T.tauTilt j s| ≤ 1.35 * T.psi0 (j + 1) ∧
      (∀ i, i ≤ j → T.phiAng i s ∈ Ioo 0 Real.pi ∧ T.phiAng i s = T.tauTilt i s + Real.pi / 2 ∧
        T.tauTilt i s = T.tauTilt j s + ∑ l ∈ Finset.Ico i j, T.delta l s) ∧
      (∀ i, i < j → 0.17 * T.psi0 j ≤ T.tauTilt i s) := by
  have hSR := H.state
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, hψratio, -, hψtail, -⟩ := H.prelim
  intro j hj s hs
  have hsk : s ≤ T.t k := hs.2.le.trans (hle (j + 1) k hj le_rfl)
  have hnz : ∀ i, i ≤ j → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0 := by
    intro i hij
    have hik : i ≤ k := by omega
    have hsi : s ∈ Icc (T.t i) (T.t k) := ⟨(hle i j hij (by omega)).trans hs.1, hsk⟩
    have hpos : 0 < T.Agrad i s := by
      have := lt_of_lt_of_le (Real.exp_pos _) (H.gradLow i hik s hsi)
      rw [lt_div_iff₀ (hSR.Aflat_pos i hik)] at this; linarith
    unfold Tower.TowerData.Agrad at hpos
    have hΘ : T.Theta i s ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hx : T.xi i s ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hxN : T.xiN i s ≠ 0 := fun h0 ↦ by apply hx; unfold Tower.TowerData.xi; rw [h0, smul_zero]
    exact ⟨hxN, hx, hΘ⟩
  have hψj1 := hψ (j + 1) (by omega) hj
  have hτj : |T.tauTilt j s| ≤ 1.35 * T.psi0 (j + 1) := by
    obtain ⟨h0, h1⟩ := hSR.lever_tilt j hj s ⟨hs.1, hs.2.le⟩
    rcases le_or_gt s (T.manStart (j + 1)) with hle' | hgt
    · rw [h0 hle', abs_zero]; nlinarith [hψj1.1]
    · exact h1 hgt.le
  have hδstage : ∀ l, l < j →
      0 < T.delta l s ∧ T.delta l s ≤ 0.3111 * T.psi0 (l + 1) := by
    intro l hl
    have hlk : l + 1 ≤ k := by omega
    have hsl : s ∈ Icc (T.t (l + 1)) (T.t k) :=
      ⟨(hle (l + 1) j (by omega) (by omega)).trans hs.1, hsk⟩
    obtain ⟨hlo, hup⟩ := hδ l hlk s hsl
    exact ⟨(mul_pos (by norm_num : (0 : ℝ) < 0.1735)
      (hψ (l + 1) (by omega) hlk).1).trans_le hlo, hup⟩
  have hbook := fan_bookkeeping T j s (fun l ↦ 0.3111 * T.psi0 (l + 1)) (fun i hij ↦ (hnz i hij).1)
    (hτj.trans (by nlinarith [hψj1.2])) hδstage
    (fun m' hm' ↦ by
      have hsub : Finset.Ico m' j ⊆ Finset.Ico m' k := Finset.Ico_subset_Ico_right (by omega)
      have h1 : ∑ l ∈ Finset.Ico m' j, 0.3111 * T.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico m' k,
          0.3111 * T.psi0 (l + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ ↦ by
          have hlk : l + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_Ico.1 hl).2
          exact mul_nonneg (by norm_num) (hψ (l + 1) (by omega) hlk).1.le
      have h2 := hψtail m' (by omega)
      have h3 := (hψ (m' + 1) (by omega) (by omega)).2
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
      rw [← Finset.mul_sum]
      nlinarith)
  refine ⟨hnz, hτj, fun i hij ↦ ?_, fun i hij ↦ ?_⟩
  · obtain ⟨hφ, -, hτ, hφτ⟩ := hbook i hij
    exact ⟨hφ, hφτ, hτ⟩
  · obtain ⟨-, -, hτ, -⟩ := hbook i hij.le
    have hj1 : 1 ≤ j := by omega
    have hψj := hψ j hj1 (by omega)
    have hδpos : ∀ l ∈ Finset.Ico i j, 0 ≤ T.delta l s := by
      intro l hl
      exact (hδstage l (Finset.mem_Ico.1 hl).2).1.le
    have hmem : j - 1 ∈ Finset.Ico i j := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hge : T.delta (j - 1) s ≤ ∑ l ∈ Finset.Ico i j, T.delta l s :=
      Finset.single_le_sum hδpos hmem
    have hsl : s ∈ Icc (T.t (j - 1 + 1)) (T.t k) := by grind
    obtain ⟨hlo, -⟩ := hδ (j - 1) (by omega) s hsl
    rw [Nat.sub_add_cancel hj1] at hlo
    have hrat := hψratio j hj1 hj
    have hτabs := abs_le.1 hτj
    rw [hτ]
    linarith [hτabs.1, hψj.1, hge, hlo, hrat]

/-- The past stages under the Theorem R inputs: every earlier time lies in a stage, the `σ` of the
older layers are close to their flat values, their clocks and angles are in their bands after their
own stage, and during each earlier stage the wave vectors are nonzero and the tilts are in their
bands. -/
theorem RInputs.past {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ m s, m ≤ k → s ∈ Ico (T.t m) (T.t k) → ∃ j, m ≤ j ∧ j + 1 ≤ k ∧
      s ∈ Ico (T.t j) (T.t (j + 1))) ∧
    (∀ i, i + 1 ≤ k → T.sigmaS2 i ≤ Real.exp 0.0046 * T.sigmaFlat i ∧ 0 < T.sigmaS2 i) ∧
    (∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.t (i + 1)) (T.t k),
      2.12 ≤ T.clock i s ∧ T.clock i s ≤ 2.42 + 0.003 * (1 + 1e-5) ∧
      0 < T.Omega i s ∧ T.Omega i s ≤ 2.4343 * T.sigmaFlat i ∧
      0.1735 * T.psi0 (i + 1) ≤ T.delta i s ∧ T.delta i s ≤ 0.3111 * T.psi0 (i + 1)) ∧
    ∀ j, j + 1 ≤ k → ∀ s ∈ Ico (T.t j) (T.t (j + 1)),
      (∀ i, i ≤ j → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0) ∧
      |T.tauTilt j s| ≤ 1.35 * T.psi0 (j + 1) ∧
      (∀ i, i ≤ j → T.phiAng i s ∈ Ioo 0 Real.pi ∧ T.phiAng i s = T.tauTilt i s + Real.pi / 2 ∧
        T.tauTilt i s = T.tauTilt j s + ∑ l ∈ Finset.Ico i j, T.delta l s) ∧
      (∀ i, i < j → 0.17 * T.psi0 j ≤ T.tauTilt i s) := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  obtain ⟨-, -, -, -, hclockTot, hgradTot, _, -⟩ := schedule_sizes T k Cg H.state
  have hAf : ∀ i, i ≤ k → 0 < T.Aflat i := hSR.Aflat_pos
  obtain ⟨hincrC0, hincrA0⟩ := incr_nonneg_of_stateCore T k hSR.toStateCore
    (fun k' h1 h2 ↦ (H.toCore.varsigma k' h1 h2).1) k H.hk le_rfl
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hexplo1 : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
  have hσ : ∀ i, i + 1 ≤ k → T.sigmaS2 i ≤ Real.exp 0.0046 * T.sigmaFlat i ∧ 0 < T.sigmaS2 i := by
    intro i hi
    have hAfi := hAf i (by omega)
    have hS4 := hSR.S4_grad i (by omega) (T.t (i + 1)) ⟨hle i (i + 1) (by omega) hi,
        hle (i + 1) k hi le_rfl⟩
    have hApos : 0 < T.Agrad i (T.t (i + 1)) := by
      have := lt_of_lt_of_le (Real.exp_pos _) hS4.1
      rw [lt_div_iff₀ hAfi] at this; linarith
    have hσS2pos : 0 < T.sigmaS2 i := by
      unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hApos)
    have hsum : (1 + ηrel) * (∑ k' ∈ Finset.Ico i k, T.incrA i k') + ηabs ≤
        0.008 * (1 + 1e-5) + 1e-6 := by
      have hsplit : ∑ k' ∈ Finset.Ico i (k + 1), T.incrA i k' =
          (∑ k' ∈ Finset.Ico i k, T.incrA i k') + T.incrA i k :=
            Finset.sum_Ico_succ_top (by omega) _
      have hηa : ηabs = 1e-6 := rfl
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have hz : ∀ k', T.incrA 0 k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrA; simp
        simp only [hz, Finset.sum_const_zero, mul_zero, zero_add, hηa]; norm_num
      · have htot := hgradTot i h0 (by omega)
        rw [hsplit, mul_add] at htot
        have := hincrA0 i (by omega)
        have hη : 0 ≤ (1 + ηrel) := by unfold Tower.TowerData.ηrel; norm_num
        rw [hηa]; nlinarith
    have hup : T.Agrad i (T.t (i + 1)) ≤ Real.exp (0.008 * (1 + 1e-5) + 1e-6) * T.Aflat i := by
      have h1 := hS4.2
      rw [div_le_iff₀ hAfi] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsum) hAfi.le)
    refine ⟨?_, hσS2pos⟩
    unfold Tower.TowerData.sigmaS2
    have h2 : κ * T.Agrad i (T.t (i + 1)) ≤ Real.exp 0.0092 * (κ * T.Aflat i) := by
      have h3 : Real.exp (0.008 * (1 + 1e-5) + 1e-6) ≤ Real.exp 0.0092 :=
        Real.exp_le_exp.2 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hup hκ.le, mul_le_mul_of_nonneg_right h3 hAfi.le]
    calc Real.sqrt (κ * T.Agrad i (T.t (i + 1))) ≤ Real.sqrt (Real.exp 0.0092 * (κ * T.Aflat i)) :=
          Real.sqrt_le_sqrt h2
      _ = Real.exp 0.0046 * T.sigmaFlat i := by
          rw [Real.sqrt_mul (Real.exp_pos _).le,
            show Real.sqrt (Real.exp 0.0092) = Real.exp 0.0046 by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num]
          rfl
  have hwin : ∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.t (i + 1)) (T.t k),
      2.12 ≤ T.clock i s ∧ T.clock i s ≤ 2.42 + 0.003 * (1 + 1e-5) ∧
      0 < T.Omega i s ∧ T.Omega i s ≤ 2.4343 * T.sigmaFlat i ∧
      0.1735 * T.psi0 (i + 1) ≤ T.delta i s ∧ T.delta i s ≤ 0.3111 * T.psi0 (i + 1) := by
    intro i hi s hs
    have hilt : i < k := by omega
    obtain ⟨hσle, hσpos⟩ := hσ i hi
    have hψi := hψ (i + 1) (by omega) hi
    have hland := hSR.S2_land i hilt
    have hincr := hSR.S2_incr i hilt s hs
    have htot := hclockTot i hi
    have hsplit : ∑ k' ∈ Finset.Ico (i + 1) (k + 1), T.incrC i k' =
        (∑ k' ∈ Finset.Ico (i + 1) k, T.incrC i k') + T.incrC i k := Finset.sum_Ico_succ_top hi _
    rw [hsplit, mul_add] at htot
    have hC0 := (hincrC0 i hi).1
    have hη : 0 ≤ (1 + ηrel) := by unfold Tower.TowerData.ηrel; norm_num
    have hclo : 2.12 ≤ T.clock i s := by linarith [hland.1, hincr.1]
    have hchi : T.clock i s ≤ 2.42 + 0.003 * (1 + 1e-5) := by nlinarith [hland.2, hincr.2]
    have hΩeq : T.Omega i s = T.clock i s * T.sigmaS2 i := by
      unfold Tower.TowerData.clock; field_simp
    have hΩpos : 0 < T.Omega i s := by rw [hΩeq]; nlinarith
    have hσF0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
    have hΩle : T.Omega i s ≤ 2.4343 * T.sigmaFlat i := by nlinarith
    have hlandδ := hSR.S3_land i hilt
    have hmono := hSR.S3_mono i hilt s hs (T.t (i + 1)) ⟨le_rfl, hs.1⟩
    have hlow := hSR.S3_lower i hilt s hs
    have hδlo : 0.1735 * T.psi0 (i + 1) ≤ T.delta i s := by
      refine le_trans ?_ hlow
      nlinarith [hψi.1, hexplo1]
    exact ⟨hclo, hchi, hΩpos, hΩle, hδlo, by linarith [hlandδ.2]⟩
  exact ⟨fun m s hm hs ↦ RInputs.past_aux_stageIdx T k m hm s hs, hσ, hwin,
    H.toCore.past_aux_fan fun i hi s hs ↦ (hwin i hi s hs).2.2.2.2⟩

/-- After its stage the lever clock of layer `i` is positive and at most `2.4343 σ_i`. -/
theorem RInputs.orr_aux_Omega {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ i, i + 1 ≤ k → ∀ s ∈ Ico (T.t (i + 1)) t, 0 < T.Omega i s ∧
    T.Omega i s ≤ 2.4343 * T.sigmaFlat i := by
  intro i hi s hs
  obtain ⟨-, hσS2, hpast, -⟩ := H.past
  rcases lt_or_ge s (T.t k) with hsk | hsk
  · obtain ⟨-, -, h1, h2, -⟩ := hpast i hi s ⟨hs.1, hsk.le⟩
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, -, hcu, hpos⟩ := H.torque i hi s ⟨hsk, hs.2.le⟩
    obtain ⟨hS2, hS2pos⟩ := hσS2 i hi
    refine ⟨hpos, ?_⟩
    have hc : T.Omega i s = T.clock i s * T.sigmaS2 i := by
      unfold Tower.TowerData.clock; field_simp
    rw [hc]
    have he : Real.exp 0.0046 ≤ 1.00462 := by cega
    have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
    calc T.clock i s * T.sigmaS2 i ≤
          (2.42 + 0.003 * (1 + 1e-5)) * (Real.exp 0.0046 * T.sigmaFlat i) :=
          mul_le_mul hcu hS2 hS2pos.le (by norm_num)
      _ ≤ 2.4343 * T.sigmaFlat i := by nlinarith

/-- After its stage each layer has nonzero wave vector, angle in `(0, π)` and angle gap to the older
layers at most `0.3124 ψ₀`. -/
theorem RInputs.orr_aux_angles {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, m ≤ k → ∀ s ∈ Ico (T.t m) t, T.xiN m s ≠ 0 ∧ T.phiAng m s ∈ Ioo 0 Real.pi ∧
      ∀ i, i < m → T.xiN i s ≠ 0 ∧ T.phiAng i s ∈ Ioo 0 Real.pi ∧ T.phiAng m s ≤ T.phiAng i s ∧
        T.phiAng i s - T.phiAng m s ≤ 0.3124 * T.psi0 (i + 1) := by
  intro m hm s hs
  obtain ⟨hE, _, _, htail, hmain⟩ := H.prelim
  obtain ⟨hidx, -, hpast, hfanP⟩ := H.past
  have hsum : ∀ i, i < m → (∀ l, i ≤ l → l < m → 0 ≤ T.delta l s ∧
      T.delta l s ≤ 0.312 * T.psi0 (l + 1)) →
      0 ≤ ∑ l ∈ Finset.Ico i m, T.delta l s ∧ ∑ l ∈ Finset.Ico i m, T.delta l s ≤
        0.3124 * T.psi0 (i + 1) := by
    intro i hi hδ
    have hmem : ∀ l ∈ Finset.Ico i m, i ≤ l ∧ l < m := fun l hl ↦ (Finset.mem_Ico.1 hl)
    refine ⟨Finset.sum_nonneg fun l hl ↦ (hδ l (hmem l hl).1 (hmem l hl).2).1, ?_⟩
    have h1 : ∑ l ∈ Finset.Ico i m, T.delta l s ≤ ∑ l ∈ Finset.Ico i m, 0.312 * T.psi0 (l + 1) :=
      Finset.sum_le_sum fun l hl ↦ (hδ l (hmem l hl).1 (hmem l hl).2).2
    have h2 : ∑ l ∈ Finset.Ico i m, T.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico i k, T.psi0 (l + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hm)
        (fun l hl _ ↦ (hE (l + 1) (by omega) (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le)
    have h3 := htail i (by omega)
    have hp := (hE (i + 1) (by omega) (by omega)).1.le
    rw [← Finset.mul_sum] at h1
    nlinarith
  rcases lt_or_ge s (T.t k) with hsk | hsk
  · obtain ⟨j, hmj, hjk, hsj⟩ := hidx m s hm ⟨hs.1, hsk⟩
    obtain ⟨hnz, _, hang, _⟩ := hfanP j hjk s hsj
    obtain ⟨hφm1, hφm2, hφm3⟩ := hang m hmj
    refine ⟨(hnz m hmj).1, hφm1, fun i hi ↦ ?_⟩
    obtain ⟨hφi1, hφi2, hφi3⟩ := hang i (by omega)
    have hdiff : T.phiAng i s - T.phiAng m s = ∑ l ∈ Finset.Ico i m, T.delta l s := by
      rw [hφi2, hφm2, hφi3, hφm3, ← Finset.sum_Ico_consecutive _ hi.le hmj]; ring
    have hδ : ∀ l, i ≤ l → l < m → 0 ≤ T.delta l s ∧ T.delta l s ≤ 0.312 * T.psi0 (l + 1) := by
      intro l _ hlm
      obtain ⟨-, -, -, -, hlo, hhi⟩ :=
        hpast l (by omega) s
            ⟨(H.prelim_aux_times.2.1 (l+1) j (by omega) (by omega)).trans hsj.1, hsk.le⟩
      have := (hE (l + 1) (by omega) (by omega)).1
      constructor <;> nlinarith
    obtain ⟨h0, h1⟩ := hsum i hi hδ
    exact ⟨(hnz i (by omega)).1, hφi1, by linarith, by linarith⟩
  · have hsI : s ∈ Ico (T.t k) t := ⟨hsk, hs.2⟩
    obtain ⟨hnz, -, hcore⟩ := hmain s hsI
    obtain ⟨-, hfanC⟩ := H.fan
    obtain ⟨-, -, hτk, -, -⟩ := hfanC s hsI
    obtain ⟨hang, -⟩ := hcore hτk
    obtain ⟨hφm1, hφm2, hφm3⟩ := hang m hm
    refine ⟨(hnz m hm).1, hφm1, fun i hi ↦ ?_⟩
    obtain ⟨hφi1, hφi2, hφi3⟩ := hang i (by omega)
    have hdiff : T.phiAng i s - T.phiAng m s = ∑ l ∈ Finset.Ico i m, T.delta l s := by
      rw [hφi2, hφm2, hφi3, hφm3, ← Finset.sum_Ico_consecutive _ hi.le hm]; ring
    have hδ : ∀ l, i ≤ l → l < m → 0 ≤ T.delta l s ∧ T.delta l s ≤ 0.312 * T.psi0 (l + 1) := by
      intro l _ hlm
      obtain ⟨-, -, -, -, hang'⟩ := H.prelim_aux_carried s hsI l (by omega)
      have := (hE (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith [hang'.1], hang'.2⟩
    obtain ⟨h0, h1⟩ := hsum i hi hδ
    exact ⟨(hnz i (by omega)).1, hφi1, by linarith, by linarith⟩

/-- `∑_{i<m} σ_i ψ₀(i + 1) ≤ 1.0446 σ_{m-1} ψ₀ m`. -/
theorem RInputsCore.orr_aux_varpi {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤
        1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  have hψ := H.psi0
  obtain ⟨fA, ρ, hG, hfA, _, hst⟩ := schedule_prefix T k hSR
  set vp : ℕ → ℝ := Tower.Schedule.varpiR fA (Tower.Schedule.steerR fA ρ) with hvp
  have hvpT : ∀ n, n ≤ k → vp n = T.psi0Sched (n + 1) * T.sigmaFlat n := by
    intro n hn
    have hf : 0 < T.frakA n := mul_pos hκ (hSR.Aflat_pos n hn)
    rw [hvp]; unfold Tower.Schedule.varpiR Tower.TowerData.psi0Sched
    rw [hst (n + 1) (by omega), hfA n hn, Nat.add_sub_cancel]
    change T.steerSched (n + 1) * T.frakA n ^ (1 / 6 : ℝ) =
      T.steerSched (n + 1) * T.frakA n ^ (-(1 / 3 : ℝ)) * Real.sqrt (κ * T.Aflat n)
    rw [show κ * T.Aflat n = T.frakA n from rfl, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hf]
    norm_num
  have hvpos : ∀ n, 0 < vp n := (Tower.Schedule.Lm_le_pos_aux fA ρ hG).2
  have hrat : ∀ n, 1 ≤ n → vp (n - 1) ≤ 1.9e-4 * vp n := by
    intro n hn
    have h := Tower.Schedule.varpi_ratio fA ρ hG n hn
    rw [div_le_iff₀ (hvpos n)] at h; exact h
  have hgeo : ∀ m, 1 ≤ m → ∑ i ∈ Finset.range m, vp i ≤ 1.0002 * vp (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp; linarith [hvpos 0]
    | succ m hm ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      have h1 := hrat m hm
      have h0 := hvpos m
      nlinarith
  intro m hm hmk
  have hterm : ∀ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤ Real.exp 4e-7 * vp i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hvpT i (by omega)]
    have h := (hψ (i + 1) (by omega) (by omega)).2.2.2
    have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
    nlinarith
  have hlast : vp (m - 1) ≤ Real.exp 0.042 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
    rw [hvpT (m - 1) (by omega), show m - 1 + 1 = m by omega]
    have h := (hψ m hm hmk).2.2.1
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
    have h2 : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h'
      exact h'
    nlinarith
  have he : Real.exp 4e-7 * 1.0002 * Real.exp 0.042 ≤ 1.0446 := by cega
  have hP : 0 ≤ T.sigmaFlat (m - 1) * T.psi0 m := mul_nonneg (Real.sqrt_nonneg _) (hψ m hm hmk).1.le
  calc ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤ ∑ i ∈ Finset.range m,
        Real.exp 4e-7 * vp i :=
        Finset.sum_le_sum hterm
    _ = Real.exp 4e-7 * ∑ i ∈ Finset.range m, vp i := by rw [Finset.mul_sum]
    _ ≤ Real.exp 4e-7 * (1.0002 * vp (m - 1)) :=
      mul_le_mul_of_nonneg_left (hgeo m hm) (Real.exp_pos _).le
    _ ≤ Real.exp 4e-7 * (1.0002 * (Real.exp 0.042 * (T.sigmaFlat (m - 1) * T.psi0 m))) := by gcongr
    _ = (Real.exp 4e-7 * 1.0002 * Real.exp 0.042) * (T.sigmaFlat (m - 1) * T.psi0 m) := by ring
    _ ≤ 1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m) := mul_le_mul_of_nonneg_right he hP

/-- `RInputsCore.orr_aux_varpi` for the full Theorem R inputs. -/
theorem RInputs.orr_aux_varpi {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤
        1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m) :=
  H.toCore.orr_aux_varpi

/-- Bounds on `[a, t)` pass to `t` for a function continuous from the left at `t`. -/
theorem RInputs.orr_aux_closure (f : ℝ → ℝ) (a t lo hi : ℝ) (hat : a < t)
    (hf : ContinuousWithinAt f (Ico a t) t) (h : ∀ u ∈ Ico a t, lo ≤ f u ∧ f u ≤ hi) :
      lo ≤ f t ∧ f t ≤ hi := by
  have : (nhdsWithin t (Ico a t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
  have hev : ∀ᶠ s in nhdsWithin t (Ico a t), lo ≤ f s ∧ f s ≤ hi :=
    eventually_nhdsWithin_of_forall h
  exact ⟨ge_of_tendsto hf (hev.mono fun s hs ↦ hs.1), le_of_tendsto hf (hev.mono fun s hs ↦ hs.2)⟩

/-- The totals of the Orr bound for layer `m`: the feed term and the jet error term times the life
of the layer are at most `1e-8` and `2.22e-8`, the shear term is at most `0.8427 ∑ incrA`, and the
increments `incrA` sum to a nonnegative number. -/
theorem RInputsCore.orr_aux_totals {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hstage : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) * (t - T.t m) ≤ 1e-8 ∧
    1.84e-8 * T.sigmaFlat (m - 1) * (t - T.t m) ≤ 2.22e-8 ∧
    0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) * (t - T.t m) ≤
      0.8427 * ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' ∧
    0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have hψ := H.psi0
  have hρ := H.rho
  have hlast := H.varsigma
  have hρm := hρ m hm1 hmk
  have hlife := H.feed_aux_life hstage m hm1 hmk
  have hrho : T.Aflat (m - 1) / T.Aflat m = (T.rho m)⁻¹ := by
    unfold Tower.TowerData.rho; rw [inv_div]
  have hρpos : 0 < T.rho m := by linarith
  have hsq : (5.2e11 : ℝ) ≤ T.rho m ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
  have hy : 0 < T.rho m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
  have hysq : T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (1 / 2 : ℝ) = T.rho m := by cas
  have he : Real.exp 0.0022 ≤ 1.0023 := by cega
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) * (t - T.t m) =
        3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ := by rw [hrho]; ring
    rw [e1]
    have h1 : 3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ ≤
        3.74 * (Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21)) * (T.rho m)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlife (by norm_num))
        (inv_pos.2 hρpos).le
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hρpos]
    nlinarith [mul_le_mul hsq hsq (by norm_num) hy.le, hysq, he, Real.exp_pos (0.0022 : ℝ)]
  · have hσrel : T.sigmaFlat (m - 1) * T.rho m ^ (1 / 2 : ℝ) = T.sigmaFlat m := by
      unfold Tower.TowerData.sigmaFlat
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (mul_nonneg hκ.le hAf1.le)]
      congr 1
      unfold Tower.TowerData.rho; field_simp
    have h1 : T.sigmaFlat (m - 1) * (t - T.t m) * T.rho m ^ (1 / 2 : ℝ) ≤
        Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21) := by nlinarith
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) * (t - T.t m) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have h2 : T.sigmaFlat (m - 1) * (t - T.t m) ≤ Real.exp 0.0022 * (1.2 + 1.21 / 5.2e11) := by
      by_contra hc
      push Not at hc
      have : Real.exp 0.0022 * (1.2 + 1.21 / 5.2e11) * T.rho m ^ (1 / 2 : ℝ) <
          T.sigmaFlat (m - 1) * (t - T.t m) * T.rho m ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right hc hy
      nlinarith [Real.exp_pos (0.0022 : ℝ)]
    nlinarith [Real.exp_pos (0.0022 : ℝ)]
  · have hera := era_length T k t hSR hstage (m + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hera
    have hsteer : T.steer m = T.steerSched m := (hSR.sched m hm1 hmk).1
    have hf : 0 < T.frakA (m - 1) := mul_pos hκ hAf1
    have hinc : ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' =
        0.945 * (T.psi0Sched m * T.sigmaFlat (m - 1)) * ∑ k' ∈ Finset.Ico m (k + 1),
          T.varsigma k' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      unfold Tower.TowerData.incrA Tower.TowerData.psi0Sched
      rw [ite_eq_right (by omega), hsteer]
      change 0.945 * T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) * T.varsigma k' =
        0.945 * (T.steerSched m * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) *
          Real.sqrt (κ * T.Aflat (m - 1))) * T.varsigma k'
      have h16 : T.frakA (m - 1) ^ (1 / 6 : ℝ) =
          T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hf]; norm_num
      rw [show κ * T.Aflat (m - 1) = T.frakA (m - 1) from rfl, Real.sqrt_eq_rpow, h16]
      ring
    have hψm := hψ m hm1 hmk
    have hSpos : 0 < T.psi0Sched m := by
      have := hψm.2.2.2; have := hψm.1; nlinarith [Real.exp_pos (4e-7 : ℝ)]
    have hςsum : 0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k' :=
      Finset.sum_nonneg fun k' hk' ↦ (hlast k' (by have := (Finset.mem_Ico.1 hk').1; omega)
        (by have := (Finset.mem_Ico.1 hk').2; omega)).1.le
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
    have he2 : 0.7944 * Real.exp 4e-7 * Real.exp 0.0022 ≤ 0.8427 * 0.945 := by cega
    rw [hinc]
    calc 0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) * (t - T.t m)
        ≤ 0.7944 * (T.sigmaFlat (m - 1) * (Real.exp 4e-7 * T.psi0Sched m)) *
            (Real.exp 0.0022 * ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by
          apply mul_le_mul _ hera (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψm.2.2.2 hσ0) (by norm_num)
      _ = (0.7944 * Real.exp 4e-7 * Real.exp 0.0022) *
            ((T.psi0Sched m * T.sigmaFlat (m - 1)) *
              ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by ring
      _ ≤ (0.8427 * 0.945) * ((T.psi0Sched m * T.sigmaFlat (m - 1)) *
          ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') :=
          mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = 0.8427 * (0.945 * (T.psi0Sched m * T.sigmaFlat (m - 1)) *
          ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by
          linarith
  · refine Finset.sum_nonneg fun k' hk' ↦ ?_
    have hk'' := Finset.mem_Ico.1 hk'
    have hsteer : T.steer m = T.steerSched m := (hSR.sched m hm1 hmk).1
    unfold Tower.TowerData.incrA
    rw [ite_eq_right (by omega), hsteer]
    obtain ⟨fA, ρ', hG, -, -, hst⟩ := schedule_prefix T k hSR
    have hst' : 0 < T.steerSched m := by
      rw [← hst m (by omega)]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 m
    have hς := (hlast k' (by omega) (by omega)).1
    have hfr : 0 ≤ T.frakA (m - 1) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (mul_pos hκ hAf1).le _
    positivity

/-- `RInputsCore.orr_aux_totals` for the full Theorem R inputs. -/
theorem RInputs.orr_aux_totals {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) * (t - T.t m) ≤ 1e-8 ∧
    1.84e-8 * T.sigmaFlat (m - 1) * (t - T.t m) ≤ 2.22e-8 ∧
    0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) * (t - T.t m) ≤
      0.8427 * ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' ∧
    0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' :=
  H.toCore.orr_aux_totals H.durations.2.1 m hm1 hmk

/-- The logarithmic rates of `A_m` and `Θ_m` exist after `T.t m`, `|rΘ| ≤ 3.74 σ_m A_{m-1} / A_m`,
and `rA` lies between `rΘ - 1.84e-8 σ_{m-1}` and `rΘ + 0.7944 σ_{m-1} ψ₀ + 1.84e-8 σ_{m-1}`. -/
theorem RInputs.orr_aux_rate {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : RecipeKin κ (T.P m).M (T.bg m t)) (hK : T.IsKinOn m t R) (hwf : (T.bg m t).WellFormed)
    (hA4 : 0 < T.Aflat4 m) :
    ∀ s ∈ Ioo (T.t m) t, T.Theta m s ≠ 0 ∧ T.xi m s ≠ 0 ∧ ∃ rA rΘ : ℝ,
      HasDerivAt (fun x ↦ Real.log (T.Agrad m x)) rA s ∧
      HasDerivAt (fun x ↦ Real.log (T.Theta m x)) rΘ s ∧
      |rΘ| ≤ 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) ∧
      rΘ - 1.84e-8 * T.sigmaFlat (m - 1) ≤ rA ∧
      rA ≤ rΘ + 0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) + 1.84e-8 * T.sigmaFlat (m - 1) := by
  intro s hs
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  obtain ⟨-, hσmono, -⟩ := aflat_chain T k hSR.toStateCore
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have hramp := hSR.ramp_end m hm1 hmk
  have hsI : s ∈ Icc (T.tIn m) t := ⟨htin.trans hs.1.le, hs.2.le⟩
  obtain ⟨hT, -, _⟩ := xiN_transport T m hm1 t R hK hwf
  have hξ := hT s hsI
  obtain ⟨-, -, -, -, hode⟩ := amp_ode T m hm1 hκ hA4 t R hK hwf
  obtain ⟨hΘd, -⟩ := hode s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨hΘ0, hxi, hrΘ⟩ := H.feed_aux_rate m hm1 hmk s hs
  have hN := amp_ode_aux_N_pos T m
  obtain ⟨h0, hφm, hang⟩ := H.orr_aux_angles m hmk s ⟨hs.1.le, hs.2⟩
  have hψm := (H.prelim.1 m hm1 hmk)
  have hjets : ∀ i < m, Tower.SiteJetBounds T (T.epsJ Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩
  have heps : ∀ i < m, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  obtain ⟨hε0, hε1, hε2⟩ := epsUpTo_le (T.epsJ Cε) _ (k + 1) H.abs m (by omega)
  have hΩ : ∀ i < m, 0 ≤ T.Omega i s ∧ T.Omega i s ≤ 2.4343 * T.sigmaFlat i := fun i hi ↦ by
    obtain ⟨h1, h2⟩ :=
      H.orr_aux_Omega i (by omega) s ⟨(hle (i + 1) m (by omega) hmk).trans hs.1.le, hs.2⟩
    exact ⟨h1.le, h2⟩
  obtain ⟨r, hr, hlo, hhi⟩ :=
    logAgrad_rate_bounds T m (T.epsJ Cε) (S := Icc (T.tIn m) t) hξ hΘd.hasDerivWithinAt
    hΘ0 hN h0 hjets heps (fun i hi ↦ hσmono i (m - 1) (by omega) (by omega)) hφm
    (fun i hi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hang i hi
      refine ⟨h1, h2, h3, h4.trans ?_⟩
      have := (H.prelim.1 (i + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three])
    (fun i hi ↦ (hΩ i hi).1)
  have hmem : Icc (T.tIn m) t ∈ nhds s := Icc_mem_nhds (lt_of_le_of_lt htin hs.1) hs.2
  refine ⟨hΘ0, hxi, r, _, hr.hasDerivAt hmem, hΘd.log hΘ0, hrΘ, ?_, ?_⟩
  · have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
    nlinarith
  · have hsum : ∑ i ∈ Finset.range m, T.Omega i s * Real.sin (T.phiAng i s - T.phiAng m s) ≤
        0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
      calc ∑ i ∈ Finset.range m, T.Omega i s * Real.sin (T.phiAng i s - T.phiAng m s)
          ≤ ∑ i ∈ Finset.range m, (2.4343 * 0.3124) * (T.sigmaFlat i * T.psi0 (i + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.1 hi
            obtain ⟨-, -, h3, h4⟩ := hang i hi'
            obtain ⟨_, hΩ1⟩ := hΩ i hi'
            have hx : 0 ≤ T.phiAng i s - T.phiAng m s := by linarith
            have hsin := Real.sin_le hx
            have hsin0 : 0 ≤ Real.sin (T.phiAng i s - T.phiAng m s) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hx (by grind)
            have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
            calc T.Omega i s * Real.sin (T.phiAng i s - T.phiAng m s) ≤
                  (2.4343 * T.sigmaFlat i) * (0.3124 * T.psi0 (i + 1)) :=
                  mul_le_mul hΩ1 (hsin.trans h4) hsin0 (by positivity)
              _ = (2.4343 * 0.3124) * (T.sigmaFlat i * T.psi0 (i + 1)) := by ring
        _ = (2.4343 * 0.3124) * ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) := by
          rw [Finset.mul_sum]
        _ ≤ (2.4343 * 0.3124) * (1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m)) :=
            mul_le_mul_of_nonneg_left (H.orr_aux_varpi m hm1 hmk) (by norm_num)
        _ ≤ 0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
            have : 0 ≤ T.sigmaFlat (m - 1) * T.psi0 m := mul_nonneg (Real.sqrt_nonneg _) hψm.1.le
            nlinarith
    nlinarith

/-- The Orr bound for one layer on `[T.t m, t)`: `log A_m - log A_m^{flat}` and the change of
`log |ξ_m|` lie between `-3.22e-8` and `0.8427 ∑ incrA + 3.22e-8`, with continuity and nonvanishing
of the amplitude, wave vector and temperature amplitude. -/
theorem RInputs.orr_aux_layer {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    (∀ u ∈ Ico (T.t m) t,
      -3.22e-8 ≤ Real.log (T.Agrad m u) - Real.log (T.Aflat m) ∧
      Real.log (T.Agrad m u) - Real.log (T.Aflat m) ≤
        0.8427 * (∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k') + 3.22e-8) ∧
    (∀ a ∈ Ico (T.t m) t, ∀ b ∈ Ico a t,
      -2.22e-8 ≤ Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖ ∧
      Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖ ≤
        0.8427 * (∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k') + 2.22e-8) ∧
    ContinuousOn (T.Agrad m) (Icc (T.t m) t) ∧ ContinuousOn (fun u ↦ ‖T.xi m u‖) (Icc (T.t m) t) ∧
    (∀ s ∈ Ico (T.t m) t, 0 < T.Agrad m s ∧ T.xi m s ≠ 0 ∧ T.Theta m s ≠ 0) := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf := hSR.Aflat_pos m hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  obtain ⟨R, hK, hwf, hAfl⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm1 hmk
  have hAf4 : (T.bg m t).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htin.trans htm)]
  have hA4 : 0 < T.Aflat4 m := by rw [← hAf4]; linarith
  obtain ⟨-, hξc, hAc, hΘc, -, -⟩ := reduced_continuity T m hm1 hκ hA4 t R hK hwf
  have hAc' := hAc.mono (Icc_subset_Icc_left htin)
  have hξc' := hξc.mono (Icc_subset_Icc_left htin)
  have hpos : ∀ s ∈ Ico (T.t m) t, 0 < T.Agrad m s ∧ T.xi m s ≠ 0 ∧ T.Theta m s ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
      have hA := (H.feed_aux_Apast m hmk (T.t m) ⟨le_rfl, hle m k hmk le_rfl⟩).1
      have hp : 0 < T.Agrad m (T.t m) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hA
      unfold Tower.TowerData.Agrad at hp
      exact ⟨by unfold Tower.TowerData.Agrad; exact hp,
        fun h0 ↦ by rw [h0, norm_zero, mul_zero] at hp; exact lt_irrefl _ hp,
        fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hp; exact lt_irrefl _ hp⟩
    · obtain ⟨hΘ, hx, -⟩ := H.feed_aux_rate m hm1 hmk s ⟨h, hs.2⟩
      exact ⟨by unfold Tower.TowerData.Agrad; exact mul_pos (abs_pos.2 hΘ) (norm_pos_iff.2 hx),
          hx, hΘ⟩
  obtain ⟨hKΘ, hc1, hcM, hSm0⟩ := H.orr_aux_totals m hm1 hmk
  set KΘ := 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m)
  set c1 := 1.84e-8 * T.sigmaFlat (m - 1)
  set cM := 0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m)
  set Sm := ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k'
  have hKΘ0 : 0 ≤ KΘ := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (div_nonneg (hSR.Aflat_pos (m - 1) (by omega)).le hAf.le)
  have hc10 : 0 ≤ c1 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hcM0 : 0 ≤ cM :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (H.prelim.1 m hm1 hmk).1.le)
  have hint : ∀ a ∈ Ico (T.t m) t, ∀ b ∈ Ico a t,
      (-(KΘ + c1) * (b - a) ≤ Real.log (T.Agrad m b) - Real.log (T.Agrad m a) ∧
        Real.log (T.Agrad m b) - Real.log (T.Agrad m a) ≤ (KΘ + cM + c1) * (b - a)) ∧
      (-c1 * (b - a) ≤ Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖ ∧
        Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖ ≤ (cM + c1) * (b - a)) := by
    intro a ha b hb
    have hab : a ≤ b := hb.1
    have hsub : Icc a b ⊆ Ico (T.t m) t := fun x hx ↦ ⟨ha.1.trans hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hne : ∀ x ∈ Icc a b, T.Agrad m x ≠ 0 := fun x hx ↦ (hpos x (hsub hx)).1.ne'
    have hneΘ : ∀ x ∈ Icc a b, T.Theta m x ≠ 0 := fun x hx ↦ (hpos x (hsub hx)).2.2
    have hcontA : ContinuousOn (fun x ↦ Real.log (T.Agrad m x)) (Icc a b) :=
      (hAc'.mono (fun x hx ↦ ⟨(hsub hx).1, (hsub hx).2.le⟩)).log hne
    have hcontG : ContinuousOn (fun x ↦
        Real.log (T.Agrad m x) - Real.log (T.Theta m x)) (Icc a b) :=
      hcontA.sub (((hΘc.mono (Icc_subset_Icc_left htin)).mono (fun x hx ↦
        ⟨(hsub hx).1, (hsub hx).2.le⟩)).log hneΘ)
    have hrates : ∀ x ∈ Ioo a b, ∃ rA rΘ : ℝ,
        HasDerivAt (fun x ↦ Real.log (T.Agrad m x)) rA x ∧
        HasDerivAt (fun x ↦ Real.log (T.Theta m x)) rΘ x ∧
        |rΘ| ≤ KΘ ∧ rΘ - c1 ≤ rA ∧ rA ≤ rΘ + cM + c1 := by
      intro x hx
      obtain ⟨-, -, rA, rΘ, h1, h2, h3, h4, h5⟩ := H.orr_aux_rate m hm1 hmk R hK hwf hA4 x
        ⟨lt_of_le_of_lt ha.1 hx.1, lt_trans hx.2 hb.2⟩
      exact ⟨rA, rΘ, h1, h2, h3, h4, h5⟩
    have hA := increment_of_rate (fun x ↦ Real.log (T.Agrad m x)) a b (-(KΘ + c1))
        (KΘ + cM + c1) hcontA
      (fun x hx ↦ by grind) b ⟨hab, le_rfl⟩
    have hG := increment_of_rate (fun x ↦ Real.log (T.Agrad m x) - Real.log (T.Theta m x)) a b
        (-c1) (cM + c1)
      hcontG (fun x hx ↦ by
        obtain ⟨rA, rΘ, h1, h2, -, h4, h5⟩ := hrates x hx
        exact ⟨rA - rΘ, h1.sub h2, by linarith, by linarith⟩) b ⟨hab, le_rfl⟩
    have hlogxi : ∀ x ∈ Icc a b, Real.log ‖T.xi m x‖ = Real.log (T.Agrad m x) -
        Real.log (T.Theta m x) := by
      intro x hx
      obtain ⟨-, hx0, hΘ0⟩ := hpos x (hsub hx)
      unfold Tower.TowerData.Agrad
      rw [Real.log_mul (abs_ne_zero.2 hΘ0) (norm_ne_zero_iff.2 hx0), Real.log_abs]; ring
    rw [hlogxi a ⟨le_rfl, hab⟩, hlogxi b ⟨hab, le_rfl⟩]
    exact ⟨hA, hG⟩
  refine ⟨fun u hu ↦ ?_, fun a ha b hb ↦ ?_, hAc', hξc', hpos⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hint (T.t m) ⟨le_rfl, lt_of_le_of_lt hu.1 hu.2⟩ u hu
    have hlen : u - T.t m ≤ t - T.t m := by linarith [hu.2]
    have e0 : T.Aflat m = T.Agrad m (T.t m) := rfl
    rw [e0]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlen (add_nonneg hKΘ0 hc10)]
    · nlinarith [mul_le_mul_of_nonneg_left hlen (add_nonneg (add_nonneg hKΘ0 hcM0) hc10)]
  · obtain ⟨-, h1, h2⟩ := hint a ha b hb
    have hlen : b - a ≤ t - T.t m := by linarith [hb.2, ha.1]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlen hc10]
    · nlinarith [mul_le_mul_of_nonneg_left hlen (add_nonneg hcM0 hc10)]

/-- The Orr bound. For every layer `m ≤ k` and `u ∈ [T.t k, t]`, `A_m(u) / A_m^{flat}` lies in
`[e^{-0.9725e-6}, e^{0.008 (1 + 1e-5) + 1e-6}]` with logarithm at most `(1 + η) ∑ incrA + 4e-8`. The
wave vector norm changes by at most `e^{0.1231}` forward and `e^{1e-6}` backward in time. -/
theorem RInputs.orr {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, m ≤ k →
      (∀ u ∈ Icc (T.t k) t,
        Real.exp (-(0.9725e-6)) ≤ T.Agrad m u / T.Aflat m ∧
        T.Agrad m u / T.Aflat m ≤ Real.exp (0.008 * (1 + 1e-5) + 1e-6) ∧
        Real.log (T.Agrad m u / T.Aflat m) ≤
          (1 + ηrel) * (∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k') + 4e-8) ∧
      (∀ s ∈ Icc (T.t m) t, ∀ u ∈ Icc s t,
        ‖T.xi m s‖ ≤ Real.exp 1e-6 * ‖T.xi m u‖ ∧ ‖T.xi m u‖ ≤ Real.exp 0.1231 * ‖T.xi m s‖) := by
  intro m hm
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf := hSR.Aflat_pos m hm
  have htm : T.t m ≤ t := (hle m k hm le_rfl).trans htk
  have hA6 : (1 + ηrel) * (∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k') ≤ 0.008 * (1 + 1e-5) := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0
      have : ∑ k' ∈ Finset.Ico 0 (k + 1), T.incrA 0 k' = 0 :=
        Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
      rw [this]; unfold Tower.TowerData.ηrel; norm_num
    · exact (schedule_sizes T k Cg H.state).2.2.2.2.2.1 m h1 hm
  have hη1 : (1 : ℝ) ≤ 1 + ηrel := by unfold Tower.TowerData.ηrel; norm_num
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · subst h0
    have hA0 : ∀ u, T.Agrad 0 u = T.Aflat 0 := fun u ↦ by
      rw [(RInputs.prelim_aux_base_data T u).2.2.1, schedule_prefix_aux_aflat0]
    have hx0 : ∀ u, ‖T.xi 0 u‖ = T.base.N0 := fun u ↦ by
      unfold Tower.TowerData.xi
      rw [norm_smul, (RInputs.prelim_aux_base_data T u).1, mul_one]
      unfold Tower.TowerData.N; simp [abs_of_pos T.base.N0_pos]
    have hsum0 : ∑ k' ∈ Finset.Ico 0 (k + 1), T.incrA 0 k' = 0 :=
      Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
    refine ⟨fun u _ ↦ ?_, fun s _ u _ ↦ ?_⟩
    · rw [hA0 u, div_self hAf.ne', hsum0]
      refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num), ?_⟩
      rw [Real.log_one]; unfold Tower.TowerData.ηrel; norm_num
    · rw [hx0 s, hx0 u]
      have hN := T.base.N0_pos
      exact ⟨by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e-6 by norm_num)],
        by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 0.1231 by norm_num)]⟩
  · obtain ⟨hwinA, hpair, hAc, hξc, hpos⟩ := H.orr_aux_layer m hm1 hm
    have hSm0 := (H.orr_aux_totals m hm1 hm).2.2.2
    set Sm := ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k'
    have hF : ∀ u ∈ Ico (T.t m) t,
        Real.exp (-3.22e-8) ≤ T.Agrad m u / T.Aflat m ∧ T.Agrad m u / T.Aflat m ≤
          Real.exp (0.8427 * Sm + 3.22e-8) := by
      intro u hu
      obtain ⟨h1, h2⟩ := hwinA u hu
      have hAu := (hpos u hu).1
      have e1 : T.Agrad m u / T.Aflat m =
          Real.exp (Real.log (T.Agrad m u) - Real.log (T.Aflat m)) := by
        rw [Real.exp_sub, Real.exp_log hAu, Real.exp_log hAf]
      rw [e1]; exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
    have hFt : ∀ u ∈ Icc (T.t m) t,
        Real.exp (-3.22e-8) ≤ T.Agrad m u / T.Aflat m ∧ T.Agrad m u / T.Aflat m ≤
          Real.exp (0.8427 * Sm + 3.22e-8) := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hlt' | heq
      · exact hF u ⟨hu.1, hlt'⟩
      · subst heq
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0, show T.Agrad m (T.t m) = T.Aflat m from rfl, div_self hAf.ne']
          exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by positivity)⟩
        · exact RInputs.orr_aux_closure (fun x ↦ T.Agrad m x / T.Aflat m) (T.t m) u _ _ h0
            (((hAc u ⟨hu.1, le_rfl⟩).div_const _).mono (fun x hx ↦ ⟨hx.1, hx.2.le⟩)) hF
    refine ⟨fun u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hFt u ⟨(hle m k hm le_rfl).trans hu.1, hu.2⟩
      have hup : 0.8427 * Sm + 3.22e-8 ≤ (1 + ηrel) * Sm + 4e-8 := by nlinarith
      refine ⟨le_trans (Real.exp_le_exp.2 (by norm_num)) h1,
        h2.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
      have hFpos : 0 < T.Agrad m u / T.Aflat m := lt_of_lt_of_le (Real.exp_pos _) h1
      rw [Real.log_le_iff_le_exp hFpos]
      exact h2.trans (Real.exp_le_exp.2 hup)
    · have hbound : 0.8427 * Sm + 2.22e-8 ≤ 0.1231 := by nlinarith
      have hpair' : ∀ a ∈ Ico (T.t m) t, ∀ b ∈ Ico a t,
          ‖T.xi m a‖ ≤ Real.exp 1e-6 * ‖T.xi m b‖ ∧ ‖T.xi m b‖ ≤ Real.exp 0.1231 * ‖T.xi m a‖ := by
        intro a ha b hb
        obtain ⟨h1, h2⟩ := hpair a ha b hb
        have ha0 := norm_pos_iff.2 (hpos a ha).2.1
        have hb0 := norm_pos_iff.2 (hpos b ⟨ha.1.trans hb.1, hb.2⟩).2.1
        have e1 : ‖T.xi m b‖ = Real.exp (Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖) *
            ‖T.xi m a‖ := by
          rw [Real.exp_sub, Real.exp_log hb0, Real.exp_log ha0]; field_simp
        constructor
        · have : ‖T.xi m a‖ = Real.exp (-(Real.log ‖T.xi m b‖ - Real.log ‖T.xi m a‖)) *
              ‖T.xi m b‖ := by
            rw [Real.exp_neg, Real.exp_sub, Real.exp_log hb0, Real.exp_log ha0]; field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hb0.le
        · rw [e1]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) ha0.le
      rcases lt_or_eq_of_le hu.2 with hut | hut
      · exact hpair' s ⟨hs.1, lt_of_le_of_lt hu.1 hut⟩ u ⟨hu.1, hut⟩
      · subst hut
        rcases lt_or_eq_of_le hu.1 with hsu | hsu
        · have hcw : ContinuousWithinAt (fun x ↦ ‖T.xi m x‖) (Ico s u) u :=
            (hξc u ⟨hs.1.trans hu.1, le_rfl⟩).mono (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)
          have h1 := RInputs.orr_aux_closure (fun x ↦ ‖T.xi m x‖) s u
            (Real.exp (-(1e-6 : ℝ)) * ‖T.xi m s‖) (Real.exp 0.1231 * ‖T.xi m s‖) hsu hcw
            (fun b hb ↦ by
              obtain ⟨q1, q2⟩ := hpair' s ⟨hs.1, hsu⟩ b hb
              refine ⟨?_, q2⟩
              have : Real.exp (-(1e-6 : ℝ)) * ‖T.xi m s‖ ≤
                  Real.exp (-(1e-6 : ℝ)) * (Real.exp 1e-6 * ‖T.xi m b‖) :=
                mul_le_mul_of_nonneg_left q1 (Real.exp_pos _).le
              rw [← mul_assoc, ← Real.exp_add, show (-(1e-6 : ℝ)) + 1e-6 =
                  0 by norm_num, Real.exp_zero,
                one_mul] at this
              exact this)
          refine ⟨?_, h1.2⟩
          have := mul_le_mul_of_nonneg_left h1.1 (Real.exp_pos (1e-6 : ℝ)).le
          rw [← mul_assoc, ← Real.exp_add, show (1e-6 : ℝ) + -(1e-6) = 0 by norm_num,
              Real.exp_zero, one_mul] at this
          exact this
        · subst hsu
          exact ⟨by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e-6 by norm_num),
                      norm_nonneg (T.xi m s)],
            by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 0.1231 by norm_num),
                norm_nonneg (T.xi m s)]⟩

/-- Under the Theorem R inputs the amplitudes of each layer are continuous, and the base wave vector
is nonzero with unit direction. -/
theorem RInputs.strainH2_aux_cont {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ i, 1 ≤ i → i ≤ k → ContinuousOn (T.Theta i) (Icc (T.tIn i) t) ∧
      ContinuousOn (T.Omega i) (Icc (T.tIn i) t) ∧
        ContinuousOn (fun u ↦ ‖T.xi i u‖) (Icc (T.tIn i) t) ∧
        (∀ u ∈ Icc (T.tIn i) t, T.xiN i u ≠ 0 ∧ T.xi i u ≠ 0)) ∧
    ContinuousOn (T.Omega 0) (Icc 0 t) ∧ (∀ u, T.xi 0 u ≠ 0 ∧ ‖unitVec (T.xi 0 u)‖ = 1) := by
  have hκ := H.prelim_aux_kpos
  have hk := H.hk
  obtain ⟨-, hle, htk, -⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := H.state.1.t_zero
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hik
    obtain ⟨R, hK, hwf, hAf1⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ i hi hik
    have htIn : T.tIn i ≤ t := (hle (i - 1) k (by omega) le_rfl).trans htk
    have hA4 : 0 < T.Aflat4 i := by
      have : (T.bg i t).Aflat = T.Aflat4 i := by
        simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
            Tower.TowerData.bg,
          min_self, min_eq_left htIn]
      linarith
    obtain ⟨hΘ, hΩ, -⟩ := amp_ode T i hi hκ hA4 t R hK hwf
    obtain ⟨-, hnorm, -⟩ := reduced_continuity T i hi hκ hA4 t R hK hwf
    obtain ⟨-, -, hne⟩ := xiN_transport T i hi t R hK hwf
    exact ⟨hΘ, hΩ, hnorm, fun u hu ↦
        ⟨hne u hu, smul_ne_zero (amp_ode_aux_N_pos T i).ne' (hne u hu)⟩⟩
  · obtain ⟨R, _, hwf1, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ 1 le_rfl hk
    have hψc : ContinuousOn T.ψ (Icc 0 t) := by
      have h := hwf1.smoothψ.continuousOn
      have htin : (T.bg 1 t).tIn = 0 := by cas
      have hτ : (T.bg 1 t).τ = t := rfl
      rw [htin, hτ] at h
      refine (h.congr fun s hs ↦ ?_)
      change T.ψ s = T.ψ (min s t)
      rw [min_eq_left hs.2]
    have hsinc : ContinuousOn (fun τ ↦ Real.sin (T.ψ τ)) (Icc 0 t) :=
      Real.continuous_sin.comp_continuousOn hψc
    have hΩdef : T.Omega 0 = fun s ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..s, Real.sin (T.ψ τ) := by rfl
    have h0t : (0 : ℝ) ≤ t := by rw [← ht0]; exact (hle 0 k (by omega) le_rfl).trans htk
    have hint : IntervalIntegrable (fun τ ↦ Real.sin (T.ψ τ)) MeasureTheory.volume 0 t :=
      (hsinc.mono (by rw [Set.uIcc_of_le h0t])).intervalIntegrable
    have hFc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.ψ τ)) (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume) hint
        (by rw [Set.uIcc_of_le h0t]; exact ⟨le_rfl, h0t⟩)
      rwa [Set.uIcc_of_le h0t] at h
    rw [hΩdef]
    exact (continuousOn_const.mul hFc)
  · intro u
    obtain ⟨hn1, -, -, -⟩ := RInputs.prelim_aux_base_data T u
    have hne : T.xiN 0 u ≠ 0 := by
      intro h; rw [h, norm_zero] at hn1; norm_num at hn1
    have hxi : T.xi 0 u ≠ 0 := smul_ne_zero (amp_ode_aux_N_pos T 0).ne' hne
    exact ⟨hxi, Tower.frame2D_facts_aux_unit_norm _ hxi⟩

/-- The lever clocks of the older layers are at most `3.3 σ_i`, and at most
`(2.42 + 0.0031) σ_{S2,i}` during stage `k`. -/
theorem RInputs.strainH2_aux_Omega {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ i, i + 1 ≤ k → ∀ u ∈ Icc (T.t i) t,
      |T.Omega i u| ≤ 3.3 * T.sigmaFlat i ∧
          (T.t k ≤ u → |T.Omega i u| ≤ (2.42 + 0.0031) * T.sigmaS2 i) := by
  intro i hi u hu
  obtain ⟨-, hle, _, -⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hS2le, hS2pos⟩ := H.past.2.1 i hi
  have he : Real.exp 0.0046 ≤ 1.005 := by cega
  have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
  by_cases hku : T.t k ≤ u
  · obtain ⟨-, -, -, hclk, hpos⟩ := H.torque i hi u ⟨hku, hu.2⟩
    have hΩ : T.Omega i u ≤ (2.42 + 0.003 * (1 + 1e-5)) * T.sigmaS2 i := by
      have := (div_le_iff₀ hS2pos).1 hclk
      exact this
    rw [abs_of_pos hpos]
    constructor
    · calc T.Omega i u ≤ (2.42 + 0.003 * (1 + 1e-5)) * T.sigmaS2 i := hΩ
        _ ≤ (2.42 + 0.003 * (1 + 1e-5)) * (Real.exp 0.0046 * T.sigmaFlat i) :=
            mul_le_mul_of_nonneg_left hS2le (by norm_num)
        _ ≤ 3.3 * T.sigmaFlat i := by nlinarith
    · intro _; exact hΩ.trans (mul_le_mul_of_nonneg_right (by norm_num) hS2pos.le)
  · push Not at hku
    refine ⟨?_, fun h ↦ absurd h (not_le.2 hku)⟩
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      have h := H.state.1.abs_Om0_le u ⟨by rw [← ht0]; exact hu.1, hku.le⟩
      have hΩ : T.Omega 0 u = T.Om0 u := by simp [Tower.TowerData.Omega]
      have hσ : T.sigmaFlat 0 = Real.sqrt (κ * T.base.A0) := by
        unfold Tower.TowerData.sigmaFlat; rw [schedule_prefix_aux_aflat0]
      rw [hΩ, hσ]; exact h
    · exact (H.state.2.L i hi1 (by omega)).Omega_le u
          ⟨(hle (i - 1) i (by omega) (by omega)).trans hu.1, hku.le⟩ hu.1

/-- The class `M` gradient with rate `a` and unit vectors has operator norm at most `|a| + ∑ |Ωᵢ|`.
-/
theorem RInputs.strainH2_aux_opnorm (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ)
    (hv : ∀ i < m, ‖v i‖ = 1) :
    ‖classMGradient a Ωv v m‖ ≤ |a| + ∑ i ∈ Finset.range m, |Ωv i| := by
  unfold classMGradient
  have hJ : ‖Jop‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [classM_rates_J_aux, Tower.frame2D_facts_aux_norm_perp, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hJ
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' := Finset.mem_range.1 hi
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      Tower.frame2D_facts_aux_norm_perp, hv i hi', mul_one, mul_one]

/-- The stirrer angle is differentiable on `[0, t]` with continuous derivative and `|ψ'| ≤ 1`. -/
private theorem RInputs.strainH2_aux_steer {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ u ∈ Icc 0 t, HasDerivWithinAt T.ψ (deriv T.ψ u) (Icc 0 t) u) ∧
    ContinuousOn (deriv T.ψ) (Icc 0 t) ∧
    (∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.ψ u) ∧ ∀ u ∈ Icc 0 t, |deriv T.ψ u| ≤ 1 := by
  have hk := H.hk
  obtain ⟨ht₀, _, htk, -⟩ := H.prelim_aux_times
  obtain ⟨-, -, -, -, ⟨_, hdk, hdt⟩, -, -⟩ := isPartialRun_pins _ _ _ _ _ _ H.run
  rw [← ht₀ k le_rfl] at hdk
  obtain ⟨R, _, hwf1, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ 1 le_rfl hk
  exact steering_facts T k t Cg H.state H.base hwf1 H.cls htk hdt

/-- The site gradient of layer `m`: the jet errors sum to at most `1.84e-8 σ_{m-1}`, and
`‖Dlt m‖ + |Ω_{m-1}| ≤ 1 + 6.7 σ_{m-1}`. -/
theorem RInputs.strainH2_aux_Dlt {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : 1 ≤ m)
    (hmk : m ≤ k) :
    (∑ i ∈ Finset.range m, T.epsJ Cε i * T.sigmaFlat i ≤ 1.84e-8 * T.sigmaFlat (m - 1)) ∧
    ∀ u ∈ Icc (T.tIn m) t, ‖T.Dlt m u - DM T m u‖ ≤ ∑ i ∈ Finset.range m,
      T.epsJ Cε i * T.sigmaFlat i ∧
      ‖T.Dlt m u‖ + |T.Omega (m - 1) u| ≤ 1 + 6.7 * T.sigmaFlat (m - 1) := by
  have hκ := H.prelim_aux_kpos
  obtain ⟨-, hle, _, -⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, -, hbase⟩ := H.strainH2_aux_cont
  obtain ⟨-, -, -, hvel⟩ := H.strainH2_aux_steer
  obtain ⟨-, hσmono, hσsum⟩ := aflat_chain T k H.state.1.toStateCore
  have hσ0 : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have heps0 : ∀ i, i ≤ k → 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  have hεsum : ∑ i ∈ Finset.range m, T.epsJ Cε i ≤ 1.84e-8 := by
    have h1 : ∑ i ∈ Finset.range m, T.epsJ Cε i ≤ ∑ i ∈ Finset.range (k + 1), T.epsJ Cε i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i hi _ ↦ heps0 i (by have := Finset.mem_range.1 hi; omega))
    have h2 := H.abs.2.2
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)] at h2
    linarith
  have hεσ : ∑ i ∈ Finset.range m, T.epsJ Cε i * T.sigmaFlat i ≤ 1.84e-8 * T.sigmaFlat (m - 1) := by
    calc ∑ i ∈ Finset.range m, T.epsJ Cε i * T.sigmaFlat i
        ≤ ∑ i ∈ Finset.range m, T.epsJ Cε i * T.sigmaFlat (m - 1) := Finset.sum_le_sum fun i hi ↦ by
          have hi' := Finset.mem_range.1 hi
          exact mul_le_mul_of_nonneg_left (hσmono i (m - 1) (by omega) (by omega))
              (heps0 i (by omega))
      _ = (∑ i ∈ Finset.range m, T.epsJ Cε i) * T.sigmaFlat (m - 1) := by rw [Finset.sum_mul]
      _ ≤ 1.84e-8 * T.sigmaFlat (m - 1) := mul_le_mul_of_nonneg_right hεsum (hσ0 _)
  refine ⟨hεσ, fun u hu ↦ ?_⟩
  have htiu : ∀ i, i + 1 ≤ m → T.t i ≤ u :=
    fun i hi ↦ (hle i (m - 1) (by omega) (by omega)).trans hu.1
  have h0u : 0 ≤ u := by rw [← ht0]; exact htiu 0 (by omega)
  have hjets : ∀ i < m, Tower.SiteJetBounds T (T.epsJ Cε) i u := fun i hi ↦
    H.jets i (by omega) u ⟨htiu i hi, hu.2⟩
  have hE := (site_coefficients_perturbed T (T.epsJ Cε) m u hjets).1
  refine ⟨hE, ?_⟩
  have hv : ∀ i < m, ‖unitVec (T.xi i u)‖ = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase u).2
    · exact Tower.frame2D_facts_aux_unit_norm _
        ((hlay i hi1 (by omega)).2.2.2 u
          ⟨(hle (i - 1) (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).2
  have hDM : ‖DM T m u‖ ≤ |deriv T.ψ u| + ∑ i ∈ Finset.range m, |T.Omega i u| :=
    RInputs.strainH2_aux_opnorm _ _ _ m hv
  have hΩi : ∑ i ∈ Finset.range m, |T.Omega i u| ≤ 3.3 * ((1 + 2e-5) * T.sigmaFlat (m - 1)) := by
    calc ∑ i ∈ Finset.range m, |T.Omega i u| ≤ ∑ i ∈ Finset.range m, 3.3 * T.sigmaFlat i :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' := Finset.mem_range.1 hi
            exact (H.strainH2_aux_Omega i (by omega) u ⟨htiu i (by omega), hu.2⟩).1
      _ = 3.3 * ∑ i ∈ Finset.range m, T.sigmaFlat i := by rw [Finset.mul_sum]
      _ ≤ 3.3 * ((1 + 2e-5) * T.sigmaFlat (m - 1)) :=
        mul_le_mul_of_nonneg_left (hσsum m hm (by omega)) (by norm_num)
  have hΩm : |T.Omega (m - 1) u| ≤ 3.3 * T.sigmaFlat (m - 1) :=
    (H.strainH2_aux_Omega (m - 1) (by omega) u ⟨htiu (m - 1) (by omega), hu.2⟩).1
  have hψ1 : |deriv T.ψ u| ≤ 1 := hvel u ⟨h0u, hu.2⟩
  have hD : ‖T.Dlt m u‖ ≤ ‖DM T m u‖ + ‖T.Dlt m u - DM T m u‖ := by
    have := norm_add_le (DM T m u) (T.Dlt m u - DM T m u)
    rwa [add_sub_cancel] at this
  have hσm := hσ0 (m - 1)
  linarith

/-- The strain of layer `m` from its start to `t` is at most `5.25 + 5.7 / ψ₀`. -/
theorem RInputs.strainH2_aux_strain {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : 1 ≤ m)
    (hmk : m ≤ k) :
    ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T.Omega i τ|) (Icc (T.tIn m) t) ∧
    (∀ s u, T.tIn m ≤ s → s ≤ u → u ≤ t → 0 ≤ T.strain m s u ∧
      T.strain m s u ≤ T.strain m (T.tIn m) t) ∧
    T.strain m (T.t k) t ≤ (1 + ηrel) * T.incrLambda m k ∧
    T.strain m (T.tIn m) t ≤ 5.25 + 5.7 / T.psi0 m := by
  have hκ := H.prelim_aux_kpos
  have hk := H.hk
  obtain ⟨-, hle, htk, -⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, hbase, -⟩ := H.strainH2_aux_cont
  obtain ⟨-, _, hσsum⟩ := aflat_chain T k H.state.1.toStateCore
  have hσ0 : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have htInk : T.tIn m ≤ T.t k := hle (m - 1) k (by omega) le_rfl
  have htIn0 : 0 ≤ T.tIn m := by rw [← ht0]; exact hle 0 (m - 1) (by omega) (by omega)
  have hcont : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T.Omega i τ|) (Icc (T.tIn m) t) := by
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase.mono (Icc_subset_Icc_left htIn0)).abs
    · exact ((hlay i hi1 (by omega)).2.1.mono
          (Icc_subset_Icc_left (hle (i - 1) (m - 1) (by omega) (by omega)))).abs
  have hnn : ∀ τ, 0 ≤ ∑ i ∈ Finset.range m, |T.Omega i τ| :=
    fun τ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hii : ∀ a b, T.tIn m ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range m, |T.Omega i τ|)
        MeasureTheory.volume a b := by
    intro a b ha hab hb
    exact (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hmono : ∀ s u, T.tIn m ≤ s → s ≤ u → u ≤ t → 0 ≤ T.strain m s u ∧
      T.strain m s u ≤ T.strain m (T.tIn m) t := by
    intro s u hs hsu hu
    unfold Tower.TowerData.strain
    refine ⟨intervalIntegral.integral_nonneg hsu fun τ _ ↦ hnn τ, ?_⟩
    exact intervalIntegral.integral_mono_interval hs hsu hu
        (Filter.Eventually.of_forall fun τ ↦ hnn τ)
      (hii _ _ le_rfl (htInk.trans htk) le_rfl)
  have hstage : T.strain m (T.t k) t ≤ T.incrLambda m k := by
    have hS2 : ∀ i < m, T.sigmaS2 i ≤ Real.exp 0.0615 * T.sigmaFlat i := fun i hi ↦
      (H.past.2.1 i (by omega)).1.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (hσ0 i))
    have h := strain_stage T m (T.t k) t (T.varsigma k) htk H.durations.2.1 (hσ0 _)
      (fun i hi ↦ by
        rcases Nat.eq_zero_or_pos i with hi0 | hi1
        · subst hi0; exact hbase.mono
              (Icc_subset_Icc_left (by rw [← ht0]; exact hle 0 k (by omega) le_rfl))
        · exact (hlay i hi1 (by omega)).2.1.mono
              (Icc_subset_Icc_left (hle (i - 1) k (by omega) le_rfl)))
      (fun i hi u hu ↦
              (H.strainH2_aux_Omega i (by omega) u
                ⟨(hle i k (by omega) le_rfl).trans hu.1, hu.2⟩).2 hu.1)
      hS2 (hσsum m hm (by omega))
    exact h.trans (le_of_eq rfl)
  have hΛ0 : 0 ≤ T.incrLambda m k := by grind
  refine ⟨hcont, hmono, ?_, ?_⟩
  · exact hstage.trans (le_mul_of_one_le_left hΛ0 (by norm_num [Tower.TowerData.ηrel]))
  · have hadd : T.strain m (T.tIn m) t = T.strain m (T.tIn m) (T.t k) + T.strain m (T.t k) t := by
      unfold Tower.TowerData.strain
      rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ le_rfl htInk htk)
          (hii _ _ htInk htk le_rfl)]
    have hpast := H.state.1.S6_strain m hm hmk
    have htot := (schedule_sizes T k Cg H.state).2.2.2.2.2.2.2.2.1 m hm hmk
    rw [Finset.sum_Ico_succ_top hmk] at htot
    rw [hadd]
    simp only [Tower.TowerData.ηrel] at hpast htot ⊢
    nlinarith

/-- The flow of layer `m` has norm at most `7.3 + 6.7 / ψ₀` between any two times of its life. -/
theorem RInputs.strainH2_aux_deform {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : 1 ≤ m)
    (hmk : m ≤ k) :
    ∀ u ∈ Icc (T.tIn m) t, ∀ v ∈ Icc (T.tIn m) t, ‖T.Phi m u v‖ ≤ 7.3 + 6.7 / T.psi0 m := by
  have hκ := H.prelim_aux_kpos
  obtain ⟨-, hle, htk, -⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, hbase, hbase'⟩ := H.strainH2_aux_cont
  obtain ⟨hψd, hψc, _, -⟩ := H.strainH2_aux_steer
  obtain ⟨hεσ, hDl⟩ := H.strainH2_aux_Dlt m hm hmk
  obtain ⟨hSc, hSmono, -, hStot⟩ := H.strainH2_aux_strain m hm hmk
  have hσ0 : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have htInk : T.tIn m ≤ T.t k := hle (m - 1) k (by omega) le_rfl
  have htIn : T.tIn m ≤ t := htInk.trans htk
  have htIn0 : 0 ≤ T.tIn m := by rw [← ht0]; exact hle 0 (m - 1) (by omega) (by omega)
  obtain ⟨R, hK, hwf, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm hmk
  have hwf' : 2 ≤ m → (T.bg (m - 1) t).WellFormed := fun h2 ↦ by
    obtain ⟨R', -, hwf', -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ (m - 1) (by omega) (by omega)
    exact hwf'
  have hkin' : 2 ≤ m → ∃ R' : RecipeKin κ (T.P (m - 1)).M (T.bg (m - 1) t),
      T.IsKinOn (m - 1) t R' := fun h2 ↦ by
    obtain ⟨R', hK', -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ (m - 1) (by omega) (by omega)
    exact ⟨R', hK'⟩
  have hmono' : 2 ≤ m → T.tIn (m - 1) ≤ T.tIn m :=
    fun h2 ↦ hle (m - 1 - 1) (m - 1) (by omega) (by omega)
  have htIn1 : m = 1 → T.tIn m = 0 := fun h1 ↦ by
    subst h1; unfold Tower.TowerData.tIn; simpa using ht0
  have hdiff : ∀ u ∈ Icc (T.tIn m) t, DifferentiableAt ℝ (T.uL (m - 1) u) 0 := fun u hu ↦
    (H.jets (m - 1) (by omega) u ⟨by simpa [Tower.TowerData.tIn] using hu.1, hu.2⟩).diffu
  have hflow := phi_isLinPropagator T m t R hK
  have hbaseT : m = 1 → T.BaseOK ∧ ContinuousOn (deriv T.ψ) (Icc (T.tIn m) t) ∧
      ∀ u ∈ Icc (T.tIn m) t, DifferentiableAt ℝ (T.uL 0 u) 0 := fun h1 ↦ by
    refine ⟨H.base, by rw [htIn1 h1]; exact hψc, fun u hu ↦ ?_⟩
    have := hdiff u hu; rw [h1] at this; exact this
  obtain ⟨htr, hsplit, hDu, hDc⟩ := site_gradients_traceless T m hm t hwf hwf' hmono' hbaseT
  have hbaseP : m = 1 → T.BaseOK ∧ ∀ u ∈ Icc (T.tIn m) t,
      HasDerivWithinAt T.ψ (deriv T.ψ u) (Icc (T.tIn m) t) u :=
    fun h1 ↦ ⟨H.base, by rw [htIn1 h1]; exact hψd⟩
  have hpar := parent_isDualTransported T m hm t htIn hwf hwf' hmono' hkin' hbaseP hdiff
  have hΩc : ContinuousOn (T.Omega (m - 1)) (Icc (T.tIn m) t) := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m - 1 = 0 := by omega
      rw [this]; exact hbase.mono (Icc_subset_Icc_left htIn0)
    · exact (hlay (m - 1) (by omega) (by omega)).2.1.mono (Icc_subset_Icc_left (hmono' h2))
  set Eo : ℝ := T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) with hEo
  have hEo0 : 0 ≤ Eo := mul_nonneg (H.abs.2.1 (m - 1) (by omega)).1 (hσ0 _)
  have hE : ∀ u ∈ Icc (T.tIn m) t,
      ‖fderiv ℝ (T.uL (m - 1) u) 0 -
        (T.Omega (m - 1) u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T.xi (m - 1) u)))
          (perp (unitVec (T.xi (m - 1) u)))‖ ≤ (fun _ ↦ Eo) u := by
    intro u hu
    have h := (H.jets (m - 1) (by omega) u ⟨by simpa [Tower.TowerData.tIn] using hu.1, hu.2⟩).vel
    simp only [unitVec, one_div]
    exact h
  have hxi : ∀ u ∈ Icc (T.tIn m) t, T.xi (m - 1) u ≠ 0 := by
    intro u hu
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m - 1 = 0 := by omega
      rw [this]; exact (hbase' u).1
    · exact ((hlay (m - 1) (by omega) (by omega)).2.2.2 u ⟨(hmono' h2).trans hu.1, hu.2⟩).2
  have horr := (H.orr (m - 1) (by omega)).2
  have hwin : ∀ s ∈ Icc (T.tIn m) t, ∀ u ∈ Icc (T.tIn m) t,
      ‖T.xi (m - 1) u‖ ≤ Real.exp 0.1231 * ‖T.xi (m - 1) s‖ := by
    intro s hs u hu
    rcases le_total s u with hsu | hus
    · exact (horr s ⟨hs.1, hs.2⟩ u ⟨hsu, hu.2⟩).2
    · calc ‖T.xi (m - 1) u‖ ≤
            Real.exp 1e-6 * ‖T.xi (m - 1) s‖ := (horr u ⟨hu.1, hu.2⟩ s ⟨hus, hs.2⟩).1
        _ ≤ Real.exp 0.1231 * ‖T.xi (m - 1) s‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (norm_nonneg _)
  have hmono : ∀ s ∈ Icc (T.tIn m) t, ∀ u ∈ Icc (T.tIn m) t, s ≤ u →
      ‖T.xi (m - 1) s‖ ≤ Real.exp 1e-6 * ‖T.xi (m - 1) u‖ := fun s hs u hu hsu ↦
        (horr s ⟨hs.1, hs.2⟩ u ⟨hsu, hu.2⟩).1
  have hlen : 0 ≤ t - T.tIn m := by linarith
  have hDΩc : ContinuousOn (fun u ↦ ‖T.Dlt m u‖ + |T.Omega (m - 1) u|) (Icc (T.tIn m) t) :=
    hDc.norm.add hΩc.abs
  have hI2 : ∫ u in (T.tIn m)..t, (‖T.Dlt m u‖ + |T.Omega (m - 1) u|) ≤
      (t - T.tIn m) * (1 + 6.7 * T.sigmaFlat (m - 1)) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) htIn
      ((hDΩc.mono (by rw [Set.uIcc_of_le htIn])).intervalIntegrable (μ := MeasureTheory.volume))
      intervalIntegrable_const (fun u hu ↦ (hDl u hu).2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hI2nn : 0 ≤ ∫ u in (T.tIn m)..t, (‖T.Dlt m u‖ + |T.Omega (m - 1) u|) :=
    intervalIntegral.integral_nonneg htIn fun u _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hI1 : ∫ u in (T.tIn m)..t, (fun _ ↦ Eo) u = (t - T.tIn m) * Eo := by norm_num
  have hEint : (∫ u in (T.tIn m)..t, (fun _ ↦ Eo) u) *
      (2 + 3 * ∫ u in (T.tIn m)..t, (‖T.Dlt m u‖ + |T.Omega (m - 1) u|)) ≤ 2e-3 := by
    rw [hI1]
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : Eo = 0 := by
        rw [hEo, show m - 1 = 0 by omega]; simp [Tower.TowerData.epsJ]
      rw [this]; norm_num
    · have hL := H.durations.2.2.1 m h2 (by omega)
      have hlin := H.linH2 m h2 hmk
      set L' := Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j with hL'
      have htt : t - T.tIn m ≤ L' := hL
      have hσ := hσ0 (m - 1)
      have hς0' : 0 ≤ ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j :=
        Finset.sum_nonneg fun j hj ↦ by
        have hj' := Finset.mem_Ico.1 hj
        exact ((schedule_sizes T k Cg H.state).2.2.2.2.2.2.2.2.2.2 j (by omega) (by omega)).1.le
      have hL'0 : 0 ≤ L' := by rw [hL']; exact mul_nonneg (Real.exp_pos _).le hς0'
      have h67 : 0 ≤ 1 + 6.7 * T.sigmaFlat (m - 1) := by
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 6.7) hσ]
      have h1 : (t - T.tIn m) * Eo ≤ L' * Eo := mul_le_mul_of_nonneg_right htt hEo0
      have h2 : 2 + 3 * ∫ u in (T.tIn m)..t, (‖T.Dlt m u‖ + |T.Omega (m - 1) u|) ≤
          2 + 3 * L' * (1 + 6.7 * T.sigmaFlat (m - 1)) := by
        have := hI2.trans (mul_le_mul_of_nonneg_right htt h67)
        nlinarith
      have h3 := mul_le_mul h1 h2 (by linarith [hI2nn]) (mul_nonneg hL'0 hEo0)
      calc (t - T.tIn m) * Eo * (2 + 3 * ∫ u in (T.tIn m)..t, (‖T.Dlt m u‖ + |T.Omega (m - 1) u|))
          ≤ L' * Eo * (2 + 3 * L' * (1 + 6.7 * T.sigmaFlat (m - 1))) := h3
        _ = T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) * L' *
            (2 + 3 * L' * (1 + 6.7 * T.sigmaFlat (m - 1))) := by
            linarith
        _ ≤ 2e-3 := hlin
  obtain ⟨ζ, hset, -, hG, hW⟩ := parent_covector_transport T m t htIn hflow hDc htr hpar hDu
    (fun u hu ↦ (hsplit u hu).2) hΩc (fun _ ↦ Eo) continuousOn_const hE hEint hxi hwin hmono
  set ηc : ℝ := ∑ i ∈ Finset.range m, T.epsJ Cε i * T.sigmaFlat i with hηc
  have hη0 : 0 ≤ ηc := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (H.abs.2.1 i (by have := Finset.mem_range.1 hi; omega)).1 (hσ0 i)
  have hxi' : ∀ i < m, ∀ u ∈ Icc (T.tIn m) t, T.xi i u ≠ 0 := by
    intro i hi u hu
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase' u).1
    · exact ((hlay i hi1 (by omega)).2.2.2 u
          ⟨(hle (i - 1) (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).2
  have hΩc' : ∀ i < m, ContinuousOn (T.Omega i) (Icc (T.tIn m) t) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact hbase.mono (Icc_subset_Icc_left htIn0)
    · exact (hlay i hi1 (by omega)).2.1.mono
          (Icc_subset_Icc_left (hle (i - 1) (m - 1) (by omega) (by omega)))
  have hadd := H2_additive_evaluation T m t ζ hset 1.16 1.16 hG hW (fun _ ↦ ηc)
    continuousOn_const (fun u hu ↦ (hDl u hu).1) hxi' hΩc'
  have hηL : ηc * (t - T.tIn m) ≤ 1.05e-3 := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      have : ηc = 0 := by rw [hηc]; simp [Tower.TowerData.epsJ]
      rw [this, zero_mul]; norm_num
    · have hL := H.durations.2.2.1 m h2 (by omega)
      have hlin := H.linH2 m h2 hmk
      set L' := Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j with hL'
      have hς0 : 0 ≤ ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.1 hj
        exact ((schedule_sizes T k Cg H.state).2.2.2.2.2.2.2.2.2.2 j (by omega) (by omega)).1.le
      have hL'0 : 0 ≤ L' := by rw [hL']; positivity
      have hown : T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) * L' ≤ 1e-3 := by
        have hb : 0 ≤ 3 * L' * (1 + 6.7 * T.sigmaFlat (m - 1)) := by have := hσ0 (m - 1); positivity
        nlinarith [hlin, hEo0]
      have hold : (∑ i ∈ Finset.range (m - 1), T.epsJ Cε i * T.sigmaFlat i) * L' ≤ 5e-5 := by
        obtain ⟨hεσ', -⟩ := H.strainH2_aux_Dlt (m - 1) (by omega) (by omega)
        have hΛ := (schedule_sizes T k Cg H.state).2.2.2.2.2.2.2.2.1 (m - 1)
            (by omega) (by omega)
        have hsum : ∑ k' ∈ Finset.Ico (m - 1) (k + 1), T.incrLambda (m - 1) k' =
            2.621 * T.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j := by
          rw [Finset.mul_sum]; rfl
        rw [hsum] at hΛ
        have hσς : T.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1),
            T.varsigma j ≤ 1.17 := by
          unfold ηrel at hΛ; nlinarith [hσ0 (m - 1 - 1), hς0]
        have he22 : Real.exp 0.0022 ≤ 1.0023 := by cega
        calc (∑ i ∈ Finset.range (m - 1), T.epsJ Cε i * T.sigmaFlat i) * L'
            ≤ (1.84e-8 * T.sigmaFlat (m - 1 - 1)) * L' := mul_le_mul_of_nonneg_right hεσ' hL'0
          _ = 1.84e-8 * Real.exp 0.0022 *
              (T.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j) := by
              ring
          _ ≤ 1.84e-8 * 1.0023 * 1.17 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left he22 (by norm_num)) hσς
                (mul_nonneg (hσ0 _) hς0) (by positivity)
          _ ≤ 5e-5 := by norm_num
      have hsplitη : ηc = (∑ i ∈ Finset.range (m - 1), T.epsJ Cε i * T.sigmaFlat i) +
          T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) := by
        rw [hηc, ← Finset.sum_range_succ, Nat.sub_add_cancel hm]
      calc ηc * (t - T.tIn m) ≤ ηc * L' := mul_le_mul_of_nonneg_left hL hη0
        _ = (∑ i ∈ Finset.range (m - 1), T.epsJ Cε i * T.sigmaFlat i) * L' +
              T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) * L' := by rw [hsplitη]; ring
        _ ≤ 5e-5 + 1e-3 := add_le_add hold hown
        _ ≤ 1.05e-3 := by norm_num
  have hψ := (H.durations.2.2.2.2.1 m hm hmk)
  have key : ∀ s ∈ Icc (T.tIn m) t, ∀ u ∈ Icc (T.tIn m) t, s ≤ u →
      ‖T.Phi m u s‖ ≤ 7.3 + 6.7 / T.psi0 m ∧ ‖T.Phi m s u‖ ≤ 7.3 + 6.7 / T.psi0 m := by
    intro s hs u hu hsu
    obtain ⟨h1, h2⟩ := hadd s hs u hu hsu
    have hint : ∫ τ in s..u, (fun _ ↦ ηc) τ = (u - s) * ηc := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hint] at h1 h2
    have hus : (u - s) * ηc ≤ 1.05e-3 := by
      calc (u - s) * ηc ≤ (t - T.tIn m) * ηc := mul_le_mul_of_nonneg_right
            (by linarith [hs.1, hu.2]) hη0
        _ = ηc * (t - T.tIn m) := by ring
        _ ≤ 1.05e-3 := hηL
    have hstr := (hSmono s u hs.1 hsu hu.2).2.trans hStot
    have hbound : 1.16 + 1.16 * (T.strain m s u + 2 * ((u - s) * ηc)) ≤ 7.3 + 6.7 / T.psi0 m := by
      have hψ0 := hψ.1
      have h57 : 1.16 * (5.7 / T.psi0 m) ≤ 6.7 / T.psi0 m := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
      nlinarith [hstr, hus]
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact (key u hu v hv huv).2
  · exact (key v hv u hu hvu).1

/-- The wave vector of layer `m` stays between `2^{-1/2} N_m` and `6.46 N_m / ψ₀` after `T.t m`, and
below `6.5 N_m / ψ₀` from its start to `T.t k`. -/
theorem RInputs.strainH2_aux_stretch {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : 1 ≤ m)
    (hmk : m ≤ k) :
    (∀ u ∈ Icc (T.t m) t, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.N m ≤ ‖T.xi m u‖ ∧
      ‖T.xi m u‖ ≤ 6.46 * T.N m / T.psi0 m) ∧
    (∀ u ∈ Icc (T.tIn m) (T.t k), (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.N m ≤ ‖T.xi m u‖ ∧
      ‖T.xi m u‖ ≤ 6.5 * T.N m / T.psi0 m) := by
  obtain ⟨-, hle, htk, -⟩ := H.prelim_aux_times
  have hN : 0 < T.N m := amp_ode_aux_N_pos T m
  have hψ := H.durations.2.2.2.2.1 m hm hmk
  have hxi : ∀ u, ‖T.xi m u‖ = T.N m * ‖T.xiN m u‖ := fun u ↦ by
    simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le]
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.7072 := by cega
  constructor
  · intro u hu
    obtain ⟨hlo, hhi⟩ :=
      (H.orr m hmk).2 (T.t m) ⟨le_rfl, (hle m k hmk le_rfl).trans htk⟩ u ⟨hu.1, hu.2⟩
    have hW := H.state.1.W3_stretch m hm hmk
    have hpark : ‖T.xi m (T.t m)‖ = T.N m * ‖T.xiN m (T.t m)‖ := hxi _
    have he1 : Real.exp 0.1231 ≤ 1.1311 := by cega
    have he2 : (0.999 : ℝ) ≤ (Real.exp 1e-6)⁻¹ := by cega
    have hψ0 := hψ.1
    constructor
    · have h1 : ‖T.xi m (T.t m)‖ ≤ Real.exp 1e-6 * ‖T.xi m u‖ := hlo
      have h3 : 3.2 * T.N m / T.psi0 m ≤ ‖T.xi m (T.t m)‖ := by
        rw [hpark, div_le_iff₀ hψ0]; nlinarith [hW.1, hN]
      have h4 : (463 : ℝ) * T.N m ≤ 3.2 * T.N m / T.psi0 m := by
        rw [le_div_iff₀ hψ0]; nlinarith [hψ.2, hN]
      have h5 : ‖T.xi m u‖ ≥ (Real.exp 1e-6)⁻¹ * ‖T.xi m (T.t m)‖ := by
        rw [ge_iff_le, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h1
      nlinarith [h2, hN, norm_nonneg (T.xi m (T.t m))]
    · have h3 : ‖T.xi m (T.t m)‖ ≤ 5.7 * T.N m / T.psi0 m := by
        rw [hpark, le_div_iff₀ hψ0]; nlinarith [hW.2, hN]
      calc ‖T.xi m u‖ ≤ Real.exp 0.1231 * ‖T.xi m (T.t m)‖ := hhi
        _ ≤ 1.1311 * (5.7 * T.N m / T.psi0 m) := mul_le_mul he1 h3 (norm_nonneg _) (by norm_num)
        _ ≤ 6.46 * T.N m / T.psi0 m := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hψ0]; nlinarith [hN]
  · intro u hu
    obtain ⟨R, hK, -, K, hS4, -⟩ := H.state.2.kin m hm hmk
    have hst := hS4.stretch u hu
    have heq : R.xiN u = T.xiN m u := by
      change Layer.xiN R.Xt u = T.xiN m u
      exact (xiN_eq_recipe T m hm (T.t k) R hK u hu).symm
    rw [heq] at hst
    have hψ0 := hψ.1
    rw [hxi]
    constructor
    · nlinarith [hst.1, hN]
    · have := hst.2
      rw [le_div_iff₀ hψ0]
      have h := (le_div_iff₀ hψ0).1 this
      change T.N m * ‖T.xiN m u‖ * T.psi0 m ≤ 6.5 * T.N m
      nlinarith [hN]

/-- The strain bound and Hypothesis H2. For every layer `1 ≤ m ≤ k` the strain over stage `k` is at
most `(1 + η) incrLambda m k`, `T.H2m m t` holds, the flow is bounded by `7.3 + 6.7 / ψ₀`, and the
wave vector by `6.46 N_m / ψ₀` during stage `k`. -/
theorem RInputs.strainH2 {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.strain m (T.t k) t ≤ (1 + ηrel) * T.incrLambda m k ∧ T.H2m m t ∧
      (∀ u ∈ Icc (T.tIn m) t, ∀ v ∈ Icc (T.tIn m) t, ‖T.Phi m u v‖ ≤ 7.3 + 6.7 / T.psi0 m) ∧
      (∀ u ∈ Icc (T.t k) t, ‖T.xi m u‖ ≤ 6.46 * T.N m / T.psi0 m) := by
  intro m hm hmk
  obtain ⟨-, hle, _, -⟩ := H.prelim_aux_times
  obtain ⟨-, -, hstage, -⟩ := H.strainH2_aux_strain m hm hmk
  have hdef := H.strainH2_aux_deform m hm hmk
  obtain ⟨hafter, hbefore⟩ := H.strainH2_aux_stretch m hm hmk
  have hψ := H.durations.2.2.2.2.1 m hm hmk
  have htmk : T.t m ≤ T.t k := hle m k hmk le_rfl
  refine ⟨hstage, ⟨?_, ?_⟩, hdef, fun u hu ↦ (hafter u ⟨htmk.trans hu.1, hu.2⟩).2⟩
  · intro s hs u hu
    have h := hdef u hu s hs
    have hψ0 := hψ.1
    have h10 : 7.3 + 6.7 / T.psi0 m ≤ 10 / T.psi0 m := by
      have h73 : (7.3 : ℝ) ≤ 3.3 / T.psi0 m := by rw [le_div_iff₀ hψ0]; nlinarith [hψ.2]
      have h33 : 3.3 / T.psi0 m + 6.7 / T.psi0 m = 10 / T.psi0 m := by ring
      linarith
    exact h.trans h10
  · intro u hu
    rcases le_total u (T.t k) with h1 | h1
    · exact hbefore u ⟨hu.1, h1⟩
    · obtain ⟨a, b⟩ := hafter u ⟨htmk.trans h1, hu.2⟩
      refine ⟨a, b.trans ?_⟩
      exact div_le_div_of_nonneg_right (by nlinarith [amp_ode_aux_N_pos T m]) hψ.1.le

end TowerData
end TowerEstimates
end BoussinesqBlowup
