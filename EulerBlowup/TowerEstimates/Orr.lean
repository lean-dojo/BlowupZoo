/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.TowerEstimates.Orr.TorqueAndFeed

/-!
# The past and Orr bounds

The past bound that `RInputsRing` gives on the older layers (`RInputsRing.past`), and the Orr
bound on the flat amplitudes of every layer (`RInputsRing.orr`): for every landed layer the
gradient ratio `A_grad/A_flat` stays in its band, from two-sided rate bounds for `log Θ_m` and
`log A_grad` (`RInputsRing.orr_aux_rate`). The torque and feed bounds and the sign of `Theta` are
in `EulerBlowup.TowerEstimates.Orr.TorqueAndFeed`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- The past bound of Theorem R: during each finished stage the wave vectors and amplitudes do not
vanish, the tilt is at most `1.35 ψ₀`, the angles `φ_i` lie in `(0, π)` with `φ_i = τ_i + π/2` and
the tilts add up the gaps, and older tilts are at least `0.17 ψ₀`. -/
theorem RInputsRing.past {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ m s, m ≤ k → s ∈ Ico (T.pl.t m) (T.pl.t k) → ∃ j, m ≤ j ∧ j + 1 ≤ k ∧
      s ∈ Ico (T.pl.t j) (T.pl.t (j + 1))) ∧
    (∀ i, i + 1 ≤ k → T.pl.sigmaS2 i ≤ Real.exp 0.0046 * T.pl.sigmaFlat i ∧ 0 < T.pl.sigmaS2 i) ∧
    (∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.pl.t (i + 1)) (T.pl.t k),
      2.12 ≤ T.pl.clock i s ∧ T.pl.clock i s ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7 ∧
      0 < T.pl.Omega i s ∧ T.pl.Omega i s ≤ 2.4343 * T.pl.sigmaFlat i ∧
      0.1735 * T.pl.psi0 (i + 1) ≤ T.pl.delta i s ∧ T.pl.delta i s ≤ 0.3111 * T.pl.psi0 (i + 1)) ∧
    ∀ j, j + 1 ≤ k → ∀ s ∈ Ico (T.pl.t j) (T.pl.t (j + 1)),
      (∀ i, i ≤ j → T.pl.xiN i s ≠ 0 ∧ T.pl.xi i s ≠ 0 ∧ T.pl.Theta i s ≠ 0) ∧
      |T.pl.tauTilt j s| ≤ 1.35 * T.pl.psi0 (j + 1) ∧
      (∀ i, i ≤ j → T.pl.phiAng i s ∈ Ioo 0 Real.pi ∧
          T.pl.phiAng i s = T.pl.tauTilt i s + Real.pi / 2 ∧
        T.pl.tauTilt i s = T.pl.tauTilt j s + ∑ l ∈ Finset.Ico i j, T.pl.delta l s) ∧
      (∀ i, i < j → 0.17 * T.pl.psi0 j ≤ T.pl.tauTilt i s) := by
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  have hηR : TowerData.ηrelR = 1.1e-5 := rfl
  have hηa : Tower.TowerData.ηabs = 1e-6 := rfl
  obtain ⟨-, hle, -, -⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := RInputsRing.prelim H
  obtain ⟨-, -, -, -, hclockTot, hgradTot, -⟩ := schedule_sizes_ring pde T Cg k H.state
  have hAf : ∀ i, i ≤ k → 0 < T.pl.Aflat i := hSR.Aflat_pos
  obtain ⟨hincrC0, hincrA0⟩ :=
    TowerEstimates.TowerData.incr_nonneg_of_stateCore T.pl k hSR.toStateCore
    (fun k' h1 h2 ↦ ((RInputsRing.toCore H).varsigma k' h1 h2).1) k H.hk le_rfl
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hexplo1 : (0.99203 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) := by cega
  have hσ : ∀ i, i + 1 ≤ k → T.pl.sigmaS2 i ≤ Real.exp 0.0046 * T.pl.sigmaFlat i ∧
      0 < T.pl.sigmaS2 i := by
    intro i hi
    have hAfi := hAf i (by omega)
    have hS4 := hSR.S4_grad i (by omega) (T.pl.t (i + 1)) ⟨hle i (i + 1) (by omega) hi,
        hle (i + 1) k hi le_rfl⟩
    have hApos : 0 < T.pl.Agrad i (T.pl.t (i + 1)) := by
      have := lt_of_lt_of_le (Real.exp_pos _) hS4.1
      rw [lt_div_iff₀ hAfi] at this; linarith
    have hσS2pos : 0 < T.pl.sigmaS2 i := by
      unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hApos)
    have hsum : (1 + TowerData.ηrelR) * (∑ k' ∈ Finset.Ico i k, T.pl.incrA i k') +
        Tower.TowerData.ηabs ≤
        0.008 * (1 + 1.1e-5) + 1e-6 := by
      have hsplit : ∑ k' ∈ Finset.Ico i (k + 1), T.pl.incrA i k' =
          (∑ k' ∈ Finset.Ico i k, T.pl.incrA i k') + T.pl.incrA i k :=
            Finset.sum_Ico_succ_top (by omega) _
      rw [hηR, hηa]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have hz : ∀ k', T.pl.incrA 0 k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrA; simp
        simp only [hz, Finset.sum_const_zero, mul_zero, zero_add]; norm_num
      · have htot := hgradTot i h0 (by omega)
        rw [hsplit, mul_add] at htot
        have := hincrA0 i (by omega)
        nlinarith
    have hup : T.pl.Agrad i (T.pl.t (i + 1)) ≤ Real.exp (0.008 * (1 + 1.1e-5) + 1e-6) *
        T.pl.Aflat i := by
      have h1 := hS4.2
      rw [div_le_iff₀ hAfi] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsum) hAfi.le)
    refine ⟨?_, hσS2pos⟩
    unfold Tower.TowerData.sigmaS2
    have h2 : κc * T.pl.Agrad i (T.pl.t (i + 1)) ≤ Real.exp 0.0092 * (κc * T.pl.Aflat i) := by
      have h3 : Real.exp (0.008 * (1 + 1.1e-5) + 1e-6) ≤ Real.exp 0.0092 :=
        Real.exp_le_exp.2 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hup hκ.le, mul_le_mul_of_nonneg_right h3 hAfi.le]
    calc Real.sqrt (κc * T.pl.Agrad i (T.pl.t (i + 1))) ≤
          Real.sqrt (Real.exp 0.0092 * (κc * T.pl.Aflat i)) :=
          Real.sqrt_le_sqrt h2
      _ = Real.exp 0.0046 * T.pl.sigmaFlat i := by
          rw [Real.sqrt_mul (Real.exp_pos _).le,
            show Real.sqrt (Real.exp 0.0092) = Real.exp 0.0046 by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num]
          rfl
  have hwin : ∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.pl.t (i + 1)) (T.pl.t k),
      2.12 ≤ T.pl.clock i s ∧ T.pl.clock i s ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7 ∧
      0 < T.pl.Omega i s ∧ T.pl.Omega i s ≤ 2.4343 * T.pl.sigmaFlat i ∧
      0.1735 * T.pl.psi0 (i + 1) ≤ T.pl.delta i s ∧
      T.pl.delta i s ≤ 0.3111 * T.pl.psi0 (i + 1) := by
    intro i hi s hs
    have hilt : i < k := by omega
    obtain ⟨hσle, hσpos⟩ := hσ i hi
    have hψi := hψ (i + 1) (by omega) hi
    have hland := hSR.S2_land i hilt
    have hincr := hSR.S2_incr i hilt s hs
    have htot := hclockTot i hi
    have hsplit : ∑ k' ∈ Finset.Ico (i + 1) (k + 1), T.pl.incrC i k' =
        (∑ k' ∈ Finset.Ico (i + 1) k, T.pl.incrC i k') + T.pl.incrC i k :=
          Finset.sum_Ico_succ_top hi _
    rw [hsplit, mul_add] at htot
    rw [hηR] at hincr
    have hC0 := (hincrC0 i hi).1
    have hclo : 2.12 ≤ T.pl.clock i s := by linarith [hland.1, hincr.1]
    have hchi : T.pl.clock i s ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7 := by
      nlinarith [hland.2, hincr.2]
    have hΩeq : T.pl.Omega i s = T.pl.clock i s * T.pl.sigmaS2 i := by
      unfold Tower.TowerData.clock; field_simp
    have hΩpos : 0 < T.pl.Omega i s := by rw [hΩeq]; nlinarith
    have hσF0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
    have hΩle : T.pl.Omega i s ≤ 2.4343 * T.pl.sigmaFlat i := by
      rw [hΩeq]
      calc T.pl.clock i s * T.pl.sigmaS2 i ≤
            (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * (Real.exp 0.0046 * T.pl.sigmaFlat i) :=
            mul_le_mul hchi hσle hσpos.le (by norm_num)
        _ ≤ 2.4343 * T.pl.sigmaFlat i := by nlinarith
    have hlandδ := hSR.S3_land i hilt
    have hmono := hSR.S3_mono i hilt s hs (T.pl.t (i + 1)) ⟨le_rfl, hs.1⟩
    have hlow := hSR.S3_lower i hilt s hs
    have hδlo : 0.1735 * T.pl.psi0 (i + 1) ≤ T.pl.delta i s := by
      refine le_trans ?_ hlow
      nlinarith [hψi.1, hexplo1]
    exact ⟨hclo, hchi, hΩpos, hΩle, hδlo, by linarith [hlandδ.2]⟩
  exact ⟨fun m s hm hs ↦ BoussinesqBlowup.TowerEstimates.TowerData.RInputs.past_aux_stageIdx
      T.pl k m hm s hs,
      hσ, hwin,
    (RInputsRing.toCore H).past_aux_fan fun i hi s hs ↦ (hwin i hi s hs).2.2.2.2⟩

/-- The shears of the finished layers stay in `(0, 2.4343 σ_i]` during the stage. -/
theorem RInputsRing.orr_aux_Omega {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ i, i + 1 ≤ k → ∀ s ∈ Ico (T.pl.t (i + 1)) t, 0 < T.pl.Omega i s ∧
    T.pl.Omega i s ≤ 2.4343 * T.pl.sigmaFlat i := by
  intro i hi s hs
  obtain ⟨-, hσS2, hpast, -⟩ := RInputsRing.past H
  rcases lt_or_ge s (T.pl.t k) with hsk | hsk
  · obtain ⟨-, -, h1, h2, -⟩ := hpast i hi s ⟨hs.1, hsk.le⟩
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, _, hcu, hpos⟩ := RInputsRing.torque H i hi s ⟨hsk, hs.2.le⟩
    obtain ⟨hS2, hS2pos⟩ := hσS2 i hi
    refine ⟨hpos, ?_⟩
    have hc : T.pl.Omega i s = T.pl.clock i s * T.pl.sigmaS2 i := by
      unfold Tower.TowerData.clock; field_simp
    rw [hc]
    have he : Real.exp 0.0046 ≤ 1.00462 := by cega
    have hσ0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
    calc T.pl.clock i s * T.pl.sigmaS2 i ≤
          (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * (Real.exp 0.0046 * T.pl.sigmaFlat i) :=
          mul_le_mul hcu hS2 hS2pos.le (by norm_num)
      _ ≤ 2.4343 * T.pl.sigmaFlat i := by nlinarith

/-- The angles of all inserted layers lie in `(0, π)`, decrease with the layer index, and
consecutive differences are at most `0.3124 ψ₀(i + 1)`. -/
theorem RInputsRing.orr_aux_angles {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m ≤ k → ∀ s ∈ Ico (T.pl.t m) t, T.pl.xiN m s ≠ 0 ∧ T.pl.phiAng m s ∈ Ioo 0 Real.pi ∧
      ∀ i, i < m → T.pl.xiN i s ≠ 0 ∧ T.pl.phiAng i s ∈ Ioo 0 Real.pi ∧
      T.pl.phiAng m s ≤ T.pl.phiAng i s ∧
        T.pl.phiAng i s - T.pl.phiAng m s ≤ 0.3124 * T.pl.psi0 (i + 1) := by
  intro m hm s hs
  obtain ⟨hE, _, _, htail, hmain⟩ := RInputsRing.prelim H
  obtain ⟨hidx, -, hpast, hfanP⟩ := RInputsRing.past H
  obtain ⟨-, hle, -, -⟩ := RInputsRing.prelim_aux_times H
  have hsum : ∀ i, i < m → (∀ l, i ≤ l → l < m → 0 ≤ T.pl.delta l s ∧
      T.pl.delta l s ≤ 0.312 * T.pl.psi0 (l + 1)) →
      0 ≤ ∑ l ∈ Finset.Ico i m, T.pl.delta l s ∧ ∑ l ∈ Finset.Ico i m, T.pl.delta l s ≤
        0.3124 * T.pl.psi0 (i + 1) := by
    intro i hi hδ
    have hmem : ∀ l ∈ Finset.Ico i m, i ≤ l ∧ l < m := fun l hl ↦ (Finset.mem_Ico.1 hl)
    refine ⟨Finset.sum_nonneg fun l hl ↦ (hδ l (hmem l hl).1 (hmem l hl).2).1, ?_⟩
    have h1 : ∑ l ∈ Finset.Ico i m, T.pl.delta l s ≤ ∑ l ∈ Finset.Ico i m,
        0.312 * T.pl.psi0 (l + 1) :=
      Finset.sum_le_sum fun l hl ↦ (hδ l (hmem l hl).1 (hmem l hl).2).2
    have h2 : ∑ l ∈ Finset.Ico i m, T.pl.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico i k, T.pl.psi0 (l + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hm)
        (fun l hl _ ↦ (hE (l + 1) (by omega) (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le)
    have h3 := htail i (by omega)
    have hp := (hE (i + 1) (by omega) (by omega)).1.le
    rw [← Finset.mul_sum] at h1
    nlinarith
  rcases lt_or_ge s (T.pl.t k) with hsk | hsk
  · obtain ⟨j, hmj, hjk, hsj⟩ := hidx m s hm ⟨hs.1, hsk⟩
    obtain ⟨hnz, _, hang, _⟩ := hfanP j hjk s hsj
    obtain ⟨hφm1, hφm2, hφm3⟩ := hang m hmj
    refine ⟨(hnz m hmj).1, hφm1, fun i hi ↦ ?_⟩
    obtain ⟨hφi1, hφi2, hφi3⟩ := hang i (by omega)
    have hdiff : T.pl.phiAng i s - T.pl.phiAng m s = ∑ l ∈ Finset.Ico i m, T.pl.delta l s := by
      rw [hφi2, hφm2, hφi3, hφm3, ← Finset.sum_Ico_consecutive _ hi.le hmj]; ring
    have hδ : ∀ l, i ≤ l → l < m → 0 ≤ T.pl.delta l s ∧
        T.pl.delta l s ≤ 0.312 * T.pl.psi0 (l + 1) := by
      intro l _ hlm
      obtain ⟨-, -, -, -, hlo, hhi⟩ :=
        hpast l (by omega) s ⟨(hle (l+1) j (by omega) (by omega)).trans hsj.1, hsk.le⟩
      have := (hE (l + 1) (by omega) (by omega)).1
      constructor <;> nlinarith
    obtain ⟨h0, h1⟩ := hsum i hi hδ
    exact ⟨(hnz i (by omega)).1, hφi1, by linarith, by linarith⟩
  · have hsI : s ∈ Ico (T.pl.t k) t := ⟨hsk, hs.2⟩
    obtain ⟨hnz, -, hcore⟩ := hmain s hsI
    obtain ⟨-, hfanC⟩ := RInputsRing.fan H
    obtain ⟨-, -, hτk, -, -⟩ := hfanC s hsI
    obtain ⟨hang, -⟩ := hcore hτk
    obtain ⟨hφm1, hφm2, hφm3⟩ := hang m hm
    refine ⟨(hnz m hm).1, hφm1, fun i hi ↦ ?_⟩
    obtain ⟨hφi1, hφi2, hφi3⟩ := hang i (by omega)
    have hdiff : T.pl.phiAng i s - T.pl.phiAng m s = ∑ l ∈ Finset.Ico i m, T.pl.delta l s := by
      rw [hφi2, hφm2, hφi3, hφm3, ← Finset.sum_Ico_consecutive _ hi.le hm]; ring
    have hδ : ∀ l, i ≤ l → l < m → 0 ≤ T.pl.delta l s ∧
        T.pl.delta l s ≤ 0.312 * T.pl.psi0 (l + 1) := by
      intro l _ hlm
      obtain ⟨-, -, -, -, hang'⟩ := RInputsRing.prelim_aux_carried H s hsI l (by omega)
      have := (hE (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith [hang'.1], hang'.2⟩
    obtain ⟨h0, h1⟩ := hsum i hi hδ
    exact ⟨(hnz i (by omega)).1, hφi1, by linarith, by linarith⟩

/-- `∑_{i<m} σ_i ψ₀(i + 1) ≤ 1.0446 σ_{m-1} ψ₀(m)`. -/
theorem RInputsRing.orr_aux_varpi {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∑ i ∈ Finset.range m, T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ≤
        1.0446 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m) :=
  (RInputsRing.toCore H).orr_aux_varpi

/-- Totals over the life of layer `m`: the relative rate terms integrate to at most `10⁻⁸` and
`2.22·10⁻⁸`, and the Orr term to at most `0.8427` times the planar gradient increment. -/
private theorem RInputsRing.orr_aux_totals {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) * (t - T.pl.t m) ≤ 1e-8 ∧
    1.84e-8 * T.pl.sigmaFlat (m - 1) * (t - T.pl.t m) ≤ 2.22e-8 ∧
    0.7944 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m) * (t - T.pl.t m) ≤
      0.8427 * ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k' ∧
    0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k' :=
  (RInputsRing.toCore H).orr_aux_totals (RInputsRing.durations H).2.1 m hm1 hmk

/-- Rate of `log A_grad` of layer `m`: between `θ'/Θ` minus the site errors and `θ'/Θ` plus
`∑_i Ω_i sin(φ_i - φ_m)` plus the site errors. -/
private theorem RInputsRing.orr_aux_logAgrad_rate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (eps : ℕ → ℝ) {S : Set ℝ} {u θ' δB : ℝ} {B : R2 →L[ℝ] R2}
    (hξ : HasDerivWithinAt (T.pl.xiN m) (-(ContinuousLinearMap.adjoint B (T.pl.xiN m u))) S u)
    (hB : ‖B - T.pl.Dlt m u‖ ≤ δB)
    (hΘ : HasDerivWithinAt (T.pl.Theta m) θ' S u) (hΘ0 : T.pl.Theta m u ≠ 0) (hN : 0 < T.pl.N m)
    (h0 : T.pl.xiN m u ≠ 0)
    (hjets : ∀ i < m, SiteJetBoundsRing T eps i u) (heps : ∀ i < m, 0 ≤ eps i)
    (hσ : ∀ i < m, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (m - 1))
    (hφm : T.pl.phiAng m u ∈ Ioo 0 Real.pi)
    (hang : ∀ i < m, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi ∧
      T.pl.phiAng m u ≤ T.pl.phiAng i u ∧ T.pl.phiAng i u - T.pl.phiAng m u ≤ Real.pi / 2)
    (hΩ : ∀ i < m, 0 ≤ T.pl.Omega i u) :
    ∃ r, HasDerivWithinAt (fun s ↦ Real.log (T.pl.Agrad m s)) r S u ∧
      θ' / T.pl.Theta m u - (1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) +
        (Real.exp 1e-7 - 1) * (∑ i ∈ Finset.range m, |T.pl.Omega i u|) + δB) ≤ r ∧
      r ≤ θ' / T.pl.Theta m u +
        (∑ i ∈ Finset.range m, T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng m u)) +
        (1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) +
          (Real.exp 1e-7 - 1) * (∑ i ∈ Finset.range m, |T.pl.Omega i u|) + δB) := by
  have hder := TowerEstimates.TowerData.logAgrad_hasDeriv T.pl m hξ hΘ h0 hΘ0 hN
  refine ⟨_, hder, ?_⟩
  set w := Tower.unitVec (T.pl.xi m u)
  have hxi : T.pl.xi m u ≠ 0 := smul_ne_zero hN.ne' h0
  have hw1 : ‖w‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hxi
  set E := B - TowerEstimates.TowerData.DM T.pl m u with hE
  have hE0 : E = (B - T.pl.Dlt m u) + (T.pl.Dlt m u - TowerEstimates.TowerData.DM T.pl m u) := by
    rw [hE]; abel
  have hsite := (K13b_site_coefficients_perturbed_ring T eps m u hjets).1
  have hsum1 : ∑ i' ∈ Finset.range m,
      (eps i' * T.pl.sigmaFlat i' + (Real.exp 1e-7 - 1) * |T.pl.Omega i' u|) =
      (∑ i' ∈ Finset.range m, eps i' * T.pl.sigmaFlat i') +
        (Real.exp 1e-7 - 1) * ∑ i' ∈ Finset.range m, |T.pl.Omega i' u| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum2 := TowerEstimates.TowerData.logAgrad_rate_bounds_aux_sum eps _ m _ heps hσ
  have hE1 : ‖E‖ ≤ 1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) +
      (Real.exp 1e-7 - 1) * (∑ i ∈ Finset.range m, |T.pl.Omega i u|) + δB := by
    rw [hE0]
    refine (norm_add_le _ _).trans ?_
    rw [hsum1] at hsite
    linarith
  have hsplit : Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
      TowerEstimates.TowerData.OmegaS T.pl i u)
      (fun i ↦ Tower.unitVec (T.pl.xi i u)) m + E = B := by
    rw [hE]; change TowerEstimates.TowerData.DM T.pl m u +
        (B - TowerEstimates.TowerData.DM T.pl m u) = B; abel
  have hframe : ∀ i < m, Tower.det2 w (Tower.unitVec (T.pl.xi i u)) =
      Real.sin (T.pl.phiAng i u - T.pl.phiAng m u) ∧
      inner ℝ (Tower.unitVec (T.pl.xi i u)) w = Real.cos (T.pl.phiAng i u - T.pl.phiAng m u) ∧
      ‖Tower.unitVec (T.pl.xi i u)‖ = 1 :=
    fun i hi ↦ TowerEstimates.TowerData.logAgrad_rate_bounds_aux_frame T.pl i m u (hang i hi).1 h0
      (hang i hi).2.1 hφm
  have hv : ∀ i < m, ‖Tower.unitVec (T.pl.xi i u)‖ = 1 := fun i hi ↦ (hframe i hi).2.2
  have hord : ∀ i < m, 0 ≤ inner ℝ (Tower.unitVec (T.pl.xi i u)) w ∧
      0 ≤ Tower.det2 w (Tower.unitVec (T.pl.xi i u)) := by
    intro i hi
    obtain ⟨hd, hin, -⟩ := hframe i hi
    obtain ⟨-, -, h1, h2⟩ := hang i hi
    rw [hd, hin]
    exact ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])⟩
  have hΩ' : ∀ i < m, 0 ≤ (fun i ↦ TowerEstimates.TowerData.OmegaS T.pl i u) i := fun i hi ↦ hΩ i hi
  obtain ⟨hlo, hhi⟩ := TowerEstimates.orr_rate_pointwise (deriv T.pl.ψ u) (fun i ↦
      TowerEstimates.TowerData.OmegaS T.pl i u)
    (fun i ↦ Tower.unitVec (T.pl.xi i u)) m hv w hw1 E hΩ' hord
  rw [hsplit] at hlo hhi
  have hsum : (∑ i ∈ Finset.range m, (fun i ↦ TowerEstimates.TowerData.OmegaS T.pl i u) i *
      Tower.det2 w (Tower.unitVec (T.pl.xi i u))) =
      ∑ i ∈ Finset.range m, T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng m u) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(hframe i (Finset.mem_range.1 hi)).1]; rfl
  rw [hsum] at hhi
  constructor <;> linarith

/-- The cumulative ring jet tolerance up to layer `m` is at most `1.01·10⁻⁸`. -/
private theorem RInputsRing.orr_aux_epsRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hmk : m ≤ k) :
    (∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i) ∧ 0 ≤ TowerEstimates.epsUpTo (T.epsJRing Cε) m ∧
    TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ 1.01e-8 := by
  have heps : ∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0; exact H.eps0.1
    · rw [K0i_epsJRing_succ T Cε i h1]; exact (H.abs.2.1 i (by omega)).1
  obtain ⟨-, hu1, hu2⟩ := TowerEstimates.epsUpTo_le (T.pl.epsJ Cε) _ (k + 1) H.abs m (by omega)
  have hcmp : TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ TowerEstimates.epsUpTo (T.pl.epsJ Cε) m +
      1e-10 / 1.84 := by
    unfold TowerEstimates.epsUpTo
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0; simp only [Finset.range_zero, Finset.sum_empty]; norm_num
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h1, Finset.sum_eq_sum_Ico_succ_bot h1]
      have hz : T.pl.epsJ Cε 0 = 0 := H.abs.1
      have h0' := H.eps0.2.1
      have hrest : ∑ i ∈ Finset.Ico 1 m, T.epsJRing Cε i / 1.84 = ∑ i ∈ Finset.Ico 1 m,
          T.pl.epsJ Cε i / 1.84 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [K0i_epsJRing_succ T Cε i (by have := (Finset.mem_Ico.1 hi).1; omega)]
      rw [hrest, hz]
      have : T.epsJRing Cε 0 / 1.84 ≤ 1e-10 / 1.84 := by gcongr
      linarith
  refine ⟨heps, ?_, by linarith⟩
  unfold TowerEstimates.epsUpTo
  exact Finset.sum_nonneg fun i hi ↦
      div_nonneg (heps i (by have := Finset.mem_range.1 hi; omega)) (by norm_num)

/-- Kinematic facts for the Orr bound: each layer has a dressed recipe with the tower kinematics, a
well-formed node background with `σ = √(κ_c A_flat4)` and `ν(N) = N √(κ_c/A_flat4)`, and the time
order `t_in ≤ t_m ≤ t`. -/
private theorem RInputsRing.orr_aux_kin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t), T.IsKinOnRing m t R ∧
    Layer.DressHyp R εring ∧ (T.nbg m t).WellFormed ∧
      (ContinuousOn R.ad (Icc (T.pl.tIn m) t) ∧ ContinuousOn R.bd (Icc (T.pl.tIn m) t)) ∧
      (T.nbg m t).Aflat = T.pl.Aflat4 m ∧ 0 < T.pl.Aflat4 m ∧
      (T.nbg m t).sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) ∧
      (∀ N, (T.nbg m t).nu κc N = N * Real.sqrt (κc / T.pl.Aflat4 m)) ∧
      T.pl.tIn m ≤ T.pl.t m ∧ T.pl.t m ≤ t ∧ 0 ≤ T.pl.tIn m := by
  obtain ⟨_, hle, htk, _⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨R, hK, hd, hca, hcb⟩ := H.kin t ⟨htk, le_rfl⟩ m hm1 hmk
  obtain ⟨hwf, hAfl⟩ := H.wfAt m hm1 hmk
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have h0 : 0 ≤ T.pl.tIn m := by
    have := hle 0 (m - 1) (by omega) (by omega); rw [H.state.1.t_zero] at this; exact this
  have hcore := (H.core (T.pl.tIn m) ⟨h0, htin.trans htm⟩).1
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := fun i hi ↦
    (H.jets i (by omega) (T.pl.tIn m) ⟨hle i (m - 1) (by omega) (by omega), htin.trans htm⟩).diffθ
  obtain ⟨hA4eq, hσ, hν⟩ :=
    K0e_nbg_Aflat T m t (htin.trans htm) hcore.fderiv hcore.differentiableAt hdiff
    (H.state.1.node_ins m hm1 (by omega))
  have hA4 : 0 < T.pl.Aflat4 m := by rw [← hA4eq]; linarith
  exact ⟨R, hK, hd, hwf, ⟨hca, hcb⟩, hA4eq, hA4, hσ, hν, htin, htm, h0⟩

set_option maxHeartbeats 800000 in
-- 310506 heartbeats: 29 `omega`, 9 `nlinarith`, 9 `linarith`; 267-line proof, 27-line statement
/-- Two-sided rate bounds for `log Θ_m` and `log A_grad` of layer `m`, with the Orr term
`0.7944 σ_{m-1} ψ₀(m)` and small errors. -/
private theorem RInputsRing.orr_aux_rate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R)
    (hd : Layer.DressHyp R εring)
    (hwf : (T.nbg m t).WellFormed) (hA4eq : (T.nbg m t).Aflat = T.pl.Aflat4 m)
    (hA4 : 0 < T.pl.Aflat4 m)
    (hcoef : ContinuousOn R.ad (Icc (T.pl.tIn m) t) ∧ ContinuousOn R.bd (Icc (T.pl.tIn m) t))
    (δD δG : ℝ) (hδG : 0 ≤ δG)
    (hED : ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m s).D s - T.pl.Dlt m s‖ ≤ δD)
    (hEG : ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m t).G s - T.pl.Glt m s‖ ≤ δG) :
    ∀ s ∈ Ioo (T.pl.t m) t, T.pl.Theta m s ≠ 0 ∧ T.pl.xi m s ≠ 0 ∧ ∃ rA rΘ : ℝ,
      HasDerivAt (fun x ↦ Real.log (T.pl.Agrad m x)) rA s ∧
      HasDerivAt (fun x ↦ Real.log (T.pl.Theta m x)) rΘ s ∧
      |rΘ| ≤ (1 + εring) * Real.exp 1e-7 *
        (3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
          δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m))) ∧
      rΘ - (1.8584e-8 * T.pl.sigmaFlat (m - 1) + (Real.exp 1e-7 - 1) *
          (2.4344 * T.pl.sigmaFlat (m - 1)) + δD) ≤ rA ∧
      rA ≤ rΘ + 0.7944 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m) +
        (1.8584e-8 * T.pl.sigmaFlat (m - 1) + (Real.exp 1e-7 - 1) *
          (2.4344 * T.pl.sigmaFlat (m - 1)) + δD) := by
  intro s hs
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨ht, hle, htk, hlt⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨hchain, hσmono, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have hramp := hSR.ramp_end m hm1 hmk
  have hsI : s ∈ Icc (T.pl.tIn m) t := ⟨htin.trans hs.1.le, hs.2.le⟩
  have h0t : 0 ≤ T.pl.tIn m := by
    have := hle 0 (m - 1) (by omega) (by omega); rw [hSR.t_zero] at this; exact this
  have hN := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hN1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (m - 1)
  obtain ⟨hT, -, hnzT⟩ := K1_xiN_transport_ring T m t R hK hwf
  have hξ := hT s hsI
  have h0 := hnzT s hsI
  have hxiall : ∀ t' ∈ Icc (T.pl.tIn m) t, T.pl.xi m t' ≠ 0 :=
    fun t' ht' ↦ smul_ne_zero hN.ne' (hnzT t' ht')
  have hxi := hxiall s hsI
  obtain ⟨-, -, hac, hbc⟩ := K2_amp_ode_ring T m hm1 t R hK hwf hcoef
  have hcont := Layer.continuousOn_sigma_ampGen R t hac hbc
  have hcoreI : ∀ t' ∈ Icc (T.pl.tIn m) t, HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node m t') :=
    fun t' ht' ↦ (H.core t' ⟨h0t.trans ht'.1, ht'.2⟩).2 m (by omega) ht'.1
  obtain ⟨hΘd, -⟩ := reduced_exact_ring T m hm1 hκ hA4 t R hK hd.mu_cont hN1 hxiall hcoreI
    (hSR.node_ins m hm1 (by omega)) s ⟨by linarith [hs.1], hs.2⟩
  have hwin : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m ≤ T.pl.Agrad m s ∧
      |T.pl.Omega m s| ≤ 3.3 * T.pl.sigmaFlat m ∧
      ∀ i < m, T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := by
    rcases lt_or_ge s (T.pl.t k) with hsk | hsk
    · refine ⟨(feed_ring_aux_Apast H m hmk s ⟨hs.1.le, hsk.le⟩).1,
        (H.state.2.L m hm1 hmk).Omega_le s ⟨htin.trans hs.1.le, hsk.le⟩ hs.1.le, fun i hi ↦ ?_⟩
      exact (feed_ring_aux_Apast H i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hsk.le⟩).2
    · have hsI' : s ∈ Ico (T.pl.t k) t := ⟨hsk, hs.2⟩
      obtain ⟨-, -, hL, -, hAk, -⟩ := H.weak s hsI'
      refine ⟨?_, (hL m hm1 hmk).1.Omega_le s ⟨htin.trans hs.1.le, le_rfl⟩ hs.1.le, fun i hi ↦ ?_⟩
      · rcases Nat.lt_or_ge m k with hmk' | hmk'
        · have := (RInputsRing.prelim_aux_carried H s hsI' m hmk').1.1
          rwa [le_div_iff₀ hAf] at this
        · have hmk2 : m = k := le_antisymm hmk hmk'
          subst hmk2
          have := (hAk s ⟨by rw [← ht m le_rfl]; exact hsk, le_rfl⟩).1
          rwa [le_div_iff₀ hAf] at this
      · have := (RInputsRing.prelim_aux_carried H s hsI' i (by omega)).1.2
        rw [div_le_iff₀ (hSR.Aflat_pos i (by omega))] at this; linarith
  obtain ⟨hAlo, hΩm, hAi⟩ := hwin
  have hApos : 0 < T.pl.Agrad m s := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hAlo
  have hΘ0 : T.pl.Theta m s ≠ 0 := by
    unfold Tower.TowerData.Agrad at hApos
    exact fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hApos; exact lt_irrefl _ hApos
  have hjets : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩
  obtain ⟨hepsall, hε0, hε1⟩ := RInputsRing.orr_aux_epsRing H m hmk
  have heps : ∀ i < m, 0 ≤ T.epsJRing Cε i := fun i hi ↦ hepsall i (by omega)
  obtain ⟨_, hφm, hang⟩ := RInputsRing.orr_aux_angles H m hmk s ⟨hs.1.le, hs.2⟩
  have hψm := ((RInputsRing.prelim H).1 m hm1 hmk)
  have hΩ : ∀ i < m, 0 ≤ T.pl.Omega i s ∧ T.pl.Omega i s ≤ 2.4343 * T.pl.sigmaFlat i :=
    fun i hi ↦ by
    obtain ⟨h1, h2⟩ := RInputsRing.orr_aux_Omega H i (by omega) s
        ⟨(hle (i + 1) m (by omega) hmk).trans hs.1.le, hs.2⟩
    exact ⟨h1.le, h2⟩
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hσ10 : 0 ≤ T.pl.sigmaFlat (m - 1) := Real.sqrt_nonneg _
  have hxn : 0 < ‖T.pl.xi m s‖ := norm_pos_iff.2 hxi
  have hAeq : T.pl.Agrad m s = |T.pl.Theta m s| * ‖T.pl.xi m s‖ := rfl
  have hΩA : |T.pl.Omega m s| / T.pl.Agrad m s ≤
      3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) := by
    rw [div_le_div_iff₀ hApos (mul_pos (Real.exp_pos _) hAf)]
    calc |T.pl.Omega m s| * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)
        ≤ (3.3 * T.pl.sigmaFlat m) * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) :=
          mul_le_mul_of_nonneg_right hΩm (by positivity)
      _ ≤ 3.3 * T.pl.sigmaFlat m * T.pl.Agrad m s := mul_le_mul_of_nonneg_left hAlo (by positivity)
  have hplanar : |(-(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) /
      ‖T.pl.xi m s‖ ^ 2 * T.pl.Omega m s) /
      T.pl.Theta m s| ≤ 3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) := by
    have hmono : ∀ i < m, T.pl.Aflat i ≤ T.pl.Aflat (m - 1) := by
      intro i hi
      have h := hchain i (m - 1) (by omega) (by omega)
      have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (m - 1 - i) := one_le_pow₀ (by norm_num)
      nlinarith [hSR.Aflat_pos i (by omega)]
    have hAΛ : ∀ i < m, T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat (m - 1) := fun i hi ↦
      (hAi i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le)
    have hrate := K11_logTheta_rate_bound_ring T m (T.epsJRing Cε) s
        (Real.exp 0.123 * T.pl.Aflat (m - 1)) hΘ0 hxi
      hjets heps hAΛ
    have hsumA : ∑ i ∈ Finset.range m, T.pl.Aflat i ≤ (1 + 2e-10) * T.pl.Aflat (m - 1) := by
      have hgeo : ∀ j, 1 ≤ j → j ≤ k → ∑ i ∈ Finset.range j, T.pl.Aflat i ≤
          (1 + 2e-10) * T.pl.Aflat (j - 1) := by
        intro j hj hjk
        induction j, hj using Nat.le_induction with
        | base => simp; linarith [hSR.Aflat_pos 0 (by omega)]
        | succ j hj ih =>
          rw [Finset.sum_range_succ, Nat.add_sub_cancel]
          have h1 := ih (by omega)
          have h2 : T.pl.Aflat (j - 1) * (1e10 : ℝ) ≤ T.pl.Aflat j := by
            have := hchain (j - 1) j (by omega) (by omega)
            rwa [show j - (j - 1) = 1 by omega, pow_one] at this
          have h0 : 0 ≤ T.pl.Aflat (j - 1) := (hSR.Aflat_pos (j - 1) (by omega)).le
          nlinarith
      exact hgeo m hm1 hmk
    have hsum : ∑ i ∈ Finset.range m,
        T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))| ≤
        Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (m - 1)) := by
      calc ∑ i ∈ Finset.range m,
            T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
              (Tower.unitVec (T.pl.xi i s))|
          ≤ ∑ i ∈ Finset.range m, Real.exp 0.123 * T.pl.Aflat i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.1 hi
            have hA0 : 0 ≤ T.pl.Agrad i s := by unfold Tower.TowerData.Agrad; positivity
            calc T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
                  (Tower.unitVec (T.pl.xi i s))| ≤
                  T.pl.Agrad i s * 1 :=
                  mul_le_mul_of_nonneg_left (TowerEstimates.TowerData.RInputs.feed_aux_det _ _) hA0
              _ ≤ Real.exp 0.123 * T.pl.Aflat i := by rw [mul_one]; exact hAi i hi'
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range m, T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (m - 1)) :=
            mul_le_mul_of_nonneg_left hsumA (Real.exp_pos _).le
    have hbr : (∑ i ∈ Finset.range m,
        T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))|) +
        1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * (Real.exp 0.123 * T.pl.Aflat (m - 1)) ≤
          Real.exp 0.123 * (1 + 2e-10 + 1.8584e-8) * T.pl.Aflat (m - 1) := by
      have : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m *
          (Real.exp 0.123 * T.pl.Aflat (m - 1)) ≤
          1.84 * 1.01e-8 * (Real.exp 0.123 * T.pl.Aflat (m - 1)) := by
        have hΛ0 : 0 ≤ Real.exp 0.123 * T.pl.Aflat (m - 1) := by positivity
        nlinarith
      nlinarith [Real.exp_pos (0.123 : ℝ)]
    have hexp : Real.exp 0.123 / Real.exp (-(1e-6 : ℝ)) ≤ 1.1309 := by cega
    have hq0 : 0 ≤ T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) :=
      mul_nonneg hσ0 (div_nonneg hAf1.le hAf.le)
    have hbr0 : 0 ≤ (∑ i ∈ Finset.range m,
        T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))|) +
        1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m *
          (Real.exp 0.123 * T.pl.Aflat (m - 1)) := by
      apply add_nonneg
      · exact Finset.sum_nonneg fun i _ ↦
            mul_nonneg (by unfold Tower.TowerData.Agrad; positivity) (abs_nonneg _)
      · positivity
    refine hrate.trans ?_
    have hE := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤
        3.3 * (1 + 2e-10 + 1.8584e-8) by norm_num)
    calc |T.pl.Omega m s| / T.pl.Agrad m s *
          ((∑ i ∈ Finset.range m, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
            (Tower.unitVec (T.pl.xi i s))|) +
            1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * (Real.exp 0.123 * T.pl.Aflat (m - 1)))
        ≤ (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) *
            (Real.exp 0.123 * (1 + 2e-10 + 1.8584e-8) * T.pl.Aflat (m - 1)) :=
          mul_le_mul hΩA hbr hbr0 (div_nonneg (mul_nonneg (by norm_num) hσ0)
            (mul_pos (Real.exp_pos _) hAf).le)
      _ = (3.3 * (1 + 2e-10 + 1.8584e-8)) * (Real.exp 0.123 / Real.exp (-(1e-6 : ℝ))) *
            (T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m)) := by ring
      _ ≤ (3.3 * (1 + 2e-10 + 1.8584e-8)) * 1.1309 *
          (T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m)) :=
          mul_le_mul_of_nonneg_right hE hq0
      _ ≤ 3.74 * (T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hq0
      _ = 3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) := by ring
  have hnode : ∀ E : R2, ‖E‖ ≤ δG →
      |(-(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 * T.pl.Omega m s) /
          T.pl.Theta m s| ≤
        δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) := by
    intro E hE
    have h1 : |inner ℝ (Layer.perp (T.pl.xi m s)) E| ≤ ‖T.pl.xi m s‖ * δG := by
      calc |inner ℝ (Layer.perp (T.pl.xi m s)) E| ≤
            ‖Layer.perp (T.pl.xi m s)‖ * ‖E‖ := abs_real_inner_le_norm _ _
        _ = ‖T.pl.xi m s‖ * ‖E‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
        _ ≤ ‖T.pl.xi m s‖ * δG := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
    calc |(-(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 * T.pl.Omega m s) /
          T.pl.Theta m s|
        = |inner ℝ (Layer.perp (T.pl.xi m s)) E| * |T.pl.Omega m s| /
          (‖T.pl.xi m s‖ ^ 2 * |T.pl.Theta m s|) := by
          rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hxn 2)]; ring
      _ ≤ (‖T.pl.xi m s‖ * δG) * |T.pl.Omega m s| / (‖T.pl.xi m s‖ ^ 2 * |T.pl.Theta m s|) := by
          gcongr
      _ = δG * (|T.pl.Omega m s| / T.pl.Agrad m s) := by
          rw [hAeq]; field_simp
      _ ≤ δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) :=
          mul_le_mul_of_nonneg_left hΩA hδG
  have hΩsum : (∑ i ∈ Finset.range m, |T.pl.Omega i s|) ≤ 2.4344 * T.pl.sigmaFlat (m - 1) := by
    have h1 : (∑ i ∈ Finset.range m, |T.pl.Omega i s|) ≤ ∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i :=
      Finset.sum_le_sum fun i hi ↦ by
        obtain ⟨ha, hb⟩ := hΩ i (Finset.mem_range.1 hi)
        rw [abs_of_nonneg ha]; exact hb
    rw [← Finset.mul_sum] at h1
    have h2 := hσsum m hm1 (by omega)
    nlinarith
  have he7 : 0 ≤ Real.exp 1e-7 - 1 := by linarith [Real.add_one_le_exp (1e-7 : ℝ)]
  have hεσ : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) ≤
      1.8584e-8 * T.pl.sigmaFlat (m - 1) := by
    nlinarith
  have hshare := mul_le_mul_of_nonneg_left hΩsum he7
  have hsumM : ∑ i ∈ Finset.range m, T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng m s) ≤
      0.7944 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m) := by
    calc ∑ i ∈ Finset.range m, T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng m s)
        ≤ ∑ i ∈ Finset.range m, (2.4343 * 0.3124) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_range.1 hi
          obtain ⟨-, -, h3, h4⟩ := hang i hi'
          obtain ⟨_, hΩ1⟩ := hΩ i hi'
          have hx : 0 ≤ T.pl.phiAng i s - T.pl.phiAng m s := by linarith
          have hsin := Real.sin_le hx
          have hsin0 : 0 ≤ Real.sin (T.pl.phiAng i s - T.pl.phiAng m s) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hx (by
              have := ((RInputsRing.prelim H).1 (i + 1) (by omega) (by omega)).2
              nlinarith [Real.pi_gt_three])
          have hσi : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
          calc T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng m s)
              ≤ (2.4343 * T.pl.sigmaFlat i) * (0.3124 * T.pl.psi0 (i + 1)) :=
                mul_le_mul hΩ1 (hsin.trans h4) hsin0 (by positivity)
            _ = (2.4343 * 0.3124) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1)) := by ring
      _ = (2.4343 * 0.3124) * ∑ i ∈ Finset.range m, T.pl.sigmaFlat i * T.pl.psi0 (i + 1) := by
        rw [Finset.mul_sum]
      _ ≤ (2.4343 * 0.3124) * (1.0446 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m)) :=
          mul_le_mul_of_nonneg_left (RInputsRing.orr_aux_varpi H m hm1 hmk) (by norm_num)
      _ ≤ 0.7944 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m) := by
          have : 0 ≤ T.pl.sigmaFlat (m - 1) * T.pl.psi0 m := mul_nonneg hσ10 hψm.1.le
          nlinarith
  obtain ⟨rA, hrA, hlo, hhi⟩ := RInputsRing.orr_aux_logAgrad_rate T m (T.epsJRing Cε)
      (S := Icc (T.pl.tIn m) t) hξ
    (hED s hs) hΘd.hasDerivWithinAt hΘ0 hN h0 hjets heps (fun i hi ↦
      hσmono i (m - 1) (by omega) (by omega)) hφm
    (fun i hi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hang i hi
      refine ⟨h1, h2, h3, h4.trans ?_⟩
      have := ((RInputsRing.prelim H).1 (i + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three])
    (fun i hi ↦ (hΩ i hi).1)
  have hmem : Icc (T.pl.tIn m) t ∈ nhds s := Icc_mem_nhds (lt_of_le_of_lt htin hs.1) hs.2
  refine ⟨hΘ0, hxi, rA, _, hrA.hasDerivAt hmem, hΘd.log hΘ0, ?_, by linarith, by linarith⟩
  have hxiN_R : T.pl.xiN m s = R.xiN s := hK.xiN_eq s hsI
  have hxi_R : T.pl.xi m s = R.xi (T.pl.N m) s := K0b_xi_eq T m t R hK s hsI
  obtain ⟨hI, εa, εb, hεa, -, hac_eq, -⟩ :=
    dressed_site_coefficients T m t εring R hd hκ (by rw [hA4eq]; exact hA4) hN
    s hsI (by rw [← hxiN_R]; exact h0)
  rw [← hxi_R] at hac_eq
  obtain ⟨EG, hEGdef⟩ : ∃ EG : R2, (T.nbg m t).G s = T.pl.Glt m s + EG :=
    ⟨(T.nbg m t).G s - T.pl.Glt m s, by abel⟩
  have hEGn : ‖EG‖ ≤ δG := by
    have : EG = (T.nbg m t).G s - T.pl.Glt m s := by rw [hEGdef]; abel
    rw [this]; exact hEG s hs
  have hp : Layer.pCoef 1 (T.pl.xi m s) ((T.nbg m t).G s) =
      -(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) / ‖T.pl.xi m s‖ ^ 2 +
        -(inner ℝ (Layer.perp (T.pl.xi m s)) EG) / ‖T.pl.xi m s‖ ^ 2 := by
    unfold Layer.pCoef
    rw [Nat.cast_one, one_smul, hEGdef, inner_add_right, neg_add, add_div]
  have hεr := hd.εring_nonneg
  have hfac : |(1 + εa) * Real.exp ((T.nbg m t).imu s)| ≤ (1 + εring) * Real.exp 1e-7 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 + εa| ≤ 1 + εring := by
      have := abs_le.1 hεa; rw [abs_le]; constructor <;> linarith
    have h2 : Real.exp ((T.nbg m t).imu s) ≤ Real.exp 1e-7 := Real.exp_le_exp.2 (abs_le.1 hI).2
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  have e2 : (T.nbg m t).sigma κc * R.ac s / (T.nbg m t).nu κc (T.pl.N m) * T.pl.Omega m s /
      T.pl.Theta m s =
      ((1 + εa) * Real.exp ((T.nbg m t).imu s)) *
        ((-(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) /
          ‖T.pl.xi m s‖ ^ 2 * T.pl.Omega m s) /
          T.pl.Theta m s +
          (-(inner ℝ (Layer.perp (T.pl.xi m s)) EG) / ‖T.pl.xi m s‖ ^ 2 * T.pl.Omega m s) /
            T.pl.Theta m s) := by
    rw [hac_eq, hp]; ring
  rw [e2, abs_mul]
  exact mul_le_mul hfac ((abs_add_le _ _).trans (add_le_add hplanar (hnode EG hEGn))) (abs_nonneg _)
      (by positivity)

/-- After landing the wave vector of layer `m` stretches by a log factor in
`[-4·10⁻⁷, 0.8427 ∑ incrA + 4·10⁻⁷]`, the gradient and the wave vector length are continuous, and
the gradient, wave vector and amplitude do not vanish. -/
private theorem RInputsRing.orr_aux_layer {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (δD δG : ℝ) (hδD : 0 ≤ δD) (hδG : 0 ≤ δG)
    (hED : ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m s).D s - T.pl.Dlt m s‖ ≤ δD)
    (hEG : ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m t).G s - T.pl.Glt m s‖ ≤ δG)
    (hslotD : δD * (t - T.pl.t m) ≤ 5e-8)
    (hslotG : δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) *
      (t - T.pl.t m) ≤ 1e-9) :
    (∀ u ∈ Ico (T.pl.t m) t,
      -(4e-7 : ℝ) ≤ Real.log (T.pl.Agrad m u) - Real.log (T.pl.Aflat m) ∧
      Real.log (T.pl.Agrad m u) - Real.log (T.pl.Aflat m) ≤
        0.8427 * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') + 4e-7) ∧
    (∀ a ∈ Ico (T.pl.t m) t, ∀ b ∈ Ico a t,
      -(4e-7 : ℝ) ≤ Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖ ∧
      Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖ ≤
        0.8427 * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') + 4e-7) ∧
    ContinuousOn (T.pl.Agrad m) (Icc (T.pl.t m) t) ∧
    ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.t m) t) ∧
    (∀ s ∈ Ico (T.pl.t m) t, 0 < T.pl.Agrad m s ∧ T.pl.xi m s ≠ 0 ∧ T.pl.Theta m s ≠ 0) := by
  have hSR := H.state.1
  obtain ⟨_, hle, _, _⟩ := RInputsRing.prelim_aux_times H
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  obtain ⟨R, hK, hd, hwf, hcoef, hA4eq, hA4, _, _, htin, htm, _⟩ :=
    RInputsRing.orr_aux_kin H m hm1 hmk
  obtain ⟨-, hξc, hAc, hΘc, -, -⟩ := K3_reduced_continuity_ring T m hm1 t R hK hwf hd.mu_cont
  have hAc' := hAc.mono (Icc_subset_Icc_left htin)
  have hξc' := hξc.mono (Icc_subset_Icc_left htin)
  have hrate := RInputsRing.orr_aux_rate H m hm1 hmk R hK hd hwf hA4eq hA4 hcoef δD δG hδG hED hEG
  have hpos : ∀ s ∈ Ico (T.pl.t m) t, 0 < T.pl.Agrad m s ∧ T.pl.xi m s ≠ 0 ∧
      T.pl.Theta m s ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
      have hA := (feed_ring_aux_Apast H m hmk (T.pl.t m) ⟨le_rfl, hle m k hmk le_rfl⟩).1
      have hp : 0 < T.pl.Agrad m (T.pl.t m) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hA
      unfold Tower.TowerData.Agrad at hp
      exact ⟨by unfold Tower.TowerData.Agrad; exact hp,
        fun h0 ↦ by rw [h0, norm_zero, mul_zero] at hp; exact lt_irrefl _ hp,
        fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hp; exact lt_irrefl _ hp⟩
    · obtain ⟨hΘ, hx, -⟩ := hrate s ⟨h, hs.2⟩
      exact ⟨by unfold Tower.TowerData.Agrad; exact mul_pos (abs_pos.2 hΘ) (norm_pos_iff.2 hx),
          hx, hΘ⟩
  obtain ⟨hKΘ, hc1, hcM, hSm0⟩ := RInputsRing.orr_aux_totals H m hm1 hmk
  set KΘ := (1 + εring) * Real.exp 1e-7 *
      (3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
        δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m))) with hKΘdef
  set c1 := 1.8584e-8 * T.pl.sigmaFlat (m - 1) + (Real.exp 1e-7 - 1) *
      (2.4344 * T.pl.sigmaFlat (m - 1)) + δD with hc1def
  set cM := 0.7944 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m)
  set Sm := ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k'
  set L := t - T.pl.t m with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hσ10 : 0 ≤ T.pl.sigmaFlat (m - 1) := Real.sqrt_nonneg _
  have hεr := H.εring_le
  have he7 : Real.exp 1e-7 ≤ 1.0000002 ∧ 0 ≤ Real.exp 1e-7 - 1 ∧ Real.exp 1e-7 - 1 ≤
      1.0000001e-7 := by
    have hb := Real.exp_bound (x := (1e-7 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb; rw [abs_le] at hb
    refine ⟨by linarith [hb.2], by linarith [Real.add_one_le_exp (1e-7 : ℝ)], by linarith [hb.2]⟩
  have hX0 : 0 ≤ 3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) :=
    div_nonneg (by positivity) (mul_pos (Real.exp_pos _) hAf).le
  have hq0 : 0 ≤ 3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) :=
    mul_nonneg (by positivity) (div_nonneg hAf1.le hAf.le)
  have hKΘ0 : 0 ≤ KΘ := by
    rw [hKΘdef]
    exact mul_nonneg (mul_nonneg (by linarith [hεr.1]) (Real.exp_pos _).le)
        (add_nonneg hq0 (mul_nonneg hδG hX0))
  have hc10 : 0 ≤ c1 := by cas
  have hcM0 : 0 ≤ cM :=
    mul_nonneg (by norm_num) (mul_nonneg hσ10 ((RInputsRing.prelim H).1 m hm1 hmk).1.le)
  have hσL : T.pl.sigmaFlat (m - 1) * L ≤ 1.2066 := by rw [hLdef]; nlinarith
  have hKΘL : KΘ * L ≤ 1.10003e-8 := by
    have hin : (3.74 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
        δG * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m))) * L ≤ 1.1e-8 := by
      linarith
    have hf : (1 + εring) * Real.exp 1e-7 ≤ 1.00001 * 1.0000002 :=
      mul_le_mul (by linarith [hεr.2]) he7.1 (Real.exp_pos _).le (by norm_num)
    have := mul_le_mul hf hin (mul_nonneg (add_nonneg hq0 (mul_nonneg hδG hX0)) hL0) (by norm_num)
    rw [hKΘdef, mul_assoc]
    linarith
  have hc1L : c1 * L ≤ 3.662e-7 := by
    have h1 : (Real.exp 1e-7 - 1) * (T.pl.sigmaFlat (m - 1) * L) ≤ 1.0000001e-7 * 1.2066 :=
      mul_le_mul he7.2.2 hσL (mul_nonneg hσ10 hL0) (by norm_num)
    have e1 : c1 * L = 1.8584e-8 * (T.pl.sigmaFlat (m - 1) * L) +
        2.4344 * ((Real.exp 1e-7 - 1) * (T.pl.sigmaFlat (m - 1) * L)) + δD * L := by
          rw [hc1def]; ring
    rw [e1, hLdef] at *
    linarith
  have hint : ∀ a ∈ Ico (T.pl.t m) t, ∀ b ∈ Ico a t,
      (-(KΘ + c1) * (b - a) ≤ Real.log (T.pl.Agrad m b) - Real.log (T.pl.Agrad m a) ∧
        Real.log (T.pl.Agrad m b) - Real.log (T.pl.Agrad m a) ≤ (KΘ + cM + c1) * (b - a)) ∧
      (-c1 * (b - a) ≤ Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖ ∧
        Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖ ≤ (cM + c1) * (b - a)) := by
    intro a ha b hb
    have hab : a ≤ b := hb.1
    have hsub : Icc a b ⊆ Ico (T.pl.t m) t := fun x hx ↦ ⟨ha.1.trans hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hne : ∀ x ∈ Icc a b, T.pl.Agrad m x ≠ 0 := fun x hx ↦ (hpos x (hsub hx)).1.ne'
    have hneΘ : ∀ x ∈ Icc a b, T.pl.Theta m x ≠ 0 := fun x hx ↦ (hpos x (hsub hx)).2.2
    have hcontA : ContinuousOn (fun x ↦ Real.log (T.pl.Agrad m x)) (Icc a b) :=
      (hAc'.mono (fun x hx ↦ ⟨(hsub hx).1, (hsub hx).2.le⟩)).log hne
    have hcontG : ContinuousOn (fun x ↦
        Real.log (T.pl.Agrad m x) - Real.log (T.pl.Theta m x)) (Icc a b) :=
      hcontA.sub (((hΘc.mono (Icc_subset_Icc_left htin)).mono (fun x hx ↦
        ⟨(hsub hx).1, (hsub hx).2.le⟩)).log hneΘ)
    have hrates : ∀ x ∈ Ioo a b, ∃ rA rΘ : ℝ,
        HasDerivAt (fun x ↦ Real.log (T.pl.Agrad m x)) rA x ∧
        HasDerivAt (fun x ↦ Real.log (T.pl.Theta m x)) rΘ x ∧
        |rΘ| ≤ KΘ ∧ rΘ - c1 ≤ rA ∧ rA ≤ rΘ + cM + c1 := by
      intro x hx
      obtain ⟨-, -, rA, rΘ, h1, h2, h3, h4, h5⟩ :=
        hrate x ⟨lt_of_le_of_lt ha.1 hx.1, lt_trans hx.2 hb.2⟩
      exact ⟨rA, rΘ, h1, h2, h3, h4, by linarith⟩
    have hA := TowerEstimates.increment_of_rate (fun x ↦ Real.log (T.pl.Agrad m x)) a b (-(KΘ + c1))
        (KΘ + cM + c1) hcontA
      (fun x hx ↦ by
        obtain ⟨rA, rΘ, h1, -, h3, h4, h5⟩ := hrates x hx
        have := abs_le.1 h3
        exact ⟨rA, h1, by linarith, by linarith⟩) b ⟨hab, le_rfl⟩
    have hG := TowerEstimates.increment_of_rate (fun x ↦
        Real.log (T.pl.Agrad m x) - Real.log (T.pl.Theta m x)) a
        b (-c1) (cM + c1)
      hcontG (fun x hx ↦ by
        obtain ⟨rA, rΘ, h1, h2, -, h4, h5⟩ := hrates x hx
        exact ⟨rA - rΘ, h1.sub h2, by linarith, by linarith⟩) b ⟨hab, le_rfl⟩
    have hlogxi : ∀ x ∈ Icc a b, Real.log ‖T.pl.xi m x‖ = Real.log (T.pl.Agrad m x) -
        Real.log (T.pl.Theta m x) := by
      intro x hx
      obtain ⟨-, hx0, hΘ0⟩ := hpos x (hsub hx)
      unfold Tower.TowerData.Agrad
      rw [Real.log_mul (abs_ne_zero.2 hΘ0) (norm_ne_zero_iff.2 hx0), Real.log_abs]; ring
    rw [hlogxi a ⟨le_rfl, hab⟩, hlogxi b ⟨hab, le_rfl⟩]
    exact ⟨hA, hG⟩
  refine ⟨fun u hu ↦ ?_, fun a ha b hb ↦ ?_, hAc', hξc', hpos⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hint (T.pl.t m) ⟨le_rfl, lt_of_le_of_lt hu.1 hu.2⟩ u hu
    have hlen : u - T.pl.t m ≤ L := by rw [hLdef]; linarith [hu.2]
    have e0 : T.pl.Aflat m = T.pl.Agrad m (T.pl.t m) := rfl
    rw [e0]
    have k1 := mul_le_mul_of_nonneg_left hlen (add_nonneg hKΘ0 hc10)
    have k2 := mul_le_mul_of_nonneg_left hlen (add_nonneg (add_nonneg hKΘ0 hcM0) hc10)
    constructor
    · linarith
    · linarith
  · obtain ⟨-, h1, h2⟩ := hint a ha b hb
    have hlen : b - a ≤ L := by rw [hLdef]; linarith [hb.2, ha.1]
    have k1 := mul_le_mul_of_nonneg_left hlen hc10
    have k2 := mul_le_mul_of_nonneg_left hlen (add_nonneg hcM0 hc10)
    constructor
    · linarith
    · linarith

/-- Main step of the Orr bound: the gradient ratio `A_grad/A_flat` of each landed layer stays in
`[e^(-(6.7·10⁻⁷ + 5·10⁻⁸)), e^(0.008(1 + 1.1·10⁻⁵) + 10⁻⁶ + 10⁻⁷)]` with its log at most
`(1 + 1.1·10⁻⁵) ∑ incrA + 4·10⁻⁷`, and the wave vector length changes by at most `e^(10⁻⁶)` down and
`e^(0.1231 + 10⁻⁷)` up. -/
private theorem RInputsRing.orr_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (δD δG : ℕ → ℝ) (hδD : ∀ m, 0 ≤ δD m) (hδG : ∀ m, 0 ≤ δG m)
    (hED : ∀ m, 1 ≤ m → m ≤ k → ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m s).D s - T.pl.Dlt m s‖ ≤ δD m)
    (hEG : ∀ m, 1 ≤ m → m ≤ k → ∀ s ∈ Ioo (T.pl.t m) t, ‖(T.nbg m t).G s - T.pl.Glt m s‖ ≤ δG m)
    (hslotD : ∀ m, 1 ≤ m → m ≤ k → δD m * (t - T.pl.t m) ≤ 5e-8)
    (hslotG : ∀ m, 1 ≤ m → m ≤ k →
      δG m * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) *
        (t - T.pl.t m) ≤ 1e-9) :
    ∀ m, m ≤ k →
      (∀ u ∈ Icc (T.pl.t k) t,
        Real.exp (-(6.7e-7 + 5e-8)) ≤ T.pl.Agrad m u / T.pl.Aflat m ∧
        T.pl.Agrad m u / T.pl.Aflat m ≤ Real.exp (0.008 * (1 + 1.1e-5) + 1e-6 + 1e-7) ∧
        Real.log (T.pl.Agrad m u / T.pl.Aflat m) ≤
          (1 + 1.1e-5) * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') + 4e-7) ∧
      (∀ s ∈ Icc (T.pl.t m) t, ∀ u ∈ Icc s t,
        ‖T.pl.xi m s‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m u‖ ∧
        ‖T.pl.xi m u‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m s‖) := by
  intro m hm
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨_, hle, htk, _⟩ := RInputsRing.prelim_aux_times H
  have hAf := hSR.Aflat_pos m hm
  have htm : T.pl.t m ≤ t := (hle m k hm le_rfl).trans htk
  have hA6 : (1 + 1.1e-5) * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') ≤
      0.008 * (1 + 1.1e-5) := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0
      have : ∑ k' ∈ Finset.Ico 0 (k + 1), T.pl.incrA 0 k' = 0 :=
        Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
      rw [this]; norm_num
    · exact (schedule_sizes_ring pde T Cg k H.state).2.2.2.2.2.1 m h1 hm
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · subst h0
    have hA0 : ∀ u, T.pl.Agrad 0 u = T.pl.Aflat 0 := fun u ↦ by
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).2.2.1,
          TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
    have hx0 : ∀ u, ‖T.pl.xi 0 u‖ = T.pl.base.N0 := fun u ↦ by
      unfold Tower.TowerData.xi
      rw [norm_smul, (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).1, mul_one]
      unfold Tower.TowerData.N; simp [abs_of_pos T.pl.base.N0_pos]
    have hsum0 : ∑ k' ∈ Finset.Ico 0 (k + 1), T.pl.incrA 0 k' = 0 :=
      Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
    refine ⟨fun u _ ↦ ?_, fun s _ u _ ↦ ?_⟩
    · rw [hA0 u, div_self hAf.ne', hsum0]
      refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num), ?_⟩
      rw [Real.log_one]; norm_num
    · rw [hx0 s, hx0 u]
      have hN := T.pl.base.N0_pos
      exact ⟨by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e-6 by norm_num)],
        by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 0.1231 + 1e-7 by norm_num)]⟩
  · obtain ⟨hwinA, hpair, hAc, hξc, hpos⟩ :=
      RInputsRing.orr_aux_layer H m hm1 hm (δD m) (δG m) (hδD m) (hδG m)
      (hED m hm1 hm) (hEG m hm1 hm) (hslotD m hm1 hm) (hslotG m hm1 hm)
    have hSm0 := (RInputsRing.orr_aux_totals H m hm1 hm).2.2.2
    set Sm := ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k'
    have hF : ∀ u ∈ Ico (T.pl.t m) t,
        Real.exp (-(6.7e-7 + 5e-8)) ≤ T.pl.Agrad m u / T.pl.Aflat m ∧
          T.pl.Agrad m u / T.pl.Aflat m ≤ Real.exp (0.8427 * Sm + 4e-7) := by
      intro u hu
      obtain ⟨h1, h2⟩ := hwinA u hu
      have hAu := (hpos u hu).1
      have e1 : T.pl.Agrad m u / T.pl.Aflat m =
          Real.exp (Real.log (T.pl.Agrad m u) - Real.log (T.pl.Aflat m)) := by
        rw [Real.exp_sub, Real.exp_log hAu, Real.exp_log hAf]
      rw [e1]; exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 h2⟩
    have hFt : ∀ u ∈ Icc (T.pl.t m) t,
        Real.exp (-(6.7e-7 + 5e-8)) ≤ T.pl.Agrad m u / T.pl.Aflat m ∧
          T.pl.Agrad m u / T.pl.Aflat m ≤ Real.exp (0.8427 * Sm + 4e-7) := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hlt' | heq
      · exact hF u ⟨hu.1, hlt'⟩
      · subst heq
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0, show T.pl.Agrad m (T.pl.t m) = T.pl.Aflat m from rfl, div_self hAf.ne']
          exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by positivity)⟩
        · exact BoussinesqBlowup.TowerEstimates.TowerData.RInputs.orr_aux_closure (fun x ↦
              T.pl.Agrad m x / T.pl.Aflat m) (T.pl.t m) u _ _ h0
            (((hAc u ⟨hu.1, le_rfl⟩).div_const _).mono (fun x hx ↦ ⟨hx.1, hx.2.le⟩)) hF
    refine ⟨fun u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hFt u ⟨(hle m k hm le_rfl).trans hu.1, hu.2⟩
      have hup : 0.8427 * Sm + 4e-7 ≤ (1 + 1.1e-5) * Sm + 4e-7 := by nlinarith
      refine ⟨h1, h2.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
      have hFpos : 0 < T.pl.Agrad m u / T.pl.Aflat m := lt_of_lt_of_le (Real.exp_pos _) h1
      rw [Real.log_le_iff_le_exp hFpos]
      exact h2.trans (Real.exp_le_exp.2 hup)
    · have hpair' : ∀ a ∈ Ico (T.pl.t m) t, ∀ b ∈ Ico a t,
          ‖T.pl.xi m a‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m b‖ ∧
          ‖T.pl.xi m b‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m a‖ := by
        intro a ha b hb
        obtain ⟨h1, h2⟩ := hpair a ha b hb
        have ha0 := norm_pos_iff.2 (hpos a ha).2.1
        have hb0 := norm_pos_iff.2 (hpos b ⟨ha.1.trans hb.1, hb.2⟩).2.1
        have e1 : ‖T.pl.xi m b‖ = Real.exp (Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖) *
            ‖T.pl.xi m a‖ := by
          rw [Real.exp_sub, Real.exp_log hb0, Real.exp_log ha0]; field_simp
        constructor
        · have : ‖T.pl.xi m a‖ = Real.exp (-(Real.log ‖T.pl.xi m b‖ - Real.log ‖T.pl.xi m a‖)) *
              ‖T.pl.xi m b‖ := by
            rw [Real.exp_neg, Real.exp_sub, Real.exp_log hb0, Real.exp_log ha0]; field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hb0.le
        · rw [e1]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) ha0.le
      rcases lt_or_eq_of_le hu.2 with hut | hut
      · exact hpair' s ⟨hs.1, lt_of_le_of_lt hu.1 hut⟩ u ⟨hu.1, hut⟩
      · subst hut
        rcases lt_or_eq_of_le hu.1 with hsu | hsu
        · have hcw : ContinuousWithinAt (fun x ↦ ‖T.pl.xi m x‖) (Ico s u) u :=
            (hξc u ⟨hs.1.trans hu.1, le_rfl⟩).mono (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)
          have h1 := BoussinesqBlowup.TowerEstimates.TowerData.RInputs.orr_aux_closure
              (fun x ↦ ‖T.pl.xi m x‖) s u
            (Real.exp (-(1e-6 : ℝ)) * ‖T.pl.xi m s‖)
              (Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m s‖) hsu hcw
            (fun b hb ↦ by
              obtain ⟨q1, q2⟩ := hpair' s ⟨hs.1, hsu⟩ b hb
              refine ⟨?_, q2⟩
              have : Real.exp (-(1e-6 : ℝ)) * ‖T.pl.xi m s‖ ≤
                  Real.exp (-(1e-6 : ℝ)) * (Real.exp 1e-6 * ‖T.pl.xi m b‖) :=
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
                      norm_nonneg (T.pl.xi m s)],
            by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 0.1231 + 1e-7 by norm_num),
                norm_nonneg (T.pl.xi m s)]⟩

/-- The Orr bounds of `RInputsRing.orr_aux_main` for every landed layer, assembled with the base
layer. -/
private theorem RInputsRing.orr_aux_final {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (steerJet : ∀ u ∈ Icc 0 t, HasFDerivAt (T.vStS u) ((deriv T.pl.ψ u) • Tower.Jop) 0)
    (nodeOff' : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hess' : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t,
      ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      (DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m) ∧
      (DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ T.gaugeL Cg m))
    (hoffsmall : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (t - T.pl.t m) ≤ 5e-8 ∧
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) *
        (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) *
          (t - T.pl.t m) ≤ 1e-9) :
    ∀ m, m ≤ k →
      (∀ u ∈ Icc (T.pl.t k) t,
        Real.exp (-(6.7e-7 + 5e-8)) ≤ T.pl.Agrad m u / T.pl.Aflat m ∧
        T.pl.Agrad m u / T.pl.Aflat m ≤ Real.exp (0.008 * (1 + 1.1e-5) + 1e-6 + 1e-7) ∧
        Real.log (T.pl.Agrad m u / T.pl.Aflat m) ≤
          (1 + 1.1e-5) * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') + 4e-7) ∧
      (∀ s ∈ Icc (T.pl.t m) t, ∀ u ∈ Icc s t,
        ‖T.pl.xi m s‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m u‖ ∧
        ‖T.pl.xi m u‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m s‖) := by
  obtain ⟨_, hle, _, _⟩ := RInputsRing.prelim_aux_times H
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  set δ : ℕ → ℝ :=
    fun m ↦ max 0 (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))
  have hδ0 : ∀ m, 0 ≤ δ m := fun m ↦ le_max_left _ _
  have hbound : ∀ m, 1 ≤ m → m ≤ k → ∀ s ∈ Ioo (T.pl.t m) t, ∀ e : ℝ,
      e ≤ T.gaugeL Cg m * ‖T.nodeRel m s‖ → e ≤ δ m := by
    intro m hm1 hmk s hs e he
    have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
    rcases le_or_gt 0 (T.gaugeL Cg m) with hg | hg
    · exact he.trans
          ((mul_le_mul_of_nonneg_left (nodeOff' m hm1 hmk s ⟨htin.trans hs.1.le, hs.2.le⟩) hg).trans
        (le_max_right _ _))
    · exact he.trans ((mul_nonpos_iff.2 (Or.inr ⟨hg.le, norm_nonneg _⟩)).trans (hδ0 m))
  refine RInputsRing.orr_aux_main H δ δ hδ0 hδ0 ?_ ?_ ?_ ?_
  · intro m hm1 hmk s hs
    have hs0 : s ∈ Icc 0 t := ⟨by rw [← ht0]; exact (hle 0 m (by omega) hmk).trans hs.1.le, hs.2.le⟩
    have hdiffu : ∀ i < m, DifferentiableAt ℝ (T.pl.uL i s) 0 := fun i hi ↦
      (H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩).diffu
    obtain ⟨E, hE, hEn⟩ :=
      K0f'_nbg_D_eq_Dlt T m s s ((hle (m - 1) m (by omega) hmk).trans hs.1.le) le_rfl
      (steerJet s hs0) hdiffu (T.gaugeL Cg m)
      (fun x hx ↦
        (hess' m hm1 hmk s ⟨(hle (m - 1) m (by omega) hmk).trans hs.1.le, hs.2.le⟩ x hx).2)
    rw [hE, add_sub_cancel_left]
    exact hbound m hm1 hmk s hs _ hEn
  · intro m hm1 hmk s hs
    have hs0 : s ∈ Icc 0 t := ⟨by rw [← ht0]; exact (hle 0 m (by omega) hmk).trans hs.1.le, hs.2.le⟩
    have hcore := (H.core s hs0).1
    have hdiffθ : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i s) 0 := fun i hi ↦
      (H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩).diffθ
    obtain ⟨E, hE, hEn⟩ := K0d_nbg_G T m t s ((hle (m - 1) m (by omega) hmk).trans hs.1.le)
        hs.2.le hcore.fderiv
      hcore.differentiableAt hdiffθ (T.gaugeL Cg m)
      (fun x hx ↦
        (hess' m hm1 hmk s ⟨(hle (m - 1) m (by omega) hmk).trans hs.1.le, hs.2.le⟩ x hx).1)
    rw [hE, add_sub_cancel_left]
    exact hbound m hm1 hmk s hs _ hEn
  · intro m hm1 hmk
    rcases le_or_gt 0 (T.gaugeL Cg m *
        (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) with hg | hg
    · have : δ m = T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
        max_eq_right hg
      rw [this]; exact (hoffsmall m hm1 hmk).1
    · have : δ m = 0 := max_eq_left hg.le
      rw [this, zero_mul]; norm_num
  · intro m hm1 hmk
    rcases le_or_gt 0 (T.gaugeL Cg m *
        (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) with hg | hg
    · have : δ m = T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
        max_eq_right hg
      rw [this]; exact (hoffsmall m hm1 hmk).2
    · have : δ m = 0 := max_eq_left hg.le
      rw [this, zero_mul, zero_mul]; norm_num

/-- The Orr bound of Theorem R: for every landed layer the gradient ratio `A_grad/A_flat` stays
within `e^(-(6.7·10⁻⁷ + 5·10⁻⁸))` and `e^(0.008(1 + 1.1·10⁻⁵) + 10⁻⁶ + 10⁻⁷)` with the planar
increment bound on its log, and the wave vector length moves by at most the factors `e^(10⁻⁶)` and
`e^(0.1231 + 10⁻⁷)`. -/
theorem RInputsRing.orr {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m ≤ k →
      (∀ u ∈ Icc (T.pl.t k) t,
        Real.exp (-(6.7e-7 + 5e-8)) ≤ T.pl.Agrad m u / T.pl.Aflat m ∧
        T.pl.Agrad m u / T.pl.Aflat m ≤ Real.exp (0.008 * (1 + 1.1e-5) + 1e-6 + 1e-7) ∧
        Real.log (T.pl.Agrad m u / T.pl.Aflat m) ≤
          (1 + 1.1e-5) * (∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k') + 4e-7) ∧
      (∀ s ∈ Icc (T.pl.t m) t, ∀ u ∈ Icc s t,
        ‖T.pl.xi m s‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m u‖ ∧
        ‖T.pl.xi m u‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m s‖) := by
  intro m hm
  exact RInputsRing.orr_aux_final H H.steerJet H.nodeOff H.hess
    (fun m' hm1 hmk ↦ ⟨(H.offSmall m' hm1 hmk).1, (H.offSmall m' hm1 hmk).2.1⟩) m hm

end Tower
end EulerBlowup.Ring
