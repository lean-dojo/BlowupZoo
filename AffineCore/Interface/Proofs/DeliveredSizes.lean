/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Interface.Proofs.DeliveredDerivControl
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Proposition 6.1, part H0': gauge, core size and clock rates

Part H0' of Proposition 6.1: at every stage, the cascade hypothesis `CascadeHypH0p` on the gauge
`Π_m`, the size of the core and the clock rates holds for every readout in standing with Theorem A,
under `Largeness` and a dominating selected master sequence (`DeliveredSizesStatement.proof`). The
helpers compare the stage scales `σ_j`, the times `t_in`, `T*` and the inverse core radius with the
gauge, and the master constants with `N_m^(7/10)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredSizesStatement

/-- Under the facts of Lemma S with `A₀ ≥ 1`, every stage scale `σ_j` is at least `1`, starting from
`σ_0 = √A₀`. -/
private theorem h0_one_le_sigma (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S) (hA0 : 1 ≤ P.A0) : ∀ j : ℕ, 1 ≤ S.sigma j
  | 0 => by
    rw [hS.sigma_zero, DesignParams.sigma0]
    exact Real.one_le_sqrt.mpr hA0
  | j + 1 => by
    have ih := h0_one_le_sigma W P ε N1 k S hS hA0 j
    have h3 : S.sigma (j + 1 - 1) ^ 3 ≤ S.sigma (j + 1) :=
      (hS.sigma_separation (j := j + 1) (by omega)).2
    rw [Nat.add_sub_cancel] at h3
    have h9 : 1 ≤ S.sigma j ^ 3 := one_le_pow₀ ih
    linarith

/-- Under the facts of Lemma S, the stage scale is at most its envelope `√C_Σ N_j^(β/2)` for
`j ≥ 1`. -/
theorem h0_sigma_le_env (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S) (hCSig : 0 ≤ W.CSig) (j : ℕ) (hj : 1 ≤ j)
    (hNj : 0 ≤ N P N1 j) : S.sigma j ≤ Real.sqrt W.CSig * N P N1 j ^ (beta / 2) := by
  have hlaw : S.sigma j ^ 2 ≤ W.CSig * N P N1 j ^ beta := (hS.clock_window hj).2
  have henv : Real.sqrt W.CSig * N P N1 j ^ (beta / 2) = Real.sqrt (W.CSig * N P N1 j ^ beta) := by
    rw [Real.sqrt_mul hCSig]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNj]
    congr 1
    ring
  rw [henv]
  exact Real.le_sqrt_of_sq_le hlaw

/-- If `K` is monotone, dominates `1 + CRc`, passes its threshold at `k_m` and
`3 (log N_m)² ≤ N_m^(7/10)`, then `3 (1 + CRc k') K k' ≤ N_m^(7/10)` for every `k' ≤ k_m`. -/
private theorem h0_master (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (CRc K : ℕ → ℝ)
    (hmono : Monotone K) (hdom : ∀ j : ℕ, 1 + CRc j ≤ K j) (hCRc : ∀ j : ℕ, 0 ≤ CRc j)
    (hsel : K (k m) ≤ Real.log (N P N1 m))
    (hN8 : 3 * Real.log (N P N1 m) ^ 2 ≤ N P N1 m ^ ((7 : ℝ) / 10)) :
    ∀ k' : ℕ, k' ≤ k m → 3 * (1 + CRc k') * K k' ≤ (N P N1 m) ^ ((7 : ℝ) / 10) := by
  intro k' hk'
  have h1 : 1 + CRc k' ≤ K k' := hdom k'
  have h0 : 0 ≤ 1 + CRc k' := by linarith [hCRc k']
  have hK : K k' ≤ K (k m) := hmono hk'
  calc 3 * (1 + CRc k') * K k' ≤ 3 * K k' * K k' := by nlinarith
    _ ≤ 3 * Real.log (N P N1 m) * Real.log (N P N1 m) := by nlinarith
    _ = 3 * Real.log (N P N1 m) ^ 2 := by ring
    _ ≤ (N P N1 m) ^ ((7 : ℝ) / 10) := hN8

/-- The scale of the previous stage is below the gauge: `σ_{m-1} ≤ Π_m`, when its envelope is. -/
private theorem h0_sigma_le_gauge (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hS : ReadoutFacts W P ε N1 k S) (hCSig : 0 ≤ W.CSig)
    (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j)
    (henv : (if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2))
      ≤ gaugePi P N1 m) : S.sigma (m - 1) ≤ gaugePi P N1 m := by
  by_cases h0 : m - 1 = 0
  · rw [ite_eq_left h0] at henv
    rw [h0, hS.sigma_zero]
    exact henv
  · rw [ite_eq_right h0] at henv
    exact (h0_sigma_le_env W P ε N1 k S hS hCSig (m - 1) (by omega)
        (hNpos (m - 1) (by omega)).le).trans
      henv

/-- Under the facts of Lemma S, `0 < t_in(m) < T*` and the ramp time `1/Γ_m` fits before `T*`. -/
private theorem h0_times (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hS : ReadoutFacts W P ε N1 k S) :
    0 < S.tIn m ∧ S.tIn m < S.Tstar ∧ (S.Gam P N1 k m)⁻¹ < S.Tstar - S.tIn m := by
  have h1 := hS.tIn_lt_tA hm
  have h2 := hS.tA_lt_tOne hm
  have h3 := hS.tOne_lt_tB hm
  have h5 := hS.tB_lt_Tstar hm
  have h8 := hS.tOne_eq hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmono := Interface.DeliveredDerivControlStatement.h2_tIn_mono W P ε N1 k S hS (le_refl 1) n
  rw [hS.tIn_one] at hmono
  refine ⟨by linarith, by linarith, ?_⟩
  rw [h8] at h3
  linarith

/-- For `m ≥ 2`, the remaining time `T* - t_in(m)` is at most the gauge `Π_m` when `C_T ≤ Π_m`. -/
private theorem h0_length_two (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 2 ≤ m) (hS : ReadoutFacts W P ε N1 k S)
    (hA0 : 1 ≤ P.A0) (hCT : W.CT ≤ gaugePi P N1 m) : S.Tstar - S.tIn m ≤ gaugePi P N1 m := by
  have htail := hS.tail_time (j := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at htail
  have hσ1 : 1 ≤ S.sigma (m - 1 - 1) := h0_one_le_sigma W P ε N1 k S hS hA0 _
  have hpos : 0 < S.Tstar - S.tIn m := by
    have := (h0_times W P ε N1 k S m (by omega) hS).2.1
    linarith
  have hCT0 : 0 ≤ W.CT := by
    rcases lt_or_ge W.CT 0 with hneg | hge
    · have : W.CT / S.sigma (m - 1 - 1) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · exact hge
  calc S.Tstar - S.tIn m ≤ W.CT / S.sigma (m - 1 - 1) := htail
    _ ≤ W.CT := div_le_self hCT0 hσ1
    _ ≤ gaugePi P N1 m := hCT

/-- For the first stage, `T* - t_in(1) ≤ Π_1` under the explicit largeness bound on `Π_1`. -/
private theorem h0_length_one (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S) (hA0 : 1 ≤ P.A0)
    (hs1 : 0 < P.sStar) (hs2 : P.sStar < 1) (hΛ : 0 < P.Lambda1) (hk1 : k 1 ≤ Q P 1 / 120)
    (hN1 : 1 ≤ N1)
    (hN6 : ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
        / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 ≤ gaugePi P N1 1) :
    S.Tstar - S.tIn 1 ≤ gaugePi P N1 1 := by
  have h4 := hS.tB_eq_tIn_succ (m := 1) le_rfl
  have h8 := hS.tOne_eq (m := 1) le_rfl
  have h9 := hS.tB_eq (m := 1) le_rfl
  have htA := hS.tA_one
  have htail := hS.tail_time (j := 1) le_rfl
  have hσ0 : S.sigma 0 = P.sigma0 := hS.sigma_zero
  have hσ0pos : 0 < P.sigma0 := by
    rw [DesignParams.sigma0]
    exact Real.sqrt_pos.mpr (by linarith)
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hs1 (by linarith [Real.pi_gt_three])
  have hΓeq : S.Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by
    simp only [SkeletonReadout.Gam, stageRate, stageTilt, le_refl, ite_true, hσ0]
  have hΛeq : SkeletonReadout.Lam P N1 k 1 = P.Lambda1 := by rfl
  have hΓpos : 0 < P.sigma0 * Real.sin P.sStar := mul_pos hσ0pos hsin
  have hlogN1 : 0 ≤ Real.log N1 := Real.log_nonneg hN1
  have hL1 : logGain P N1 k 1 ≤ (((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 := by
    unfold logGain
    have hk : (k 1 : ℝ) ≤ ((Q P 1 / 120 : ℕ) : ℝ) := by exact_mod_cast hk1
    exact mul_le_mul_of_nonneg_right (by linarith) hlogN1
  have hlen : S.tIn 2 - S.tIn 1
      = (logGain P N1 k 1 + 2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar) := by
    rw [← h4, h9, h8, htA, hS.tIn_one, hΓeq, hΛeq]
    field_simp
    ring
  have hsum : S.Tstar - S.tIn 1 = (S.Tstar - S.tIn 2) + (S.tIn 2 - S.tIn 1) := by ring
  rw [hsum, hlen]
  rw [show (1 : ℕ) - 1 = 0 from rfl, hσ0] at htail
  calc S.Tstar - S.tIn 2 + (logGain P N1 k 1 + 2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar)
      ≤ W.CT / P.sigma0
        + ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
          / (P.sigma0 * Real.sin P.sStar) :=
        add_le_add htail (div_le_div_of_nonneg_right (by linarith) hΓpos.le)
    _ ≤ gaugePi P N1 1 := by linarith

/-- For `N₁ > e` and an admissible design, every stage `m ≥ 1` has `N_m > 1`, `ℓ_m > 0` and
`ℓ_m N_m + 1 ≤ N_m`. -/
private theorem h0_sched (P : DesignParams) (N1 : ℝ) (hN1 : Real.exp 1 < N1) (hA0 : 1 ≤ P.A0)
    (hs0 : 0 < P.s0) (hs1 : P.s0 < 1) (hCell : 4 ≤ P.Cell) :
    ∀ m : ℕ, 1 ≤ m → 1 < N P N1 m ∧ 0 < ell P N1 m ∧ ell P N1 m * N P N1 m + 1 ≤ N P N1 m
  | 0, h0 => absurd h0 (by omega)
  | 1, _ => by
    have he : (2 : ℝ) < Real.exp 1 := by cega
    have hN0 : (1 : ℝ) ≤ P.N0 := by
      rw [DesignParams.N0]
      have : 1 ≤ datumN0 P.A0 := by
        rw [datumN0]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      exact_mod_cast this
    simp only [N, ell]
    have hden : 0 < P.Cell * P.N0 := by positivity
    have hell : P.s0 / (P.Cell * P.N0) ≤ 1 / 4 := by
      rw [div_le_iff₀ hden]
      nlinarith
    refine ⟨by linarith, div_pos hs0 hden, ?_⟩
    nlinarith [div_pos hs0 hden]
  | (n + 2), _ => by
    have he : (2 : ℝ) < Real.exp 1 := by cega
    have hx : N1 ≤ N P N1 (n + 1) :=
      Construction.Cascade.OrderChoice.N1_le_N P (by linarith) (Nat.le_add_left 1 n)
    have hx2 : 2 < N P N1 (n + 1) := by linarith
    have hxpos : 0 < N P N1 (n + 1) := by linarith
    have hQ : 1 ≤ Q P (n + 2) := by unfold Q; omega
    simp only [N, ell]
    have hy : N P N1 (n + 1) ≤ N P N1 (n + 1) ^ Q P (n + 2) := by
      calc N P N1 (n + 1) = N P N1 (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ N P N1 (n + 1) ^ Q P (n + 2) := pow_le_pow_right₀ (by linarith) hQ
    have hcube : (8 : ℝ) ≤ N P N1 (n + 1) ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2.le 3
      norm_num at h
      exact h
    have hrpow : N P N1 (n + 1) ^ (-suppExp) = (N P N1 (n + 1) ^ (3 : ℕ))⁻¹ := by
      rw [suppExp, Real.rpow_neg hxpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hrpow]
    refine ⟨lt_of_lt_of_le (by linarith) hy, by positivity, ?_⟩
    have hprod : (N P N1 (n + 1) ^ (3 : ℕ))⁻¹ * N P N1 (n + 1) ^ Q P (n + 2)
        ≤ N P N1 (n + 1) ^ Q P (n + 2) / 8 := by
      rw [inv_mul_eq_div, div_le_div_iff_of_pos_left (by linarith) (by linarith) (by norm_num)]
      exact hcube
    linarith

/-- H0' at one stage: from admissibility, the facts of Lemma S, `N₁ > e` and the gauge bounds on the
cell, the envelope, `C_T` and the master sequence, `CascadeHypH0p` holds at stage `m`. -/
private theorem h0_core (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (CRc K : ℕ → ℝ)
    (hm : 1 ≤ m)
    (hP : P.Admissible) (hk : KAdmissible P k) (hS : ReadoutFacts W P ε N1 k S)
    (hN1 : Real.exp 1 < N1) (hCSig : 0 ≤ W.CSig)
    (hcell : (ell P N1 m)⁻¹ ≤ gaugePi P N1 m)
    (hgauge : gaugePi P N1 m ≤ N P N1 m ^ ((5 : ℝ) / (Q P m : ℝ)))
    (henv : (if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2))
      ≤ gaugePi P N1 m)
    (hCT : W.CT ≤ gaugePi P N1 m)
    (hN6 : m = 1 → ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
        / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 ≤ gaugePi P N1 1)
    (hmono : Monotone K) (hdom : ∀ j : ℕ, 1 + CRc j ≤ K j) (hCRc : ∀ j : ℕ, 0 ≤ CRc j)
    (hsel : K (k m) ≤ Real.log (N P N1 m))
    (hN8 : 3 * Real.log (N P N1 m) ^ 2 ≤ N P N1 m ^ ((7 : ℝ) / 10)) :
    CascadeHypH0p W Lc P B ε N1 k S m CRc K := by
  have he : (2 : ℝ) < Real.exp 1 := by cega
  have hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j :=
    AffineCore.Construction.Cascade.OrderChoice.N_pos P (by linarith)
  have hσ1 : 1 ≤ S.sigma (m - 1) := h0_one_le_sigma W P ε N1 k S hS hP.one_le_A0 _
  have hsigPi : S.sigma (m - 1) ≤ gaugePi P N1 m :=
    h0_sigma_le_gauge W P ε N1 k S m hm hS hCSig hNpos henv
  obtain ⟨ht0, htT, hΓinv⟩ := h0_times W P ε N1 k S m hm hS
  have hΓpos : 0 < S.Gam P N1 k m := hS.Gam_pos hm
  have hlen : S.Tstar - S.tIn m ≤ gaugePi P N1 m := by
    by_cases h1 : m = 1
    · subst h1
      exact h0_length_one W P ε N1 k S hS hP.one_le_A0 hP.sStar_pos hP.sStar_lt_one hP.Lambda1_pos
        (hk 1 le_rfl) (by linarith) (hN6 rfl)
    · exact h0_length_two W P ε N1 k S m (by omega) hS hP.one_le_A0 hCT
  have hPipos : 0 < gaugePi P N1 m := lt_of_lt_of_le (by linarith) hsigPi
  have hΓle : S.Gam P N1 k m ≤ gaugePi P N1 m := by
    have hsin :
        Real.sin (stageTilt P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))) ≤ 1 :=
      Real.sin_le_one _
    have hG : S.Gam P N1 k m ≤ S.sigma (m - 1) := by
      unfold SkeletonReadout.Gam stageRate
      nlinarith
    exact hG.trans hsigPi
  have hΓge : (gaugePi P N1 m)⁻¹ ≤ S.Gam P N1 k m := by
    rw [inv_le_comm₀ hPipos hΓpos]
    linarith
  obtain ⟨hNgt, hellpos, hellN⟩ :=
    h0_sched P N1 hN1 hP.one_le_A0 hP.s0_pos hP.s0_lt_one hP.four_le_Cell m hm
  have hQ : 201 ≤ Q P m := by
    have := hP.q0_large
    unfold Q
    omega
  exact ⟨hcell, hgauge, hQ, ⟨hσ1, hsigPi⟩, ⟨hΓge, hΓle⟩, ⟨ht0, htT, hlen⟩, hk m hm,
    h0_master P N1 k m CRc K hmono hdom hCRc hsel hN8, ⟨hNgt, hellpos, hellN⟩⟩

end DeliveredSizesStatement

open Interface.DeliveredSizesStatement in
/-- Proposition 6.1 (H0'). For every readout in standing with Theorem A, under `Largeness` and a
selected dominating master sequence, `CascadeHypH0p` holds at every stage `m ≥ 1`. -/
theorem DeliveredSizesStatement.proof : DeliveredSizesStatement := by
  intro W Lc A C P B ε _ K hMD N1 k S hA hL hMS m hm
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  have hV : W.Valid := hA.skel.valid
  have hin : S.tIn m ∈ S.Iwin m := ⟨le_rfl, lt_trans (hf.tIn_lt_tA hm)
    (lt_trans (hf.tA_lt_tOne hm) (lt_trans (hf.tOne_lt_tB hm) (hf.tB_lt_Tstar hm)))⟩
  have hCSig : 0 ≤ W.CSig := by
    have hz := hf.zeta_window hm hin
    have hHi : 0 ≤ W.zetaHi := le_trans hV.zetaLo_pos.le (hz.1.trans hz.2)
    unfold StageWindows.CSig
    exact mul_nonneg hHi (Real.exp_pos _).le
  have henv := hL.letters.cascadeClockEnv_le_gauge hm
  simp only [Cascade.cascadeClockEnv] at henv
  have hN6 : ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
      / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 ≤ gaugePi P N1 1 := by
    have h := hL.n6
    unfold LargenessN6 logGain at h
    simpa only [N] using h
  have hCRc : ∀ j : ℕ, 0 ≤ CRcOf P j := fun j ↦ ENNReal.toReal_nonneg
  exact h0_core W Lc P B ε N1 k S m (CRcOf P) K hm hA.skel.admissible hA.skel.kAdmissible
      hf hL.exp_one_lt
    hCSig (hL.n5.cell.at hm) (hL.n7.gauge.at hm) henv (hL.n5.CT_le_gauge hm) (fun _ ↦ hN6)
      hMD.1 hMD.2 hCRc
    (hMS m hm) (hL.n8.three_log_sq hm)

end Interface

end AffineCore
