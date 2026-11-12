/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

public import EulerBlowup.SolutionConstruction.TimeRegularity.SteerRows
import CAS.CEGA

/-!
# The layer inputs of the node derivative bounds

The eventual lower bound on `m0` (`m0_eventually_ge`) and the inputs for `nodeRel_deriv_bound`:
layer time rows `L`, `Ls`, `Lv` for every layer with `Ls_m^(j+1) Lv_m` eventually at most a constant
times `N_m⁻¹` (`node_deriv_bound_s_asm_6_aux_C4v3`), and series whose terms are eventually at most
`D / N_m`. We also compare the envelopes of older layers (`nodeRel_deriv_bound_s_asm_6_aux_F2`) and
bound the pinned node size (`nodeRel_deriv_bound_s_asm_6_aux_F6P`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- `m0` of the layers is eventually at least any given `j`. -/
theorem m0_eventually_ge (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (j : ℕ) :
    ∃ mstar : ℕ, ∀ m, mstar ≤ m → j ≤ Tower.m0β (T.pl.P m).β := by
  have hgl := SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore
  obtain ⟨-, hm0⟩ := SolutionConstruction.Escalation.beta_tendsto_zero NStar κc T.pl.frakA T.pl.rho
      (fun n ↦ (T.pl.P n).β) hgl hT.halving
  have hev := (Filter.tendsto_atTop.1 hm0) (j : ℝ)
  obtain ⟨mstar, hmstar⟩ := Filter.eventually_atTop.1 hev
  refine ⟨mstar, fun m hm ↦ ?_⟩
  have h := hmstar m hm
  have hdef : SolutionConstruction.Escalation.m0 ((T.pl.P m).β) = Tower.m0β (T.pl.P m).β := rfl
  rw [hdef] at h
  exact_mod_cast h

/-- A series whose terms are eventually at most `D / N_m`, with `N_m² ≤ N_(m+1)`, has partial sums
at most the first `mstar` terms plus `2D`. -/
private theorem node_deriv_bound_s_asm_6_aux_series (a N : ℕ → ℝ) (mstar : ℕ) (D : ℝ)
    (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hD : 0 ≤ D)
    (hN2 : 2 ≤ N 1) (hlad : ∀ m, 1 ≤ m → N m ^ 2 ≤ N (m + 1))
    (hterm : ∀ m, 1 ≤ m → mstar ≤ m → a m ≤ D * (N m)⁻¹) :
    ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 (k + 1), a m ≤ (∑ m ∈ Finset.Icc 1 mstar, a m) + 2 * D := by
  have hpow : ∀ m, 1 ≤ m → (2 : ℝ) ^ m ≤ N m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hN2
    | succ m hm ih =>
      have h2m : (2 : ℝ) ≤ 2 ^ m := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      have h0 : (0 : ℝ) ≤ 2 ^ m := by positivity
      calc (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
        _ ≤ 2 ^ m * 2 ^ m := mul_le_mul_of_nonneg_right h2m h0
        _ = (2 ^ m) ^ 2 := by ring
        _ ≤ N m ^ 2 := pow_le_pow_left₀ h0 ih 2
        _ ≤ N (m + 1) := hlad m hm
  have hinv : ∀ m, 1 ≤ m → (N m)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    rw [one_div, inv_pow]
    exact inv_anti₀ hp (hpow m hm)
  intro k
  set S := Finset.Icc 1 (k + 1) with hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m ↦ m < mstar)]
  have hhead : ∑ m ∈ S.filter (fun m ↦ m < mstar), a m ≤ ∑ m ∈ Finset.Icc 1 mstar, a m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, hS] at hm ⊢
      exact ⟨hm.1.1, hm.2.le⟩
    · intro m hm _
      exact ha m (Finset.mem_Icc.1 hm).1
  have htail : ∑ m ∈ S.filter (fun m ↦ ¬ m < mstar), a m ≤ 2 * D := by
    calc ∑ m ∈ S.filter (fun m ↦ ¬ m < mstar), a m
        ≤ ∑ m ∈ S.filter (fun m ↦ ¬ m < mstar), D * (1 / 2 : ℝ) ^ m := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc, hS, not_lt] at hm
          exact (hterm m hm.1.1 hm.2).trans (mul_le_mul_of_nonneg_left (hinv m hm.1.1) hD)
      _ ≤ ∑ m ∈ Finset.range (k + 2), D * (1 / 2 : ℝ) ^ m := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc, hS] at hm
            exact Finset.mem_range.2 (by omega)
          · intro m _ _; positivity
      _ = D * ∑ m ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ m := by rw [Finset.mul_sum]
      _ ≤ D * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hD
      _ = 2 * D := by ring
  linarith

/-- The envelope `envU` is nonnegative. -/
theorem node_deriv_bound_s_asm_6_aux_envU_nonneg (Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (j m : ℕ)
    (hN1 : 1 ≤ T.pl.N m) (hNp : 0 ≤ T.pl.N (m - 1)) : 0 ≤ envU Cg T j m := by
  unfold envU
  have hK : 0 ≤ Layer.Kreg j (T.pl.P m).β := by unfold Layer.Kreg; positivity
  have hlog : 0 ≤ Real.log (T.pl.N m) := Real.log_nonneg hN1
  exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hlog _)) (pow_nonneg hNp 3)

/-- `Ls_m^(j+1) Lv_m` is eventually at most a constant times `N_m⁻¹`. -/
private theorem node_deriv_bound_s_asm_6_aux_C4bG (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (j mstar : ℕ) (Kc Cσ : ℝ)
    (Ls Lv : ℕ → ℝ) (hKc : 1 ≤ Kc) (hCσ : 1 ≤ Cσ)
    (hLs0 : ∀ m, 1 ≤ m → 0 ≤ Ls m) (hLv0 : ∀ m, 1 ≤ m → 0 ≤ Lv m)
    (hLs : ∀ m, 1 ≤ m → mstar ≤ m →
      Ls m ≤ Kc * (envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m))
    (hLv : ∀ m, 1 ≤ m →
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2))
    (hβ : ∀ m, 1 ≤ m → 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) (hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m)
    (henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T j m) (hσ0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.sigmaFlat m)
    (hσ : ∀ m, 1 ≤ m → T.pl.sigmaFlat m ≤ Cσ * T.pl.N m ^ (T.pl.P m).β)
    (Cψ : ℝ) (hCψ : 1 ≤ Cψ) (hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ)
    (hm0 : ∀ m, 1 ≤ m → mstar ≤ m → j ≤ Tower.m0β (T.pl.P m).β)
    (henv : ∀ m, 1 ≤ m → mstar ≤ m →
      envU Cg T j m ^ (Tower.m0β (T.pl.P m).β + 1) * T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) ≤
        T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)))
    (hG0 : ∀ m, 1 ≤ m → 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β))
    (hG : ∀ m, 1 ≤ m → mstar ≤ m → (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤
      T.pl.N m ^ ((T.pl.P m).β / 4)) :
    ∀ m, 1 ≤ m → mstar ≤ m →
      Ls m ^ (j + 1) * Lv m ≤ (Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * (Kc * Cσ)) *
        (T.pl.N m)⁻¹ := by
  intro m hm hms
  obtain ⟨hβ0, hβ1⟩ := hβ m hm
  set β := (T.pl.P m).β
  set N := T.pl.N m
  set U := envU Cg T j m
  set σ := T.pl.sigmaFlat m
  set G := (T.pl.P m).gauge (Cg β)
  have hN : 1 ≤ N := hN1 m hm
  have hNpos : 0 < N := by linarith
  have hU0 : 0 ≤ U := henv0 m hm
  have hs0 : 0 ≤ σ := hσ0 m hm
  have hKc0 : 0 ≤ Kc := by linarith
  have hCσ0 : 0 ≤ Cσ := by linarith
  have hCψ0 : 0 ≤ Cψ := by linarith
  have hm0β : ((Tower.m0β β : ℕ) : ℝ) * β ≤ 1 / 8 := by
    have hfl : ((Tower.m0β β : ℕ) : ℝ) ≤ 1 / (8 * β) := by
      unfold Tower.m0β
      have h1 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        norm_num
      exact h1.trans (Nat.floor_le (by positivity))
    calc ((Tower.m0β β : ℕ) : ℝ) * β ≤ 1 / (8 * β) * β := mul_le_mul_of_nonneg_right hfl hβ0.le
      _ = 1 / 8 := by field_simp
  have hexpj : β * ((j : ℝ) + 1) ≤ 0.1375 := by
    have hjm : ((j : ℝ) + 1) ≤ (Tower.m0β β : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hm0 m hm hms)
    calc β * ((j : ℝ) + 1) ≤ β * ((Tower.m0β β : ℝ) + 1) := mul_le_mul_of_nonneg_left hjm hβ0.le
      _ = (Tower.m0β β : ℝ) * β + β := by ring
      _ ≤ 1 / 8 + 1 / 80 := add_le_add hm0β hβ1
      _ = 0.1375 := by norm_num
  have hmono : ∀ a c : ℝ, a ≤ c → N ^ a ≤ N ^ c := fun a c h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have hone : ∀ a : ℝ, 0 ≤ a → 1 ≤ N ^ a := fun a ha ↦ Real.one_le_rpow hN ha
  have hU1 : U ^ (j + 1) ≤ 2 * N ^ (0.1375 : ℝ) := by
    have hN8 : N ^ (β / 8) ≤ N ^ (0.1375 : ℝ) := hmono _ _ (by linarith)
    have h1375 : 1 ≤ N ^ (0.1375 : ℝ) := hone _ (by norm_num)
    by_cases hU1 : U ≤ 1
    · have : U ^ (j + 1) ≤ 1 := pow_le_one₀ hU0 hU1
      linarith
    · push Not at hU1
      have hpow : U ^ (j + 1) ≤ U ^ (Tower.m0β β + 1) :=
        pow_le_pow_right₀ hU1.le (Nat.succ_le_succ (hm0 m hm hms))
      have hroom : U ^ (Tower.m0β β + 1) ≤ N ^ (β / 8) := by
        have h := henv m hm hms
        have hpos : 0 < N ^ (-(13 / 8 * β)) := Real.rpow_pos_of_pos hNpos _
        have h2 : U ^ (Tower.m0β β + 1) ≤ N ^ (-(3 / 2 * β)) / N ^ (-(13 / 8 * β)) :=
          (le_div_iff₀ hpos).2 h
        have h3 : N ^ (-(3 / 2 * β)) / N ^ (-(13 / 8 * β)) = N ^ (β / 8) := by
          rw [← Real.rpow_sub hNpos]; congr 1; ring
        rw [h3] at h2; exact h2
      linarith [hpow.trans (hroom.trans hN8)]
  have hσm := hσ m hm
  have hσ1 : σ ≤ Cσ * N ^ (1 / 80 : ℝ) :=
    hσm.trans (mul_le_mul_of_nonneg_left (hmono _ _ hβ1) hCσ0)
  have hσpow : σ ^ (j + 1) ≤ Cσ ^ (j + 1) * N ^ (0.1375 : ℝ) := by
    have h1 : σ ^ (j + 1) ≤ (Cσ * N ^ β) ^ (j + 1) := pow_le_pow_left₀ hs0 hσm _
    have h2 : (Cσ * N ^ β) ^ (j + 1) = Cσ ^ (j + 1) * N ^ (β * ((j : ℝ) + 1)) := by
      rw [mul_pow, Real.rpow_mul hNpos.le]
      congr 1
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hmono _ _ hexpj) (by positivity))
  have hσpow' : (Cψ * σ) ^ (j + 1) ≤ (Cψ * Cσ) ^ (j + 1) * N ^ (0.1375 : ℝ) := by
    rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσpow (pow_nonneg hCψ0 _)
  have hψm := hψ m hm
  have hLs1 : Ls m ≤ Kc * (U + Cψ * σ) := by
    refine (hLs m hm hms).trans (mul_le_mul_of_nonneg_left ?_ hKc0)
    have : T.pl.psi0 (m + 1) * σ ≤ Cψ * σ := mul_le_mul_of_nonneg_right hψm.2 hs0
    linarith
  have hLspow : Ls m ^ (j + 1) ≤ Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * N ^
      (0.1375 : ℝ) := by
    have hCs0 : 0 ≤ Cψ * σ := mul_nonneg hCψ0 hs0
    have h1 : Ls m ^ (j + 1) ≤ (Kc * (U + Cψ * σ)) ^ (j + 1) := pow_le_pow_left₀ (hLs0 m hm) hLs1 _
    have h2 : (U + Cψ * σ) ^ (j + 1) ≤ 2 ^ (j + 1) * (U ^ (j + 1) + (Cψ * σ) ^ (j + 1)) :=
      fan_err_rows_aux_add_pow U (Cψ * σ) hU0 hCs0 _
    have h3 : U ^ (j + 1) + (Cψ * σ) ^ (j + 1) ≤ (2 + (Cψ * Cσ) ^ (j + 1)) * N ^ (0.1375 : ℝ) := by
      linarith
    calc Ls m ^ (j + 1) ≤ (Kc * (U + Cψ * σ)) ^ (j + 1) := h1
      _ = Kc ^ (j + 1) * (U + Cψ * σ) ^ (j + 1) := mul_pow _ _ _
      _ ≤ Kc ^ (j + 1) * (2 ^ (j + 1) * ((2 + (Cψ * Cσ) ^ (j + 1)) * N ^ (0.1375 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * N ^ (0.1375 : ℝ) := by ring
  have hLv1 : Lv m ≤ Kc * Cσ * (N ^ (1 / 80 : ℝ) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) := by
    have hA : N ^ (-2 + 5 / 2 * β) ≤ N ^ (5 / 160 - 2 : ℝ) := hmono _ _ (by linarith)
    have hG0' : 0 ≤ G := hG0 m hm
    have hGle : G ^ 2 ≤ N ^ (1 / 160 : ℝ) := by
      have h1 : G ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hG0' (hG m hm hms) 2
      have h2 : (N ^ (β / 4)) ^ 2 = N ^ (β / 2) := by rw [sq, ← Real.rpow_add hNpos]; congr 1; ring
      rw [h2] at h1; exact h1.trans (hmono _ _ (by linarith))
    have hNa0 : 0 ≤ N ^ (-2 + 5 / 2 * β) := (Real.rpow_pos_of_pos hNpos _).le
    have hprod : σ * N ^ (-2 + 5 / 2 * β) * G ^ 2 ≤
        (Cσ * N ^ (1 / 80 : ℝ)) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ) := by
      have h1 : σ * N ^ (-2 + 5 / 2 * β) ≤ (Cσ * N ^ (1 / 80 : ℝ)) * N ^ (5 / 160 - 2 : ℝ) :=
        mul_le_mul hσ1 hA hNa0 (by positivity)
      exact mul_le_mul h1 hGle (pow_nonneg hG0' 2) (by positivity)
    calc Lv m ≤ Kc * (σ * N ^ (-2 + 5 / 2 * β) * G ^ 2) := hLv m hm
      _ ≤ Kc * ((Cσ * N ^ (1 / 80 : ℝ)) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hKc0
      _ = Kc * Cσ * (N ^ (1 / 80 : ℝ) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) := by ring
  have hpow : N ^ (0.1375 : ℝ) * (N ^ (1 / 80 : ℝ) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) ≤
      N⁻¹ := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_neg_one]
    exact hmono _ _ (by norm_num)
  have hD0 : 0 ≤ Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * (Kc * Cσ) := by positivity
  calc Ls m ^ (j + 1) * Lv m
      ≤ (Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * N ^ (0.1375 : ℝ)) *
          (Kc * Cσ * (N ^ (1 / 80 : ℝ) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ))) :=
        mul_le_mul hLspow hLv1 (hLv0 m hm) (by positivity)
    _ = (Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * (Kc * Cσ)) *
          (N ^ (0.1375 : ℝ) * (N ^ (1 / 80 : ℝ) * N ^ (5 / 160 - 2 : ℝ) * N ^ (1 / 160 : ℝ))) := by
            ring
    _ ≤ (Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * (Kc * Cσ)) * N⁻¹ :=
        mul_le_mul_of_nonneg_left hpow hD0

/-- Layer time rows `L, Ls, Ls', Lv, Lv'` for every layer, bounded by constant multiples of `envU`,
`envU + ψ₀ σ_flat`, `RndGrow`, `LvPin` and `LvGrow`. -/
private theorem node_deriv_bound_s_asm_6_aux_C4v3 (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j) :
    ∃ (Kc : ℝ) (L Ls Ls' Lv Lv' : ℕ → ℝ), 1 ≤ Kc ∧
      ∀ m, 1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L m ∧ 0 ≤ Ls m ∧ 0 ≤ Ls' m ∧
      0 ≤ Lv m ∧ 0 ≤ Lv' m ∧
        L m ≤ Kc * envU Cg T j m ∧
        Ls m ≤ Kc * (envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
        Ls' m ≤ Kc * RndGrow Cg T j m ∧
        Lv m ≤ Kc * LvPin Cg T m ∧ Lv' m ≤ Kc * LvGrow Cg T m ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j m (L m) (Ls m) (Ls' m) (Lv m) (Lv' m) := by
  obtain ⟨Kc, hKc, hall⟩ := hsites
  have hall' : ∀ m : ℕ, ∃ L Ls Ls' Lv Lv' : ℝ, 1 ≤ m →
      (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      L ≤ Kc * envU Cg T j m ∧
      Ls ≤ Kc * (envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T j m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j m L Ls Ls' Lv Lv') := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h⟩ := hall m hm
      exact ⟨L, Ls, Ls', Lv, Lv', fun _ ↦ h⟩
    · exact ⟨0, 0, 0, 0, 0, fun h ↦ absurd h hm⟩
  choose L Ls Ls' Lv Lv' hrows using hall'
  exact ⟨Kc, L, Ls, Ls', Lv, Lv', hKc, fun m hm ↦ hrows m hm⟩

/-- `Ls_m^(j+2) Lv_m` is eventually at most a constant times `N_m⁻¹`. -/
private theorem node_deriv_bound_s_asm_6_aux_C4bG2 (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (j mstar : ℕ) (Kc Cσ : ℝ)
    (Ls Lv : ℕ → ℝ) (hKc : 1 ≤ Kc) (hCσ : 1 ≤ Cσ)
    (hLs0 : ∀ m, 1 ≤ m → 0 ≤ Ls m) (hLv0 : ∀ m, 1 ≤ m → 0 ≤ Lv m)
    (hLs : ∀ m, 1 ≤ m → mstar ≤ m →
      Ls m ≤ Kc * ((envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)))
    (hLv : ∀ m, 1 ≤ m → Lv m ≤
      Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2))
    (hβ : ∀ m, 1 ≤ m → 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) (hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m)
    (henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T j m) (hσ0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.sigmaFlat m)
    (hσ : ∀ m, 1 ≤ m → T.pl.sigmaFlat m ≤ Cσ * T.pl.N m ^ (T.pl.P m).β)
    (Cψ : ℝ) (hCψ : 1 ≤ Cψ) (hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ)
    (hm0 : ∀ m, 1 ≤ m → mstar ≤ m → j ≤ Tower.m0β (T.pl.P m).β)
    (henv : ∀ m, 1 ≤ m → mstar ≤ m →
      envU Cg T j m ^ (Tower.m0β (T.pl.P m).β + 1) * T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) ≤
        T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)))
    (hG0 : ∀ m, 1 ≤ m → 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β))
    (hG : ∀ m, 1 ≤ m → mstar ≤ m → (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤
      T.pl.N m ^ ((T.pl.P m).β / 4)) :
    ∀ m, 1 ≤ m → mstar ≤ m →
      Ls m ^ (j + 2) * Lv m ≤ (Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * Kc) *
        (T.pl.N m)⁻¹ := by
  intro m hm hms
  obtain ⟨hβ0, hβ1⟩ := hβ m hm
  set β := (T.pl.P m).β with hβdef
  set N := T.pl.N m
  set U := envU Cg T j m
  set σ := T.pl.sigmaFlat m
  set G := (T.pl.P m).gauge (Cg β)
  have hN : 1 ≤ N := hN1 m hm
  have hNpos : 0 < N := by linarith
  have hU0 : 0 ≤ U := henv0 m hm
  have hs0 : 0 ≤ σ := hσ0 m hm
  have hKc0 : 0 ≤ Kc := by linarith
  have hCψ0 : 0 ≤ Cψ := by linarith
  have hmono : ∀ a c : ℝ, a ≤ c → N ^ a ≤ N ^ c := fun a c h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have hone : ∀ a : ℝ, 0 ≤ a → 1 ≤ N ^ a := fun a ha ↦ Real.one_le_rpow hN ha
  have hm0β : ((Tower.m0β β : ℕ) : ℝ) * β ≤ 1 / 8 := by
    have hfl : ((Tower.m0β β : ℕ) : ℝ) ≤ 1 / (8 * β) := by
      unfold Tower.m0β
      have h1 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      exact h1.trans (Nat.floor_le (by positivity))
    calc ((Tower.m0β β : ℕ) : ℝ) * β ≤ 1 / (8 * β) * β := mul_le_mul_of_nonneg_right hfl hβ0.le
      _ = 1 / 8 := by field_simp
  have hexpj : β * ((j : ℝ) + 2) ≤ 0.15 := by
    have hjm : ((j : ℝ) + 2) ≤ (Tower.m0β β : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (hm0 m hm hms) 2
    calc β * ((j : ℝ) + 2) ≤ β * ((Tower.m0β β : ℝ) + 2) := mul_le_mul_of_nonneg_left hjm hβ0.le
      _ = (Tower.m0β β : ℝ) * β + 2 * β := by ring
      _ ≤ 1 / 8 + 2 * (1 / 80) := by linarith
      _ = 0.15 := by norm_num
  have hU1 : U ^ (j + 2) ≤ 2 * N ^ (0.15 : ℝ) := by
    have h015 : 1 ≤ N ^ (0.15 : ℝ) := hone _ (by norm_num)
    by_cases hU1 : U ≤ 1
    · have : U ^ (j + 2) ≤ 1 := pow_le_one₀ hU0 hU1
      linarith
    · push Not at hU1
      have hroom : U ^ (Tower.m0β β + 1) ≤ N ^ (β / 8) := by
        have h := henv m hm hms
        have hpos : 0 < N ^ (-(13 / 8 * β)) := Real.rpow_pos_of_pos hNpos _
        have h2 : U ^ (Tower.m0β β + 1) ≤ N ^ (-(3 / 2 * β)) / N ^ (-(13 / 8 * β)) :=
          (le_div_iff₀ hpos).2 h
        have h3 : N ^ (-(3 / 2 * β)) / N ^ (-(13 / 8 * β)) = N ^ (β / 8) := by
          rw [← Real.rpow_sub hNpos]; congr 1; ring
        rw [h3] at h2; exact h2
      have hpow : U ^ (j + 2) ≤ U ^ (2 * (Tower.m0β β + 1)) :=
        pow_le_pow_right₀ hU1.le (by have h := hm0 m hm hms; rw [← hβdef] at h; omega)
      have hsq : U ^ (2 * (Tower.m0β β + 1)) = (U ^ (Tower.m0β β + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hNb : (N ^ (β / 8)) ^ 2 = N ^ (β / 4) := by rw [sq, ← Real.rpow_add hNpos]; congr 1; ring
      have h4 : (U ^ (Tower.m0β β + 1)) ^ 2 ≤ (N ^ (β / 8)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hU0 _) hroom 2
      have h5 : N ^ (β / 4) ≤ N ^ (0.15 : ℝ) := hmono _ _ (by linarith)
      rw [hsq] at hpow; rw [hNb] at h4
      linarith [hpow.trans (h4.trans h5)]
  have hσm := hσ m hm
  have hσpow : σ ^ (j + 2) ≤ Cσ ^ (j + 2) * N ^ (0.15 : ℝ) := by
    have h1 : σ ^ (j + 2) ≤ (Cσ * N ^ β) ^ (j + 2) := pow_le_pow_left₀ hs0 hσm _
    have h2 : (Cσ * N ^ β) ^ (j + 2) = Cσ ^ (j + 2) * N ^ (β * ((j : ℝ) + 2)) := by
      rw [mul_pow, Real.rpow_mul hNpos.le]
      congr 1
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hmono _ _ hexpj) (by positivity))
  have hσpow' : (Cψ * σ) ^ (j + 2) ≤ (Cψ * Cσ) ^ (j + 2) * N ^ (0.15 : ℝ) := by
    rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσpow (pow_nonneg hCψ0 _)
  have hψm := hψ m hm
  have hq0 : 0 ≤ N ^ (3 / 4 * β) := Real.rpow_nonneg hNpos.le _
  have hLs1 : Ls m ≤ Kc * (U + Cψ * σ) * N ^ (3 / 4 * β) := by
    have h : T.pl.psi0 (m + 1) * σ ≤ Cψ * σ := mul_le_mul_of_nonneg_right hψm.2 hs0
    calc Ls m ≤ Kc * ((U + T.pl.psi0 (m + 1) * σ) * N ^ (3 / 4 * β)) := hLs m hm hms
      _ ≤ Kc * ((U + Cψ * σ) * N ^ (3 / 4 * β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hq0) hKc0
      _ = Kc * (U + Cψ * σ) * N ^ (3 / 4 * β) := by ring
  have hqpow : (N ^ (3 / 4 * β)) ^ (j + 2) ≤ N ^ (0.1125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    exact hmono _ _ (by push_cast; nlinarith [hexpj, hβ0])
  have hLspow : Ls m ^ (j + 2) ≤ Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * N ^
      (0.15 : ℝ) * N ^ (0.1125 : ℝ) := by
    have hCs0 : 0 ≤ Cψ * σ := mul_nonneg hCψ0 hs0
    have h1 : Ls m ^ (j + 2) ≤ (Kc * (U + Cψ * σ) * N ^ (3 / 4 * β)) ^ (j + 2) :=
      pow_le_pow_left₀ (hLs0 m hm) hLs1 _
    have h2 : (U + Cψ * σ) ^ (j + 2) ≤ 2 ^ (j + 2) * (U ^ (j + 2) + (Cψ * σ) ^ (j + 2)) :=
      fan_err_rows_aux_add_pow U (Cψ * σ) hU0 hCs0 _
    have h3 : U ^ (j + 2) + (Cψ * σ) ^ (j + 2) ≤ (2 + (Cψ * Cσ) ^ (j + 2)) * N ^ (0.15 : ℝ) := by
      nlinarith [hU1, hσpow']
    calc Ls m ^ (j + 2) ≤ (Kc * (U + Cψ * σ) * N ^ (3 / 4 * β)) ^ (j + 2) := h1
      _ = Kc ^ (j + 2) * (U + Cψ * σ) ^ (j + 2) * (N ^ (3 / 4 * β)) ^ (j + 2) := by
        rw [mul_pow, mul_pow]
      _ ≤ Kc ^ (j + 2) * (2 ^ (j + 2) * ((2 + (Cψ * Cσ) ^ (j + 2)) * N ^ (0.15 : ℝ))) * N ^
          (0.1125 : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)) hqpow
              (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * N ^ (0.15 : ℝ) * N ^
          (0.1125 : ℝ) := by ring
  have hLv1 : Lv m ≤ Kc * (N ^ (1 / 40 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) := by
    have hA : N ^ (-2 + 2 * β) ≤ N ^ (1 / 40 - 2 : ℝ) := hmono _ _ (by linarith)
    have hG0' : 0 ≤ G := hG0 m hm
    have hGle : G ^ 2 ≤ N ^ (1 / 160 : ℝ) := by
      have h1 : G ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hG0' (hG m hm hms) 2
      have h2 : (N ^ (β / 4)) ^ 2 = N ^ (β / 2) := by rw [sq, ← Real.rpow_add hNpos]; congr 1; ring
      rw [h2] at h1; exact h1.trans (hmono _ _ (by linarith))
    calc Lv m ≤ Kc * (N ^ (-2 + 2 * β) * G ^ 2) := hLv m hm
      _ ≤ Kc * (N ^ (1 / 40 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA hGle (pow_nonneg hG0' 2) (by positivity)) hKc0
  have hpow : N ^ (0.15 : ℝ) * N ^ (0.1125 : ℝ) * (N ^ (1 / 40 - 2 : ℝ) * N ^ (1 / 160 : ℝ)) ≤
      N⁻¹ := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_neg_one]
    exact hmono _ _ (by norm_num)
  have hD0 : 0 ≤ Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * Kc := by positivity
  calc Ls m ^ (j + 2) * Lv m
      ≤ (Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * N ^
        (0.15 : ℝ) * N ^ (0.1125 : ℝ)) *
          (Kc * (N ^ (1 / 40 - 2 : ℝ) * N ^ (1 / 160 : ℝ))) :=
            mul_le_mul hLspow hLv1 (hLv0 m hm) (by positivity)
    _ = (Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * Kc) *
          (N ^ (0.15 : ℝ) * N ^ (0.1125 : ℝ) * (N ^ (1 / 40 - 2 : ℝ) * N ^ (1 / 160 : ℝ))) := by
            ring
    _ ≤ (Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * Kc) * N⁻¹ :=
      mul_le_mul_of_nonneg_left hpow hD0

/-- Layer time rows whose sums `∑ (Ls^(j+1) Lv + Ls'^(j+2) Lv')` over the layers are bounded
uniformly. -/
theorem node_deriv_bound_s_asm_6_aux_inputs_core3 (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j)
    (hN2 : 2 ≤ T.pl.N 1) (hlad : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hN1 : ∀ n, 1 ≤ T.pl.N n)
    (hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N)
    (hβ : ∀ m, 1 ≤ m → 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80)
    (Cσ : ℝ) (hCσ : 1 ≤ Cσ) (hσ : ∀ m, 1 ≤ m → T.pl.sigmaFlat m ≤ Cσ * T.pl.N m ^ (T.pl.P m).β)
    (Cψ : ℝ) (hCψ : 1 ≤ Cψ) (hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ)
    (mstar₁ : ℕ) (hm0 : ∀ m, mstar₁ ≤ m → j ≤ Tower.m0β (T.pl.P m).β)
    (hthr : ∀ m, 1 ≤ m → SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m)
    (hNprev : ∀ m, 1 ≤ m → T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) :
    ∃ (Kc : ℝ) (L Ls Ls' Lv Lv' : ℕ → ℝ) (B : ℝ), 1 ≤ Kc ∧
      (∀ m, 1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L m ∧ 0 ≤ Ls m ∧ 0 ≤ Ls' m ∧
        0 ≤ Lv m ∧ 0 ≤ Lv' m ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j m (L m) (Ls m) (Ls' m) (Lv m) (Lv' m)) ∧
      ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 (k + 1),
        (Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m) ≤ B := by
  obtain ⟨Kc, L, Ls, Ls', Lv, Lv', hKc, hrows⟩ :=
    node_deriv_bound_s_asm_6_aux_C4v3 Cr Cg K hK χ₀ hχ T j hsites
  set mstar : ℕ := max mstar₁ 1
  have hσ0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.sigmaFlat m := fun m _ ↦ by
    change 0 ≤ Real.sqrt _; exact Real.sqrt_nonneg _
  have henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T j m := fun m hm ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T j m (hN1 m) (zero_le_one.trans (hN1 _))
  have hG1 : ∀ m, 1 ≤ m → 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := fun m hm ↦ by
    unfold LayerParams.gauge; rw [← hNm m hm]; exact Real.one_le_rpow (hlog1 m hm)
        (hCg _ (hβ m hm).1).le
  have hG0 : ∀ m, 1 ≤ m → 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) :=
    fun m hm ↦ zero_le_one.trans (hG1 m hm)
  have hroom : ∀ m, 1 ≤ m → mstar ≤ m →
      envU Cg T j m ^ (Tower.m0β (T.pl.P m).β + 1) * T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) ≤
          T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) ∧
        (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := fun m hm hms' ↦
    node_deriv_bound_s_asm_6_aux_envRoom Cg T j m (hβ m hm).1 (hthr m hm) (hNm m hm)
      (hN1 _) (hNprev m hm)
      (hm0 m ((le_max_left _ _).trans hms'))
  have hLvPpin : ∀ m, 1 ≤ m → Lv m ≤ Kc *
      (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2) := by
    intro m hm
    have hN := hN1 m; have hNp : 0 < T.pl.N m := by linarith
    have hs0 := hσ0 m hm; have hg1 := hG1 m hm; have hg0 := hG0 m hm
    refine (hrows m hm).2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    unfold LvPin TowerData.gaugeL
    have ha : T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith [(hβ m hm).1])
    have hb : (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2 := by
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha hs0) hb hg0
        (mul_nonneg hs0 (Real.rpow_nonneg hNp.le _))
  have htermP := node_deriv_bound_s_asm_6_aux_C4bG Cg T j mstar Kc Cσ Ls Lv hKc hCσ
    (fun m hm ↦ (hrows m hm).2.1) (fun m hm ↦ (hrows m hm).2.2.2.1)
    (fun m hm _ ↦ (hrows m hm).2.2.2.2.2.2.1) hLvPpin hβ (fun m _ ↦ hN1 m) henv0 hσ0 hσ Cψ hCψ hψ
    (fun m _ hms' ↦ hm0 m ((le_max_left _ _).trans hms'))
    (fun m hm hms' ↦ (hroom m hm hms').1) hG0 (fun m hm hms' ↦ (hroom m hm hms').2)
  have htermG := node_deriv_bound_s_asm_6_aux_C4bG2 Cg T j mstar Kc Cσ Ls' Lv' hKc hCσ
    (fun m hm ↦ (hrows m hm).2.2.1) (fun m hm ↦ (hrows m hm).2.2.2.2.1)
    (fun m hm _ ↦ by have h := (hrows m hm).2.2.2.2.2.2.2.1; unfold RndGrow Rnd at h; exact h)
    (fun m hm ↦ by
      have h := (hrows m hm).2.2.2.2.2.2.2.2.2.1; unfold LvGrow TowerData.gaugeL at h; exact h)
    hβ (fun m _ ↦ hN1 m) henv0 hσ0 hσ Cψ hCψ hψ
    (fun m _ hms' ↦ hm0 m ((le_max_left _ _).trans hms'))
    (fun m hm hms' ↦ (hroom m hm hms').1) hG0 (fun m hm hms' ↦ (hroom m hm hms').2)
  set D1 : ℝ := Kc ^ (j + 1) * 2 ^ (j + 1) * (2 + (Cψ * Cσ) ^ (j + 1)) * (Kc * Cσ)
  set D2 : ℝ := Kc ^ (j + 2) * 2 ^ (j + 2) * (2 + (Cψ * Cσ) ^ (j + 2)) * Kc
  have hD10 : 0 ≤ D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  set a : ℕ → ℝ := fun m ↦ Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m
  have ha0 : ∀ m, 1 ≤ m → 0 ≤ a m := fun m hm ↦
    add_nonneg (mul_nonneg (pow_nonneg (hrows m hm).2.1 _) (hrows m hm).2.2.2.1)
      (mul_nonneg (pow_nonneg (hrows m hm).2.2.1 _) (hrows m hm).2.2.2.2.1)
  have hterm : ∀ m, 1 ≤ m → mstar ≤ m → a m ≤ (D1 + D2) * (T.pl.N m)⁻¹ := by grind
  refine ⟨Kc, L, Ls, Ls', Lv, Lv', (∑ m ∈ Finset.Icc 1 mstar, a m) + 2 * (D1 + D2), hKc,
    fun m hm ↦ ⟨(hrows m hm).1, (hrows m hm).2.1, (hrows m hm).2.2.1, (hrows m hm).2.2.2.1,
      (hrows m hm).2.2.2.2.1,
      (hrows m hm).2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
  exact node_deriv_bound_s_asm_6_aux_series a T.pl.N mstar (D1 + D2) ha0
      (add_nonneg hD10 hD20) hN2 hlad hterm

/-- `EregS7` is nonnegative. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F2_E0 (Cg : ℝ → ℝ)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ)
    (β : ℝ) (hβ : 0 < β) :
    0 ≤ SolutionConstruction.EregS7 Pr Cg n β :=
  one_le_Rnd_aux_E Cg n β (hCg β hβ)

/-- `envU_j(l) N_l ≤ Kr envU_(j+1)(m)` for older layers `l < m`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F2 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j : ℕ) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ l m : ℕ, 1 ≤ l → l < m → envU Cg T j l * T.pl.N l ≤
      Kr * envU Cg T (j + 1) m := by
  obtain ⟨lstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT j
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hroom : ∀ l, 1 ≤ l → lstar ≤ l → envU Cg T j l ≤ T.pl.N l := fun l hl hls ↦
    (envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCg hCrle hone
      hlog1 j l hl (hm0 l hls)).1.trans
      ((Real.rpow_le_rpow_of_exponent_le (hone l) (by linarith [(T.pl.P l).β_le])).trans_eq
        (Real.rpow_one _))
  set H : ℝ := ∑ l ∈ Finset.range lstar, envU Cg T j l * T.pl.N l
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (henv0 j l) (zero_le_one.trans (hone l))
  have hsq : ∀ l, 1 ≤ l → envU Cg T j l * T.pl.N l ≤ (H + 1) * T.pl.N l ^ 2 := by
    intro l hl
    have hN1 := hone l
    by_cases hls : lstar ≤ l
    · calc envU Cg T j l * T.pl.N l ≤
            T.pl.N l * T.pl.N l := mul_le_mul_of_nonneg_right (hroom l hl hls) (by linarith)
        _ = 1 * T.pl.N l ^ 2 := by ring
        _ ≤ (H + 1) * T.pl.N l ^ 2 := by nlinarith
    · push Not at hls
      have hmem : envU Cg T j l * T.pl.N l ≤ H :=
        Finset.single_le_sum (f := fun l ↦ envU Cg T j l * T.pl.N l)
          (fun l' _ ↦ mul_nonneg (henv0 j l') (zero_le_one.trans (hone l')))
          (Finset.mem_range.mpr hls)
      have hN2 : (1 : ℝ) ≤ T.pl.N l ^ 2 := one_le_pow₀ hN1
      nlinarith [mul_nonneg hH0 (sub_nonneg.2 hN2)]
  have hbig : ∀ m, 1 ≤ m → T.pl.N (m - 1) ^ 3 ≤ envU Cg T (j + 1) m := by
    intro m hm
    unfold envU
    have hK1 : 1 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by
      unfold Layer.Kreg
      refine one_le_pow₀ ?_
      linarith
    have hL1 : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg (j + 1) (T.pl.P m).β :=
      Real.one_le_rpow (hlog1 m hm)
        (nodeRel_deriv_bound_s_asm_6_aux_F2_E0 (Pr := Pr) Cg hCg (j + 1) _ (T.pl.P m).β_pos)
    have hN3 : 0 ≤ T.pl.N (m - 1) ^ 3 := pow_nonneg (zero_le_one.trans (hone _)) 3
    calc T.pl.N (m - 1) ^ 3 = 1 * 1 * T.pl.N (m - 1) ^ 3 := by ring
      _ ≤ Layer.Kreg (j + 1) (T.pl.P m).β * Real.log (T.pl.N m) ^
          SolutionConstruction.EregS7 Pr Cg (j + 1)
          (T.pl.P m).β * T.pl.N (m - 1) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK1 hL1 zero_le_one (by linarith)) hN3
  refine ⟨H + 1, by linarith, fun l m hl hlm ↦ ?_⟩
  have hNl : T.pl.N l ≤ T.pl.N (m - 1) := hNmono l (m - 1) (by omega)
  have hN1l := hone l
  calc envU Cg T j l * T.pl.N l ≤ (H + 1) * T.pl.N l ^ 2 := hsq l hl
    _ ≤ (H + 1) * T.pl.N (m - 1) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        calc T.pl.N l ^ 2 ≤ T.pl.N (m - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hNl 2
          _ = T.pl.N (m - 1) ^ 2 * 1 := (mul_one _).symm
          _ ≤ T.pl.N (m - 1) ^ 2 * T.pl.N (m - 1) :=
            mul_le_mul_of_nonneg_left (hone _) (by positivity)
          _ = T.pl.N (m - 1) ^ 3 := by ring
    _ ≤ (H + 1) * envU Cg T (j + 1) m := mul_le_mul_of_nonneg_left (hbig m (by omega)) (by linarith)

/-- The pinned node size, also times `N_m` and times `N_(m-1)²`, is bounded uniformly in `m`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F6P (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hN01 : T.pl.N 0 ^ 2 ≤ T.pl.N 1)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ m, 1 ≤ m →
      (envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) ≤ S ∧
      T.pl.N m * ((envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) ≤ S ∧
      T.pl.N (m - 1) ^ 2 * ((envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) ≤ S ∧
      1 ≤ envU Cg T n m := by
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨lstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT n
  have hβ : ∀ m, 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 :=
    fun m ↦ ⟨(T.pl.P m).β_pos, (T.pl.P m).β_le⟩
  have hNpos : ∀ n, 0 < T.pl.N n := fun n ↦ zero_lt_one.trans_le (hone n)
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hσ0 : ∀ m, 0 ≤ T.pl.sigmaFlat m := fun m ↦ Real.sqrt_nonneg _
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hgL0 : ∀ m, 1 ≤ m → 0 ≤ T.gaugeL Cg m := fun m hm ↦ by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    exact Real.rpow_nonneg (Real.log_nonneg (hone m)) _
  set SX : ℕ → ℝ := fun m ↦
      (envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)
  have hSnd0 : ∀ m, 1 ≤ m → 0 ≤ SX m := fun m hm ↦
    add_nonneg (mul_nonneg (mul_nonneg (henv0 _ _) (Real.rpow_nonneg (hNpos m).le _)) (hgL0 m hm))
      (mul_nonneg (mul_nonneg (hσ0 m) (Real.rpow_nonneg (hNpos m).le _)) (hgL0 m hm))
  have henv1 : ∀ m, 1 ≤ m → 1 ≤ envU Cg T n m := fun m hm ↦
    timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hΘ.cg n m hm
  have hroom : ∀ m, 1 ≤ m → lstar ≤ m →
      envU Cg T n m ≤ T.pl.N m ^ ((T.pl.P m).β / 8) ∧
      T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := fun m hm hms ↦
    envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.cg hΘ.crle hone hlog1 n
      m hm (hm0 m hms)
  have hN2le : ∀ m, 1 ≤ m → T.pl.N (m - 1) ^ 2 ≤ T.pl.N m := by grind
  have htail : ∀ m, 1 ≤ m → lstar ≤ m → SX m ≤ 1 + Cσ ∧ T.pl.N m * SX m ≤ 1 + Cσ ∧
      T.pl.N (m - 1) ^ 2 * SX m ≤ 1 + Cσ := by
    intro m hm hms
    obtain ⟨hU, hG⟩ := hroom m hm hms
    obtain ⟨hβ0, hβ1⟩ := hβ m
    set N := T.pl.N m
    set β := (T.pl.P m).β
    have hN1 : 1 ≤ N := hone m
    have hNp : 0 < N := hNpos m
    have hσm : T.pl.sigmaFlat m ≤ Cσ * N ^ β := hσ m hm
    have hg0 := hgL0 m hm
    have he1 : N ^ (β / 8) * N ^ (-2 + 2 * β) * N ^ (β / 4) * N = N ^ (-1 + 19 / 8 * β) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      conv_lhs => rw [show (N : ℝ) = N ^ (1 : ℝ) from (Real.rpow_one N).symm]
      rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]; congr 1; ring
    have he2 : N ^ β * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4) * N = N ^ (-1 + 3 * β) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      conv_lhs => rw [show (N : ℝ) = N ^ (1 : ℝ) from (Real.rpow_one N).symm]
      rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]; congr 1; ring
    have hl1 : N ^ (-1 + 19 / 8 * β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hl2 : N ^ (-1 + 3 * β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hcoreN : N * SX m ≤ 1 + Cσ := by
      change N * (envU Cg T n m * N ^ (-2 + 2 * β) * T.gaugeL Cg m + T.pl.sigmaFlat m * N ^
          (-2 + 7 / 4 * β) * T.gaugeL Cg m) ≤ 1 + Cσ
      have t1 : envU Cg T n m * N ^ (-2 + 2 * β) * T.gaugeL Cg m * N ≤ 1 := by
        calc envU Cg T n m * N ^ (-2 + 2 * β) * T.gaugeL Cg m * N ≤
              N ^ (β / 8) * N ^ (-2 + 2 * β) * N ^ (β / 4) * N := by
              apply mul_le_mul_of_nonneg_right _ hNp.le
              exact mul_le_mul (mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg hNp.le _)) hG hg0
                  (by positivity)
          _ = N ^ (-1 + 19 / 8 * β) := he1
          _ ≤ 1 := hl1
      have t2 : T.pl.sigmaFlat m * N ^ (-2 + 7 / 4 * β) * T.gaugeL Cg m * N ≤ Cσ := by
        calc T.pl.sigmaFlat m * N ^ (-2 + 7 / 4 * β) * T.gaugeL Cg m * N ≤
              (Cσ * N ^ β) * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4) * N := by
              apply mul_le_mul_of_nonneg_right _ hNp.le
              exact mul_le_mul (mul_le_mul_of_nonneg_right hσm (Real.rpow_nonneg hNp.le _)) hG hg0
                  (by positivity)
          _ = Cσ * (N ^ β * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4) * N) := by ring
          _ = Cσ * N ^ (-1 + 3 * β) := by rw [he2]
          _ ≤ Cσ * 1 := mul_le_mul_of_nonneg_left hl2 (by linarith)
          _ = Cσ := mul_one _
      nlinarith
    have hS0 := hSnd0 m hm
    have hcore2 : T.pl.N (m - 1) ^ 2 * SX m ≤ 1 + Cσ :=
      (mul_le_mul_of_nonneg_right (hN2le m hm) hS0).trans hcoreN
    refine ⟨?_, hcoreN, hcore2⟩
    calc SX m = 1 * SX m := (one_mul _).symm
      _ ≤ N * SX m := mul_le_mul_of_nonneg_right hN1 hS0
      _ ≤ 1 + Cσ := hcoreN
  set H : ℝ := ∑ m ∈ Finset.Ico 1 lstar, (SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m)
  have hterm0 : ∀ m ∈ Finset.Ico 1 lstar, 0 ≤ SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m :=
    fun m hm' ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm').1
    have h0 := hSnd0 m hm1
    exact add_nonneg (add_nonneg h0 (mul_nonneg (hNpos m).le h0))
        (mul_nonneg (pow_nonneg (hNpos _).le 2) h0)
  have hH0 : 0 ≤ H := Finset.sum_nonneg hterm0
  have hheadle : ∀ m, 1 ≤ m → m < lstar → SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m ≤
      H := fun m hm hms ↦
    Finset.single_le_sum (f := fun m ↦ SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m) hterm0
      (Finset.mem_Ico.mpr ⟨hm, hms⟩)
  refine ⟨1 + Cσ + H, by linarith, fun m hm ↦ ?_⟩
  have h0 := hSnd0 m hm
  have h1 := mul_nonneg (hNpos m).le h0
  have h2 := mul_nonneg (pow_nonneg (hNpos (m - 1)).le 2) h0
  change SX m ≤ 1 + Cσ + H ∧ T.pl.N m * SX m ≤ 1 + Cσ + H ∧ T.pl.N (m - 1) ^ 2 * SX m ≤ 1 + Cσ + H ∧
      1 ≤ envU Cg T n m
  by_cases hms : lstar ≤ m
  · obtain ⟨a1, a2, a3⟩ := htail m hm hms
    exact ⟨by linarith, by linarith, by linarith, henv1 m hm⟩
  · push Not at hms
    have hh := hheadle m hm hms
    exact ⟨by linarith, by linarith, by linarith, henv1 m hm⟩

end SolutionConstruction
end Ring
end EulerBlowup
