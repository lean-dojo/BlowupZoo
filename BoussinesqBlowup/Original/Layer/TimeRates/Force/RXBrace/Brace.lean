/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector
import CAS.CEGA

/-!
# Time rates of the brace term

The brace term of the good force of a piece is where the piece's velocity carries the background
and the model velocity carries its projection. Its time derivatives are bounded through the time
rows of the approximate velocity of the piece, of the background vorticity and of a two-slot
product advecting a Taylor remainder (`time_rates_force_good_brace_aux_slot`,
`time_rates_force_good_brace_aux_rem`), with convolution bounds in powers of `N`
(`time_rates_force_good_brace_aux_mix2`). The result is `time_rates_force_good_brace`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A mixed convolution bound: if `c i ≤ Kc L'^i λ^i` with `L' ≤ L A₁` and `0 ≤ ρ ≤ L A₂`, all of
`L, A₁, A₂, λ` at least one, then `Σ_i c i ρ^(n-i) ≤ (n + 1) Kc (L A₁ A₂ λ)^n`. -/
theorem time_rates_force_good_brace_aux_mix (n : ℕ) (c : ℕ → ℝ)
    (Kc L' L A₁ A₂ lam ρ : ℝ) (hKc : 0 ≤ Kc)
    (hL : 1 ≤ L) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hlam : 1 ≤ lam) (hL'0 : 0 ≤ L') (hL' : L' ≤ L * A₁)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ L * A₂) (hc : ∀ i ≤ n, c i ≤ Kc * L' ^ i * lam ^ i) :
    ∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i) ≤
      ((n : ℝ) + 1) * Kc * (L * (A₁ * A₂ * lam)) ^ n := by
  have hterm : ∀ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i) ≤ Kc * (L * (A₁ * A₂ * lam)) ^ n := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : L' ^ i * lam ^ i ≤ (L * (A₁ * A₂ * lam)) ^ i := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      calc L' * lam ≤ (L * A₁) * lam := mul_le_mul_of_nonneg_right hL' (by linarith)
        _ = L * (A₁ * 1 * lam) := by ring
        _ ≤ L * (A₁ * A₂ * lam) := by gcongr
    have h2 : ρ ^ (n - i) ≤ (L * (A₁ * A₂ * lam)) ^ (n - i) := by
      apply pow_le_pow_left₀ hρ0
      calc ρ ≤ L * A₂ := hρ
        _ = L * (1 * A₂ * 1) := by ring
        _ ≤ L * (A₁ * A₂ * lam) := by gcongr
    calc c i * ρ ^ (n - i) ≤ (Kc * L' ^ i * lam ^ i) * ρ ^ (n - i) :=
          mul_le_mul_of_nonneg_right (hc i hin) (pow_nonneg hρ0 _)
      _ = Kc * (L' ^ i * lam ^ i) * ρ ^ (n - i) := by ring
      _ ≤ Kc * (L * (A₁ * A₂ * lam)) ^ i * (L * (A₁ * A₂ * lam)) ^ (n - i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKc) h2 (pow_nonneg hρ0 _) (by positivity)
      _ = Kc * (L * (A₁ * A₂ * lam)) ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hin]
  calc ∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i)
      ≤ ∑ _ ∈ Finset.range (n + 1), Kc * (L * (A₁ * A₂ * lam)) ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * Kc * (L * (A₁ * A₂ * lam)) ^ n := by cas

/-- A convolution bound in powers of `N`: if `0 ≤ T ≤ L N^(1-2β) A₃` and `W ≤ A₃ N^(2β)` with
`β ≤ 1/2`, then `Σ_a T^a Z (L W)^(j'-a) ≤ (j' + 1) Z (L A₃²)^j' N^j'`. -/
theorem time_rates_force_good_brace_aux_mix2 (j' : ℕ) (Z T L W A₃ N β : ℝ) (hZ : 0 ≤ Z)
    (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hA₃ : 1 ≤ A₃) (hN : 1 ≤ N) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) (hT0 : 0 ≤ T)
    (hT : T ≤ L * N ^ (1 - 2 * β) * A₃)
    (hWN : W ≤ A₃ * N ^ (2 * β)) :
    ∑ a ∈ Finset.range (j' + 1), T ^ a * (Z * (L * W) ^ (j' - a)) ≤
      ((j' : ℝ) + 1) * Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hterm : ∀ a ∈ Finset.range (j' + 1), T ^ a * (Z * (L * W) ^ (j' - a)) ≤
      Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ) := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : T ^ a ≤ (L * A₃) ^ a * N ^ ((1 - 2 * β) * a) := by
      calc T ^ a ≤ (L * N ^ (1 - 2 * β) * A₃) ^ a := pow_le_pow_left₀ hT0 hT a
        _ = (L * A₃) ^ a * (N ^ (1 - 2 * β)) ^ a := by rw [← mul_pow]; ring
        _ = (L * A₃) ^ a * N ^ ((1 - 2 * β) * a) := by
          rw [← Real.rpow_natCast (N ^ (1 - 2 * β)) a, ← Real.rpow_mul hN0.le]
    have h2 : (L * W) ^ (j' - a) ≤ (L * A₃) ^ (j' - a) * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) := by
      calc (L * W) ^ (j' - a) ≤ (L * (A₃ * N ^ (2 * β))) ^ (j' - a) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hWN hL0) _
        _ = (L * A₃) ^ (j' - a) * (N ^ (2 * β)) ^ (j' - a) := by rw [← mul_pow]; ring
        _ = (L * A₃) ^ (j' - a) * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (N ^ (2 * β)) (j' - a), ← Real.rpow_mul hN0.le]
    have h3 : N ^ ((1 - 2 * β) * a) * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) ≤ N ^ (j' : ℝ) := by
      rw [← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      have hja : ((j' - a : ℕ) : ℝ) = (j' : ℝ) - a := by rw [Nat.cast_sub haj]
      rw [hja]
      nlinarith
    have h4 : (L * A₃) ^ a * (L * A₃) ^ (j' - a) ≤ (L * (A₃ * A₃)) ^ j' := by
      rw [← pow_add, Nat.add_sub_cancel' haj]
      apply pow_le_pow_left₀ (by positivity)
      calc L * A₃ = L * (A₃ * 1) := by ring
        _ ≤ L * (A₃ * A₃) := by gcongr
    calc T ^ a * (Z * (L * W) ^ (j' - a))
        ≤ ((L * A₃) ^ a * N ^ ((1 - 2 * β) * a)) *
          (Z * ((L * A₃) ^ (j' - a) * N ^ (2 * β * ((j' - a : ℕ) : ℝ)))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hZ) (by positivity) (by positivity)
      _ = Z * ((L * A₃) ^ a * (L * A₃) ^ (j' - a)) *
          (N ^ ((1 - 2 * β) * a) * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) := by
          linarith
      _ ≤ Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 hZ) h3 (by positivity) (by positivity)
  calc ∑ a ∈ Finset.range (j' + 1), T ^ a * (Z * (L * W) ^ (j' - a))
      ≤ ∑ _ ∈ Finset.range (j' + 1), Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((j' : ℝ) + 1) * Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ) := by cas

/-- The factor `l` of a vorticity envelope cancels against the frequency `N l`:
`phaseConv (ν c i l) ρ n t / (N l) = (ν/N) Σ_i c i t ρ^(n-i)` for `l ≠ 0`. -/
private theorem time_rates_force_good_brace_aux_pc (ν N l ρ : ℝ) (hl : l ≠ 0) (c : ℕ → ℝ → ℝ)
    (n : ℕ) (t : ℝ) :
    phaseConv (fun i t ↦ ν * (((1 : ℕ) : ℝ) * c i t) * l) ρ n t / (N * l) =
      ν / N * ∑ i ∈ Finset.range (n + 1), c i t * ρ ^ (n - i) := by
  have hll : l / l = 1 := div_self hl
  unfold phaseConv
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  calc ν * (1 * c i t) * l * ρ ^ (n - i) / (N * l) =
        ν / N * (c i t * ρ ^ (n - i)) * (l / l) := by ring
    _ = ν / N * (c i t * ρ ^ (n - i)) := by rw [hll, mul_one]

/-- Arithmetic for `time_rates_force_good_brace_aux_uM`: with the gauge-type factor `Φ = Lg^D`, the
bound `Crp0 QL1 (N QL1 (g2 + 1))^k S` on the realized velocity expansion is at most a constant times
`Lg^(DE + Cωs) L^j' N^(β+k+j')`. -/
theorem time_rates_force_good_brace_aux_uMarith
    {N Lg L Φ D Crp0 Crps cP QL1 g2 Z es Cfs cφ Cωs K₃ A₃ S β POLY : ℝ}
    {k j' m0β efs E : ℕ}
    (hN : 1 ≤ N) (hLg : 1 ≤ Lg) (hΦ : Φ = Lg ^ D) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hCrp0 : 0 ≤ Crp0) (hCrp : Crp0 ≤ Crps) (hcP : 1 ≤ cP) (hQL0 : 0 ≤ QL1) (hQL : QL1 ≤ cP)
    (hg20 : 0 ≤ g2) (hg2 : g2 + 1 ≤ 2 * Φ) (hk : k ≤ m0β) (hj : j' ≤ m0β + 1)
    (hCfs : 0 ≤ Cfs) (hcφ : 1 ≤ cφ) (hCωs : 0 ≤ Cωs) (hes0 : 0 ≤ es) (hes : es ≤ 2 * N ^ β)
    (hZ : Z = Cfs * (4 * cφ * Φ) ^ efs * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs * es))
    (hK₃ : 1 ≤ K₃) (hA₃ : A₃ = K₃ * Φ ^ 2)
    (hS0 : 0 ≤ S) (hS : S ≤ ((j' : ℝ) + 1) * Z * (L * (A₃ * A₃)) ^ j' * N ^ (j' : ℝ))
    (hE : E = m0β + efs + 1 + 4 * (m0β + 1))
    (hPOLY : POLY = Crps * cP * (2 * cP) ^ m0β * ((m0β : ℝ) + 2) ^ 2 * Cfs * (4 * cφ) ^
      efs * Cωs * 2 *
      (K₃ * K₃) ^ (m0β + 1)) :
    Crp0 * QL1 * (N * QL1 * (g2 + 1)) ^ k * S ≤ (POLY * Lg ^ (D * E + Cωs)) * L ^ j' * N ^
      (β + k + j') := by
  have hN0 : 0 < N := by linarith
  have hLg0 : 0 < Lg := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact Real.one_le_rpow hLg hD
  have h2cP : 1 ≤ 2 * cP := by linarith
  have h1 : (N * QL1 * (g2 + 1)) ^ k ≤ N ^ k * ((2 * cP) ^ m0β * Φ ^ m0β) := by
    calc (N * QL1 * (g2 + 1)) ^ k ≤ (N * cP * (2 * Φ)) ^ k := by
          apply pow_le_pow_left₀ (by positivity); gcongr
      _ = N ^ k * ((2 * cP) ^ k * Φ ^ k) := by rw [mul_pow, mul_pow]; ring
      _ ≤ N ^ k * ((2 * cP) ^ m0β * Φ ^ m0β) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ h2cP hk) (pow_le_pow_right₀ hΦ1 hk) (by positivity)
              (by positivity)
  have h2 : Z ≤ (Cfs * (4 * cφ) ^ efs * ((m0β : ℝ) + 2) * Cωs * 2) * (Φ ^ efs * Φ) * Lg ^
      Cωs * N ^ β := by
    rw [hZ, mul_pow]
    have : 0 ≤ Cfs * ((4 * cφ) ^ efs * Φ ^ efs) * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs) := by
      positivity
    calc Cfs * ((4 * cφ) ^ efs * Φ ^ efs) * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs * es)
        = (Cfs * ((4 * cφ) ^ efs * Φ ^ efs) * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs)) *
          es := by ring
      _ ≤ (Cfs * ((4 * cφ) ^ efs * Φ ^ efs) * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs)) *
          (2 * N ^ β) :=
          mul_le_mul_of_nonneg_left hes this
      _ = _ := by ring
  have h3 : (L * (A₃ * A₃)) ^ j' ≤ L ^ j' * ((K₃ * K₃) ^ (m0β + 1) * Φ ^ (4 * (m0β + 1))) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hKΦ : 1 ≤ K₃ * K₃ * Φ ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₃ hK₃) (one_le_pow₀ hΦ1)
    calc (A₃ * A₃) ^ j' = (K₃ * K₃ * Φ ^ 4) ^ j' := by rw [hA₃]; ring
      _ ≤ (K₃ * K₃ * Φ ^ 4) ^ (m0β + 1) := pow_le_pow_right₀ hKΦ hj
      _ = (K₃ * K₃) ^ (m0β + 1) * Φ ^ (4 * (m0β + 1)) := by rw [mul_pow, ← pow_mul]
  have h4 : (j' : ℝ) + 1 ≤ (m0β : ℝ) + 2 := by
    have : (j' : ℝ) ≤ (m0β : ℝ) + 1 := by exact_mod_cast hj
    linarith
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hS' : S ≤ ((m0β : ℝ) + 2) *
      ((Cfs * (4 * cφ) ^ efs * ((m0β : ℝ) + 2) * Cωs * 2) * (Φ ^ efs * Φ) * Lg ^ Cωs * N ^ β) *
      (L ^ j' * ((K₃ * K₃) ^ (m0β + 1) * Φ ^ (4 * (m0β + 1)))) * N ^ (j' : ℝ) := by
    refine hS.trans ?_
    have hb0 : 0 ≤ (Cfs * (4 * cφ) ^ efs * ((m0β : ℝ) + 2) * Cωs * 2) * (Φ ^ efs * Φ) * Lg ^ Cωs *
        N ^ β := by positivity
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul h4 h2 hZ0 (by positivity)) h3
          (pow_nonneg (mul_nonneg hL0 (mul_self_nonneg A₃)) _)
      (mul_nonneg (by positivity) hb0)) (by positivity)
  have hNsplit : N ^ (β + k + j') = N ^ β * N ^ k * N ^ (j' : ℝ) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_natCast]
  have hLgsplit : Lg ^ (D * E + Cωs) = Φ ^ E * Lg ^ Cωs := by
    rw [Real.rpow_add hLg0, hΦ, ← Real.rpow_natCast (Lg ^ D) E, ← Real.rpow_mul hLg0.le]
  have hΦE : Φ ^ m0β * (Φ ^ efs * Φ) * Φ ^ (4 * (m0β + 1)) = Φ ^ E := by cas
  calc Crp0 * QL1 * (N * QL1 * (g2 + 1)) ^ k * S
      ≤ Crps * cP * (N ^ k * ((2 * cP) ^ m0β * Φ ^ m0β)) *
        (((m0β : ℝ) + 2) * ((Cfs * (4 * cφ) ^ efs * ((m0β : ℝ) + 2) * Cωs * 2) *
          (Φ ^ efs * Φ) * Lg ^ Cωs * N ^ β) *
          (L ^ j' * ((K₃ * K₃) ^ (m0β + 1) * Φ ^ (4 * (m0β + 1)))) * N ^ (j' : ℝ)) := by
        have hCrps0 : 0 ≤ Crps := hCrp0.trans hCrp
        apply mul_le_mul _ hS' hS0 (by positivity)
        exact mul_le_mul (mul_le_mul hCrp hQL hQL0 hCrps0) h1 (by positivity) (by positivity)
    _ = (POLY * Lg ^ (D * E + Cωs)) * L ^ j' * N ^ (β + k + j') := by grind

/-- Time rows of the approximate velocity of a piece. There are a threshold and a constant `Cu ≥ 1`
such that, under the gauge, stage and amplitude hypotheses and background time data of order
`j ≤ m₀` with rate `L ≥ Nprev`, each component of the approximate velocity `uMf` of a piece
`1 ≤ jp ≤ M` is jointly smooth and supported in the ball of radius `γ* ℓ`. For `j' ≤ j + 1` and
`k ≤ m₀` its `j'`-th time derivative has `C^k` norm at most `Cu (log N)^Cu L^j' N^(β+k+j')`. -/
private theorem time_rates_force_good_brace_aux_uM (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ jp, 1 ≤ jp → jp ≤ p.M → ∀ i : Fin 2,
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i) ∧
        (∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦
          Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
        ∀ j' ≤ j + 1, ∀ k ≤ p.m0, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'
              (fun s ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * L ^ j' * p.N ^ (p.β + k + j')) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 1, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨imax, himax⟩ : ∃ n : ℕ, n = m0β + 2 * Mβ + 2 := ⟨_, rfl⟩
  obtain ⟨Cω, hCω0, N₁, hRP⟩ := realPacket_pieces Pr β Cg imax
  choose Cf hCf0 ef hUf using fun jm ↦ timeRows_uM_coef jm imax
  obtain ⟨cφ, hcφ1, N₂, hPF⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N₃, hPH⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Crp, hCrp1, hCrpm, N₄, hRPk⟩ := timeRows_realPacket β Cg
  obtain ⟨Cb, hCb1, hCbm, N₅, hAmp⟩ := timeRows_ampGen β Cg
  obtain ⟨N₆, hSM⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N₇, hN₇⟩ := polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨Cfs, hCfs⟩ : ∃ x : ℝ, x = ∑ jm ∈ Finset.range (m0β + 2), Cf jm := ⟨_, rfl⟩
  obtain ⟨efs, hefs⟩ : ∃ n : ℕ, n = ∑ jm ∈ Finset.range (m0β + 2), ef jm := ⟨_, rfl⟩
  obtain ⟨Cωs, hCωs⟩ : ∃ x : ℝ, x = ∑ n ∈ Finset.range (m0β + 2), Cω n := ⟨_, rfl⟩
  have hCfs0 : 0 ≤ Cfs := by rw [hCfs]; exact Finset.sum_nonneg fun jm _ ↦ hCf0 jm
  have hCωs0 : 0 ≤ Cωs := by rw [hCωs]; exact Finset.sum_nonneg fun n _ ↦ hCω0 n
  have hCfle : ∀ jm ≤ m0β + 1, Cf jm ≤ Cfs := fun jm hjm ↦ by
    rw [hCfs]; exact Finset.single_le_sum (f := Cf) (fun i _ ↦ hCf0 i)
        (Finset.mem_range.mpr (by omega))
  have hefle : ∀ jm ≤ m0β + 1, ef jm ≤ efs := fun jm hjm ↦ by
    rw [hefs]; exact Finset.single_le_sum (f := ef) (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hCωle : ∀ n ≤ m0β + 1, Cω n ≤ Cωs := fun n hn ↦ by
    rw [hCωs]; exact Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = 3 * |Cg| + Cb m0β := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; have := hCb1 m0β; have := abs_nonneg Cg; linarith
  obtain ⟨cP, hcP⟩ : ∃ x : ℝ, x = 2 ^ Mβ + 1 := ⟨_, rfl⟩
  have hcP1 : 1 ≤ cP := by rw [hcP]; have : (0 : ℝ) ≤ 2 ^ Mβ := (by positivity); linarith
  obtain ⟨rG, hrG⟩ : ∃ x : ℝ, x = rowG cφ (m0β + 1) := ⟨_, rfl⟩
  have hrG1 : 1 ≤ rG := by rw [hrG]; exact one_le_pow₀ hcφ1
  have hrGpos : 0 < rG := lt_of_lt_of_le one_pos hrG1
  obtain ⟨K₃, hK₃⟩ : ∃ x : ℝ, x = 4 * cP * Cb m0β * rG := ⟨_, rfl⟩
  have hK₃1 : 1 ≤ K₃ := by
    rw [hK₃]; have := hCb1 m0β
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ 4 * cP * Cb m0β * rG := by gcongr; linarith only [hcP1, this, hrG1]
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = m0β + efs + 1 + 4 * (m0β + 1) := ⟨_, rfl⟩
  obtain ⟨POLY, hPOLY⟩ : ∃ x : ℝ, x = Crp (2 * m0β + 1) * cP * (2 * cP) ^ m0β *
      ((m0β : ℝ) + 2) ^ 2 * Cfs *
      (4 * cφ) ^ efs * Cωs * 2 * (K₃ * K₃) ^ (m0β + 1) := ⟨_, rfl⟩
  have hPOLY0 : 0 ≤ POLY := by
    rw [hPOLY]; have := hCrp1 (2 * m0β + 1); have : 0 ≤ cφ := by linarith
    positivity
  obtain ⟨Cu, hCu⟩ : ∃ x : ℝ, x = POLY + (D * E + Cωs) + 1 := ⟨_, rfl⟩
  have hCu1 : 1 ≤ Cu := by rw [hCu]; have : 0 ≤ D * E + Cωs := (by positivity); linarith
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) N₇), Cu, hCu1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL hjm0 jp hjp hjpM i
  have hpN1 : N₁ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN2 : N₂ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN3 : N₃ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hpN
  have hpN4 : N₄ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hpN
  have hpN5 : N₅ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hpN
  have hpN6 : N₆ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hpN
  have hpN7 : N₇ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hm0p : p.m0 = m0β := by rw [hm0β]; change Nat.floor (1 / (8 * p.β)) - 10 = _; rw [hpβ]
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  obtain ⟨hNpos, hlog, hgpos, _⟩ := gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set Lg := Real.log p.N with hLg
  have hlog0 : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge p R K hS hG
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  obtain ⟨-, hBrows⟩ := hAmp p hpβ hpN5 R K Nprev hG hS hA j L hBT
  obtain ⟨bbar, hbbar⟩ : ∃ x : ℝ, x = Cb j * Lg ^ Cb j * L := ⟨_, rfl⟩
  have hCbj1 : 1 ≤ Cb j := hCb1 j
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  have hB : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hBrows a ha s hs).trans ?_
    rw [hbbar, pow_succ]
    have h1 : Cb a ≤ Cb j := hCbm a j ha
    have h2 : Lg ^ Cb a ≤ Lg ^ Cb j := Real.rpow_le_rpow_of_exponent_le hlog h1
    have h3 : 0 ≤ Cb a := zero_le_one.trans (hCb1 a)
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) = Cb a * Lg ^ Cb a * (L ^ a * L) := by rw [hLg]
      _ ≤ Cb j * Lg ^ Cb j * (L ^ a * L) := by gcongr
      _ = Cb j * Lg ^ Cb j * L * L ^ a := by ring
  obtain ⟨hlam1, hlamN, hRPj⟩ := hRP p hpβ hpN1 R K Nprev hG hS hA j L hBT hNL bbar hbbar0 hB
  obtain ⟨hband0, hLP, hETR, hES, hsuppP, _, -, -⟩ :=
    hRPj jp hjp hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hr, hpos, -, hFs, hFam⟩ := hSM p hpβ hpN6 R K Nprev hG hS
  have hNz : p.N ≠ 0 := hNpos.ne'
  set Pω : Analysis.Pres := (pieceFam Pr p R Nprev jp jp).om
  set Q : Analysis.Pres := uMpres p.M R.X p.N Pω i
  have hUMj : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (Q.g l sl)) (Icc B.tIn B.τ ×ˢ univ) :=
    piece_jointSmooth_auxUMp R hS.wf p.N hNz hr hpos p.M
      (fun l sl ↦ by rw [piece_jointSmooth_auxJ_unc]; exact (hES l sl).2) (hFs jp jp).2 i
  have hQs : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) (Q.g l q) := fun l q ↦ by
    have h := hUMj l q; rwa [piece_jointSmooth_auxJ_unc] at h
  have hApar : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y) (Pω.g l q t) p.M) := by
    intro t ht l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact differentiable_parAK_harmonic_zero p.N (R.X t) _ p.M
    · have hPa := (piece_smooth_auxPar R p.N hNz hr hpos (hFam jp jp l q).2
        (fun s hs y hy ↦ (hFs jp jp).2 s hs l q y hy) l hl p.M).1
      exact differentiable_parAK p.N _ _ p.M fun k ↦ ((hPa k).2.2 t ht).differentiable (by simp)
  have hXd : ∀ t, Differentiable ℝ (R.X t) := fun t ↦ Analysis.R10_propagator_aux1 (R.Xt t)
  have hreal : ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) t x i = realTrig R.X p.N Q t x :=
    fun t ht x ↦ uMpres_real p.M R.X p.N Pω t (hXd t) (hApar t ht) i x
  have hQsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ, tsupport (Q.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro l q t ht
    have hKc : IsClosed (tsupport (Pω.g l 0 t) ∪ tsupport (Pω.g l 1 t)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    have hKsub : tsupport (Pω.g l 0 t) ∪ tsupport (Pω.g l 1 t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      union_subset (hsuppP l 0 t ht).2 (hsuppP l 1 t ht).2
    have hvan : ∀ q' : Fin 2, ∀ x ∉ tsupport (Pω.g l 0 t) ∪ tsupport (Pω.g l 1 t),
        Pω.g l q' t x = 0 := by
      intro q' x hx
      fin_cases q'
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h)
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)
    have hk : ∀ x ∉ tsupport (Pω.g l 0 t) ∪ tsupport (Pω.g l 1 t), Q.g l q t x = 0 := by
      intro x hx
      have hpk : ∀ q' : Fin 2, uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y) (Pω.g l q' t) i x =
          (0, 0) :=
        fun q' ↦ uMpacket_eq_zero_off hKc (hvan q') p.N _ p.M i x hx
      change (∑ q' : Fin 2, requad q'
          (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y) (Pω.g l q' t) i x).1
        (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y) (Pω.g l q' t) i x).2 q) = 0
      rw [Fin.sum_univ_two, hpk 0, hpk 1]
      fin_cases q <;> simp [requad]
    exact (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hk x h)) hKc).trans hKsub
  have hXj : EnvSmooth (Icc B.tIn B.τ) R.X :=
    (hPF p hpβ hpN2 R K Nprev hG hS hA j L hBT _ hMX hL1).1
  have hRTs : EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ realTrig R.X p.N Q s x) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
      Q.g l q z.1 z.2 * Real.sin (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact (hQs l q).mul (timeRows_realPacket_aux_smooth R.X hXj (p.N * l) (Analysis.slotPhase q)).1
  have hUs : EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i) :=
    hRTs.congr fun z hz ↦ hreal z.1 (mem_prod.1 hz).1 z.2
  have hUsupp : ∀ t ∈ Icc B.tIn B.τ,
      tsupport (fun x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) t x i) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro t ht
    have hKc : IsClosed (⋃ l ∈ Finset.range (Q.L + 1),
        (tsupport (Q.g l 0 t) ∪ tsupport (Q.g l 1 t))) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun l _ ↦
        (isClosed_tsupport _).union (isClosed_tsupport _)
    have hKsub : (⋃ l ∈ Finset.range (Q.L + 1), (tsupport (Q.g l 0 t) ∪ tsupport (Q.g l 1 t))) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      Set.iUnion₂_subset fun l _ ↦ union_subset (hQsupp l 0 t ht) (hQsupp l 1 t ht)
    refine (closure_minimal (fun x hx ↦ ?_) hKc).trans hKsub
    by_contra hxK
    apply hx
    change Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) t x i = 0
    rw [hreal t ht x]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hx0 : x ∉ tsupport (Q.g l 0 t) ∪ tsupport (Q.g l 1 t) := fun h ↦ hxK (Set.mem_biUnion hl h)
    have : Q.g l q t x = 0 := by
      fin_cases q
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx0 (Or.inl h)
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx0 (Or.inr h)
    rw [this, zero_mul]
  refine ⟨hUs, hUsupp, fun j' hj' k hk t ht ↦ ?_⟩
  have hph : ∀ s ∈ Icc B.tIn B.τ, PhaseHyp (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hPH p hpβ hpN3 R K Nprev hG hS
  have hptr := hPF p hpβ hpN2 R K Nprev hG hS hA j L hBT _ hMX hL1
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := by
    have h1 := hN₇ p.N hpN7
    rw [one_mul, ← hpβ] at h1
    exact hG.P.trans h1
  have hjle : j ≤ m0β := hm0p ▸ hjm0
  have hjm : j + 1 ≤ m0β + 1 := by omega
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  obtain ⟨Φ, hΦ⟩ : ∃ x : ℝ, x = Lg ^ D := ⟨_, rfl⟩
  have hLgle : ∀ c c' : ℝ, c ≤ c' → Lg ^ c ≤ Lg ^ c' :=
    fun c c' h ↦ Real.rpow_le_rpow_of_exponent_le hlog h
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact Real.one_le_rpow hlog hD0
  have hΦpos : 0 < Φ := lt_of_lt_of_le one_pos hΦ1
  have habsCg : |Cg| ≤ D := by rw [hD]; have := hCb1 m0β; linarith only [this, abs_nonneg Cg]
  have hgΦ : p.gauge Cg ≤ Φ := by rw [hgauge, hΦ]; exact hLgle _ _ ((le_abs_self Cg).trans habsCg)
  have hg2Φ : p.gauge Cg ^ 2 ≤ Φ := by
    rw [hgauge, hΦ, ← Real.rpow_natCast (Lg ^ Cg) 2, ← Real.rpow_mul hlog0.le]
    refine hLgle _ _ ?_
    rw [hD]; push_cast; linarith only [hCb1 m0β, le_abs_self Cg, abs_nonneg Cg]
  have hCbgΦ : Lg ^ Cb j * p.gauge Cg ≤ Φ := by
    rw [hgauge, hΦ, ← Real.rpow_add hlog0]
    refine hLgle _ _ ?_
    rw [hD]; linarith only [hCbm j m0β hjle, le_abs_self Cg, abs_nonneg Cg]
  obtain ⟨hν0, hνle⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hνN : B.nu κ p.N / p.N ≤ Φ := by
    rw [div_le_iff₀ hNpos]
    calc B.nu κ p.N ≤ p.N * p.gauge Cg := hνle
      _ ≤ Φ * p.N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgΦ hNpos.le
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    obtain ⟨_, hk1, -⟩ := hG.kappa
    obtain ⟨hA1, hA2⟩ := hG.Aflat
    change Real.sqrt (κ * B.Aflat) ≤ p.gauge Cg
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk1 hA2 (by linarith only [hA1]) hgpos.le)
      _ = p.gauge Cg := Real.sqrt_mul_self hgpos.le
  obtain ⟨A₁, hA₁⟩ : ∃ x : ℝ, x = 2 * Cb m0β * Φ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ x : ℝ, x = 2 * rG * Φ := ⟨_, rfl⟩
  have hCbm1 : 1 ≤ Cb m0β := hCb1 m0β
  have hA₁1 : 1 ≤ A₁ := by
    rw [hA₁]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hCbm1) hΦ1
  have hA₂1 : 1 ≤ A₂ := by
    rw [hA₂]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hrG1) hΦ1
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg hL0 (mul_nonneg hbbar0 (Real.sqrt_nonneg _))
  have hL' : L + bbar * B.sigma κ ≤ L * A₁ := by
    have h1 : bbar * B.sigma κ ≤ Cb m0β * Φ * L := by
      rw [hbbar]
      calc Cb j * Lg ^ Cb j * L * B.sigma κ = Cb j * (Lg ^ Cb j * B.sigma κ) * L := by ring
        _ ≤ Cb m0β * Φ * L := by
            apply mul_le_mul_of_nonneg_right _ hL0
            exact mul_le_mul (hCbm j m0β hjle) ((mul_le_mul_of_nonneg_left hσg
              (Real.rpow_nonneg hlog0.le _)).trans hCbgΦ) (mul_nonneg (Real.rpow_nonneg hlog0.le _)
                (Real.sqrt_nonneg _))
              (zero_le_one.trans hCbm1)
    have h2 : L ≤ Cb m0β * Φ * L := by
      calc L = 1 * 1 * L := by ring
        _ ≤ Cb m0β * Φ * L := by gcongr
    rw [hA₁]; linarith only [h1, h2]
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = K.P * (rowG cφ (j + 1) * (L + K.P ^ 2)) := ⟨_, rfl⟩
  have hrGj : rowG cφ (j + 1) ≤ rG := by
    rw [hrG]; exact pow_le_pow_right₀ hcφ1 (Nat.pow_le_pow_left (by omega) 2)
  have hrG0 : 0 ≤ rowG cφ (j + 1) := by unfold rowG; exact pow_nonneg (by linarith) _
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρA : ρ ≤ L * A₂ := by
    rw [hρ, hA₂]
    have hLP : L + K.P ^ 2 ≤ 2 * L := by linarith only [hBT.P2_le]
    calc K.P * (rowG cφ (j + 1) * (L + K.P ^ 2)) ≤ Φ * (rG * (2 * L)) :=
          mul_le_mul (hG.P.trans hgΦ) (mul_le_mul hrGj hLP (by positivity) hrGpos.le)
            (by positivity) hΦpos.le
      _ = L * (2 * rG * Φ) := by ring
  have hes : ∀ s ∈ Icc B.tIn B.τ, 0 ≤ max (envScale p R 1 s) 0 ∧ max (envScale p R 1 s) 0 ≤
      2 * p.N ^ p.β := by
    intro s hs
    obtain ⟨_, -, h1, -, h2⟩ := envScale_bounds p R hA s hs 1 le_rfl hN1
    refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
    rw [h1]
    refine h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [le_refl p.β])) (by norm_num))
  obtain ⟨Bph, hBph⟩ : ∃ x : ℝ, x = p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) := ⟨_, rfl⟩
  have hγ1 := (hph B.tIn (left_mem_Icc.2 hab.le)).one_le_γ
  have hCXpos := (hph B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hcφ0 : 0 < cφ := lt_of_lt_of_le one_pos hcφ1
  have hBph0 : 0 ≤ Bph := by cas
  have hBphle : Bph ≤ 4 * cφ * Φ := by
    rw [hBph, abs_of_nonneg hMX0]
    have h1 : p.gammaStar ≤ Φ := hG.gammaStar.trans hgΦ
    have h2 : K.CX ≤ Φ := hG.CX.trans hgΦ
    have h3 : cφ * (1 + p.gauge Cg ^ 2) ≤ cφ * (2 * Φ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΦ1, hg2Φ]) hcφ0.le
    have h5 : Φ ≤ cφ * Φ := le_mul_of_one_le_left hΦpos.le hcφ1
    linarith only [h1, h2, h3, h5]
  obtain ⟨W, hW⟩ : ∃ x : ℝ, x = A₁ * A₂ * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA₁1 hA₂1) hlam1
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z : ℝ → ℝ, Z = fun s ↦ Cfs * (4 * cφ * Φ) ^ efs * Φ * ((m0β : ℝ) + 2) *
      (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) := ⟨_, rfl⟩
  have hZ₁0 : ∀ s, 0 ≤ Z₁ s := fun s ↦ by
    rw [hZ₁]
    have : 0 ≤ max (envScale p R 1 s) 0 := le_max_right _ _
    positivity
  have hcoefQ : ∀ (l : ℕ), 1 ≤ l → ∀ n ≤ j + 1, ∀ m ≤ m0β, ∀ s ∈ Icc B.tIn B.τ, ∀ (q : Fin 2),
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (L * W) ^ n * (p.N ^ (2 * p.β)) ^ m) := by
    intro l hl n hn m hm s hs q
    have h := hUf (j + 1) hab R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) _ K.P _ hph hptr p.N
        hN1 l hl Pω _ _
      (fun q' ↦ (hETR l hl q').2) hmulam n hn s hs m (by rw [hMp, himax]; omega) i q
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    rw [time_rates_force_good_brace_aux_pc _ _ _ _ hl0.ne', ← hρ]
    obtain ⟨_, -⟩ := hes s hs
    have hmix := time_rates_force_good_brace_aux_mix n
      (fun i' ↦ Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
        max (envScale p R 1 s) 0 * lamPow p i')
      (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) (L + bbar * B.sigma κ) L A₁ A₂ (p.N ^ (2 * p.β)) ρ
      (by positivity) hL1 hA₁1 hA₂1 hlam1 hL'0 hL' hρ0 hρA ?_
    · have hpre : Cf (j + 1) * Bph ^ ef (j + 1) * (B.nu κ p.N / p.N) ≤
          Cfs * (4 * cφ * Φ) ^ efs * Φ := by
        have h4 : 1 ≤ 4 * cφ * Φ :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hcφ1) hΦ1
        refine mul_le_mul (mul_le_mul (hCfle _ hjm) ((pow_le_pow_left₀ hBph0 hBphle _).trans
          (pow_le_pow_right₀ h4 (hefle _ hjm))) (pow_nonneg hBph0 _) hCfs0) hνN (div_nonneg hν0
            hNpos.le) (by positivity)
      have hn2 : (n : ℝ) + 1 ≤ (m0β : ℝ) + 2 := by
        have : (n : ℝ) ≤ (m0β : ℝ) + 1 := by exact_mod_cast hn.trans hjm
        linarith only [this]
      rw [← hBph]
      have hX0 : 0 ≤ Cfs * (4 * cφ * Φ) ^ efs * Φ := by positivity
      have hKc0 : 0 ≤ Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0 := by positivity
      have hR0 : 0 ≤ (L * (A₁ * A₂ * p.N ^ (2 * p.β))) ^ n := by positivity
      have hlm0 : 0 ≤ (p.N ^ (2 * p.β)) ^ m := by positivity
      have hsum0 : 0 ≤ ∑ i' ∈ Finset.range (n + 1),
          Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
            lamPow p i' * ρ ^ (n - i') :=
        Finset.sum_nonneg fun i' _ ↦ by
          have := hCω0 i'; have := le_max_right (envScale p R 1 s) 0; have :=
            (hlam i').le; positivity
      calc Cf (j + 1) * Bph ^ ef (j + 1) * ((B.nu κ p.N / p.N * ∑ i' ∈ Finset.range (n + 1),
            Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
              lamPow p i' * ρ ^ (n - i')) *
            (p.N ^ (2 * p.β)) ^ m)
          = (Cf (j + 1) * Bph ^ ef (j + 1) * (B.nu κ p.N / p.N)) * (∑ i' ∈ Finset.range (n + 1),
            Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
              lamPow p i' * ρ ^ (n - i')) *
            (p.N ^ (2 * p.β)) ^ m := by ring
        _ ≤ (Cfs * (4 * cφ * Φ) ^ efs * Φ) *
            (((n : ℝ) + 1) * (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) *
            (L * (A₁ * A₂ * p.N ^ (2 * p.β))) ^ n) * (p.N ^ (2 * p.β)) ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul hpre hmix hsum0 hX0) hlm0
        _ = ((n : ℝ) + 1) * ((Cfs * (4 * cφ * Φ) ^ efs * Φ) *
            (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) *
            (L * (A₁ * A₂ * p.N ^ (2 * p.β))) ^ n * (p.N ^ (2 * p.β)) ^ m) := by ring
        _ ≤ ((m0β : ℝ) + 2) * ((Cfs * (4 * cφ * Φ) ^ efs * Φ) *
            (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) *
            (L * (A₁ * A₂ * p.N ^ (2 * p.β))) ^ n * (p.N ^ (2 * p.β)) ^ m) :=
            mul_le_mul_of_nonneg_right hn2 (mul_nonneg (mul_nonneg (mul_nonneg hX0 hKc0) hR0) hlm0)
        _ = Z₁ s * (L * W) ^ n * (p.N ^ (2 * p.β)) ^ m := by simp only [hZ₁, hW]; ring
    · intro i' hi'
      have hi'm : i' ≤ m0β + 1 := hi'.trans (hn.trans hjm)
      have hlp : lamPow p i' = (p.N ^ (2 * p.β)) ^ i' := by
        unfold lamPow; rw [← Real.rpow_natCast (p.N ^ (2 * p.β)) i', ← Real.rpow_mul hNpos.le]
      rw [hlp, ← hLg]
      have h1 : Cω i' * Lg ^ Cω i' ≤ Cωs * Lg ^ Cωs :=
        mul_le_mul (hCωle i' hi'm) (hLgle _ _ (hCωle i' hi'm)) (Real.rpow_nonneg hlog0.le _) hCωs0
      have : 0 ≤ (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 * (p.N ^ (2 * p.β)) ^
          i' := by positivity
      calc Cω i' * Lg ^ Cω i' * (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
            (p.N ^ (2 * p.β)) ^ i'
          = (Cω i' * Lg ^ Cω i') * ((L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
            (p.N ^ (2 * p.β)) ^ i') := by ring
        _ ≤ (Cωs * Lg ^ Cωs) * ((L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
            (p.N ^ (2 * p.β)) ^ i') :=
            mul_le_mul_of_nonneg_right h1 this
        _ = _ := by ring
  have hQ0 : ∀ (q : Fin 2) (s : ℝ), Q.g 0 q s = fun _ ↦ 0 := piece_smooth_auxUM0 p.M R.X p.N Pω i
  have hrowsQ : ∀ n ≤ j + 1, ∀ m ≤ m0β, ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ Q.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (L * W) ^ n * (p.N ^ (2 * p.β)) ^ m)) ∧
      (l ≤ Q.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (L * W) ^ n * (p.N ^ (2 * p.β)) ^ m)) := by
    intro n hn m hm s hs l q
    have hrow : Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (L * W) ^ n * (p.N ^ (2 * p.β)) ^ m) := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · have e : (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.g 0 q s' x) (Icc B.tIn B.τ) s) =
            fun _ ↦ 0 := by
          cas
        rw [e]
        refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
        rw [Analysis.iterPartial_zero w, abs_zero]
        have := hZ₁0 s; positivity
      · exact hcoefQ l hl n hn m hm s hs q
    exact ⟨fun _ ↦ hrow, fun _ ↦ hrow⟩
  have hkm : k ≤ m0β := hm0p ▸ hk
  have hRaw := (hRPk p hpβ hpN4 R K Nprev hG hS hA j L hBT _ hMX ⟨Q, Q⟩ m0β (p.N ^ (2 * p.β))
    (fun n s ↦ Z₁ s * (L * W) ^ n) (fun n s ↦ Z₁ s * (L * W) ^ n) hlam1 hlamN
    (fun n s ↦ by have := hZ₁0 s; positivity) (fun n s ↦ by have := hZ₁0 s; positivity)
    (fun l q ↦ ⟨hQs l q, hQs l q⟩) hrowsQ (fun l q s hs ↦ ⟨hQsupp l q s hs, hQsupp l q s hs⟩) j'
      hj' k hkm t ht).1
  have hfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N ⟨Q, Q⟩ s x)
        (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs ↦ by rw [hreal s hs x]; rfl) ht
  rw [hfun]
  refine hRaw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hQL : ((Pres2.mk Q Q).th.L : ℝ) + 1 ≤ cP := by
    change (Pω.L : ℝ) + 1 ≤ cP
    rw [hcP]
    have h1 : (Pω.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLP.2
    have h2 : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hMp ▸ hjpM)
    linarith only [h1, h2]
  have hQL0 : (0 : ℝ) ≤ ((Pres2.mk Q Q).th.L : ℝ) + 1 := by positivity
  obtain ⟨hest0, hest⟩ := hes t ht
  have hg2 : p.gauge Cg ^ 2 + 1 ≤ 2 * Φ := by linarith only [hg2Φ, hΦ1]
  have hT0 : 0 ≤ p.N ^ (1 - 2 * p.β) * (((Pres2.mk Q Q).th.L : ℝ) + 1) * p.gammaStar *
      (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) := by
    positivity
  have hT : p.N ^ (1 - 2 * p.β) * (((Pres2.mk Q Q).th.L : ℝ) + 1) * p.gammaStar *
      (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) ≤
      L * p.N ^ (1 - 2 * p.β) * (K₃ * Φ ^ 2) := by
    have hLP2 : L + K.P ^ 2 ≤ 2 * L := by linarith only [hBT.P2_le]
    have hγΦ : p.gammaStar ≤ Φ := hG.gammaStar.trans hgΦ
    calc p.N ^ (1 - 2 * p.β) * (((Pres2.mk Q Q).th.L : ℝ) + 1) * p.gammaStar *
          (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)
        ≤ p.N ^ (1 - 2 * p.β) * cP * Φ * (2 * Φ) * (2 * L) := by gcongr
      _ = L * p.N ^ (1 - 2 * p.β) * ((4 * cP) * Φ ^ 2) := by ring
      _ ≤ L * p.N ^ (1 - 2 * p.β) * (K₃ * Φ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hK₃]
          calc 4 * cP = 4 * cP * 1 * 1 := by ring
            _ ≤ 4 * cP * Cb m0β * rG := by gcongr
  have hWN : W ≤ K₃ * Φ ^ 2 * p.N ^ (2 * p.β) := by
    rw [hW, hA₁, hA₂]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hK₃]
    calc 2 * Cb m0β * Φ * (2 * rG * Φ) = 4 * 1 * Cb m0β * rG * Φ ^ 2 := by ring
      _ ≤ 4 * cP * Cb m0β * rG * Φ ^ 2 := by gcongr
  have hβhalf : p.β ≤ 1 / 2 := by linarith only [p.β_le]
  have hmix2 := time_rates_force_good_brace_aux_mix2 j' (Z₁ t) _ L W (K₃ * Φ ^ 2) p.N p.β
      (hZ₁0 t) hL1 hW1
    (one_le_mul_of_one_le_of_one_le hK₃1 (one_le_pow₀ hΦ1)) hN1 p.β_pos.le hβhalf hT0 hT hWN
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * (((Pres2.mk Q Q).th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        (Z₁ t * (L * W) ^ (j' - a)) :=
    Finset.sum_nonneg fun a _ ↦ by have := hZ₁0 t; positivity
  have harith := time_rates_force_good_brace_aux_uMarith (k := k) (j' := j') (m0β := m0β)
      (efs := efs) (E := E)
    hN1 hlog hΦ hD0 hL1 (zero_le_one.trans (hCrp1 _)) (hCrpm (j' + k) (2 * m0β + 1) (by omega)) hcP1
      hQL0 hQL hMX0 hg2 hkm (hj'.trans hjm)
    hCfs0 hcφ1 hCωs0 hest0 hest (by rw [hZ₁]) hK₃1 rfl hS0 hmix2 hE hPOLY
  refine harith.trans ?_
  have hpoly : POLY * Lg ^ (D * E + Cωs) ≤ Cu * Lg ^ Cu := by
    rw [hCu]
    have hDE : (0 : ℝ) ≤ D * E + Cωs := by positivity
    refine mul_le_mul (by linarith only [hDE]) (hLgle _ _ (by linarith only [hPOLY0]))
        (Real.rpow_nonneg hlog0.le _) ?_
    linarith only [hDE, hPOLY0]
  rw [hLg] at hpoly
  have : 0 ≤ L ^ j' * p.N ^ (p.β + k + j') := by positivity
  calc POLY * Real.log p.N ^ (D * ↑E + Cωs) * L ^ j' * p.N ^ (p.β + ↑k + ↑j')
      = (POLY * Real.log p.N ^ (D * ↑E + Cωs)) * (L ^ j' * p.N ^ (p.β + ↑k + ↑j')) := by ring
    _ ≤ (Cu * Real.log p.N ^ Cu) * (L ^ j' * p.N ^ (p.β + ↑k + ↑j')) :=
      mul_le_mul_of_nonneg_right hpoly this
    _ = Cu * Real.log p.N ^ Cu * L ^ j' * p.N ^ (p.β + ↑k + ↑j') := by ring

/-- Time rows of the background vorticity on the ball of radius 2: it is jointly smooth, and for
`n ≤ j` and `k ≤ Mβ + 1` its `n`-th time derivative has `C^k` norm on that ball at most
`2 P^(Mβ+3) L^n`. -/
private theorem time_rates_force_good_brace_aux_Om {κ : ℝ} {p : LayerParams}
    {B : Background} {K : S4Const}
    {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeData κ p B K j L) (Mβ : ℕ)
    (hMβ : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2))
    (hP1 : 1 ≤ K.P) (hL : 1 ≤ L) :
    EnvSmooth (Icc B.tIn B.τ) B.Om ∧
    ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (2 * K.P ^ (Mβ + 3) * L ^ n) := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hUc : ∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y c) := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).contDiff.comp_contDiffOn
      ((EuclideanSpace.equiv (Fin 2) ℝ).contDiff.comp_contDiffOn hwf.smoothU)
  have hpd : ∀ (c i : Fin 2), EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ pd i (fun z ↦ B.U s z c) y) :=
    fun c i ↦
    (Kit.iterPartial_slice_contDiffOn (fun s y ↦ B.U s y c) B.tIn B.τ (hUc c) [i]).1
  have hOmEq : ∀ s ∈ Icc B.tIn B.τ, ∀ x, B.Om s x = pd 0 (fun y ↦ B.U s y 1) x -
      pd 1 (fun y ↦ B.U s y 0) x :=
    fun s hs x ↦ hwf.Om_eq s hs x
  have hOs : EnvSmooth (Icc B.tIn B.τ) B.Om := by
    refine ((hpd 1 0).sub (hpd 0 1)).congr fun z hz ↦ ?_
    exact hOmEq z.1 (mem_prod.1 hz).1 z.2
  refine ⟨hOs, fun n hn t ht k hk ↦ ?_⟩
  have hslice : (fun x ↦ iteratedDerivWithin n (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) = fun x ↦
      iteratedPartialDeriv [0] (fun y ↦
        iteratedDerivWithin n (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t) x +
        (-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦
          iteratedDerivWithin n (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x := by
    funext x
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ pd 0 (fun y ↦ B.U s y 1) x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hpd 1 0) x) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ pd 1 (fun y ↦ B.U s y 0) x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hpd 0 1) x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_congr (fun s hs ↦ hOmEq s hs x) ht,
      show (fun s ↦ pd 0 (fun y ↦ B.U s y 1) x - pd 1 (fun y ↦ B.U s y 0) x) =
        (fun s ↦ pd 0 (fun y ↦ B.U s y 1) x) - (fun s ↦ pd 1 (fun y ↦ B.U s y 0) x) from rfl,
      iteratedDerivWithin_sub ht hU h1 h2]
    change iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [0] (fun y ↦ B.U s y 1) x)
        (Icc B.tIn B.τ) t -
        iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [1] (fun y ↦ B.U s y 0) x)
          (Icc B.tIn B.τ) t = _
    rw [timeRows_Xt_aux_comm hab [0] (fun s y ↦ B.U s y 1) (hUc 1) n t ht x,
      timeRows_Xt_aux_comm hab [1] (fun s y ↦ B.U s y 0) (hUc 0) n t ht x]
    ring
  rw [hslice]
  have hsm : ∀ c : Fin 2, ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin n (fun s ↦ B.U s y c) (Icc B.tIn B.τ) t) := fun c ↦
    timeRows_mul_fun_aux_xsmooth hab _ (hUc c) n t ht
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hp0 : ContDiff ℝ (⊤ : ℕ∞)
      (iteratedPartialDeriv [0] (fun y ↦
        iteratedDerivWithin n (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t)) :=
    contDiff_top_iteratedPartialDeriv (hsm 1) [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞)
      (iteratedPartialDeriv [1] (fun y ↦
        iteratedDerivWithin n (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t)) :=
    contDiff_top_iteratedPartialDeriv (hsm 0) [1]
  rw [Analysis.iterPartial_add (hp0.of_le (by exact_mod_cast le_top))
    ((contDiff_const.mul hp1).of_le (by exact_mod_cast le_top)) w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have hb : ∀ (c i : Fin 2), |iteratedPartialDeriv w (iteratedPartialDeriv [i]
      (fun y ↦ iteratedDerivWithin n (fun s ↦ B.U s y c) (Icc B.tIn B.τ) t)) x| ≤
        K.P ^ (Mβ + 3) * L ^ n := by
    intro c i
    rw [← Analysis.iterPartial_append]
    have h1 := hBT.dtU' n hn t ht c (w.length + 1) (by omega)
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h1
        (w ++ [i]) (by simp) x hx
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (by positivity))
  calc |iteratedPartialDeriv w (iteratedPartialDeriv [0] fun y ↦
        iteratedDerivWithin n (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t) x +
        -1 * iteratedPartialDeriv w (iteratedPartialDeriv [1] fun y ↦
          iteratedDerivWithin n (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x|
      ≤ |iteratedPartialDeriv w (iteratedPartialDeriv [0] fun y ↦
        iteratedDerivWithin n (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t) x| +
        |(-1 : ℝ) * iteratedPartialDeriv w (iteratedPartialDeriv [1] fun y ↦
            iteratedDerivWithin n (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x| :=
        abs_add_le _ _
    _ ≤ K.P ^ (Mβ + 3) * L ^ n + K.P ^ (Mβ + 3) * L ^ n := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb 1 0) (hb 0 1)
    _ = 2 * K.P ^ (Mβ + 3) * L ^ n := by ring

/-- Time rows of a two-slot product `U₀ T₀ + U₁ T₁`, the advection of a Taylor remainder. If each
`U i` is jointly smooth, supported in the ball of radius `r`, with `C^m` rows `Gz n`, and each `T i`
has derivative rows `KT n (2r)^Mβ (2r)^(-|v|)` on the ball of radius `2r`, then the product is
jointly smooth, its time derivatives are supported in the ball of radius `2r`, and its `j'`-th time
derivative has `C^m` norm at most `2^m (2r)^Mβ Λ^m · 2 Σ_n C(j', n) Gz n KT(j' - n)` for any
`Λ ≥ max(1, 1/(2r))`. -/
theorem time_rates_force_good_brace_aux_slot {a b : ℝ} (hab : a < b) (U Tg : Fin 2 → ℝ → R2 → ℝ)
    (r : ℝ) (hr : 0 < r)
    (jm m Mβ : ℕ) (hmM : m ≤ Mβ) (Gz KT : ℕ → ℝ) (hGz : ∀ n, 0 ≤ Gz n) (hKT : ∀ n, 0 ≤ KT n)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) (hrΛ : (2 * r)⁻¹ ≤ Λ)
    (hU : ∀ i, EnvSmooth (Icc a b) (U i)) (hT : ∀ i, EnvSmooth (Icc a b) (Tg i))
    (hUsupp : ∀ i, ∀ s ∈ Icc a b, tsupport (U i s) ⊆ Metric.ball (0 : R2) r)
    (hUrow : ∀ i, ∀ n ≤ jm, ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ U i s x) (Icc a b) t) ≤
        ENNReal.ofReal (Gz n))
    (hTrow : ∀ i, ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ Mβ →
      ∀ y ∈ Metric.ball (0 : R2) (2 * r),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ Tg i s x) (Icc a b) t) y| ≤
        KT n * (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length) :
    EnvSmooth (Icc a b) (fun s x ↦ U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) ∧
    (∀ t ∈ Icc a b, ∀ n, tsupport (fun x ↦
          iteratedDerivWithin n (fun s ↦ U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) (Icc a b) t) ⊆
      Metric.ball (0 : R2) (2 * r)) ∧
    ∀ j' ≤ jm, ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦
          U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) (Icc a b) t) ≤
        ENNReal.ofReal (2 ^ m * ((2 * r) ^ Mβ * Λ ^ m) *
          (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) * (Gz n * KT (j' - n)))) := by
  have hUT : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hF : EnvSmooth (Icc a b) (fun s x ↦ U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) :=
    ((hU 0).mul (hT 0)).add ((hU 1).mul (hT 1))
  have hFsupp : ∀ s ∈ Icc a b, tsupport (fun x ↦ U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) ⊆
      Metric.ball (0 : R2) r := by
    intro s hs
    refine (tsupport_add (fun x ↦ U 0 s x * Tg 0 s x) (fun x ↦ U 1 s x * Tg 1 s x)).trans
        (union_subset ?_ ?_)
    · exact (tsupport_mul_subset_left (f := U 0 s) (g := Tg 0 s)).trans (hUsupp 0 s hs)
    · exact (tsupport_mul_subset_left (f := U 1 s) (g := Tg 1 s)).trans (hUsupp 1 s hs)
  have hclos : closure (Metric.ball (0 : R2) r) ⊆ Metric.ball (0 : R2) (2 * r) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  refine ⟨hF, fun t ht n ↦ (timeRows_structure_aux_tsupp _ hFsupp n ht).trans
      (Metric.closedBall_subset_ball (by linarith)), ?_⟩
  intro j' hj' t ht
  obtain ⟨Ua, hUa⟩ : ∃ Ua : Fin 2 → ℕ → R2 → ℝ, Ua = fun i n y ↦
      iteratedDerivWithin n (fun s ↦ U i s y) (Icc a b) t := ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ : ∃ Ta : Fin 2 → ℕ → R2 → ℝ, Ta = fun i n y ↦
      iteratedDerivWithin n (fun s ↦ Tg i s y) (Icc a b) t := ⟨_, rfl⟩
  have hUas : ∀ i n, ContDiff ℝ ∞ (Ua i n) := fun i n ↦ by
    rw [hUa]; exact timeRows_mul_fun_aux_xsmooth hab _ (hU i) n t ht
  have hTas : ∀ i n, ContDiff ℝ ∞ (Ta i n) := fun i n ↦ by
    rw [hTa]; exact timeRows_mul_fun_aux_xsmooth hab _ (hT i) n t ht
  have hLeib :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        U 0 s x * Tg 0 s x + U 1 s x * Tg 1 s x) (Icc a b) t) =
      fun x ↦ (∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) * (Ua 0 n x * Ta 0 (j' - n) x)) +
        ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) * (Ua 1 n x * Ta 1 (j' - n) x) := by
    funext x
    have hcu : ∀ i, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ U i s x) (Icc a b) t := fun i ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hU i) x) t ht).of_le (by exact_mod_cast le_top)
    have hct : ∀ i, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ Tg i s x) (Icc a b) t := fun i ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hT i) x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add ht hUT ((hcu 0).mul (hct 0)) ((hcu 1).mul (hct 1))]
    have hprod : ∀ i, iteratedDerivWithin j' (fun s ↦ U i s x * Tg i s x) (Icc a b) t =
        ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) * (Ua i n x * Ta i (j' - n) x) := by
      intro i
      rw [show (fun s ↦ U i s x * Tg i s x) = (fun s ↦ U i s x) * (fun s ↦ Tg i s x) from rfl,
        iteratedDerivWithin_mul ht hUT (hcu i) (hct i)]
      simp only [hUa, hTa]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hprod 0, hprod 1]
  rw [hLeib]
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hterm_s : ∀ i, ∀ n ∈ Finset.range (j' + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (j'.choose n : ℝ) * (Ua i n y * Ta i (j' - n) y)) :=
    fun i n _ ↦ contDiff_const.mul ((hUas i n).mul (hTas i (j' - n)))
  have hsum_s : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑ n ∈ Finset.range (j' + 1),
      (j'.choose n : ℝ) * (Ua i n y * Ta i (j' - n) y)) :=
    fun i ↦ ContDiff.sum (hterm_s i)
  have hone : ∀ i, ∀ n ∈ Finset.range (j' + 1),
      |iteratedPartialDeriv w (fun y ↦ (j'.choose n : ℝ) * (Ua i n y * Ta i (j' - n) y)) x| ≤
        (j'.choose n : ℝ) * (2 ^ m * ((2 * r) ^ Mβ * Λ ^ m) * (Gz n * KT (j' - n))) := by
    intro i n hn
    have hn' : n ≤ jm := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)).trans hj'
    have hjn : j' - n ≤ jm := (Nat.sub_le j' n).trans hj'
    rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hM0 : 0 ≤ Gz n * (KT (j' - n) * (2 * r) ^ Mβ * Λ ^ m) := by
      have := hGz n; have := hKT (j' - n); positivity
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) (2 * r)) w
          (Ua i n) (Ta i (j' - n))
        (Gz n * (KT (j' - n) * (2 * r) ^ Mβ * Λ ^ m))
        ((hUas i n).of_le (by exact_mod_cast le_top))
          ((hTas i (j' - n)).of_le (by exact_mod_cast le_top)) ?_ x hx
      · refine hL.trans ?_
        calc 2 ^ w.length * (Gz n * (KT (j' - n) * (2 * r) ^ Mβ * Λ ^ m))
            ≤ 2 ^ m * (Gz n * (KT (j' - n) * (2 * r) ^ Mβ * Λ ^ m)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hM0
          _ = 2 ^ m * ((2 * r) ^ Mβ * Λ ^ m) * (Gz n * KT (j' - n)) := by ring
      intro u v huv y hy
      have h1 : |iteratedPartialDeriv u (Ua i n) y| ≤ Gz n := by
        have hr := hUrow i n hn' t ht
        rw [hUa]
        exact Analysis.abs_iterPartial_le_of_cnorm_le (hGz n) hr u (by omega) y
      have h2 : |iteratedPartialDeriv v (Ta i (j' - n)) y| ≤
          KT (j' - n) * (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length := by
        rw [hTa]; exact hTrow i (j' - n) hjn t ht v (by omega) y hy
      have h3 : ((2 * r)⁻¹) ^ v.length ≤ Λ ^ m :=
        (pow_le_pow_left₀ (by positivity) hrΛ _).trans (pow_le_pow_right₀ hΛ (by omega))
      calc |iteratedPartialDeriv u (Ua i n) y| * |iteratedPartialDeriv v (Ta i (j' - n)) y|
          ≤ Gz n * (KT (j' - n) * (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length) :=
            mul_le_mul h1 h2 (abs_nonneg _) (hGz n)
        _ ≤ Gz n * (KT (j' - n) * (2 * r) ^ Mβ * Λ ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 (mul_nonneg (hKT _) (by positivity))) (hGz n)
    · have hx' : x ∉ closure (Metric.ball (0 : R2) r) := fun h ↦ hx (hclos h)
      have hcomm : (fun y ↦ Ua i n y * Ta i (j' - n) y) =
          fun y ↦ Ta i (j' - n) y * iteratedDerivWithin n (fun s ↦ U i s y) (Icc a b) t := by
        grind
      rw [hcomm, timeRows_smulFun_aux_vanish (fun s y ↦ U i s y) (hUsupp i) (Ta i (j' - n))
          n ht w hx', abs_zero]
      have := hGz n; have := hKT (j' - n); positivity
  have hsum : ∀ i, |iteratedPartialDeriv w (fun y ↦ ∑ n ∈ Finset.range (j' + 1),
      (j'.choose n : ℝ) * (Ua i n y * Ta i (j' - n) y)) x| ≤
      2 ^ m * ((2 * r) ^ Mβ * Λ ^ m) * ∑ n ∈ Finset.range (j' + 1),
        (j'.choose n : ℝ) * (Gz n * KT (j' - n)) := by
    intro i
    rw [Analysis.iterPartial_finset_sum _ _ (hterm_s i) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ (hone i n hn).trans (le_of_eq ?_)
    ring
  rw [Analysis.iterPartial_add ((hsum_s 0).of_le (by exact_mod_cast le_top))
      ((hsum_s 1).of_le (by exact_mod_cast le_top)) w le_rfl]
  refine (abs_add_le _ _).trans ?_
  have := hsum 0; have := hsum 1
  linarith

/-- Final arithmetic for the brace term: when `m + j' = m₀`, `r = γ N^(-2β)` and
`β + 2m₀ - 2βMβ ≤ -3`, the bound of `time_rates_force_good_brace_aux_slot` with the velocity rows
`Cu Lg^Cu L^n N^(β+m+n)` and the remainder rows `CT · 2P^(Mβ+3) L^(j'-n)` is at most a constant
times `Lg^(Cu + |Cg|(2Mβ+3)) L^j' N^(-3)`. -/
theorem time_rates_force_good_brace_aux_final {N Lg L g γ P r β Cu CT Cg : ℝ} {m j' m0 Mβ : ℕ}
    (hN : 1 ≤ N) (hLg : 1 ≤ Lg) (hL : 1 ≤ L) (hgL : g ≤ Lg ^ |Cg|)
    (hγ1 : 1 ≤ γ) (hγg : γ ≤ g)
    (hP1 : 1 ≤ P) (hPg : P ≤ g) (hr : r = γ * N ^ (-(2 * β))) (hmj : m + j' = m0)
    (hCu : 1 ≤ Cu) (hCT : 0 ≤ CT)
    (hexpo : β + 2 * (m0 : ℝ) - 2 * β * Mβ ≤ -3) :
    2 ^ m * ((2 * r) ^ Mβ * N ^ m) * (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Lg ^ Cu * L ^ n * N ^ (β + m + n) * (CT * (2 * P ^ (Mβ + 3) * L ^ (j' - n))))) ≤
      (4 * 2 ^ m0 * 2 ^ Mβ * Cu * CT) * Lg ^ (Cu + |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) * L ^ j' *
        N ^ (-3 : ℝ) := by
  have hg1 : 1 ≤ g := by linarith
  have hN0 : 0 < N := by linarith
  have hLg0 : 0 < Lg := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hmm0 : m ≤ m0 := by omega
  have hterm : ∀ n ∈ Finset.range (j' + 1),
      (j'.choose n : ℝ) * (Cu * Lg ^ Cu * L ^ n * N ^ (β + m + n) *
        (CT * (2 * P ^ (Mβ + 3) * L ^ (j' - n)))) ≤
        (j'.choose n : ℝ) * (2 * Cu * CT * Lg ^ Cu * P ^ (Mβ + 3) * L ^ j' * N ^ (β + m + j')) := by
    intro n hn
    have hnj : n ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hLL : L ^ n * L ^ (j' - n) = L ^ j' := by rw [← pow_add, Nat.add_sub_cancel' hnj]
    have hNN : N ^ (β + m + n) ≤ N ^ (β + m + j') :=
      Real.rpow_le_rpow_of_exponent_le hN
        (by have : (n : ℝ) ≤ j' := (by exact_mod_cast hnj); linarith)
    have h0 : 0 ≤ Cu * Lg ^ Cu * CT * (2 * P ^ (Mβ + 3)) * (L ^ n * L ^ (j' - n)) := by positivity
    calc Cu * Lg ^ Cu * L ^ n * N ^ (β + m + n) * (CT * (2 * P ^ (Mβ + 3) * L ^ (j' - n)))
        = Cu * Lg ^ Cu * CT * (2 * P ^ (Mβ + 3)) * (L ^ n * L ^ (j' - n)) * N ^
          (β + m + n) := by ring
      _ ≤ Cu * Lg ^ Cu * CT * (2 * P ^ (Mβ + 3)) * (L ^ n * L ^ (j' - n)) * N ^ (β + m + j') :=
          mul_le_mul_of_nonneg_left hNN h0
      _ = 2 * Cu * CT * Lg ^ Cu * P ^ (Mβ + 3) * L ^ j' * N ^ (β + m + j') := by rw [hLL]; ring
  have hsum : ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
      (Cu * Lg ^ Cu * L ^ n * N ^ (β + m + n) * (CT * (2 * P ^ (Mβ + 3) * L ^ (j' - n)))) ≤
        2 ^ j' * (2 * Cu * CT * Lg ^ Cu * P ^ (Mβ + 3) * L ^ j' * N ^ (β + m + j')) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2r : (2 * r) ^ Mβ = 2 ^ Mβ * γ ^ Mβ * N ^ (-(2 * β) * Mβ) := by
    rw [hr, mul_pow, mul_pow, ← Real.rpow_natCast (N ^ (-(2 * β))) Mβ, ← Real.rpow_mul hN0.le]; ring
  have hNpow : N ^ (-(2 * β) * Mβ) * N ^ m * N ^ (β + m + j') ≤ N ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast N m, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hm : (m : ℝ) ≤ m0 := by exact_mod_cast hmm0
    have hmj' : (m : ℝ) + j' = m0 := by exact_mod_cast hmj
    linarith
  have hgam : γ ^ Mβ * P ^ (Mβ + 3) ≤ Lg ^ (|Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) := by
    calc γ ^ Mβ * P ^ (Mβ + 3) ≤ g ^ Mβ * g ^ (Mβ + 3) :=
          mul_le_mul (pow_le_pow_left₀ hγ0 hγg _) (pow_le_pow_left₀ (by linarith) hPg _)
            (by positivity) (by positivity)
      _ = g ^ (2 * Mβ + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ (Lg ^ |Cg|) ^ (2 * Mβ + 3) := pow_le_pow_left₀ hg0 hgL _
      _ = Lg ^ (|Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (Lg ^ |Cg|) (2 * Mβ + 3), ← Real.rpow_mul hLg0.le]
  have h2pow : (2 : ℝ) ^ m * 2 ^ j' ≤ 2 ^ m0 := by rw [← pow_add, hmj]
  have hLgsplit : Lg ^ (Cu + |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) =
      Lg ^ Cu * Lg ^ (|Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) :=
    Real.rpow_add hLg0 _ _
  calc 2 ^ m * ((2 * r) ^ Mβ * N ^ m) * (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Lg ^ Cu * L ^ n * N ^ (β + m + n) * (CT * (2 * P ^ (Mβ + 3) * L ^ (j' - n)))))
      ≤ 2 ^ m * ((2 * r) ^ Mβ * N ^ m) *
        (2 * (2 ^ j' * (2 * Cu * CT * Lg ^ Cu * P ^ (Mβ + 3) * L ^ j' * N ^ (β + m + j')))) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num))
        rw [h2r]; positivity
    _ = (2 ^ m * 2 ^ j') * (4 * 2 ^ Mβ * Cu * CT) * (Lg ^ Cu * (γ ^ Mβ * P ^ (Mβ + 3))) * L ^ j' *
          (N ^ (-(2 * β) * Mβ) * N ^ m * N ^ (β + m + j')) := by rw [h2r]; ring
    _ ≤ 2 ^ m0 * (4 * 2 ^ Mβ * Cu * CT) * (Lg ^ Cu * Lg ^ (|Cg| * ((2 * Mβ + 3 : ℕ) : ℝ))) * L ^
        j' * N ^ (-3 : ℝ) := by
        apply mul_le_mul _ hNpow (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2pow (by positivity))
          (mul_le_mul_of_nonneg_left hgam (by positivity)) (by positivity) (by positivity)
    _ = (4 * 2 ^ m0 * 2 ^ Mβ * Cu * CT) * Lg ^ (Cu + |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ)) * L ^ j' *
        N ^ (-3 : ℝ) := by
        grind

/-- Time rows of the gradient of a Taylor remainder. There is a constant `CT` such that, for a
jointly smooth `f` whose `n`-th time derivatives have `C^k` norms at most `A n` on the ball of
radius 2 for `k ≤ Mβ + 1`, the family `∂_i (f - jet_Mβ f)` is jointly smooth, its time derivatives
are the gradients of the remainders of the time derivatives of `f`, and on the ball of radius `2ℓ'`
their derivatives of order `|v| ≤ Mβ` are at most `CT A n (2ℓ')^Mβ (2ℓ')^(-|v|)`. -/
theorem time_rates_force_good_brace_aux_rem (Mβ : ℕ) : ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ), EnvSmooth (Icc a b) f →
    ∀ (jm : ℕ) (A : ℕ → ℝ), (∀ n, 0 ≤ A n) →
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ k ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A n)) →
    ∀ (i : Fin 2) (ℓ' : ℝ), 0 < ℓ' → 2 * ℓ' ≤ 1 →
      EnvSmooth (Icc a b) (fun s x ↦ pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b,
        (fun x ↦ iteratedDerivWithin n (fun s ↦
          pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) (Icc a b) t) =
          pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t -
            Analysis.taylorTrunc Mβ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) y) ∧
        ∀ v : List (Fin 2), v.length ≤ Mβ → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
          |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n
              (fun s ↦ pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) (Icc a b) t) y| ≤
            CT * A n * (2 * ℓ') ^ Mβ * ((2 * ℓ')⁻¹) ^ v.length := by
  obtain ⟨CT, hCT0, hCT⟩ := taylor_rem_ball Mβ
  refine ⟨CT, hCT0, ?_⟩
  intro a b hab f hf jm A hA hfb i ℓ' hℓ0 hℓ
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hTs, hTd⟩ := timeRows_rowTh_taylor_aux_tayComm hab f hf Mβ
  have hRs : EnvSmooth (Icc a b) (fun s y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) := hf.sub hTs
  have hpd : EnvSmooth (Icc a b) (fun s x ↦
      pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) :=
    timeRows_parA_aux_pdw (fun s y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) hRs [i]
  refine ⟨hpd, fun n hn t ht ↦ ?_⟩
  have hRn :
      (fun y ↦ iteratedDerivWithin n (fun s ↦
        f s y - Analysis.taylorTrunc Mβ (f s) y) (Icc a b) t) =
      fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t -
        Analysis.taylorTrunc Mβ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) y := by
    funext y
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ f s y) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab f hf y) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Analysis.taylorTrunc Mβ (f s) y) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hTs y) t ht).of_le (by exact_mod_cast le_top)
    rw [show (fun s ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) =
        (fun s ↦ f s y) - (fun s ↦ Analysis.taylorTrunc Mβ (f s) y) from rfl,
      iteratedDerivWithin_sub ht hU h1 h2, hTd n t ht y]
  have hcomm := timeRows_parA_aux_commw hab n t ht [i] (fun s y ↦
      f s y - Analysis.taylorTrunc Mβ (f s) y) hRs
  have heq :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) (Icc a b) t) =
      pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t -
        Analysis.taylorTrunc Mβ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) y) := by
    have e :
        (fun x ↦ iteratedDerivWithin n (fun s ↦
          pd i (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦
          iteratedPartialDeriv [i] (fun y ↦ f s y - Analysis.taylorTrunc Mβ (f s) y) x)
          (Icc a b) t := rfl
    rw [e, hcomm, hRn]; rfl
  refine ⟨heq, fun v hv y hy ↦ ?_⟩
  rw [heq]
  have hFs : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) :=
    timeRows_mul_fun_aux_xsmooth hab f hf n t ht
  exact (abs_deriv_pd_taylor_remainder_le Mβ CT hCT0 hCT _ (A n) (hA n) hFs (hfb n hn t ht)
      i ℓ' hℓ0 hℓ Mβ le_rfl).2 v hv y hy

/-- Time rows of the second half of the brace term. Above a threshold, under the hypotheses of Lemma
4.8 and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each
piece `1 ≤ jp ≤ M` and every time of the stage, the `j'`-th time derivative of the approximate
velocity of the piece advecting the Taylor remainder `Th - jet_M Th` of the background temperature
has `C^(m₀ - j')` norm, plus the velocity norm of the same advection of the vorticity remainder, at
most `L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_brace (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
              (fun y ↦ B.Th s y - B.PMTh p.M s y) x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
                    (fun y ↦ B.Om s y - B.PMOm p.M s y) x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
  by_cases hβc : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβc⟩
  obtain ⟨hβ0, hβ80⟩ := hβc
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₁, Cu, hCu1, hUM⟩ := time_rates_force_good_brace_aux_uM Pr β Cg
  obtain ⟨CT, hCT0, hREM⟩ := time_rates_force_good_brace_aux_rem Mβ
  obtain ⟨N₂, hPH⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₃, hN₃⟩ := polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := beta_add_two_m0_sub_le β hβ0 hβ80 m0β Mβ hm0β hMβ
  obtain ⟨K₀, hK₀⟩ : ∃ x : ℝ, x = 4 * 2 ^ m0β * 2 ^ Mβ * Cu * CT := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; have : 0 ≤ Cu := (by linarith); positivity
  obtain ⟨e₀, he₀⟩ : ∃ x : ℝ, x = Cu + |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨N₄, hN₄⟩ := polylog_absorb (80 * K₀) e₀ (11 / 4) (by norm_num)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hGl hA hP hRh hNσ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hpN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hpN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hpN3 : N₃ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hpN4 : N₄ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hm0p : p.m0 = m0β := by rw [hm0β]; change Nat.floor (1 / (8 * p.β)) - 10 = _; rw [hpβ]
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  rw [← hMp] at hREM
  obtain ⟨hNpos, hlog, _, hg1⟩ := gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hBT' : BgTimeData κ p B K j' L := bgTimeData_mono hBT hj'
  have hph := hPH p hpβ hpN2 R K Nprev hG hS t ht
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hr0 : 0 < p.gammaStar * p.ell := hph.ℓ'_pos
  have hrdef : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * p.β)) := rfl
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hgL : p.gauge Cg ≤ Real.log p.N ^ |Cg| :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Cg)
  have h2r : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h1 := hN₃ p.N hpN3
    rw [← hpβ] at h1
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by rw [← Real.rpow_add hNpos]; simp
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.N ^ (-(2 * p.β)) := by rw [hrdef]; ring
      _ ≤ (2 * Real.log p.N ^ Cg) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγg']) (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  have hrΛ : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ = p.N ^ (-(1 : ℝ)) := (Real.rpow_neg_one p.N).symm
    have h2 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
    rw [h1]
    calc p.N ^ (-(1 : ℝ)) ≤ 1 * p.N ^ (-(2 * p.β)) := by rw [one_mul]; exact h2
      _ ≤ (2 * p.gammaStar) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (Real.rpow_nonneg hNpos.le _)
      _ = 2 * (p.gammaStar * p.ell) := by rw [hrdef]; ring
  have hmM : p.m0 - j' ≤ p.M := by
    have h1 : (2 : ℝ) * m0β ≤ 2 * β * Mβ := by linarith only [hexpo, hβ0]
    have h2 : (m0β : ℝ) ≤ Mβ := by nlinarith only [h1, hβ0, hβ80, Nat.cast_nonneg (α := ℝ) Mβ]
    have h3 : m0β ≤ Mβ := by exact_mod_cast h2
    rw [hm0p, hMp]; omega
  have hMbig : p.M + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith only [Nat.zero_le p.M, Nat.zero_le p.m0]
  have hU := fun i ↦ hUM p hpβ hpN1 R K Nprev hG hS hA j' L hBT' hNL hj'm jp hjp hjpM i
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ, A = fun n ↦ 2 * K.P ^ (p.M + 3) * L ^ n := ⟨_, rfl⟩
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ by rw [hAdef]; positivity
  have hThrows : ∀ n ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ k ≤ p.M + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s' ↦ B.Th s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (A n) := by
    intro n hn s hs k hk
    refine (hBT'.dtTh' n hn s hs k
        (by nlinarith only [hk, Nat.zero_le p.M, Nat.zero_le p.m0])).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [hAdef]
    have h1 : K.P ^ (k + 1) ≤ K.P ^ (p.M + 3) := pow_le_pow_right₀ hP1 (by omega)
    have h2 : 0 ≤ L ^ n := by positivity
    have h3 : K.P ^ (p.M + 3) * L ^ n ≤ 2 * K.P ^ (p.M + 3) * L ^ n := by
      have : 0 ≤ K.P ^ (p.M + 3) * L ^ n := by positivity
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right h1 h2).trans h3
  obtain ⟨hOmS, hOmR⟩ := time_rates_force_good_brace_aux_Om hS.wf hBT' p.M hMbig hP1 hL1
  have hOmrows : ∀ n ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ k ≤ p.M + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s' ↦ B.Om s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (A n) := fun n hn s hs k hk ↦ by rw [hAdef]; exact hOmR n hn s hs k hk
  have hRT := fun i ↦ hREM hab B.Th hS.wf.smoothTh j' A hA0 hThrows i (p.gammaStar * p.ell) hr0 h2r
  have hRO := fun i ↦ hREM hab B.Om hOmS j' A hA0 hOmrows i (p.gammaStar * p.ell) hr0 h2r
  have hslotT := time_rates_force_good_brace_aux_slot hab
    (fun i s x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i)
    (fun i s x ↦ pd i (fun y ↦ B.Th s y - Analysis.taylorTrunc p.M (B.Th s) y) x)
    (p.gammaStar * p.ell) hr0 j' (p.m0 - j') p.M hmM
    (fun n ↦ Cu * Real.log p.N ^ Cu * L ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) (fun n ↦ CT * A n)
    (fun n ↦ by positivity) (fun n ↦ mul_nonneg hCT0 (hA0 n)) p.N hN1 hrΛ
    (fun i ↦ (hU i).1) (fun i ↦ (hRT i).1) (fun i ↦ (hU i).2.1)
    (fun i n hn s hs ↦ (hU i).2.2 n (by omega) (p.m0 - j') (Nat.sub_le _ _) s hs)
    (fun i n hn s hs v hv y hy ↦ by
      have h := ((hRT i).2 n hn s hs).2 v hv y hy
      calc _ ≤ _ := h
        _ = _ := by ring)
  have hslotO := time_rates_force_good_brace_aux_slot hab
    (fun i s x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x i)
    (fun i s x ↦ pd i (fun y ↦ B.Om s y - Analysis.taylorTrunc p.M (B.Om s) y) x)
    (p.gammaStar * p.ell) hr0 j' (p.m0 - j') p.M hmM
    (fun n ↦ Cu * Real.log p.N ^ Cu * L ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) (fun n ↦ CT * A n)
    (fun n ↦ by positivity) (fun n ↦ mul_nonneg hCT0 (hA0 n)) p.N hN1 hrΛ
    (fun i ↦ (hU i).1) (fun i ↦ (hRO i).1) (fun i ↦ (hU i).2.1)
    (fun i n hn s hs ↦ (hU i).2.2 n (by omega) (p.m0 - j') (Nat.sub_le _ _) s hs)
    (fun i n hn s hs v hv y hy ↦ by
      have h := ((hRO i).2 n hn s hs).2 v hv y hy
      calc _ ≤ _ := h
        _ = _ := by ring)
  obtain ⟨-, -, hθb⟩ := hslotT
  obtain ⟨hOs, hOsupp, hωb⟩ := hslotO
  have hθ := hθb j' le_rfl t ht
  have hω := hωb j' le_rfl t ht
  have hfin := time_rates_force_good_brace_aux_final (Cg := Cg) (m := p.m0 - j') (j' := j')
      (m0 := p.m0) (Mβ := p.M)
    hN1 hlog hL1 hgL hγ1 hγg hP1 hG.P hrdef (Nat.sub_add_cancel hj'm) hCu1 hCT0
    (by rw [hm0p, hMp, hpβ]; exact hexpo)
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = K₀ * Real.log p.N ^ e₀ * L ^ j' * p.N ^ (-3 : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hBX : 2 ^ (p.m0 - j') * ((2 * (p.gammaStar * p.ell)) ^ p.M * p.N ^ (p.m0 - j')) *
      (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Real.log p.N ^ Cu * L ^ n * p.N ^
          (p.β + ↑(p.m0 - j') + ↑n) * (CT * A (j' - n)))) ≤ X := by
    rw [hX, hK₀, he₀, ← hm0p, ← hMp]
    refine le_trans (le_of_eq ?_) hfin
    simp only [hAdef]
  have hθX : Analysis.cnorm (p.m0 - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
      (fun y ↦ B.Th s y - B.PMTh p.M s y) x) (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal X :=
    hθ.trans (ENNReal.ofReal_le_ofReal hBX)
  have hFω : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
      (fun y ↦ B.Om s y - B.PMOm p.M s y) x) (Icc B.tIn B.τ) t) :=
    timeRows_mul_fun_aux_xsmooth hab _ hOs j' t ht
  have hωX : velCnorm (p.m0 - j') (biotSavart (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s) (fun y ↦
        B.Om s y - B.PMOm p.M s y) x)
      (Icc B.tIn B.τ) t)) ≤ ENNReal.ofReal (2 * (2 * (2 * (p.gammaStar * p.ell)) * X)) :=
    velCnorm_biotSavart_le _ hFω _ (by positivity) (hOsupp t ht j') _ X hX0
      (hω.trans (ENNReal.ofReal_le_ofReal hBX))
  have h5X : X + 2 * (2 * (2 * (p.gammaStar * p.ell)) * X) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by
    have h1 : 2 * (2 * (2 * (p.gammaStar * p.ell)) * X) ≤ 4 * X := by nlinarith only [h2r, hX0, hr0]
    have h2 := hN₄ p.N hpN4
    have h3 : 80 * X ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) := by
      rw [hX]
      have h4 : p.N ^ (11 / 4 : ℝ) * p.N ^ (-3 : ℝ) = p.N ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h5 : 0 ≤ L ^ j' * p.N ^ (-3 : ℝ) := by positivity
      calc 80 * (K₀ * Real.log p.N ^ e₀ * L ^ j' * p.N ^ (-3 : ℝ))
          = (80 * K₀ * Real.log p.N ^ e₀) * (L ^ j' * p.N ^ (-3 : ℝ)) := by ring
        _ ≤ p.N ^ (11 / 4 : ℝ) * (L ^ j' * p.N ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right h2 h5
        _ = L ^ j' * (p.N ^ (11 / 4 : ℝ) * p.N ^ (-3 : ℝ)) := by ring
        _ = L ^ j' * p.N ^ (-(1 / 4 : ℝ)) := by rw [h4]
    linarith only [h1, h3, hX0]
  calc _ ≤ ENNReal.ofReal X +
        ENNReal.ofReal (2 * (2 * (2 * (p.gammaStar * p.ell)) * X)) := add_le_add hθX hωX
    _ = ENNReal.ofReal (X + 2 * (2 * (2 * (p.gammaStar * p.ell)) * X)) :=
      (ENNReal.ofReal_add hX0 (by positivity)).symm
    _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := ENNReal.ofReal_le_ofReal h5X

end Layer
end BoussinesqBlowup
