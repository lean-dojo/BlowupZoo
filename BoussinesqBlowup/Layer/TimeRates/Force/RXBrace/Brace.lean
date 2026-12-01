/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Layer.TimeRates.Force.Corrector
import CAS.CEGA

/-!
# Time rates of the brace term

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_brace_aux_mix`: A mixed convolution bound: if `c i ≤ Kc L'^i λ^i` with `L'
  ≤ L A₁` and `0 ≤ ρ ≤ L A₂`, all of `L, A₁, A₂, λ` at least one, then `Σ_i c i ρ^(n-i) ≤ (n + 1) Kc
  (L A₁ A₂ λ)^n`.
* `time_rates_force_good_brace_aux_mix2`: A convolution bound in powers of `N`: if `0 ≤ T ≤ L
  N^(1-2β) A₃` and `W ≤ A₃ N^(2β)` with `β ≤ 1/2`, then `Σ_a T^a Z (L W)^(j'-a) ≤ (j' + 1) Z (L
  A₃²)^j' N^j'`.
* `time_rates_force_good_brace_aux_uMarith`: Arithmetic for the realized velocity expansion in the
  brace term: with the gauge-type factor `Φ = Lg^D`, the bound `Crp0 QL1 (N QL1 (g2 + 1))^k S` on
  the realized velocity expansion is at most a constant times `Lg^(DE + Cωs) L^j' N^(β+k+j')`.
* `time_rates_force_good_brace_aux_slot`: Time rows of a two-slot product `U₀ T₀ + U₁ T₁`, the
  advection of a Taylor remainder.
* `time_rates_force_good_brace_aux_final`: Final arithmetic for the brace term: when `m + j' = m₀`,
  `r = γ N^(-2β)` and `β + 2m₀ - 2βMβ ≤ -3`, the bound of `time_rates_force_good_brace_aux_slot`
  with the velocity rows `Cu Lg^Cu L^n N^(β+m+n)` and the remainder rows `CT · 2P^(Mβ+3) L^(j'-n)`
  is at most a constant times `Lg^(Cu + |Cg|(2Mβ+3)) L^j' N^(-3)`.
* `time_rates_force_good_brace_aux_rem`: Time rows of the gradient of a Taylor remainder.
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

/-- Arithmetic for the realized velocity expansion in the brace term: with the gauge-type factor
`Φ = Lg^D`, the bound `Crp0 QL1 (N QL1 (g2 + 1))^k S` on the realized velocity expansion is at most
a constant times `Lg^(DE + Cωs) L^j' N^(β+k+j')`. -/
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

end Layer
end BoussinesqBlowup
