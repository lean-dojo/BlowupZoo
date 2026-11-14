/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Pieces.Fields.Packets

public import BoussinesqBlowup.Layer.TimeRates.Force.Ends.Insertion

/-!
# Time rates of the end terms of the layer force

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_ends_aux_arithH_of_exp`: The arithmetic of the high-frequency force end: for a
  seed bound `es ≤ c N^(-1+b) N^(-d)` and a loss `N^(-e)` whose exponents add up to at most `-3`,
  the weighted sum is at most a constant times `N^(-3)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The arithmetic of the high-frequency force end: for a seed bound `es ≤ c N^(-1+b) N^(-d)` and a
loss `N^(-e)` whose exponents add up to at most `-3`, the weighted sum is at most a constant times
`N^(-3)`. -/
theorem time_rates_force_ends_aux_arithH_of_exp (N L S b es A₀ Cr LF MX γ P c d e : ℝ) (j' k m0 : ℕ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hb80 : b ≤ 1 / 80) (hes : 0 ≤ es)
    (hA₀ : 0 ≤ A₀) (hCr : 0 ≤ Cr)
    (hLF : 0 ≤ LF) (hMX : 0 ≤ MX) (hγ : 0 ≤ γ) (hjk : j' + k = m0) (hS1 : (LF + 1) * (MX + 1) ≤ S)
    (hS2 : 2 * (LF + 1) * γ * (MX + 1) ≤ S)
    (hS3 : P ^ 2 ≤ L) (L' : ℝ) (hL'L : L ≤ L') (hL'S : L' ≤ S * L) (hc : 0 ≤ c)
    (hexpo : (m0 : ℝ) + (-1 + b) + -d + -e ≤ -3) (hesb : es ≤ c * N ^ (-1 + b) * N ^ (-d)) :
    Cr * (LF + 1) * (N * (LF + 1) * (MX + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
          (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e)) ≤
      (c * Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * S ^ (k + 2 * j') * L ^ j' * N ^ (-(3 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hL'0 : 0 ≤ L' := hL0.trans hL'L
  have hterm : ∀ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
        (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e)) ≤
        A₀ * es * N ^ (-e) * (S ^ (2 * j') * L ^ j' * N ^ (j' : ℝ)) := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : (LF + 1) * γ * (MX + 1) * (L + P ^ 2) ≤ S * L := by
      calc (LF + 1) * γ * (MX + 1) * (L + P ^ 2) ≤ (LF + 1) * γ * (MX + 1) * (2 * L) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * (LF + 1) * γ * (MX + 1)) * L := by ring
        _ ≤ S * L := mul_le_mul_of_nonneg_right hS2 hL0
    have hfa : (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a ≤
        (N ^ (1 - 2 * b)) ^ a * (S * L) ^ a := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      calc N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2) =
            N ^ (1 - 2 * b) * ((LF + 1) * γ * (MX + 1) * (L + P ^ 2)) := by ring
        _ ≤ N ^ (1 - 2 * b) * (S * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hfb : (L' * N ^ (2 * b)) ^ (j' - a) ≤ (S * L) ^ (j' - a) * (N ^ (2 * b)) ^ (j' - a) := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); exact mul_le_mul_of_nonneg_right hL'S
          (by positivity)
    have hSL : (S * L) ^ a * (S * L) ^ (j' - a) = (S * L) ^ j' := by
      rw [← pow_add, Nat.add_sub_cancel' haj]
    have hNpow : (N ^ (1 - 2 * b)) ^ a * (N ^ (2 * b)) ^ (j' - a) ≤ N ^ (j' : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have haj' : (a : ℝ) ≤ j' := by exact_mod_cast haj
      have hsub : ((j' - a : ℕ) : ℝ) = (j' : ℝ) - a := by rw [Nat.cast_sub haj]
      rw [hsub]
      nlinarith [mul_nonneg hb0 ha0, mul_nonneg hb0 (sub_nonneg.mpr haj')]
    have hSj : (S * L) ^ j' ≤ S ^ (2 * j') * L ^ j' := by
      rw [mul_pow, pow_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc S ^ j' = (S ^ 1) ^ j' := by rw [pow_one]
        _ ≤ (S ^ 2) ^ j' := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hS (by norm_num)) j'
    calc (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a * (A₀ * (L' * N ^ (2 * b)) ^
        (j' - a) * es * N ^ (-e))
        ≤ ((N ^ (1 - 2 * b)) ^ a * (S * L) ^ a) *
          (A₀ * ((S * L) ^ (j' - a) * (N ^ (2 * b)) ^ (j' - a)) * es * N ^ (-e)) := by
          gcongr
      _ = A₀ * es * N ^ (-e) * (((S * L) ^ a * (S * L) ^ (j' - a)) *
          ((N ^ (1 - 2 * b)) ^ a * (N ^ (2 * b)) ^ (j' - a))) := by ring
      _ ≤ A₀ * es * N ^ (-e) * ((S ^ (2 * j') * L ^ j') * N ^ (j' : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hSL]
          exact mul_le_mul hSj hNpow (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hk : (N * (LF + 1) * (MX + 1)) ^ k ≤ N ^ k * S ^ k := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    calc N * (LF + 1) * (MX + 1) = N * ((LF + 1) * (MX + 1)) := by ring
      _ ≤ N * S := mul_le_mul_of_nonneg_left hS1 hN0.le
  have hNall : (N : ℝ) ^ k * N ^ (j' : ℝ) * (es * N ^ (-e)) ≤ c * N ^ (-(3 : ℝ)) := by
    have e1 : (N : ℝ) ^ k * N ^ (j' : ℝ) = N ^ (m0 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; congr 1; rw [← hjk]; push_cast; ring
    rw [e1]
    calc N ^ (m0 : ℝ) * (es * N ^ (-e)) ≤
          N ^ (m0 : ℝ) * ((c * N ^ (-1 + b) * N ^ (-d)) * N ^ (-e)) := by
          gcongr
      _ = c * N ^ ((m0 : ℝ) + (-1 + b) + -d + -e) := by
          rw [Real.rpow_add hN0 ((m0 : ℝ) + (-1 + b) + -d) (-e),
            Real.rpow_add hN0 ((m0 : ℝ) + (-1 + b)) (-d), Real.rpow_add hN0 (m0 : ℝ) (-1 + b)]
          ring
      _ ≤ c * N ^ (-(3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hc
          exact Real.rpow_le_rpow_of_exponent_le hN hexpo
  calc Cr * (LF + 1) * (N * (LF + 1) * (MX + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
          (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e))
      ≤ Cr * (LF + 1) * (N ^ k * S ^ k) *
        (((j' : ℝ) + 1) * (A₀ * es * N ^ (-e) * (S ^ (2 * j') * L ^ j' * N ^ (j' : ℝ)))) := by
        have : ((j' + 1 : ℕ) : ℝ) = (j' : ℝ) + 1 := by push_cast; ring
        rw [this] at hsum
        gcongr
    _ = (Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * (S ^ k * S ^ (2 * j')) * L ^ j' *
        (N ^ k * N ^ (j' : ℝ) * (es * N ^ (-e))) := by ring
    _ ≤ (Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * (S ^ k * S ^ (2 * j')) * L ^ j' *
        (c * N ^ (-(3 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hNall (by positivity)
    _ = _ := by rw [← pow_add]; ring

end Layer
end BoussinesqBlowup
