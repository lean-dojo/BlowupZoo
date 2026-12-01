/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Framework.Operators
import AffineCore.Framework.Numerics.Exponents

/-!
# Bracket bounds of a layer

Inequalities between the scales of a layer, used for the `T`, `U` and `Z` leaf terms of the cascade:
each `bracket_...` bound puts a product of powers of `Π`, `ℓ⁻¹`, `N`, `σ`, `δ` and `Y*` below
`N^(-1/8)` or `N^(-1/4)`, or below `Ybr` times a power of `Π`. They follow from `Π ≤ N^(5/Q)` with
`Q ≥ 201`, `σ ≤ Π`, `ℓ⁻¹ ≤ Π` and `Y* ≤ Ybr N^(-7/8)`, taken in logarithms (`log_facts`).
-/

public section

noncomputable section

open Real

namespace AffineCore.CascadeClasses

open AffineCore.CascadeClasses

namespace Scales

/-- Logarithms of the scales: `log N > 0`, `log Π ≥ 0`, `-log ℓ ≤ log Π`, `0 ≤ log σ ≤ log Π`. -/
theorem log_facts (S : Scales) :
    0 < Real.log S.N ∧ 0 ≤ Real.log S.piL ∧ -Real.log S.ell ≤ Real.log S.piL ∧
      0 ≤ Real.log S.sigma ∧ Real.log S.sigma ≤ Real.log S.piL :=
  ⟨Real.log_pos S.one_lt_N, Real.log_nonneg S.one_le_piL,
    Numerics.neg_log_le_log_of_inv_le S.ell_pos S.ellInv_le_piL, Real.log_nonneg S.one_le_sigma,
    Real.log_le_log S.sigma_pos S.sigma_le_piL⟩

/-- `log Y* ≤ log Ybr - 7/8 log N` from `Y* ≤ Ybr N^(-7/8)`. -/
theorem log_Ystar_le (S : Scales) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) :
    Real.log S.Ystar ≤ Real.log Ybr + -(7 : ℝ) / 8 * Real.log S.N := by
  have hN := S.N_pos
  have h := Real.log_le_log S.Ystar_pos hY
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h
  exact h

/-- `Π² (Π² ℓ⁻¹) / (N σ δ) ≤ N^(-1/8)`. -/
theorem bracket_T1 (S : Scales) :
    S.piL ^ 2 * (S.piL ^ 2 * S.ell⁻¹) * (S.N * S.sigma * S.delta)⁻¹ ≤ S.N ^ (-(1 : ℝ) / 8) := by
  obtain ⟨_, _, h3, h4, _⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos; have hs := S.sigma_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `Y* Π² / (ℓ σ δ) ≤ Ybr Π^(-2)`. -/
theorem bracket_T2 (S : Scales) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) :
    S.Ystar * S.piL ^ 2 * (S.ell * S.sigma * S.delta)⁻¹ ≤ Ybr * (S.piL ^ 2)⁻¹ := by
  obtain ⟨_, _, h3, h4, _⟩ := S.log_facts
  have hY' := S.log_Ystar_le hYbr hY
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos; have hs := S.sigma_pos
  have hYs := S.Ystar_pos; have hb : 0 < Ybr := by linarith
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `Y* Π² ℓ^(-2) / (N σ δ²) ≤ Ybr Π^(-6) N^(-1/8)`. -/
theorem bracket_T3 (S : Scales) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) :
    S.Ystar * S.piL ^ 2 * S.ell⁻¹ ^ 2 * (S.N * S.sigma * S.delta ^ 2)⁻¹ ≤
      Ybr * (S.piL ^ 6)⁻¹ * S.N ^ (-(1 : ℝ) / 8) := by
  obtain ⟨_, _, h3, h4, _⟩ := S.log_facts
  have hY' := S.log_Ystar_le hYbr hY
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos; have hs := S.sigma_pos
  have hYs := S.Ystar_pos; have hb : 0 < Ybr := by linarith
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_rpow,
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul, Nat.cast_ofNat]
  norm_num
  linarith

/-- `Π (Π ℓ⁻¹) N⁻¹ δ⁻¹ Π² ≤ N^(-1/8)`. -/
theorem bracket_U1 (S : Scales) :
    S.piL * (S.piL * S.ell⁻¹) * S.N⁻¹ * S.delta⁻¹ * S.piL ^ 2 ≤ S.N ^ (-(1 : ℝ) / 8) := by
  obtain ⟨_, _, h3, _, _⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `Π² ℓ^(-2) N^(-2) δ^(-2) Π² ≤ Π^(-4) N^(-1/4)`. -/
theorem bracket_U2 (S : Scales) :
    S.piL ^ 2 * S.ell⁻¹ ^ 2 * (S.N ^ 2)⁻¹ * (S.delta ^ 2)⁻¹ * S.piL ^ 2 ≤
      (S.piL ^ 4)⁻¹ * S.N ^ (-(1 : ℝ) / 4) := by
  obtain ⟨_, _, h3, _, _⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_rpow,
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul, Nat.cast_ofNat]
  norm_num
  linarith

/-- `σ Π³ ℓ⁻¹ / (N δ) ≤ N^(-1/8)`. -/
theorem bracket_U3 (S : Scales) :
    S.sigma * S.piL ^ 3 * S.ell⁻¹ * (S.N * S.delta)⁻¹ ≤ S.N ^ (-(1 : ℝ) / 8) := by
  obtain ⟨_, _, h3, _, h5⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos; have hs := S.sigma_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `Π ℓ⁻¹ / (N δ) ≤ Π^(-3) N^(-1/8)`. -/
theorem bracket_Z1 (S : Scales) :
    S.piL * S.ell⁻¹ * (S.N * S.delta)⁻¹ ≤ (S.piL ^ 3)⁻¹ * S.N ^ (-(1 : ℝ) / 8) := by
  obtain ⟨_, _, h3, _, _⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `Π ℓ^(-2) N^(-2) δ^(-2) ≤ Π^(-7) N^(-1/4)`. -/
theorem bracket_Z2 (S : Scales) :
    S.piL * S.ell⁻¹ ^ 2 * (S.N ^ 2)⁻¹ * (S.delta ^ 2)⁻¹ ≤ (S.piL ^ 7)⁻¹ * S.N ^ (-(1 : ℝ) / 4) := by
  obtain ⟨_, _, h3, _, _⟩ := S.log_facts
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_rpow,
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul, Nat.cast_ofNat]
  norm_num
  linarith

end Scales

end AffineCore.CascadeClasses
