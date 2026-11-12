/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Framework.Brackets
import AffineCore.Framework.Numerics.Exponents
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Exponent bookkeeping for the cascade

Powers of the scales of a layer against powers of its frequency `N`, from `Π ≤ N^(5/Q)` with
`Q ≥ 201`: `log Π ≤ (5/201) log N`, the level gain `δ ≤ N^(-3/4) ≤ 1/2`, and the bounds on the ramp,
row, remainder and mean terms that put each part of the layer force below `N^(-31/20)` and the
assembled force below `N^(-1/2)` (`assembly_le`). The orders satisfy `120 k ≤ Q`, the admissible
range of `k_m`.
-/

public section

noncomputable section

open Real

namespace AffineCore.CascadeClasses

open AffineCore.CascadeClasses

namespace Scales

/-- `log Π ≤ (5/201) log N`. -/
private theorem log_piL_le (S : Scales) : Real.log S.piL ≤ (5 : ℝ) / 201 * Real.log S.N := by
  have := Numerics.mul_log_le_of_le_rpow_div (k := 1) (m := 201) (c := 5) S.one_le_piL
    S.one_lt_N.le S.Q_pos (by norm_num) (by norm_num) zero_le_one S.piL_le_N_rpow
    (by linarith [S.Q_ge])
  linarith

/-- For `120 k ≤ Q`, `24 k log Π ≤ log N`. -/
private theorem level_log_piL_le (S : Scales) (k : ℕ) (hk : (k : ℝ) * 120 ≤ S.Q) :
    24 * ((k : ℝ) * Real.log S.piL) ≤ Real.log S.N :=
  Numerics.mul_log_le_log_div_of_level S.one_le_piL S.one_lt_N.le S.Q_pos (Nat.cast_nonneg k)
    S.piL_le_N_rpow hk

/-- `δ ≤ N^(-3/4)`. -/
private theorem delta_le_N_rpow (S : Scales) : S.delta ≤ S.N ^ (-(3 : ℝ) / 4) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have h201 := S.log_piL_le
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
  linarith

/-- `N > 3`. -/
private theorem three_lt_N (S : Scales) : 3 < S.N := by
  by_contra h
  have hN := S.N_pos
  have hl := S.ell_pos
  have hℓ : S.ell ≤ 2 / 3 := by
    have h1 : S.ell * S.N ≤ S.N - 1 := by linarith [S.ell_N]
    have h2 : S.ell ≤ (S.N - 1) / S.N := by rw [le_div_iff₀ hN]; exact h1
    have h3 : (S.N - 1) / S.N ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hN (by norm_num : (0 : ℝ) < 3)]; linarith
    exact h2.trans h3
  have hinv : (3 : ℝ) / 2 ≤ S.ell⁻¹ := by
    have := inv_anti₀ hl hℓ
    norm_num at this ⊢
    exact this
  have hQ : (5 : ℝ) / S.Q ≤ 5 / 201 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) S.Q_ge
  have h32 : (3 : ℝ) / 2 ≤ S.N ^ ((5 : ℝ) / 201) :=
    hinv.trans ((S.ellInv_le_piL.trans S.piL_le_N_rpow).trans
      (Real.rpow_le_rpow_of_exponent_le S.one_lt_N.le hQ))
  have hpow : ((3 : ℝ) / 2) ^ 40 ≤ (S.N ^ ((5 : ℝ) / 201)) ^ 40 :=
    pow_le_pow_left₀ (by norm_num) h32 40
  have hexp : (S.N ^ ((5 : ℝ) / 201)) ^ 40 = S.N ^ ((200 : ℝ) / 201) := by cas
  have hle : S.N ^ ((200 : ℝ) / 201) ≤ S.N := by
    have := Real.rpow_le_rpow_of_exponent_le S.one_lt_N.le (by norm_num : (200 : ℝ) / 201 ≤ 1)
    rwa [Real.rpow_one] at this
  linarith

/-- `N^(3/4) ≥ 2`. -/
private theorem two_le_N_rpow_three_quarters (S : Scales) : 2 ≤ S.N ^ ((3 : ℝ) / 4) := by
  have hN := S.N_pos
  have h3 := S.three_lt_N
  rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)]
  have h4 : (S.N ^ ((3 : ℝ) / 4)) ^ 4 = S.N ^ 3 := by cas
  rw [h4]
  have : (3 : ℝ) ^ 3 ≤ S.N ^ 3 := pow_le_pow_left₀ (by norm_num) h3.le 3
  nlinarith

/-- `δ ≤ 1/2`. -/
theorem delta_le_half (S : Scales) : S.delta ≤ 1 / 2 := by
  refine S.delta_le_N_rpow.trans ?_
  have hN0 := S.N_pos
  have : S.N ^ (-(3 : ℝ) / 4) = (S.N ^ ((3 : ℝ) / 4))⁻¹ := by cas
  rw [this, one_div]
  exact inv_anti₀ (by norm_num) S.two_le_N_rpow_three_quarters

/-- `δ^(4k + 17) N^(7/10) ≤ 1`. -/
theorem delta_pow_tail_le (S : Scales) (k : ℕ) :
    S.delta ^ (4 * k + 17) * S.N ^ ((7 : ℝ) / 10) ≤ 1 := by
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos
  have h1 := Real.log_pos S.one_lt_N
  have hd := Real.log_le_log hδ S.delta_le_N_rpow
  rw [Real.log_rpow hN] at hd
  apply Numerics.le_one_of_log_nonpos (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul]
  nlinarith

/-- Ramp bound for the temperature: `Π^(3k+1) N^(k - k_m - 6) ≤ N^(-29/5)` for `k ≤ k_m` and
`120 k_m ≤ Q`. -/
theorem ramp_theta_le (S : Scales) (k km : ℕ) (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q) :
    S.piL ^ (3 * k + 1) * S.N ^ ((k : ℝ) - km - 6) ≤ S.N ^ (-(29 : ℝ) / 5) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have hkr : (k : ℝ) ≤ km := Nat.cast_le.2 hk
  have h24 := S.level_log_piL_le k (le_trans (mul_le_mul_of_nonneg_right hkr (by norm_num)) hkm)
  have h201 := S.log_piL_le
  have hkN : (k : ℝ) * Real.log S.N ≤ km * Real.log S.N := mul_le_mul_of_nonneg_right hkr h1.le
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- Ramp bound for the vorticity: `Π^(3k+1) N^(k - k_m - 5) ≤ N^(-24/5)`. -/
theorem ramp_omega_le (S : Scales) (k km : ℕ) (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q) :
    S.piL ^ (3 * k + 1) * S.N ^ ((k : ℝ) - km - 5) ≤ S.N ^ (-(24 : ℝ) / 5) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have hkr : (k : ℝ) ≤ km := Nat.cast_le.2 hk
  have h24 := S.level_log_piL_le k (le_trans (mul_le_mul_of_nonneg_right hkr (by norm_num)) hkm)
  have h201 := S.log_piL_le
  have hkN : (k : ℝ) * Real.log S.N ≤ km * Real.log S.N := mul_le_mul_of_nonneg_right hkr h1.le
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- Row bound for the vorticity: `Π^(3k+3) N^(-7/4) ≤ N^(-31/20)` for `120 k ≤ Q`. -/
theorem row_omega_le (S : Scales) (k : ℕ) (hk : (k : ℝ) * 120 ≤ S.Q) :
    S.piL ^ (3 * k + 3) * S.N ^ (-(7 : ℝ) / 4) ≤ S.N ^ (-(31 : ℝ) / 20) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have h24 := S.level_log_piL_le k hk
  have h201 := S.log_piL_le
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- `Π^(2k+18) N^(-27/8) ≤ Π^(3k+3) N^(-7/4)`. -/
theorem raw_omega_le (S : Scales) (k : ℕ) :
    S.piL ^ (2 * k + 18) * S.N ^ (-(27 : ℝ) / 8) ≤ S.piL ^ (3 * k + 3) * S.N ^ (-(7 : ℝ) / 4) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have h2 := Real.log_nonneg S.one_le_piL
  have h201 := S.log_piL_le
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul]
  nlinarith

/-- Remainder bound: `(N Π²)^k N N^(-7/8) δ^(2 k_m + 9) ≤ N^(-6)`. -/
theorem remainder_le (S : Scales) (k km : ℕ) (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q) :
    (S.N * S.piL ^ 2) ^ k * S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9)
      ≤ S.N ^ (-(6 : ℝ)) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have h1 := Real.log_pos S.one_lt_N
  have h2 := Real.log_nonneg S.one_le_piL
  have hkr : (k : ℝ) ≤ km := Nat.cast_le.2 hk
  have h24 := S.level_log_piL_le km hkm
  have h201 := S.log_piL_le
  have hkN : (k : ℝ) * Real.log S.N ≤ km * Real.log S.N := mul_le_mul_of_nonneg_right hkr h1.le
  have hkP : (k : ℝ) * Real.log S.piL ≤ km * Real.log S.piL := mul_le_mul_of_nonneg_right hkr h2
  have hkmN : 0 ≤ (km : ℝ) * Real.log S.N := mul_nonneg (Nat.cast_nonneg km) h1.le
  unfold Scales.delta
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, mul_pow,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
  linarith

/-- Mean vorticity bracket: `Y*² Π ℓ^(-2) σ^(-2) ≤ Ybr² Π³ N^(-7/4)`. -/
theorem mean_omega_bracket (S : Scales) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) :
    S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2
      ≤ Ybr ^ 2 * S.piL ^ 3 * S.N ^ (-(7 : ℝ) / 4) := by
  obtain ⟨_, _, h3, h4, _⟩ := S.log_facts
  have hY' := S.log_Ystar_le hYbr hY
  have hN := S.N_pos; have hP := S.piL_pos; have hl := S.ell_pos; have hs := S.sigma_pos
  have hYs := S.Ystar_pos; have hb : 0 < Ybr := by linarith
  apply Numerics.le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

/-- `N^a ≤ N^b` for `a ≤ b`. -/
private theorem N_rpow_le_of_le (S : Scales) {a b : ℝ} (h : a ≤ b) : S.N ^ a ≤ S.N ^ b :=
  Real.rpow_le_rpow_of_exponent_le S.one_lt_N.le h

/-- `N^(7/10) N^(-31/20) ≤ N^(-1/2)`. -/
theorem assembly_le (S : Scales) :
    S.N ^ ((7 : ℝ) / 10) * S.N ^ (-(31 : ℝ) / 20) ≤ S.N ^ (-(1 : ℝ) / 2) := by
  rw [← Real.rpow_add S.N_pos]
  exact S.N_rpow_le_of_le (by norm_num)

/-- `N^(-29/5)`, `N^(-24/5)` and `N^(-53/10)` are all at most `N^(-31/20)`. -/
theorem pieces_le (S : Scales) :
    S.N ^ (-(29 : ℝ) / 5) ≤ S.N ^ (-(31 : ℝ) / 20) ∧ S.N ^ (-(24 : ℝ) / 5) ≤ S.N ^ (-(31 : ℝ) / 20)
      ∧ S.N ^ (-(53 : ℝ) / 10) ≤ S.N ^ (-(31 : ℝ) / 20) :=
  ⟨S.N_rpow_le_of_le (by norm_num), S.N_rpow_le_of_le (by norm_num),
    S.N_rpow_le_of_le (by norm_num)⟩

end Scales

end AffineCore.CascadeClasses
