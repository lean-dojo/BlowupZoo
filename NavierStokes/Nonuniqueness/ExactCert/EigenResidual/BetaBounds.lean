/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.BetaCoefficients
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorBounds
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBounds

/-!
# The sizes of the `β` coefficients of the stored odd layout

## Motivation

The first stage of a factor row adds products of data words and `β` coefficients in slots of
fixed width. The slots do not overflow if every coefficient, without its bias, is at most a
known number. How large are the ten coefficients of the stored odd layout?

## The idea

Each coefficient minus the bias `betaBiasE M` is `2^62` times a combination of stored modes
(`betaCoefSinE_sub` to `betaCoefQO_sub`), and a stored mode is at most `2` in absolute value.
A mode, its derivative and its second derivative at the frequency `k ≤ 2M + 2` give at most
`2`, `2k` and `2k²`. A quotient is a sum of at most `M + 2` doubled modes with signs, so it is
at most `4 (M + 2)`. All of these are at most `2 (2M + 3)²`, so every coefficient minus the
bias is at most `(2M + 3)² 2^63` in absolute value: the bias itself.

## Main results

All for every mesh `N`, every literal, every node `j` and every `m ≤ M`; the four coefficients
with sums ask for `M < 2^14` (scope: all).

* `natAbs_betaCoefSinE_sub_le`, `natAbs_betaCoefDCosE_sub_le`, `natAbs_betaCoefDDSinE_sub_le`,
  `natAbs_betaCoefQE_sub_le`, `natAbs_betaCoefDE_sub_le`: the coefficients of the later
  columns.
* `natAbs_betaCoefCosO_sub_le`, `natAbs_betaCoefDSinNegO_sub_le`,
  `natAbs_betaCoefDDCosNegO_sub_le`, `natAbs_betaCoefQO_sub_le`, `natAbs_betaCoefDCO_sub_le`:
  the coefficients of column 0.

## Relations

These are the twins of `NavierStokes.SpectralProfile.natAbs_betaCoefSin_sub_le` to
`natAbs_betaCoefQ_sub_le` (`Profile/ResidualFactorBounds.lean`), with the bias of the odd
layout. `natAbs_le_of_abs_le` and `abs_betaModesOf_le` are level 8's. The closed forms of the
quotients are `PDE.Analysis.sum_range_trigQuotientWeight_even`,
`TrigPoly2.divCosModes_even`, `divCosModes_odd` and `divSinOfCosModes_odd` (the last three
staged), and the bound of a sum of bounded terms is the staged `abs_sum_range_le_mul`. The
error bound of a factor row (`FactorSpec.abs_approx_sub_factorRow_le` in
`EigenResidual.Program`) takes bounds of this form.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile

variable {N M lit : ℕ}

/-- A coefficient that decodes to `2^62 v` with `|v| ≤ 2K` and `K ≤ (2M+3)²` is within
`(2M+3)² 2^63` of its bias. -/
private theorem natAbs_sub_le_of_decode {c b K : ℕ} {v : ℝ} (hdec : (c : ℝ) - b = 2 ^ 62 * v)
    (hv : |v| ≤ 2 * K) (hK : K ≤ (2 * M + 3) ^ 2) :
    ((c : ℤ) - b).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [hdec, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  have hK' : (K : ℝ) ≤ (2 * (M : ℝ) + 3) ^ 2 := by exact_mod_cast hK
  linarith

/-- Twice a stored mode is at most `4` in absolute value. -/
private theorem abs_two_mul_mode_le (j : ℕ) (i : Fin 2) (k : ℕ) :
    |2 * betaModesOf N lit j i k| ≤ 4 := by
  rw [abs_mul, abs_two]
  linarith [abs_betaModesOf_le N lit j i k]

/-- Twice a stored mode with a sign is at most `4` in absolute value. -/
private theorem abs_two_mul_sign_mul_mode_le (j : ℕ) (i : Fin 2) (e k : ℕ) :
    |2 * (-1) ^ e * betaModesOf N lit j i k| ≤ 4 := by
  rw [abs_mul, abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  linarith [abs_betaModesOf_le N lit j i k]

/-! ### The columns `l ≥ 1`, the swirl and the pressure -/

/-- The sine coefficient of the later columns is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefSinE_sub_le (m j : ℕ) :
    ((betaCoefSinE N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 :=
  natAbs_sub_le_of_decode (K := 1) (betaCoefSinE_sub m j)
    (by rw [Nat.cast_one, mul_one]; exact abs_betaModesOf_le N lit j 1 (2 * m + 2))
    (Nat.one_le_pow _ _ (by omega))

/-- For `m ≤ M`, the coefficient of the derivative of the sine mode of the later columns is
within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDCosE_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDCosE N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * m + 2) (betaCoefDCosE_sub hm j) ?_ (by nlinarith)
  rw [derivModes_one, abs_mul, abs_of_nonneg (by positivity)]
  have h := abs_betaModesOf_le N lit j 0 (2 * m + 2)
  have h0 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by positivity
  nlinarith

/-- For `m ≤ M`, the coefficient of the second derivative of the sine mode of the later
columns is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDDSinE_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDDSinE N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := (2 * m + 2) ^ 2) (betaCoefDDSinE_sub hm j) ?_
    (Nat.pow_le_pow_left (by omega) 2)
  rw [derivModes_one, derivModes_zero, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ))]
  have h := abs_betaModesOf_le N lit j 1 (2 * m + 2)
  have h0 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by positivity
  push_cast at h0 ⊢
  nlinarith [mul_nonneg h0 h0]

/-- For `M < 2^14` and `m ≤ M`, the coefficient of the quotient by `sin β` of the sine mode of
the later columns is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefQE_sub_le (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefQE N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * m + 2) (betaCoefQE_sub hM hm j) ?_ (by nlinarith)
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, sum_range_trigQuotientWeight_even]
  refine (abs_sum_range_le_mul (m + 1) fun s ↦ abs_two_mul_mode_le j 0 (2 * s + 1)).trans ?_
  push_cast
  linarith

/-- For `M < 2^14` and `m ≤ M`, the coefficient of the quotient by `cos β` of the sine mode of
the later columns is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDE_sub_le (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDE N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * m + 2) (betaCoefDE_sub hM hm j) ?_ (by nlinarith)
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, divCosModes_even]
  refine (abs_sum_range_le_mul (m + 1) fun s ↦
    abs_two_mul_sign_mul_mode_le j 1 (m + 1 - 1 - s) (2 * s + 1)).trans ?_
  push_cast
  linarith

/-! ### Column 0 -/

/-- The cosine coefficient of column 0 is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefCosO_sub_le (m j : ℕ) :
    ((betaCoefCosO N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 :=
  natAbs_sub_le_of_decode (K := 1) (betaCoefCosO_sub m j)
    (by rw [Nat.cast_one, mul_one]; exact abs_betaModesOf_le N lit j 0 (2 * m + 1))
    (Nat.one_le_pow _ _ (by omega))

/-- For `m ≤ M`, the coefficient of the derivative of the cosine mode of column 0 is within
`(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDSinNegO_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDSinNegO N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * m + 1) (betaCoefDSinNegO_sub hm j) ?_ (by nlinarith)
  rw [derivModes_zero, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have h := abs_betaModesOf_le N lit j 1 (2 * m + 1)
  have h0 : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- For `m ≤ M`, the coefficient of the second derivative of the cosine mode of column 0 is
within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDDCosNegO_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDDCosNegO N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := (2 * m + 1) ^ 2) (betaCoefDDCosNegO_sub hm j) ?_
    (Nat.pow_le_pow_left (by omega) 2)
  rw [derivModes_zero, derivModes_one, abs_mul, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ))]
  have h := abs_betaModesOf_le N lit j 0 (2 * m + 1)
  have h0 : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by positivity
  push_cast at h0 ⊢
  nlinarith [mul_nonneg h0 h0]

/-- For `M < 2^14` and `m ≤ M`, the coefficient of the origin quotient of column 0 is within
`(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefQO_sub_le (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefQO N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * M + 4) (betaCoefQO_sub hM hm j) ?_ (by nlinarith)
  rw [divSinOfCosModes_odd]
  refine (abs_sum_range_le_mul (c := 4) (M + 1 + 1) fun s ↦ ?_).trans ?_
  · split_ifs
    · exact abs_two_mul_mode_le j 1 (2 * s)
    · rw [abs_zero]
      norm_num
  · push_cast
    linarith

/-- For `M < 2^14` and `m ≤ M`, the coefficient of the quotient by `cos β` of the cosine mode
of column 0 is within `(2M+3)² 2^63` of the bias. -/
theorem natAbs_betaCoefDCO_sub_le (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDCO N M lit j m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  refine natAbs_sub_le_of_decode (K := 2 * m + 1) (betaCoefDCO_sub hM hm j) ?_ (by nlinarith)
  rw [divCosModes_odd]
  have h0 : |(-1 : ℝ) ^ m * betaModesOf N lit j 0 0| ≤ 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_betaModesOf_le N lit j 0 0
  have hs := abs_sum_range_le_mul m fun s ↦
    abs_two_mul_sign_mul_mode_le (N := N) (lit := lit) j 0 (m - 1 - s) (2 * s + 2)
  refine (abs_add_le _ _).trans ?_
  push_cast
  linarith

end NavierStokes.Nonuniqueness.Exact.EigenResidual
