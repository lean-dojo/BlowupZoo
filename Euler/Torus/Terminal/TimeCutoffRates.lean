/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeCutoffRates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StepNumericalBudgets
public import Euler.Torus.Schedule.Growth

/-!
# The numerical inequalities of the truncation step for time derivatives

Three inequalities between powers of a frequency `λ ≥ 2` close the truncation step: the tail of the
cutoff has to beat the growth of the approximate solution.
`TorusEuler.terminalTime_cutoff_tail_rate`: if `C ≤ λ` and `5m+5+e ≤ 3P`, then
`C (λ⁵)^(m-P) λ^(2(P+1)+e) ≤ ½ λ⁻¹`. `TorusEuler.terminalTime_cutoff_velocity_rate` gives
`C λ^(2+e) ≤ λ^(e+3)`, and `TorusEuler.terminalTime_cutoff_residual_rate` bounds the two terms of
the residual by `λ_next^(-5/2)` when `λ_next = λ^k` and `16 + 2e ≤ k`.
`Euler.Torus.Terminal.TimeVelocityCutoff` uses the first and `Euler.Torus.Terminal.TimeCutoffBounds`
the other two.

## Motivation

In the last two paragraphs of Section 2 of the auxiliary note on terminal smoothness, the Fourier
cutoff of step `j` turns bounds for the approximate solution into the bounds of Lemmas 1.2 and
1.3 for the new stage. Each time the argument ends with a comparison of powers of `λ = λ_j` and
`λ_{j+1}`: the tail of the cutoff, `Λ_j^(m - P)` with `Λ_j = λ⁵`, must beat the growth
`λ^(2(P + 1) + e)` of the approximate solution in `C^{P,1/2}`, and the result must be below
`½ λ⁻¹` or below `λ_{j+1}^(-5/2)`. Do these comparisons hold, and under which conditions on the
depth `P` and on the exponent `k` of `λ_{j+1} = λ^k`? This module proves the three inequalities
that are needed, as statements about real numbers. The module serves the auxiliary theorem on
terminal smoothness, not Theorem 1.1.

## The idea

Write every factor as a power of `λ` and add the exponents. A constant `C ≤ λ` costs one power.
For the tail, `C Λ^(m - P) λ^(2(P + 1) + e)` is at most `λ^(5m - 3P + 3 + e)`, which is at most
`λ⁻²` when `5m + 5 + e ≤ 3P`, and `λ⁻² ≤ ½ λ⁻¹` because `λ ≥ 2`. For the velocity,
`C λ^(2 + e) ≤ λ^(e + 3)`. For the residual, with `P = 6k` and `λ_{j+1} = λ^k`, the term from the
approximate residual is at most `λ^(e + 1) λ_{j+1}^(-4) ≤ λ_{j+1}^(-3)`, and the quadratic tail
term is at most `λ^(15 - 6k + 2e) ≤ λ_{j+1}^(-3)`, both when `k ≥ 16 + 2e`. The sum is at most
`2 λ_{j+1}^(-3) ≤ λ_{j+1}^(-5/2)`, because `λ_{j+1} ≥ 4`.

## Main results

* **lemma** `TorusEuler.terminalTime_cutoff_tail_rate`: for real `λ ≥ 2`, `C ≤ λ`, a real `e` and
  natural numbers `m`, `P` with `5m + 5 + e ≤ 3P`:
  `C (λ⁵)^(m - P) λ^(2(P + 1) + e) ≤ ½ λ⁻¹`.
* **lemma** `TorusEuler.terminalTime_cutoff_velocity_rate`: for `λ ≥ 2` and `C ≤ λ`:
  `C λ^(2 + e) ≤ λ^(e + 3)`.
* **lemma** `TorusEuler.terminalTime_cutoff_residual_rate`: for `λ ≥ 2`, `e ≥ 0`, `C ≤ λ`, `R ≤ λ`,
  `λ_next = λ^k` and `16 + 2e ≤ k`:
  `R λ^e λ_next^(-4) + C (λ⁵)^(2 - 6k) (λ^(2(6k + 1) + e))² ≤ λ_next^(-5/2)`.

## Relations

The proofs use only arithmetic of real powers. The first lemma is used by
`TorusEuler.TruncatedChildStage.slabTimeJet_increment_rate`
(`Euler.Torus.Terminal.TimeVelocityCutoff`) for the truncation difference. The other two are used
by `TorusEuler.TruncatedChildStage.slabTimeJet_cutoffVelocity_rate` and
`TorusEuler.slabTimeJet_cutoffResidual_rate` (`Euler.Torus.Terminal.TimeCutoffBounds`) for the
truncated velocity and its residual. In the note the corresponding computations give
`μ λ^(-3P + 5m + 2 + ψ')` for the truncation difference and `λ^(15 - P + 2ψ')` for the residual.

## What stays open

The conditions `C ≤ λ`, `R ≤ λ`, `5m + 5 + e ≤ 3P` and `16 + 2e ≤ k` are hypotheses. The first two
hold when the schedule dominates the constants of the cutoff, and the last two hold for all
large stages because the exponents of the schedule tend to infinity. Both are checked in
`Euler.Torus.Terminal.StageFromGraph`.
-/

@[expose] public section

open Filter

namespace TorusEuler

private theorem cutoffPower_eq_rpow {freq : ℝ} (hf : 0 < freq) (m depth : ℕ) :
    (freq ^ (5 : ℕ)) ^ ((m : ℤ) - depth) = freq ^ (5 * ((m : ℝ) - depth)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_natCast freq, ← Real.rpow_mul hf.le]
  push_cast
  norm_num

/-- The cutoff tail absorbs any fixed mixed derivative cost once the
depth is large, at the prescribed cutoff radius.

For real numbers `freq ≥ 2`, `C ≤ freq` and `exponent`, and natural numbers `m`, `depth` with
`5m + 5 + exponent ≤ 3 · depth`:
`C · (freq⁵)^(m - depth) · freq^(2(depth + 1) + exponent) ≤ ½ freq⁻¹`.

Here `freq⁵` is the cutoff frequency, the middle factor is the gain of the tail of the cutoff
from the order `depth` to the order `m`, and the last factor is the size of the approximate
solution at the order `depth`. The inequality bounds the time derivatives of the truncation
difference by half of what Lemma 1.2 of the auxiliary note allows. The proof adds the exponents
of `freq`, which gives at most `-2`, and uses `freq⁻¹ ≤ ½`. -/
theorem terminalTime_cutoff_tail_rate {freq C exponent : ℝ} {m depth : ℕ}
    (hf : 2 ≤ freq) (hC : C ≤ freq)
    (hDepth : 5 * (m : ℝ) + 5 + exponent ≤ 3 * depth) :
    C * (freq ^ (5 : ℕ)) ^ ((m : ℤ) - depth) * freq ^ (2 * ((depth : ℝ) + 1) + exponent) ≤
      (1 / 2 : ℝ) * freq ^ (-1 : ℝ) := by
  have hf₀ : 0 < freq := zero_lt_two.trans_le hf
  have h₁ : 1 ≤ freq := one_le_two.trans hf
  calc
    _ ≤ freq * (freq ^ (5 : ℕ)) ^ ((m : ℤ) - depth) * freq ^ (2 * ((depth : ℝ) + 1) + exponent) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
    _ = freq ^ (5 * (m : ℝ) - 3 * depth + 3 + exponent) := by
      rw [cutoffPower_eq_rpow hf₀]
      conv_lhs => lhs; lhs; rw [← Real.rpow_one freq]
      rw [← Real.rpow_add hf₀, ← Real.rpow_add hf₀]
      congr 1
      ring
    _ ≤ freq ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hDepth])
    _ = freq ^ (-1 : ℝ) * freq ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hf₀]
      congr 1
      norm_num
    _ ≤ (1 / 2 : ℝ) * freq ^ (-1 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.rpow_neg_one]
      exact (inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hf).trans_eq (by norm_num)

/-- Multiplication by the uniform order-zero cutoff constant costs one
fixed power of the scheduled frequency.

For real numbers `freq ≥ 2`, `C ≤ freq` and `exponent`:
`C · freq^(2 + exponent) ≤ freq^(exponent + 3)`. With `C` the constant of the Fourier cutoff on
`C^{0,1/2}`, this turns the bound for the time derivatives of the approximate velocity at the
order zero into the bound for those of the truncated velocity. The proof bounds `C` by `freq` and
adds the exponents. -/
theorem terminalTime_cutoff_velocity_rate {freq C exponent : ℝ}
    (hf : 2 ≤ freq) (hC : C ≤ freq) :
    C * freq ^ (2 + exponent) ≤ freq ^ (exponent + 3) := by
  have hf₀ : 0 < freq := zero_lt_two.trans_le hf
  calc
    _ ≤ freq * freq ^ (2 + exponent) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by
      conv_lhs => lhs; rw [← Real.rpow_one freq]
      rw [← Real.rpow_add hf₀]
      congr 1
      ring

/-- The differentiated residual bound absorbs both the projected residual
and the quadratic cutoff error.

For real numbers `freq ≥ 2`, `exponent ≥ 0`, `C ≤ freq`, `R ≤ freq` and `next = freq^k` with a
natural number `k` such that `16 + 2 · exponent ≤ k`, the sum of
`R · freq^exponent · next^(-4)` and `C · (freq⁵)^(2 - 6k) · (freq^(2(6k + 1) + exponent))²` is at
most `next^(-5/2)`.

The first term is the cutoff of the approximate residual, the second the quadratic tail of the
cutoff at the depth `6k` with the cutoff frequency `freq⁵`, and `next` is the next frequency of
the schedule. The inequality gives the bound of Lemma 1.3 of the auxiliary note for the time
derivatives of the residual of the new stage. The proof shows that each term is at most
`next^(-3)`, by adding exponents of `freq`, and that `2 · next^(-3) ≤ next^(-5/2)` because
`next ≥ 4`. -/
theorem terminalTime_cutoff_residual_rate {freq next C R exponent : ℝ} {k : ℕ}
    (hf : 2 ≤ freq) (hExp : 0 ≤ exponent) (hC : C ≤ freq) (hR : R ≤ freq)
    (hNext : next = freq ^ k) (hk : 16 + 2 * exponent ≤ (k : ℝ)) :
    R * (freq ^ exponent * next ^ (-4 : ℝ)) +
      C * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - (6 * k : ℕ)) *
        (freq ^ (2 * (((6 * k : ℕ) : ℝ) + 1) + exponent)) ^ (2 : ℕ)) ≤
      next ^ (-5 / 2 : ℝ) := by
  have hf₀ : 0 < freq := zero_lt_two.trans_le hf
  have h₁ : 1 ≤ freq := one_le_two.trans hf
  have hk₁ : 2 ≤ k := by
    by_contra hn
    have h : (k : ℝ) < 2 := by exact_mod_cast (Nat.lt_of_not_ge hn)
    linarith only [h, hk, hExp]
  have hn : 4 ≤ next := by
    rw [hNext]
    have hf₂ : 4 ≤ freq ^ (2 : ℕ) := by
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hf 2
    exact hf₂.trans (pow_le_pow_right₀ h₁ hk₁)
  have hn₀ : 0 < next := by linarith only [hn]
  -- the term from the approximate residual is at most `next ^ (-3)`
  have hFirst : R * (freq ^ exponent * next ^ (-4 : ℝ)) ≤ next ^ (-3 : ℝ) := by
    calc
      _ ≤ freq * (freq ^ exponent * next ^ (-4 : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = freq ^ (exponent + 1) * next ^ (-4 : ℝ) := by
        rw [← mul_assoc, mul_comm freq]
        conv_lhs => lhs; rhs; rw [← Real.rpow_one freq]
        rw [← Real.rpow_add hf₀]
      _ ≤ next * next ^ (-4 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hNext, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hk, hExp])
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one next]
        rw [← Real.rpow_add hn₀]
        congr 1
        norm_num
  -- the quadratic tail term at the depth `6 * k` is at most `next ^ (-3)`
  let depth : ℕ := 6 * k
  have hDepth : (depth : ℝ) = 6 * (k : ℝ) := by
    dsimp [depth]
    push_cast
    rfl
  have hSecond : C * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - depth) *
        (freq ^ (2 * ((depth : ℝ) + 1) + exponent)) ^ (2 : ℕ)) ≤ next ^ (-3 : ℝ) := by
    calc
      _ ≤ freq * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - depth) *
          (freq ^ (2 * ((depth : ℝ) + 1) + exponent)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = freq ^ (15 - (depth : ℝ) + 2 * exponent) := by
        rw [show (freq ^ (5 : ℕ)) ^ ((2 : ℤ) - depth) = freq ^ (5 * (2 - (depth : ℝ))) by
          simpa only [Nat.cast_ofNat] using cutoffPower_eq_rpow hf₀ 2 depth]
        rw [← Real.rpow_natCast (freq ^ (_ : ℝ)), ← Real.rpow_mul hf₀.le]
        conv_lhs => lhs; rw [← Real.rpow_one freq]
        rw [← Real.rpow_add hf₀, ← Real.rpow_add hf₀]
        push_cast
        congr 1
        ring
      _ ≤ freq ^ ((k : ℝ) * (-3)) :=
        Real.rpow_le_rpow_of_exponent_le h₁ (by rw [hDepth]; linarith only [hk, hExp])
      _ = _ := by rw [hNext, ← Real.rpow_natCast, ← Real.rpow_mul hf₀.le]
  -- two terms of size `next ^ (-3)` are below `next ^ (-5/2)`, because `next ≥ 4`
  have hTwo : 2 ≤ next ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_div_two_eq_sqrt 1 hn₀.le]
    simpa only [Real.rpow_one] using Real.le_sqrt_of_sq_le (show (2 : ℝ) ^ 2 ≤ next by norm_num; exact hn)
  calc
    _ ≤ next ^ (-3 : ℝ) + next ^ (-3 : ℝ) := add_le_add hFirst hSecond
    _ = 2 * next ^ (-3 : ℝ) := (two_mul _).symm
    _ ≤ next ^ (1 / 2 : ℝ) * next ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right hTwo (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hn₀]
      congr 1
      norm_num

end TorusEuler
