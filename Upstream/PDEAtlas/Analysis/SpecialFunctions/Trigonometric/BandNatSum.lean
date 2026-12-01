/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.BudgetWeightedSum

/-!
# Band lists with nonnegative budgets, and band sums of natural weights

## Motivation

A weighted sum of a band list, `bandWeightedSum W Δ d L`, is bounded term by term when the
masses of the list are nonnegative and the weights have upper bounds. When are the masses of
a band list nonnegative, and which rational number is the sum for natural bounds of the
weights?

## The idea

The budget of a band list `[a₀, a₁, …]` of width `Δ > 0` is the polynomial
`a₀ + a₁ X^Δ + a₂ X^(2Δ) + …`, so the mass `a_b` is its coefficient of the exponent `b Δ`:
nonnegative coefficients give nonnegative masses, by induction on the list. For natural
weights `B e` the recursion of `bandWeightedSum` runs in the rational numbers (`bandNatSum`),
and its cast is the real sum.

## Main results

* `nonneg_of_mem_of_coeff_bandPoly_nonneg` (scope: all band widths `Δ > 0`, all band lists):
  the masses of a band list whose budget has nonnegative coefficients are nonnegative.
* `bandNatSum`, `cast_bandNatSum` (all natural weights, widths, shifts and band lists): the
  band sum of natural weights is a rational number, and its cast is `bandWeightedSum`.

## Relations

`bandPoly` (`RowExprBudget.lean`), `bandWeightedSum` (`BudgetWeightedSum.lean`). A frequency
budget has nonnegative coefficients (`HasFrequencyBudget.coeff_nonneg`,
`FrequencyBudget.lean`), so the first statement applies to the band list of every budget. The
first user is BlowupZoo's `bandWeightedSum_le_natCast_bandNatSum`
(`NavierStokes/Nonuniqueness/ExactCert/AuxSolve/ModeWeightCaps.lean`): a band sum from natural
bounds of the weights at the exponents of its bands.

## What stays open

The converse of the first statement is not stated. `bandNatSum` has natural weights; a form
with rational weights is not stated.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- **The masses of a band list whose budget has nonnegative coefficients are nonnegative**:
for a band width `Δ > 0`, if every coefficient of `bandPoly Δ L` is nonnegative, then every
entry of `L` is nonnegative. The entry `b` is the coefficient of the exponent `b Δ`. -/
theorem nonneg_of_mem_of_coeff_bandPoly_nonneg {Δ : ℕ} (hΔ : 0 < Δ) {L : List ℚ}
    (h : ∀ k, 0 ≤ (bandPoly Δ L).coeff k) : ∀ a ∈ L, 0 ≤ a := by
  induction L with
  | nil =>
    intro a ha
    cases ha
  | cons c L ih =>
    -- the first entry is the coefficient of the exponent `0`
    have h0 : (0 : ℝ) ≤ (c : ℝ) := by
      have h1 := h 0
      rw [bandPoly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hΔ.ne', zero_mul,
        add_zero] at h1
      exact h1
    -- the coefficients of the tail are those of the list from the exponent `Δ` on
    have ht : ∀ k, 0 ≤ (bandPoly Δ L).coeff k := fun k ↦ by
      have h1 := h (k + Δ)
      rw [bandPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul,
        Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.add_pos_right k hΔ)),
        zero_add] at h1
      exact h1
    intro a ha
    rcases List.mem_cons.mp ha with hac | haL
    · rw [hac]
      exact Rat.cast_nonneg.mp h0
    · exact ih ht a haL

/-- The band sum of a band list with natural weights, for the band width `Δ` and the shift
`d`: the entry `b` has the mass `L b` and the weight `B (b Δ + d)`. A rational number; the
recursion of `bandWeightedSum`. -/
def bandNatSum (B : ℕ → ℕ) (Δ : ℕ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | d, a :: L => a * (B d : ℚ) + bandNatSum B Δ (Δ + d) L

/-- **The band sum of natural weights is a rational number**: the cast of `bandNatSum B Δ d L`
is the band sum `bandWeightedSum` of the list with the weights `B e` as real numbers, for all
weights, widths, shifts and band lists. -/
theorem cast_bandNatSum (B : ℕ → ℕ) (Δ d : ℕ) (L : List ℚ) :
    ((bandNatSum B Δ d L : ℚ) : ℝ) = bandWeightedSum (fun e ↦ (B e : ℝ)) Δ d L := by
  induction L generalizing d with
  | nil => rw [bandNatSum, bandWeightedSum, Rat.cast_zero]
  | cons a L ih =>
    rw [bandNatSum, bandWeightedSum, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, ih]

end PDE.Analysis
