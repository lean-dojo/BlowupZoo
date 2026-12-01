/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.RowExprBudget
import Mathlib.Tactic.Ring

/-!
# Weighted sums of the coefficients of a frequency budget

## Motivation

A bound that is taken piece by piece from a frequency budget `S` is a sum `∑_k S_k W (k)`,
where the weight `W (k)` is what a piece of frequency at most `k` costs. The moment
`budgetMoment` is one such sum. A Leibniz bound of a product with a second factor of
exponential type gives another weight, a power of a rate that grows with `k`. Which rules do
these sums have in common, and how is one of them evaluated on a band list?

## The idea

For a weight `W : ℕ → ℝ` and a shift `d` put `budgetWeightedSum W d S = ∑_k S_k W (k + d)`, the
sum over the exponents up to the degree of `S`. It is additive in `S`, it is `a W (e + d)` on a
monomial `a X^e`, and a factor `X^Δ` of the budget is a shift of the weight by `Δ`. So on a band
list `[a₀, a₁, …]` of width `Δ` it is `a₀ W (d) + a₁ W (Δ + d) + a₂ W (2Δ + d) + …`, a
recursion on the list (`bandWeightedSum`). It is monotone in the budget for nonnegative
weights, and in the weight for nonnegative budgets.

## Main results

* `budgetWeightedSum`, `budgetMoment_eq_budgetWeightedSum` (scope: all weights, shifts and
  budgets): the sum, and the moment of a budget as the case of the weight
  `∏_{t<n} (e + 2t) / κ`.
* `budgetWeightedSum_zero`, `budgetWeightedSum_add`, `budgetWeightedSum_monomial`,
  `budgetWeightedSum_C`, `budgetWeightedSum_X_pow_mul`, `budgetWeightedSum_eq_sum_range` (all
  weights, shifts and budgets).
* `budgetWeightedSum_le_budgetWeightedSum`, `budgetWeightedSum_mono_weight`,
  `budgetWeightedSum_nonneg` (nonnegative weights, respectively nonnegative budgets).
* `bandWeightedSum`, `budgetWeightedSum_bandPoly` (all weights, band widths, shifts and band
  lists): the value on a band list.
* `bandWeightedSum_le_of_forall_lt` (all weights, band lists with nonnegative masses): the
  value on a band list is monotone in the weights at the exponents of its bands.

## Relations

`budgetMoment` and its rules `budgetMoment_add`, `budgetMoment_monomial`, `budgetMoment_C`,
`budgetMoment_X_pow_mul`, `budgetMoment_le_budgetMoment` (`FrequencyBudget.lean`) are the cases
of the weight `∏_{t<n} (e + 2t) / κ`, by `budgetMoment_eq_budgetWeightedSum`; they keep their
own proofs there. `bandMoment` with `budgetMoment_bandPoly` (`RowExprBudget.lean`) is the
rational form of `bandWeightedSum` for that weight. The first user is the part "modes times
table" of the derivative bounds of a radial function in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/OddBall/RadialBound.lean`), where the weight of the
exponent `e` is `∑_m q_m (ρ + (e + 126) / 22 + μ_m) ^ n`.

## What stays open

The band list has rational masses and the value `bandWeightedSum` is real; a rational form
needs a rational weight. Linearity in the weight is not stated.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- **The weighted sum of the coefficients of a budget**: `∑_k S_k W (k + d)`, the sum over the
exponents `k` up to the degree of `S`, for a weight `W` of the exponents and a shift `d`. -/
def budgetWeightedSum (W : ℕ → ℝ) (d : ℕ) (S : Polynomial ℝ) : ℝ :=
  ∑ k ∈ range (S.natDegree + 1), S.coeff k * W (k + d)

/-- **The moment of a budget is a weighted sum**: `budgetMoment κ d n S` is the sum with the
weight `∏_{t<n} (e + 2t) / κ` of the exponent `e`. -/
theorem budgetMoment_eq_budgetWeightedSum (κ : ℝ) (d n : ℕ) (S : Polynomial ℝ) :
    budgetMoment κ d n S =
      budgetWeightedSum (fun e ↦ ∏ t ∈ range n, ((e + 2 * t : ℕ) : ℝ) / κ) d S :=
  rfl

/-- The weighted sum as a sum over the support of the polynomial. -/
theorem budgetWeightedSum_eq_polynomial_sum (W : ℕ → ℝ) (d : ℕ) (S : Polynomial ℝ) :
    budgetWeightedSum W d S = S.sum fun k a ↦ a * W (k + d) :=
  (Polynomial.sum_over_range S (f := fun k a ↦ a * W (k + d)) fun _ ↦ zero_mul _).symm

/-- The weighted sum as a sum over every range of exponents beyond the degree. -/
theorem budgetWeightedSum_eq_sum_range (W : ℕ → ℝ) (d : ℕ) {S : Polynomial ℝ} {N : ℕ}
    (hN : S.natDegree < N) :
    budgetWeightedSum W d S = ∑ k ∈ range N, S.coeff k * W (k + d) := by
  rw [budgetWeightedSum_eq_polynomial_sum]
  exact Polynomial.sum_over_range' S (f := fun k a ↦ a * W (k + d)) (fun _ ↦ zero_mul _) N hN

/-- The weighted sum of the zero budget is zero. -/
theorem budgetWeightedSum_zero (W : ℕ → ℝ) (d : ℕ) : budgetWeightedSum W d 0 = 0 := by
  rw [budgetWeightedSum_eq_polynomial_sum]
  exact Polynomial.sum_zero_index _

/-- The weighted sum is additive in the budget. -/
theorem budgetWeightedSum_add (W : ℕ → ℝ) (d : ℕ) (S T : Polynomial ℝ) :
    budgetWeightedSum W d (S + T) = budgetWeightedSum W d S + budgetWeightedSum W d T := by
  rw [budgetWeightedSum_eq_polynomial_sum, budgetWeightedSum_eq_polynomial_sum,
    budgetWeightedSum_eq_polynomial_sum]
  exact Polynomial.sum_add_index S T _ (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- The weighted sum of the budget `a X^e` is `a W (e + d)`. -/
theorem budgetWeightedSum_monomial (W : ℕ → ℝ) (d e : ℕ) (a : ℝ) :
    budgetWeightedSum W d (Polynomial.monomial e a) = a * W (e + d) := by
  rw [budgetWeightedSum_eq_polynomial_sum]
  exact Polynomial.sum_monomial_index a _ (zero_mul _)

/-- The weighted sum of the constant budget `a` is `a W (d)`. -/
theorem budgetWeightedSum_C (W : ℕ → ℝ) (d : ℕ) (a : ℝ) :
    budgetWeightedSum W d (Polynomial.C a) = a * W d := by
  rw [← Polynomial.monomial_zero_left, budgetWeightedSum_monomial, Nat.zero_add]

/-- **A factor `X^Δ` of the budget is a shift of the weight**:
`budgetWeightedSum W d (X^Δ S) = budgetWeightedSum W (Δ + d) S`. -/
theorem budgetWeightedSum_X_pow_mul (W : ℕ → ℝ) (d Δ : ℕ) (S : Polynomial ℝ) :
    budgetWeightedSum W d (Polynomial.X ^ Δ * S) = budgetWeightedSum W (Δ + d) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, budgetWeightedSum_add, budgetWeightedSum_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.X_pow_mul_monomial, budgetWeightedSum_monomial, budgetWeightedSum_monomial,
      Nat.add_assoc]

/-- **The weighted sum is monotone in the budget**, for a nonnegative weight: if `S` is at most
`T` coefficient by coefficient, then `budgetWeightedSum W d S ≤ budgetWeightedSum W d T`. -/
theorem budgetWeightedSum_le_budgetWeightedSum {W : ℕ → ℝ} (hW : ∀ e, 0 ≤ W e) (d : ℕ)
    {S T : Polynomial ℝ} (h : ∀ k, S.coeff k ≤ T.coeff k) :
    budgetWeightedSum W d S ≤ budgetWeightedSum W d T := by
  rw [budgetWeightedSum_eq_sum_range W d
      (Nat.lt_succ_of_le (le_max_left S.natDegree T.natDegree)),
    budgetWeightedSum_eq_sum_range W d
      (Nat.lt_succ_of_le (le_max_right S.natDegree T.natDegree))]
  exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (hW _)

/-- **The weighted sum is monotone in the weight**, for a budget with nonnegative coefficients:
if `W e ≤ W' e` for all `e`, then `budgetWeightedSum W d S ≤ budgetWeightedSum W' d S`. -/
theorem budgetWeightedSum_mono_weight {W W' : ℕ → ℝ} (d : ℕ) {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) (h : ∀ e, W e ≤ W' e) :
    budgetWeightedSum W d S ≤ budgetWeightedSum W' d S := by
  unfold budgetWeightedSum
  exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h _) (hS k)

/-- The weighted sum of a budget with nonnegative coefficients and a nonnegative weight is
nonnegative. -/
theorem budgetWeightedSum_nonneg {W : ℕ → ℝ} (hW : ∀ e, 0 ≤ W e) (d : ℕ) {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) : 0 ≤ budgetWeightedSum W d S := by
  unfold budgetWeightedSum
  exact sum_nonneg fun k _ ↦ mul_nonneg (hS k) (hW _)

/-! ### Band lists -/

/-- The weighted sum of a band list for the band width `Δ`, with the shift `d`: the entry `b`
has the mass `L b` and the weight of the exponent `b Δ + d`. -/
def bandWeightedSum (W : ℕ → ℝ) (Δ : ℕ) : ℕ → List ℚ → ℝ
  | _, [] => 0
  | d, a :: L => (a : ℝ) * W d + bandWeightedSum W Δ (Δ + d) L

/-- **The weighted sum of the budget of a band list** is the recursion `bandWeightedSum` on the
list, for every weight, band width and shift:
`budgetWeightedSum W d (bandPoly Δ L) = bandWeightedSum W Δ d L`. -/
theorem budgetWeightedSum_bandPoly (W : ℕ → ℝ) (d Δ : ℕ) (L : List ℚ) :
    budgetWeightedSum W d (bandPoly Δ L) = bandWeightedSum W Δ d L := by
  induction L generalizing d with
  | nil => rw [bandPoly, bandWeightedSum, budgetWeightedSum_zero]
  | cons a L ih =>
    rw [bandPoly, bandWeightedSum, budgetWeightedSum_add, budgetWeightedSum_C,
      budgetWeightedSum_X_pow_mul, ih]

/-- **A band sum is monotone in the weights at the exponents of its bands**, for a band list
with nonnegative masses: if `W (b Δ + d) ≤ W' (b Δ + d)` for every band `b` of the list, then
`bandWeightedSum W Δ d L ≤ bandWeightedSum W' Δ d L`. Nothing is asked of the weights at other
exponents. -/
theorem bandWeightedSum_le_of_forall_lt {W W' : ℕ → ℝ} (Δ d : ℕ) {L : List ℚ}
    (hL : ∀ a ∈ L, 0 ≤ a) (h : ∀ b < L.length, W (b * Δ + d) ≤ W' (b * Δ + d)) :
    bandWeightedSum W Δ d L ≤ bandWeightedSum W' Δ d L := by
  induction L generalizing d with
  | nil => exact le_of_eq (by rw [bandWeightedSum, bandWeightedSum])
  | cons a L ih =>
    have h0 : W d ≤ W' d := by
      have h1 := h 0 (Nat.succ_pos L.length)
      rw [Nat.zero_mul, Nat.zero_add] at h1
      exact h1
    have ha : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr (hL a (List.mem_cons.mpr (Or.inl rfl)))
    have htail : ∀ b < L.length, W (b * Δ + (Δ + d)) ≤ W' (b * Δ + (Δ + d)) := fun b hb ↦ by
      have h1 := h (b + 1) (Nat.succ_lt_succ hb)
      have e : (b + 1) * Δ + d = b * Δ + (Δ + d) := by ring
      rw [e] at h1
      exact h1
    rw [bandWeightedSum, bandWeightedSum]
    exact add_le_add (mul_le_mul_of_nonneg_left h0 ha)
      (ih (Δ + d) (fun c hc ↦ hL c (List.mem_cons.mpr (Or.inr hc))) htail)

end PDE.Analysis
