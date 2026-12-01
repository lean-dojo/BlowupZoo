/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowProgram

/-!
# The stored slots and the errors of the sum over the mesh rows

## Motivation

The sum over the mesh rows of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is
bounded in `OperatorTotal.lean` by one integer. Two of its hypotheses are short facts about
real numbers: the stored slots are upper bounds of the three scaled integers of the row
program, and the errors `polarErr` of the rows have a sum of the size of the error of one row.
From what do they follow?

## The idea

A stored slot `s` with `F ≤ 2^r s` gives `F / 2^e / q ≤ s / (2^(e - r) q)`. The error of a row
is at most a part that does not depend on the mixed weight plus the mixed weight times a
second part, because the mixed weight is at most `1`, so its square is at most itself. The
mixed weights have the sum `1`, so the sum of the errors over `n` rows is at most `n` times
the first part plus the second part. A bound of every error with the mixed weight `1` would
count the second part `n` times.

## Main results

* `div_div_le_div_of_le_two_pow_mul` (scope: all integers, `r ≤ e`, `q > 0`): the stored slot
  as an upper bound of the scaled integer.
* `polarErrBase`, `polarErrSlope`, `polarErr_le_base_add_mul_slope`, `sum_polarErr_le` (scope:
  all `c > 0`, all weights in `[0, τb]`, mixed weights in `[0, 1]` of sum at most `1`): the sum
  of the errors of `n` rows is at most `n polarErrBase + polarErrSlope`.

## Relations

`polarErr`, `polar_program_row_le` (`OperatorRowProgram.lean`) give the error of a row;
`four_pi_mul_sum_rows_le_sq`, `integral_sq_fieldOperator_sub_le_sq_of_opTotal`
(`OperatorTotal.lean`) take the results as the hypotheses `hV`, `hG`, `hC` and `herr`;
`OperatorKernel.opRowCheck_stored` (`OperatorCheckSpec.lean`) gives `F ≤ 2^r s`.
`stored_enclosure` (`OperatorFormSound.lean`) is the two-sided form of the first result for a
number near `F / 2^e`; it needs both sides of the slot. The bounds of the coefficients are in
`OperatorWeightSound.lean`. All statements are general and have no constant of the November
data.

## What stays open

The assembly for one field and the instance for the November data are not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset

/-! ### The stored slot as an upper bound -/

/-- **A stored slot bounds the scaled integer from above.** If `F ≤ 2 ^ r s` for integers,
`r ≤ e`, `q > 0` and the natural number `E` is `2 ^ (e - r) q`, then `F / 2 ^ e / q ≤ s / E`.
With `F` a form of the row program, `s` its stored slot, `e = 2g + r₀` and `q` one of `a²`,
`b²`, `a b`, this bounds `V'`, `G'`, `C'` of `polar_program_row_le` by the stored row. -/
theorem div_div_le_div_of_le_two_pow_mul {F s : ℤ} {r e E : ℕ} {q : ℝ} (hr : r ≤ e)
    (hq : 0 < q) (hE : (E : ℝ) = 2 ^ (e - r) * q) (h : F ≤ 2 ^ r * s) :
    (F : ℝ) / 2 ^ e / q ≤ (s : ℝ) / E := by
  have h1 : (F : ℝ) ≤ 2 ^ r * (s : ℝ) := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ e = 2 ^ r * 2 ^ (e - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have h3 : (F : ℝ) / 2 ^ e / q ≤ 2 ^ r * (s : ℝ) / 2 ^ e / q :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) hq.le
  have h4 : (2 : ℝ) ^ r * (s : ℝ) / 2 ^ e / q = (s : ℝ) / E := by
    rw [h2, mul_div_mul_left _ _ (by positivity), div_div, hE]
  exact h3.trans_eq h4

/-! ### The sum of the errors of the rows -/

/-- The part of the bound of the error of a row that does not depend on the mixed weight, for
first and second weights in `[0, τb]`. -/
def polarErrBase (τb c ex ey εV εG : ℝ) : ℝ :=
  (τb + c * τb ^ 2) * ((εV + 3 * ex ^ 2) + (εG + 2 * ey ^ 2)) +
    (1 / c + τb) * (3 * ex ^ 2 + 3 * ey ^ 2)

/-- The factor of the mixed weight in the bound of the error of a row, for first and second
weights in `[0, τb]` and a mixed weight in `[0, 1]`. -/
def polarErrSlope (τb c ex ey εV εG εC : ℝ) : ℝ :=
  c * ((εV + 3 * ex ^ 2) + (εG + 2 * ey ^ 2)) + (2 + 4 * c * τb) * (εC + 2 * (ex * ey)) +
    (3 * ex ^ 2 + 3 * ey ^ 2)

/-- **The error of one row, linear in the mixed weight.** For `c > 0`, weights `τ`, `P` in
`[0, τb]`, a mixed weight `M` in `[0, 1]` and errors that are not negative:
`polarErr τ P M … ≤ polarErrBase τb … + M polarErrSlope τb …`. The squares of `τ` and `P` are
bounded by `τb²` and the square of `M` by `M`. -/
theorem polarErr_le_base_add_mul_slope {τ P M c ex ey εV εG εC τb : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ τb) (hP0 : 0 ≤ P) (hP : P ≤ τb) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hεV : 0 ≤ εV) (hεG : 0 ≤ εG) (hεC : 0 ≤ εC) (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    polarErr τ P M c ex ey εV εG εC ≤
      polarErrBase τb c ex ey εV εG + M * polarErrSlope τb c ex ey εV εG εC := by
  have ha : 0 ≤ εV + 3 * ex ^ 2 := add_nonneg hεV (mul_nonneg (by norm_num) (sq_nonneg ex))
  have hb : 0 ≤ εG + 2 * ey ^ 2 := add_nonneg hεG (mul_nonneg (by norm_num) (sq_nonneg ey))
  have hd : 0 ≤ εC + 2 * (ex * ey) :=
    add_nonneg hεC (mul_nonneg (by norm_num) (mul_nonneg hex hey))
  have he1 : 0 ≤ 3 * ex ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ex)
  have he2 : 0 ≤ 3 * ey ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ey)
  have hτ2 : τ ^ 2 ≤ τb ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have hP2 : P ^ 2 ≤ τb ^ 2 := pow_le_pow_left₀ hP0 hP 2
  have hM2 : M ^ 2 ≤ M := by
    rw [pow_two]
    exact mul_le_of_le_one_right hM0 hM1
  have hC0 : 0 ≤ 2 * M + c * (2 * τ * M + 2 * P * M) :=
    add_nonneg (mul_nonneg (by norm_num) hM0) (mul_nonneg hc.le (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hτ0) hM0)
      (mul_nonneg (mul_nonneg (by norm_num) hP0) hM0)))
  have t1 : τ + c * (τ ^ 2 + M ^ 2) ≤ τb + c * (τb ^ 2 + M) :=
    add_le_add hτ (mul_le_mul_of_nonneg_left (add_le_add hτ2 hM2) hc.le)
  have t2 : P + c * (P ^ 2 + M ^ 2) ≤ τb + c * (τb ^ 2 + M) :=
    add_le_add hP (mul_le_mul_of_nonneg_left (add_le_add hP2 hM2) hc.le)
  have t3 : 2 * M + c * (2 * τ * M + 2 * P * M) ≤ 2 * M + c * (2 * τb * M + 2 * τb * M) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num)) hM0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hM0)) hc.le)
  have t4 : 1 / c + τ + M ≤ 1 / c + τb + M := add_le_add (add_le_add le_rfl hτ) le_rfl
  have t5 : 1 / c + P + M ≤ 1 / c + τb + M := add_le_add (add_le_add le_rfl hP) le_rfl
  have e : (τb + c * (τb ^ 2 + M)) * (εV + 3 * ex ^ 2) +
        (τb + c * (τb ^ 2 + M)) * (εG + 2 * ey ^ 2) +
        (2 * M + c * (2 * τb * M + 2 * τb * M)) * (εC + 2 * (ex * ey)) +
        ((1 / c + τb + M) * (3 * ex ^ 2) + (1 / c + τb + M) * (3 * ey ^ 2)) =
      (τb + c * τb ^ 2) * ((εV + 3 * ex ^ 2) + (εG + 2 * ey ^ 2)) +
          (1 / c + τb) * (3 * ex ^ 2 + 3 * ey ^ 2) +
        M * (c * ((εV + 3 * ex ^ 2) + (εG + 2 * ey ^ 2)) +
          (2 + 4 * c * τb) * (εC + 2 * (ex * ey)) + (3 * ex ^ 2 + 3 * ey ^ 2)) := by ring
  unfold polarErr polarErrBase polarErrSlope
  rw [abs_of_nonneg hC0, abs_of_nonneg hM0, ← e]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right t1 ha)
    (mul_le_mul_of_nonneg_right t2 hb)) (mul_le_mul_of_nonneg_right t3 hd))
    (add_le_add (mul_le_mul_of_nonneg_right t4 he1) (mul_le_mul_of_nonneg_right t5 he2))

/-- **The sum of the errors of `n` rows.** For `c > 0`, `τb ≥ 0`, weights `τ i`, `P i` in
`[0, τb]`, mixed weights `M i` in `[0, 1]` of sum at most `1` and errors that are not negative:
`∑_i polarErr (τ i) (P i) (M i) … ≤ n polarErrBase τb … + polarErrSlope τb …`. -/
theorem sum_polarErr_le {n : ℕ} {τ P M : Fin n → ℝ} {c ex ey εV εG εC τb : ℝ} (hc : 0 < c)
    (hτb : 0 ≤ τb) (hτ0 : ∀ i : Fin n, 0 ≤ τ i) (hτ : ∀ i : Fin n, τ i ≤ τb)
    (hP0 : ∀ i : Fin n, 0 ≤ P i) (hP : ∀ i : Fin n, P i ≤ τb) (hM0 : ∀ i : Fin n, 0 ≤ M i)
    (hM1 : ∀ i : Fin n, M i ≤ 1) (hMs : ∑ i : Fin n, M i ≤ 1) (hεV : 0 ≤ εV) (hεG : 0 ≤ εG)
    (hεC : 0 ≤ εC) (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    ∑ i : Fin n, polarErr (τ i) (P i) (M i) c ex ey εV εG εC ≤
      n * polarErrBase τb c ex ey εV εG + polarErrSlope τb c ex ey εV εG εC := by
  have ha : 0 ≤ εV + 3 * ex ^ 2 := add_nonneg hεV (mul_nonneg (by norm_num) (sq_nonneg ex))
  have hb : 0 ≤ εG + 2 * ey ^ 2 := add_nonneg hεG (mul_nonneg (by norm_num) (sq_nonneg ey))
  have hd : 0 ≤ εC + 2 * (ex * ey) :=
    add_nonneg hεC (mul_nonneg (by norm_num) (mul_nonneg hex hey))
  have he : 0 ≤ 3 * ex ^ 2 + 3 * ey ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg ex))
      (mul_nonneg (by norm_num) (sq_nonneg ey))
  have h24 : 0 ≤ 2 + 4 * c * τb :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hc.le) hτb)
  have hK : 0 ≤ polarErrSlope τb c ex ey εV εG εC := by
    unfold polarErrSlope
    exact add_nonneg (add_nonneg (mul_nonneg hc.le (add_nonneg ha hb)) (mul_nonneg h24 hd)) he
  have h1 : ∑ i : Fin n, polarErr (τ i) (P i) (M i) c ex ey εV εG εC ≤
      ∑ i : Fin n,
        (polarErrBase τb c ex ey εV εG + M i * polarErrSlope τb c ex ey εV εG εC) :=
    sum_le_sum fun i _ ↦ polarErr_le_base_add_mul_slope hc (hτ0 i) (hτ i) (hP0 i) (hP i)
      (hM0 i) (hM1 i) hεV hεG hεC hex hey
  have h2 : ∑ i : Fin n,
        (polarErrBase τb c ex ey εV εG + M i * polarErrSlope τb c ex ey εV εG εC) =
      n * polarErrBase τb c ex ey εV εG +
        (∑ i : Fin n, M i) * polarErrSlope τb c ex ey εV εG εC := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  have h3 : (∑ i : Fin n, M i) * polarErrSlope τb c ex ey εV εG εC ≤
      polarErrSlope τb c ex ey εV εG εC := by
    have h := mul_le_mul_of_nonneg_right hMs hK
    rwa [one_mul] at h
  exact (h1.trans_eq h2).trans (add_le_add le_rfl h3)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
