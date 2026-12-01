/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorValues

/-!
# The nine gradient tables of a decaying field from approximate factor values

## Motivation

Level 8 writes `8 s` times each of the nine tables of the frame matrix of the derivative of a
decaying field as a signed sum of ten factor values, in eight identities and a ninth on
`[0, π/2] × [0, π]`. A certificate has numbers close to the ten factor values at a node. How
close are the nine tables to the same sums of these numbers?

## The idea

The nine sums are one function `gradEntryOf κ V` of the ten values `V` and of the number `κ` in
the place of `cos θ`. Eight of its entries are sums of at most three values with signs, so
their errors are sums of the errors of the values. The entry `(1, 2)` is `-(κ V₈)`, and
`|κ| ≤ 1`. Dividing by `8 s` gives the tables.

## Main results

* `gradEntryOf`, `gradEntryError`: the nine sums, and the nine sums of errors.
* `DecayingCoefficients.eight_mul_scale_mul_eval_gradientTrig_eq_gradEntryOf` (scope: all
  decaying fields of positive scale, all points of `[0, π/2] × [0, π]`, all nine entries): the
  tables are `gradEntryOf (cos θ)` of the factor values.
* `abs_gradEntryOf_sub_le` (all `κ` with `|κ| ≤ 1`, all values and errors): the error of the
  nine sums.
* `DecayingCoefficients.abs_eval_gradientTrig_sub_gradEntryOf_le` (all decaying fields of
  positive scale, all points of `[0, π/2] × [0, π]`, all numbers within `ε` of the ten factor
  values): the table `(i, j)` is within `gradEntryError ε i j / (8 s)` of
  `gradEntryOf (cos θ) W i j / (8 s)`.

## Relations

Level 8: `gradientFactorValue`, `eight_mul_scale_mul_eval_gradientTrig`,
`eight_mul_scale_mul_eval_gradientTrig_two_two`
(`Profile/FiniteRank/GradientFactorValues.lean`). The numbers `W v` of the gradient rows of
(4.80) are the rounded first stages against the stored angular slots, with the errors of
`abs_gradientFactorValue_sub_rounded_le` (`Exact/Trial/GradRows.lean`).
`Exact/Trial/GradNodes.lean` uses `gradEntryOf` for the row form at the nodes
(`sum_mul_gradEntryOf`, `sum_sq_gradEntryOf`), and `Exact/Trial/GradFinal.lean` uses the last
theorem for the node values (`abs_eval_gradientTrig_sub_gradNodeV_le`).

## What stays open

Nothing here. The node values of the gradient rows are `gradNodeV`
(`Exact/Trial/GradFinal.lean`), and the row form of the gradient at the nodes is
`sum_weight_mul_sum_sq_gradEntryOf_le` (`Exact/Trial/GradNodes.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

/-- The nine entries of the frame matrix of the derivative, times `8 s`, from ten factor values
`V` and the number `κ` in the place of `cos θ`. -/
def gradEntryOf (κ : ℝ) (V : ℕ → ℝ) (i j : Fin 3) : ℝ :=
  ![![V 0, V 3 - V 4, -V 5], ![V 1, V 6 + V 7, -(κ * V 8)],
    ![V 2, V 9, -(V 0 + V 6 + V 7)]] i j

/-- The errors of the nine entries, times `8 s`, from errors `ε` of the ten factor values. -/
def gradEntryError (ε : ℕ → ℝ) (i j : Fin 3) : ℝ :=
  ![![ε 0, ε 3 + ε 4, ε 5], ![ε 1, ε 6 + ε 7, ε 8], ![ε 2, ε 9, ε 0 + ε 6 + ε 7]] i j

variable {M L : ℕ}

/-- **The nine scaled gradient tables from the ten factor values**, in one statement: level 8's
eight identities and its entry `(2, 2)`, on `[0, π/2] × [0, π]`. -/
theorem DecayingCoefficients.eight_mul_scale_mul_eval_gradientTrig_eq_gradEntryOf
    (B : DecayingCoefficients M L) (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 Real.pi) (i j : Fin 3) :
    8 * B.scale * (B.gradientTrig i j).eval β θ =
      gradEntryOf (Real.cos θ) (gradientFactorValue B (trigModes β) (trigModes θ)) i j := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21⟩ :=
    B.eight_mul_scale_mul_eval_gradientTrig hs.ne' β θ
  have h22 := B.eight_mul_scale_mul_eval_gradientTrig_two_two hs hβ hθ
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- **The nine entries from approximate factor values.** If ten numbers `W v` are within `ε v`
of the numbers `V v` and `|κ| ≤ 1`, every entry of `gradEntryOf κ W` is within
`gradEntryError ε` of that of `gradEntryOf κ V`. -/
theorem abs_gradEntryOf_sub_le {κ : ℝ} (hκ : |κ| ≤ 1) {V W ε : ℕ → ℝ}
    (h : ∀ v < 10, |V v - W v| ≤ ε v) (i j : Fin 3) :
    |gradEntryOf κ V i j - gradEntryOf κ W i j| ≤ gradEntryError ε i j := by
  have a0 := abs_le.mp (h 0 (by norm_num))
  have a1 := abs_le.mp (h 1 (by norm_num))
  have a2 := abs_le.mp (h 2 (by norm_num))
  have a3 := abs_le.mp (h 3 (by norm_num))
  have a4 := abs_le.mp (h 4 (by norm_num))
  have a5 := abs_le.mp (h 5 (by norm_num))
  have a6 := abs_le.mp (h 6 (by norm_num))
  have a7 := abs_le.mp (h 7 (by norm_num))
  have a9 := abs_le.mp (h 9 (by norm_num))
  have h8 : |κ * V 8 - κ * W 8| ≤ ε 8 := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hκ (h 8 (by norm_num)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have a8 := abs_le.mp h8
  fin_cases i <;> fin_cases j <;>
    simp only [gradEntryOf, gradEntryError, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- **A gradient table at a point from approximate factor values.** For a decaying field of
scale `s > 0`, a point of `[0, π/2] × [0, π]` and ten numbers `W v` within `ε v` of the factor
values there: the table `(i, j)` is within `gradEntryError ε i j / (8 s)` of
`gradEntryOf (cos θ) W i j / (8 s)`. -/
theorem DecayingCoefficients.abs_eval_gradientTrig_sub_gradEntryOf_le
    (B : DecayingCoefficients M L) (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 Real.pi) {W ε : ℕ → ℝ}
    (h : ∀ v < 10, |gradientFactorValue B (trigModes β) (trigModes θ) v - W v| ≤ ε v)
    (i j : Fin 3) :
    |(B.gradientTrig i j).eval β θ - gradEntryOf (Real.cos θ) W i j / (8 * B.scale)| ≤
      gradEntryError ε i j / (8 * B.scale) := by
  have h8 : (0 : ℝ) < 8 * B.scale := by positivity
  have he := abs_gradEntryOf_sub_le (Real.abs_cos_le_one θ) h i j
  rw [← B.eight_mul_scale_mul_eval_gradientTrig_eq_gradEntryOf hs hβ hθ i j] at he
  rw [le_div_iff₀ h8]
  calc |(B.gradientTrig i j).eval β θ - gradEntryOf (Real.cos θ) W i j / (8 * B.scale)| *
        (8 * B.scale)
      = |8 * B.scale * (B.gradientTrig i j).eval β θ - gradEntryOf (Real.cos θ) W i j| := by
        rw [← abs_of_pos h8, ← abs_mul, abs_of_pos h8]
        congr 1
        field_simp
    _ ≤ gradEntryError ε i j := he

end NavierStokes.Nonuniqueness.FiniteRank
