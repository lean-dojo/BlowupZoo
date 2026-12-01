/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientCoefs

/-!
# The numbers of the terms of the slope row of a stored odd field

## Motivation

The slope row of the gradient program of a stored odd field
(`Exact/OddFields/GradientPrograms.lean`, triple `1`, component `1`) multiplies the data row of
the term `k` by the natural number `slopeCoef`, a combination of five words of the literal, for
the gradient Gram matrix behind (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section
4.5.1, p. 43). How far is this number, minus its offset `slopeWeightMax M * 2^41` and over
`2^62`, from the five words `sixteenSlope` over `2^22`, and how large is it?

## The idea

A word is `2^63` plus a number within one unit of `2^62` times a cosine or a sine at the node.
The slope number is `(p₁ W₁ + p₂ W₂ + p₃ (2^64 - W₃) + p₄ (2^64 - W₄) + p₅ W₅) / 2^22` plus
`2^41` times the weight that is missing to `slopeWeightMax M`. So the word sum is
`(p₁ + … + p₅) 2^63` plus a number within `p₁ + … + p₅` of `2^62` times
`p₁ τ₁ + p₂ τ₂ - p₃ τ₃ - p₄ τ₄ + p₅ τ₅`, and the division loses at most one unit. The weights
and the frequencies of the program are natural numbers with natural subtraction. For the
cosines, `f = 2m+1`, the differences are exact for `m ≥ 2`; for `m = 0` and `m = 1` a
difference that is cut off at zero comes with the weight zero. For the sines, `f = 2m+2`, they
are exact for `m ≥ 1`; for `m = 0` the program has the middle weight `21` and the weight `0`.
In every case the combination with the natural weights is `sixteenSlope`.

## Main results

* `abs_five_sub_le`, `abs_fiveWord_sub_le`, `natAbs_quotient_add_sub_le`,
  `natAbs_fiveWord_sub_le` (all words, all natural weights): a number of five words.
* `slopeCoefOf_eq`, `slopeCoef_true`, `slopeCoef_false` (all arguments): the programs in the
  usual notation.
* `slopeWordsCombination` (definition), `abs_slopeCoefOf_sub_le`, `slopeWordsCombination_cos`,
  `slopeWordsCombination_sin` (all `m`, `β`): the natural weights give `sixteenSlope`.
* `abs_slopeCoef_sub_le` (all `N > 0`, all sound literals, all `a`, all `m ≤ M`, both kinds),
  `natAbs_slopeCoef_sub_le` (all literals): the slope number.
* `abs_gradientCoef_sub_le_slope`, `natAbs_gradientCoef_sub_le_slope` (the row `t ≠ 0`, `c = 1`,
  all terms; the second for `slopeWeightMax M ≤ (4M+10) 2^11`, that is `M ≤ 511`): the two
  joint statements of `GradientCoefs.lean` for the row that they leave out.

## Relations

Uses `StageSlots.lean`, `GradientPrograms.lean`, `sixteenSlope`, `slopeMode`
(`GradientRows.lean`) and `gradientMode`, `gradientWeight`, `le_gradientWeight`,
`gradientCoef_eq`, `gradientOffset_eq`, `sixteenSlope_true_eq`, `sixteenSlope_false_eq`
(`GradientCoefs.lean`), SymLean's `GridBall.natDiv_eq_div` and `abs_scaledQuotient_sub_le`,
`abs_natDiv_sub_le`, `abs_nodeWord_sub_le`, `nodeWord_lt` (`StageSlots.lean`). The three
programs are brought to the usual notation by rewriting, not by `rfl`: the kernel would unfold
the product with `2^41` on the literal. `abs_sub_gradientStage_slot_le_gradientMode`
(`GradientModeRows.lean`) uses the two statements for the slope row, so that the bound of a
rounded slot holds for every row.

## What stays open

Nothing for the numbers of the slope row. The bound of the size needs
`slopeWeightMax M ≤ (4M+10) 2^11`, which holds for `M ≤ 511`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.SpectralProfile.Eigenpair (sixteenSlope slopeMode)

/-! ### The slope number in the usual notation -/

/-- The slope number for a frequency `f`, a kind `s` and a middle weight `mid`: the five words
with their natural weights, divided by `2^22`, plus `2^41` times the weight that is missing to
`slopeWeightMax M`. The program in the usual notation. -/
theorem slopeCoefOf_eq (N M lit a s f mid : ℕ) :
    slopeCoefOf N M lit a s f mid =
      ((f + 1) * (f + 3) * nodeWord N lit a s (f + 4) +
            4 * (f + 1) * nodeWord N lit a s (f + 2) +
            mid * (2 ^ 64 - nodeWord N lit a s f) +
            4 * (f - 1) * (2 ^ 64 - nodeWord N lit a s (f - 2)) +
            (f - 1) * (f - 3) * nodeWord N lit a s (f - 4)) / 2 ^ 22 +
        (slopeWeightMax M -
          ((f + 1) * (f + 3) + 4 * (f + 1) + mid + 4 * (f - 1) + (f - 1) * (f - 3))) *
          2 ^ 41 := by
  rw [slopeCoefOf]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, GridBall.natDiv_eq_div]

/-- The slope number of the first column: the cosines at the frequency `2m+1` with the middle
weight `2(2m+1)² + 14`. -/
theorem slopeCoef_true (N M lit a m : ℕ) :
    slopeCoef N M lit a true m =
      slopeCoefOf N M lit a 0 (2 * m + 1) (2 * (2 * m + 1) ^ 2 + 14) := by
  rw [slopeCoef, Bool.cond_true]

/-- The slope number of the later columns: the sines at the frequency `2m+2` with the middle
weight `2(2m+2)² + 14`, less one for `m = 0`. -/
theorem slopeCoef_false (N M lit a m : ℕ) :
    slopeCoef N M lit a false m =
      slopeCoefOf N M lit a 1 (2 * m + 2)
        (2 * (2 * m + 2) ^ 2 + 14 - cond (Nat.beq m 0) 1 0) := by
  rw [slopeCoef, Bool.cond_false, Nat.sub_eq]

/-! ### A number of five words -/

/-- The scalar step for five words, in real numbers: if `w₁, …, w₅` are `2^63` plus numbers
within one unit of `2^62 τ₁, …, 2^62 τ₅`, the weights `p₁, …, p₅` are not negative, and `q` is
within one of `(p₁ w₁ + p₂ w₂ + p₃ (2^64 - w₃) + p₄ (2^64 - w₄) + p₅ w₅) / 2^22`, then
`(q - (p₁ + … + p₅) 2^41) / 2^62` is within `((p₁ + … + p₅) / 2^22 + 1) / 2^62` of
`(p₁ τ₁ + p₂ τ₂ - p₃ τ₃ - p₄ τ₄ + p₅ τ₅) / 2^22`. By `abs_scaledQuotient_sub_le` with
`e = p₁ + … + p₅` and `d = 2^22`. -/
theorem abs_five_sub_le {w₁ w₂ w₃ w₄ w₅ p₁ p₂ p₃ p₄ p₅ τ₁ τ₂ τ₃ τ₄ τ₅ q : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hp₄ : 0 ≤ p₄) (hp₅ : 0 ≤ p₅)
    (e₁ : |w₁ - 2 ^ 63 - 2 ^ 62 * τ₁| ≤ 1) (e₂ : |w₂ - 2 ^ 63 - 2 ^ 62 * τ₂| ≤ 1)
    (e₃ : |w₃ - 2 ^ 63 - 2 ^ 62 * τ₃| ≤ 1) (e₄ : |w₄ - 2 ^ 63 - 2 ^ 62 * τ₄| ≤ 1)
    (e₅ : |w₅ - 2 ^ 63 - 2 ^ 62 * τ₅| ≤ 1)
    (hq : |q - (p₁ * w₁ + p₂ * w₂ + p₃ * (2 ^ 64 - w₃) + p₄ * (2 ^ 64 - w₄) + p₅ * w₅) /
      2 ^ 22| ≤ 1) :
    |(q - (p₁ + p₂ + p₃ + p₄ + p₅) * 2 ^ 41) / 2 ^ 62 -
        (p₁ * τ₁ + p₂ * τ₂ - p₃ * τ₃ - p₄ * τ₄ + p₅ * τ₅) / 2 ^ 22| ≤
      ((p₁ + p₂ + p₃ + p₄ + p₅) / 2 ^ 22 + 1) * (1 / 2 ^ 62) := by
  have hX : |p₁ * w₁ + p₂ * w₂ + p₃ * (2 ^ 64 - w₃) + p₄ * (2 ^ 64 - w₄) + p₅ * w₅ -
      (p₁ + p₂ + p₃ + p₄ + p₅) * 2 ^ 63 -
      2 ^ 62 * (p₁ * τ₁ + p₂ * τ₂ - p₃ * τ₃ - p₄ * τ₄ + p₅ * τ₅)| ≤
      p₁ + p₂ + p₃ + p₄ + p₅ := by
    obtain ⟨l₁, u₁⟩ := abs_le.mp e₁
    obtain ⟨l₂, u₂⟩ := abs_le.mp e₂
    obtain ⟨l₃, u₃⟩ := abs_le.mp e₃
    obtain ⟨l₄, u₄⟩ := abs_le.mp e₄
    obtain ⟨l₅, u₅⟩ := abs_le.mp e₅
    have a1 := mul_le_mul_of_nonneg_left l₁ hp₁
    have a2 := mul_le_mul_of_nonneg_left u₁ hp₁
    have b1 := mul_le_mul_of_nonneg_left l₂ hp₂
    have b2 := mul_le_mul_of_nonneg_left u₂ hp₂
    have c1 := mul_le_mul_of_nonneg_left l₃ hp₃
    have c2 := mul_le_mul_of_nonneg_left u₃ hp₃
    have d1 := mul_le_mul_of_nonneg_left l₄ hp₄
    have d2 := mul_le_mul_of_nonneg_left u₄ hp₄
    have f1 := mul_le_mul_of_nonneg_left l₅ hp₅
    have f2 := mul_le_mul_of_nonneg_left u₅ hp₅
    rw [abs_le]
    constructor <;> linarith
  have h := abs_scaledQuotient_sub_le (P := 2 ^ 62) (by positivity) (by positivity) hX hq
  rw [mul_div_cancel_left₀ (p₁ * τ₁ + p₂ * τ₂ - p₃ * τ₃ - p₄ * τ₄ + p₅ * τ₅) (by positivity)]
    at h
  have e : (p₁ + p₂ + p₃ + p₄ + p₅) * (2 : ℝ) ^ 63 / 2 ^ 22 =
      (p₁ + p₂ + p₃ + p₄ + p₅) * 2 ^ 41 := by ring
  rw [e] at h
  exact h

/-- **A number of five words.** For words `W₁, …, W₅` with `W₃, W₄ ≤ 2^64` that are `2^63` plus
numbers within one unit of `2^62 τ₁, …, 2^62 τ₅`, natural weights `p₁, …, p₅` and a natural
number `E` with `p₁ + … + p₅ + E = K`: the number
`(p₁ W₁ + p₂ W₂ + p₃ (2^64 - W₃) + p₄ (2^64 - W₄) + p₅ W₅) / 2^22 + E 2^41`, minus `K 2^41` and
over `2^62`, is within `(K / 2^22 + 1) / 2^62` of
`(p₁ τ₁ + p₂ τ₂ - p₃ τ₃ - p₄ τ₄ + p₅ τ₅) / 2^22`. By `abs_five_sub_le` and
`abs_natDiv_sub_le`. Twin of `abs_threeWord_sub_le`. -/
theorem abs_fiveWord_sub_le {W₁ W₂ W₃ W₄ W₅ p₁ p₂ p₃ p₄ p₅ E K : ℕ} {τ₁ τ₂ τ₃ τ₄ τ₅ : ℝ}
    (h₃ : W₃ ≤ 2 ^ 64) (h₄ : W₄ ≤ 2 ^ 64) (hE : p₁ + p₂ + p₃ + p₄ + p₅ + E = K)
    (e₁ : |(W₁ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₁| ≤ 1) (e₂ : |(W₂ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₂| ≤ 1)
    (e₃ : |(W₃ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₃| ≤ 1) (e₄ : |(W₄ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₄| ≤ 1)
    (e₅ : |(W₅ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₅| ≤ 1) :
    |((((p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅) / 2 ^ 22 +
            E * 2 ^ 41 : ℕ) : ℤ) - ((K * 2 ^ 41 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        (p₁ * τ₁ + p₂ * τ₂ - p₃ * τ₃ - p₄ * τ₄ + p₅ * τ₅) / 2 ^ 22| ≤
      ((K : ℝ) / 2 ^ 22 + 1) * (1 / 2 ^ 62) := by
  have hq := abs_natDiv_sub_le
    (p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅) (2 ^ 22)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h₃, Nat.cast_sub h₄,
    Nat.cast_pow] at hq
  have h := abs_five_sub_le (Nat.cast_nonneg p₁) (Nat.cast_nonneg p₂) (Nat.cast_nonneg p₃)
    (Nat.cast_nonneg p₄) (Nat.cast_nonneg p₅) e₁ e₂ e₃ e₄ e₅ hq
  have hER : (p₁ : ℝ) + p₂ + p₃ + p₄ + p₅ + E = K := by exact_mod_cast hE
  have hS : (p₁ : ℝ) + p₂ + p₃ + p₄ + p₅ ≤ K := by
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith
  have e : ((((p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅) /
        2 ^ 22 + E * 2 ^ 41 : ℕ) : ℤ) - ((K * 2 ^ 41 : ℕ) : ℤ) : ℝ) =
      (((p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅) / 2 ^ 22 :
        ℕ) : ℝ) - ((p₁ : ℝ) + p₂ + p₃ + p₄ + p₅) * 2 ^ 41 := by
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linarith
  rw [e]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hS (by positivity)) (by norm_num)) (by positivity)

/-- A quotient by `2^22` plus `E 2^41` is within `K 2^41` of `K 2^41`, for a number `S` that is
at most `P 2^64` and `P + E = K`. The statement has four variables, so that `omega` does not
see the five products of weights and words. -/
theorem natAbs_quotient_add_sub_le {S P E K : ℕ} (hS : S ≤ P * 2 ^ 64) (hE : P + E = K) :
    (((S / 2 ^ 22 + E * 2 ^ 41 : ℕ) : ℤ) - ((K * 2 ^ 41 : ℕ) : ℤ)).natAbs ≤ K * 2 ^ 41 := by
  omega

/-- A number of five words is within `K 2^41` of `K 2^41`, for words `W₁, W₂, W₅` below `2^64`
and `p₁ + … + p₅ + E = K`. The five products are at most `p₁, …, p₅` times `2^64`. Twin of
`natAbs_threeWord_sub_le`. -/
theorem natAbs_fiveWord_sub_le {W₁ W₂ W₃ W₄ W₅ p₁ p₂ p₃ p₄ p₅ E K : ℕ} (h₁ : W₁ < 2 ^ 64)
    (h₂ : W₂ < 2 ^ 64) (h₅ : W₅ < 2 ^ 64) (hE : p₁ + p₂ + p₃ + p₄ + p₅ + E = K) :
    ((((p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅) / 2 ^ 22 +
        E * 2 ^ 41 : ℕ) : ℤ) - ((K * 2 ^ 41 : ℕ) : ℤ)).natAbs ≤ K * 2 ^ 41 := by
  have a₁ : p₁ * W₁ ≤ p₁ * 2 ^ 64 := Nat.mul_le_mul_left p₁ h₁.le
  have a₂ : p₂ * W₂ ≤ p₂ * 2 ^ 64 := Nat.mul_le_mul_left p₂ h₂.le
  have a₃ : p₃ * (2 ^ 64 - W₃) ≤ p₃ * 2 ^ 64 := Nat.mul_le_mul_left p₃ (Nat.sub_le _ _)
  have a₄ : p₄ * (2 ^ 64 - W₄) ≤ p₄ * 2 ^ 64 := Nat.mul_le_mul_left p₄ (Nat.sub_le _ _)
  have a₅ : p₅ * W₅ ≤ p₅ * 2 ^ 64 := Nat.mul_le_mul_left p₅ h₅.le
  have hS : p₁ * W₁ + p₂ * W₂ + p₃ * (2 ^ 64 - W₃) + p₄ * (2 ^ 64 - W₄) + p₅ * W₅ ≤
      (p₁ + p₂ + p₃ + p₄ + p₅) * 2 ^ 64 := by
    have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a₁ a₂) a₃) a₄) a₅
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at h
    exact h
  exact natAbs_quotient_add_sub_le hS hE

/-! ### The sum of the weights -/

/-- The five natural weights of the slope number of the first column add up to at most
`slopeWeightMax M`, for `m ≤ M`: the sum is `4f² + 8f + 20` at `f = 2m+1 ≤ 2M+2`. For `m = 0`
by evaluation, and for `m ≥ 1` the natural differences are exact. -/
theorem slopeWeightSum_true_le {M m : ℕ} (hm : m ≤ M) :
    (2 * m + 1 + 1) * (2 * m + 1 + 3) + 4 * (2 * m + 1 + 1) + (2 * (2 * m + 1) ^ 2 + 14) +
        4 * (2 * m + 1 - 1) + (2 * m + 1 - 1) * (2 * m + 1 - 3) ≤ slopeWeightMax M := by
  have hf : 2 * m + 1 ≤ 2 * M + 2 := by omega
  have e : (2 * m + 1 + 1) * (2 * m + 1 + 3) + 4 * (2 * m + 1 + 1) +
      (2 * (2 * m + 1) ^ 2 + 14) + 4 * (2 * m + 1 - 1) + (2 * m + 1 - 1) * (2 * m + 1 - 3) =
      4 * (2 * m + 1) ^ 2 + 8 * (2 * m + 1) + 20 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (n + 1) + 1 - 1 = 2 * n + 2 from by omega,
        show 2 * (n + 1) + 1 - 3 = 2 * n from by omega]
      ring
  rw [e, slopeWeightMax]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hf 2))
    (Nat.mul_le_mul_left 8 hf)) 20

/-- The five natural weights of the slope number of the later columns add up to at most
`slopeWeightMax M`, for `m ≤ M`: the sum is `4f² + 8f + 20` at `f = 2m+2 ≤ 2M+2`. For `m = 0`
the middle weight is `21` and the fifth weight is the natural number `0`, and the sum is `52`
by evaluation; for `m ≥ 1` the natural differences are exact. -/
theorem slopeWeightSum_false_le {M m : ℕ} (hm : m ≤ M) :
    (2 * m + 2 + 1) * (2 * m + 2 + 3) + 4 * (2 * m + 2 + 1) +
        (2 * (2 * m + 2) ^ 2 + 14 - cond (Nat.beq m 0) 1 0) + 4 * (2 * m + 2 - 1) +
        (2 * m + 2 - 1) * (2 * m + 2 - 3) ≤ slopeWeightMax M := by
  have hf : 2 * m + 2 ≤ 2 * M + 2 := by omega
  have e : (2 * m + 2 + 1) * (2 * m + 2 + 3) + 4 * (2 * m + 2 + 1) +
      (2 * (2 * m + 2) ^ 2 + 14 - cond (Nat.beq m 0) 1 0) + 4 * (2 * m + 2 - 1) +
      (2 * m + 2 - 1) * (2 * m + 2 - 3) = 4 * (2 * m + 2) ^ 2 + 8 * (2 * m + 2) + 20 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [Bool.eq_false_iff.mpr (fun h ↦ Nat.add_one_ne_zero n (Nat.beq_eq.mp h)),
        Bool.cond_false, Nat.sub_zero,
        show 2 * (n + 1) + 2 - 1 = 2 * n + 3 from by omega,
        show 2 * (n + 1) + 2 - 3 = 2 * n + 1 from by omega]
      ring
  rw [e, slopeWeightMax]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hf 2))
    (Nat.mul_le_mul_left 8 hf)) 20

/-! ### The slope number for a frequency and a middle weight -/

/-- The five-term combination of a function `τ` with the natural weights and frequencies of
the program at the frequency `f` and the middle weight `mid`:
`(f+1)(f+3) τ((f+4)β) + 4(f+1) τ((f+2)β) - mid τ(fβ) - 4(f-1) τ((f-2)β)
+ (f-1)(f-3) τ((f-4)β)`, every weight and frequency a natural number, with natural
subtraction, cast to the real numbers. -/
def slopeWordsCombination (τ : ℝ → ℝ) (f mid : ℕ) (β : ℝ) : ℝ :=
  (((f + 1) * (f + 3) : ℕ) : ℝ) * τ (((f + 4 : ℕ) : ℝ) * β) +
    ((4 * (f + 1) : ℕ) : ℝ) * τ (((f + 2 : ℕ) : ℝ) * β) - (mid : ℝ) * τ ((f : ℝ) * β) -
    ((4 * (f - 1) : ℕ) : ℝ) * τ (((f - 2 : ℕ) : ℝ) * β) +
    (((f - 1) * (f - 3) : ℕ) : ℝ) * τ (((f - 4 : ℕ) : ℝ) * β)

/-- **The slope number for a frequency and a middle weight**, minus `slopeWeightMax M * 2^41`
and over `2^62`, is within `(slopeWeightMax M / 2^22 + 1) / 2^62` of the combination of the
cosines (`s = 0`) or the sines (`s = 1`) with its own natural weights, over `2^22`: for every
`N > 0`, every sound literal, every node `a`, and every `f`, `mid` whose five weights add up to
at most `slopeWeightMax M`. By `abs_fiveWord_sub_le` with the five words of the number. -/
theorem abs_slopeCoefOf_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    {f mid : ℕ}
    (hW : (f + 1) * (f + 3) + 4 * (f + 1) + mid + 4 * (f - 1) + (f - 1) * (f - 3) ≤
      slopeWeightMax M) :
    |((slopeCoefOf N M lit a 0 f mid : ℤ) - ((slopeWeightMax M * 2 ^ 41 : ℕ) : ℤ) : ℝ) /
          2 ^ 62 -
        slopeWordsCombination Real.cos f mid (a * Real.pi / (2 * N)) / 2 ^ 22| ≤
        ((slopeWeightMax M : ℝ) / 2 ^ 22 + 1) * (1 / 2 ^ 62) ∧
      |((slopeCoefOf N M lit a 1 f mid : ℤ) - ((slopeWeightMax M * 2 ^ 41 : ℕ) : ℤ) : ℝ) /
            2 ^ 62 -
        slopeWordsCombination Real.sin f mid (a * Real.pi / (2 * N)) / 2 ^ 22| ≤
        ((slopeWeightMax M : ℝ) / 2 ^ 22 + 1) * (1 / 2 ^ 62) := by
  have w₁ := abs_nodeWord_sub_le hN hlit a (f + 4)
  have w₂ := abs_nodeWord_sub_le hN hlit a (f + 2)
  have w₃ := abs_nodeWord_sub_le hN hlit a f
  have w₄ := abs_nodeWord_sub_le hN hlit a (f - 2)
  have w₅ := abs_nodeWord_sub_le hN hlit a (f - 4)
  rw [Int.cast_natCast, Int.cast_natCast] at w₁ w₂ w₃ w₄ w₅
  rw [slopeCoefOf_eq, slopeCoefOf_eq, slopeWordsCombination, slopeWordsCombination]
  exact ⟨abs_fiveWord_sub_le (nodeWord_lt N lit a 0 f).le (nodeWord_lt N lit a 0 (f - 2)).le
      (Nat.add_sub_of_le hW) w₁.1 w₂.1 w₃.1 w₄.1 w₅.1,
    abs_fiveWord_sub_le (nodeWord_lt N lit a 1 f).le (nodeWord_lt N lit a 1 (f - 2)).le
      (Nat.add_sub_of_le hW) w₁.2 w₂.2 w₃.2 w₄.2 w₅.2⟩

/-! ### The weights of the program give the five words -/

/-- A five-term combination from five weights and five frequencies that are those of the
five-term combination at the frequency `f`. -/
theorem fiveTerm_congr {τ : ℝ → ℝ} {f β p₁ p₂ p₃ p₄ p₅ k₁ k₂ k₃ k₄ k₅ : ℝ}
    (h₁ : p₁ = (f + 1) * (f + 3)) (h₂ : p₂ = 4 * (f + 1)) (h₃ : p₃ = 2 * f ^ 2 + 14)
    (h₄ : p₄ = 4 * (f - 1)) (h₅ : p₅ = (f - 1) * (f - 3))
    (g₁ : k₁ = f + 4) (g₂ : k₂ = f + 2) (g₃ : k₃ = f) (g₄ : k₄ = f - 2) (g₅ : k₅ = f - 4) :
    p₁ * τ (k₁ * β) + p₂ * τ (k₂ * β) - p₃ * τ (k₃ * β) - p₄ * τ (k₄ * β) + p₅ * τ (k₅ * β) =
      (f + 1) * (f + 3) * τ ((f + 4) * β) + 4 * (f + 1) * τ ((f + 2) * β) -
        (2 * f ^ 2 + 14) * τ (f * β) - 4 * (f - 1) * τ ((f - 2) * β) +
        (f - 1) * (f - 3) * τ ((f - 4) * β) := by
  rw [h₁, h₂, h₃, h₄, h₅, g₁, g₂, g₃, g₄, g₅]

/-- The five words of the cosine mode `m = 0`: `8 cos 5β + 8 cos 3β - 16 cos β`. The last two
weights are zero. -/
theorem sixteenSlope_true_zero (β : ℝ) :
    sixteenSlope true 0 β =
      8 * Real.cos (5 * β) + 8 * Real.cos (3 * β) - 16 * Real.cos β := by
  rw [sixteenSlope, ite_eq_left (rfl : true = true), Nat.cast_zero,
    show (2 * (0 : ℝ) + 5) * β = 5 * β by ring, show (2 * (0 : ℝ) + 3) * β = 3 * β by ring,
    show (2 * (0 : ℝ) + 1) * β = β by ring]
  ring

/-- The five words of the cosine mode `m = 1`: `24 cos 7β + 16 cos 5β - 32 cos 3β - 8 cos β`.
The last weight is zero. -/
theorem sixteenSlope_true_one (β : ℝ) :
    sixteenSlope true 1 β =
      24 * Real.cos (7 * β) + 16 * Real.cos (5 * β) - 32 * Real.cos (3 * β) -
        8 * Real.cos β := by
  rw [sixteenSlope, ite_eq_left (rfl : true = true), Nat.cast_one,
    show (2 * (1 : ℝ) + 5) * β = 7 * β by ring, show (2 * (1 : ℝ) + 3) * β = 5 * β by ring,
    show (2 * (1 : ℝ) + 1) * β = 3 * β by ring, show (2 * (1 : ℝ) - 1) * β = β by ring]
  ring

/-- The five words of the sine mode `m = 0`: `15 sin 6β + 12 sin 4β - 21 sin 2β`. The fourth
term has `sin 0 = 0`, and the fifth is `(-1) sin(-2β) = sin 2β`, which makes the middle weight
`21`. -/
theorem sixteenSlope_false_zero (β : ℝ) :
    sixteenSlope false 0 β =
      15 * Real.sin (6 * β) + 12 * Real.sin (4 * β) - 21 * Real.sin (2 * β) := by
  rw [sixteenSlope, ite_eq_right (by decide : ¬false = true), Nat.cast_zero,
    show (2 * (0 : ℝ) + 6) * β = 6 * β by ring, show (2 * (0 : ℝ) + 4) * β = 4 * β by ring,
    show (2 * (0 : ℝ) + 2) * β = 2 * β by ring, show 2 * (0 : ℝ) * β = 0 by ring,
    show (2 * (0 : ℝ) - 2) * β = -(2 * β) by ring, Real.sin_zero, Real.sin_neg]
  ring

/-- The combination of the cosines with the natural weights of the program at the frequency
`1` and the middle weight `16`: `8 cos 5β + 8 cos 3β - 16 cos β`. The natural differences
`1 - 1`, `1 - 3` are zero. -/
theorem slopeWordsCombination_cos_one (β : ℝ) :
    slopeWordsCombination Real.cos 1 16 β =
      8 * Real.cos (5 * β) + 8 * Real.cos (3 * β) - 16 * Real.cos β := by
  norm_num [slopeWordsCombination]

/-- The combination of the cosines with the natural weights of the program at the frequency
`3` and the middle weight `32`: `24 cos 7β + 16 cos 5β - 32 cos 3β - 8 cos β`. The natural
difference `3 - 3` is zero. -/
theorem slopeWordsCombination_cos_three (β : ℝ) :
    slopeWordsCombination Real.cos 3 32 β =
      24 * Real.cos (7 * β) + 16 * Real.cos (5 * β) - 32 * Real.cos (3 * β) -
        8 * Real.cos β := by
  have c1 : (((3 + 1) * (3 + 3) : ℕ) : ℝ) = 24 := by norm_num
  have c2 : ((3 + 4 : ℕ) : ℝ) = 7 := by norm_num
  have c3 : ((4 * (3 + 1) : ℕ) : ℝ) = 16 := by norm_num
  have c4 : ((3 + 2 : ℕ) : ℝ) = 5 := by norm_num
  have c5 : ((32 : ℕ) : ℝ) = 32 := by norm_num
  have c6 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have c7 : ((4 * (3 - 1) : ℕ) : ℝ) = 8 := by norm_num
  have c8 : ((3 - 2 : ℕ) : ℝ) = 1 := by norm_num
  have c9 : (((3 - 1) * (3 - 3) : ℕ) : ℝ) = 0 := by norm_num
  rw [slopeWordsCombination, c1, c2, c3, c4, c5, c6, c7, c8, one_mul β, c9]
  ring

/-- The combination of the sines with the natural weights of the program at the frequency `2`
and the middle weight `21`: `15 sin 6β + 12 sin 4β - 21 sin 2β`. The fourth term has
`sin 0 = 0`, and the natural difference `2 - 3` is zero. -/
theorem slopeWordsCombination_sin_two (β : ℝ) :
    slopeWordsCombination Real.sin 2 21 β =
      15 * Real.sin (6 * β) + 12 * Real.sin (4 * β) - 21 * Real.sin (2 * β) := by
  norm_num [slopeWordsCombination]

/-- **The natural weights of the cosines give the five words**: for every `m` and `β`, the
combination of the cosines with the natural weights of the program at `f = 2m+1` and the
middle weight `2f² + 14` is `sixteenSlope true m β`. For `m = 0` and `m = 1` by the two
explicit forms; for `m ≥ 2` the natural differences are exact (`fiveTerm_congr`). -/
theorem slopeWordsCombination_cos (m : ℕ) (β : ℝ) :
    slopeWordsCombination Real.cos (2 * m + 1) (2 * (2 * m + 1) ^ 2 + 14) β =
      sixteenSlope true m β := by
  obtain rfl | rfl | h2 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · rw [sixteenSlope_true_zero]
    exact slopeWordsCombination_cos_one β
  · rw [sixteenSlope_true_one]
    exact slopeWordsCombination_cos_three β
  · rw [sixteenSlope_true_eq, slopeWordsCombination]
    exact fiveTerm_congr (τ := Real.cos) (f := 2 * (m : ℝ) + 1) (β := β)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m + 1)]; push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m + 1),
        Nat.cast_sub (by omega : 3 ≤ 2 * m + 1)]; push_cast; ring)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by rw [Nat.cast_sub (by omega : 2 ≤ 2 * m + 1)]; push_cast; ring)
      (by rw [Nat.cast_sub (by omega : 4 ≤ 2 * m + 1)]; push_cast; ring)

/-- **The natural weights of the sines give the five words**: for every `m` and `β`, the
combination of the sines with the natural weights of the program at `f = 2m+2` and the middle
weight `2f² + 14`, less one for `m = 0`, is `sixteenSlope false m β`. For `m = 0` by the two
explicit forms; for `m ≥ 1` the natural differences are exact (`fiveTerm_congr`). -/
theorem slopeWordsCombination_sin (m : ℕ) (β : ℝ) :
    slopeWordsCombination Real.sin (2 * m + 2)
        (2 * (2 * m + 2) ^ 2 + 14 - cond (Nat.beq m 0) 1 0) β =
      sixteenSlope false m β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [sixteenSlope_false_zero]
    exact slopeWordsCombination_sin_two β
  · rw [Bool.eq_false_iff.mpr (fun h ↦ hm.ne' (Nat.beq_eq.mp h)), Bool.cond_false,
      Nat.sub_zero, sixteenSlope_false_eq, slopeWordsCombination]
    exact fiveTerm_congr (τ := Real.sin) (f := 2 * (m : ℝ) + 2) (β := β)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]; push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m + 2),
        Nat.cast_sub (by omega : 3 ≤ 2 * m + 2)]; push_cast; ring)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by rw [Nat.cast_sub (by omega : 2 ≤ 2 * m + 2)]; push_cast; ring)
      (by rw [Nat.cast_sub (by omega : 4 ≤ 2 * m + 2)]; push_cast; ring)

/-! ### The slope row -/

/-- **The slope number** minus its offset `slopeWeightMax M * 2^41`, over `2^62`, is within
`(slopeWeightMax M / 2^22 + 1) / 2^62` of the five words of the radial mode over `2^22`, at the
node `a π/(2N)`: for the first column (cosines) and the later columns (sines), for every
`N > 0`, every sound literal and `m ≤ M`. By `abs_slopeCoefOf_sub_le` and the two identities of
the natural weights. -/
theorem abs_slopeCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    {m : ℕ} (hm : m ≤ M) :
    |((slopeCoef N M lit a true m : ℤ) - ((slopeWeightMax M * 2 ^ 41 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        sixteenSlope true m (a * Real.pi / (2 * N)) / 2 ^ 22| ≤
        ((slopeWeightMax M : ℝ) / 2 ^ 22 + 1) * (1 / 2 ^ 62) ∧
      |((slopeCoef N M lit a false m : ℤ) - ((slopeWeightMax M * 2 ^ 41 : ℕ) : ℤ) : ℝ) /
            2 ^ 62 -
        sixteenSlope false m (a * Real.pi / (2 * N)) / 2 ^ 22| ≤
        ((slopeWeightMax M : ℝ) / 2 ^ 22 + 1) * (1 / 2 ^ 62) := by
  constructor
  · have h := (abs_slopeCoefOf_sub_le hN hlit a (slopeWeightSum_true_le hm)).1
    rw [slopeWordsCombination_cos] at h
    rw [slopeCoef_true]
    exact h
  · have h := (abs_slopeCoefOf_sub_le hN hlit a (slopeWeightSum_false_le hm)).2
    rw [slopeWordsCombination_sin] at h
    rw [slopeCoef_false]
    exact h

/-- The slope number is within `slopeWeightMax M * 2^41` of its offset
`slopeWeightMax M * 2^41`, for every literal, both kinds of columns and `m ≤ M`. By
`natAbs_fiveWord_sub_le`: a word is below `2^64`. -/
theorem natAbs_slopeCoef_sub_le (N lit a : ℕ) (first : Bool) {M m : ℕ} (hm : m ≤ M) :
    ((slopeCoef N M lit a first m : ℤ) - ((slopeWeightMax M * 2 ^ 41 : ℕ) : ℤ)).natAbs ≤
      slopeWeightMax M * 2 ^ 41 := by
  cases first
  · rw [slopeCoef_false, slopeCoefOf_eq]
    exact natAbs_fiveWord_sub_le (nodeWord_lt _ _ _ _ _) (nodeWord_lt _ _ _ _ _)
      (nodeWord_lt _ _ _ _ _) (Nat.add_sub_of_le (slopeWeightSum_false_le hm))
  · rw [slopeCoef_true, slopeCoefOf_eq]
    exact natAbs_fiveWord_sub_le (nodeWord_lt _ _ _ _ _) (nodeWord_lt _ _ _ _ _)
      (nodeWord_lt _ _ _ _ _) (Nat.add_sub_of_le (slopeWeightSum_true_le hm))

/-- **The number of a term of the slope row** is within `gradientWeight M / 2^62` of
`gradientMode`: for every `N > 0`, every sound literal, every node `a`, the row `t ≠ 0`,
`c = 1` and every term `k < stageCount M 1`. This is the row that `abs_gradientCoef_sub_le`
leaves out. By `abs_slopeCoef_sub_le`. -/
theorem abs_gradientCoef_sub_le_slope {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {t k : ℕ} (ht : t ≠ 0) (hk : k < stageCount M 1) :
    |((gradientCoef N M lit a t 1 k : ℤ) - (gradientOffset M t 1 : ℤ) : ℝ) / 2 ^ 62 -
        gradientMode N M a t 1 k| ≤ gradientWeight M * (1 / 2 ^ 62) := by
  rw [stageCount_eq, ite_eq_right (by decide : ¬(1 : ℕ) = 2)] at hk
  obtain ⟨-, -, hWl⟩ := le_gradientWeight M
  have h62 : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  rw [gradientCoef_eq, gradientOffset_eq, gradientMode, ite_eq_right ht, ite_eq_right ht,
    ite_eq_right ht, ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_left (rfl : (1 : ℕ) = 1),
    ite_eq_left (rfl : (1 : ℕ) = 1), slopeMode]
  by_cases hkM : k < M
  · rw [ite_eq_left hkM, ite_eq_left hkM]
    exact (abs_slopeCoef_sub_le hN hlit a hkM.le).2.trans (mul_le_mul_of_nonneg_right hWl h62)
  · rw [ite_eq_right hkM, ite_eq_right hkM]
    exact (abs_slopeCoef_sub_le hN hlit a (by omega : k - M ≤ M)).1.trans
      (mul_le_mul_of_nonneg_right hWl h62)

/-- **The bound of the offset-free numbers of the slope row**: for every literal, every node
`a`, the row `t ≠ 0`, `c = 1`, every term `k < stageCount M 1` and every `M` with
`slopeWeightMax M ≤ (4M+10) 2^11`, the number `gradientCoef` minus `gradientOffset` is at most
`(4M+10) 2^52` in absolute value. This is the row that `natAbs_gradientCoef_sub_le` leaves
out. By `natAbs_slopeCoef_sub_le`. -/
theorem natAbs_gradientCoef_sub_le_slope {N M lit : ℕ} (a : ℕ) {t k : ℕ} (ht : t ≠ 0)
    (hM : slopeWeightMax M ≤ (4 * M + 10) * 2 ^ 11) (hk : k < stageCount M 1) :
    ((gradientCoef N M lit a t 1 k : ℤ) - (gradientOffset M t 1 : ℤ)).natAbs ≤
      (4 * M + 10) * 2 ^ 52 := by
  rw [stageCount_eq, ite_eq_right (by decide : ¬(1 : ℕ) = 2)] at hk
  have hS : slopeWeightMax M * 2 ^ 41 ≤ (4 * M + 10) * 2 ^ 52 := by omega
  rw [gradientCoef_eq, gradientOffset_eq, ite_eq_right ht, ite_eq_right ht,
    ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_left (rfl : (1 : ℕ) = 1)]
  by_cases hkM : k < M
  · rw [ite_eq_left hkM]
    exact (natAbs_slopeCoef_sub_le N lit a false hkM.le).trans hS
  · rw [ite_eq_right hkM]
    exact (natAbs_slopeCoef_sub_le N lit a true (by omega : k - M ≤ M)).trans hS

end NavierStokes.Nonuniqueness.Exact.OddFields
