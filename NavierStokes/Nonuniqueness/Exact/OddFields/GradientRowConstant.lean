/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientMatrix
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowBound
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.QuarterSinMomentBound

/-!
# A bound of the constant of the row form with five rows

## Motivation

The kernel program for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) works with rounded rows. The row form with five rows at the rounding
errors is at most `rowFormFiveConstant L · ε²` (`rowFormFive_le_of_abs_le`,
`Exact/OddFields/GradientRowBound.lean`). The constant is a finite sum of absolute values of
Gram numbers. How large is it?

## The idea

The constant is `∑_{l<L} 2 μ_l/(4l+3) + ∑_{l,k<L} (|angularGram 2 l k| + |swirlGradientGram l k|)`
with `μ_l = (2l+1)(2l+2)`. Each part is bounded term by term.

* `2 μ_l/(4l+3) ≤ 2l+2`, because `2 (2l+1) ≤ 4l+3`. For `l < L` this is at most `2L`.
* The moments `m_i = 1/(1-4i²)` of the quarter sine rule are at most `1` in absolute value: the
  moment is `1` at `i = 0`, and the denominator is at most `-3` for `i ≥ 1`. So
  `|angularGram 2 l k| = |m_|l-k| - m_(l+k+2)|/2 ≤ 1`.
* The Gram number of the regular quotients is a sum of the numbers `1/(2j-1)` over
  `|l-k| < j ≤ l+k+2` (`evenSineQuotientGram_eq_sum_Ioc`). Each term is in `[0, 1]` and there are
  at most `l+k+2` of them. So `|swirlGradientGram l k| ≤ (2l+2)(2k+2) + (l+k+2)`, which is at
  most `4L² + 2L` for `l, k < L`.

The sum is at most `L · 2L + L² (1 + 4L² + 2L) = L² (4L² + 2L + 3)`. At `L = 150` this is
`2 031 817 500`, below `2³¹ = 2 147 483 648`.

## Main results

* `evenSineQuotientGram_nonneg`, `evenSineQuotientGram_le` (scope: all `l`, `k`):
  `0 ≤ evenSineQuotientGram l k ≤ l + k + 2`.
* `abs_angularGram_two_le_one`, `abs_swirlGradientGram_le` (all `l`, `k`): the two Gram numbers
  of the swirl are at most `1` and `(2l+2)(2k+2) + (l+k+2)` in absolute value.
* `two_mul_angularEigenvalue_div_le` (all `L`, all columns): `2 μ_l/(4l+3) ≤ 2l+2`.
* `rowFormFiveConstant_le` (all `L`): `rowFormFiveConstant L ≤ L² (4L² + 2L + 3)`.
* `rowFormFiveConstant_le_two_pow` (one example, `L = 150`): `rowFormFiveConstant 150 ≤ 2³¹`.

## Relations

Uses `rowFormFiveConstant` (`Exact/OddFields/GradientRowBound.lean`), `angularGram`
(`Exact/OddFields/StageValues.lean`), `swirlGradientGram` (`Exact/OddFields/GradientRowForm.lean`),
`evenSineQuotientGram_eq_sum_Ioc` (`Exact/OddFields/GradientMatrix.lean`),
`angularEigenvalue` (`Profile/Eigenpair/AngularEigenfunction.lean`), PDEAtlas's
`PDE.Analysis.quarterSinMoment`, its bound `PDE.Analysis.abs_quarterSinMoment_le_one`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/QuarterSinMomentBound.lean`) and
Mathlib's `Finset.sum_le_card_nsmul`, `Nat.card_Ioc`.
`rowFormFiveConstant_le_two_pow` is for the instance of the gradient bound of the 25 odd inverse
fields (`ExactCert/OddFields/GradientFinal.lean`), with `rowFormFive_le_of_abs_le`.

## What stays open

The bound is not sharp: the true value of the constant at `L = 150` is smaller, and it is not
computed here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.Analysis Finset

/-! ### The Gram numbers of the swirl -/

/-- A term `1/(2j-1)` of the interval form of `evenSineQuotientGram` is in `[0, 1]`, for every
`j` in an interval `(d, n]` of natural numbers: `j ≥ 1`, so `2j - 1 ≥ 1`. -/
private theorem odd_reciprocal_mem_of_mem_Ioc {d n j : ℕ} (hj : j ∈ Ioc d n) :
    0 ≤ 1 / (2 * (j : ℝ) - 1) ∧ 1 / (2 * (j : ℝ) - 1) ≤ 1 := by
  have hj1 : 1 ≤ j := Nat.succ_le_of_lt ((Nat.zero_le d).trans_lt (mem_Ioc.mp hj).1)
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hpos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith [h1]
  exact ⟨div_nonneg zero_le_one hpos.le, (div_le_one hpos).mpr (by linarith [h1])⟩

/-- **The Gram numbers of the regular quotients are nonnegative**, for all `l`, `k`: every term
of the interval form `∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)` is nonnegative. -/
theorem evenSineQuotientGram_nonneg (l k : ℕ) : 0 ≤ evenSineQuotientGram l k := by
  rw [evenSineQuotientGram_eq_sum_Ioc]
  exact sum_nonneg fun j hj ↦ (odd_reciprocal_mem_of_mem_Ioc hj).1

/-- **A bound of the Gram numbers of the regular quotients**, for all `l`, `k`:
`evenSineQuotientGram l k ≤ l + k + 2`. The interval form has `l + k + 2 - |l-k|` terms, and
each is at most `1`. -/
theorem evenSineQuotientGram_le (l k : ℕ) : evenSineQuotientGram l k ≤ (l : ℝ) + k + 2 := by
  have h := sum_le_card_nsmul (Ioc (max l k - min l k) (l + k + 2))
    (fun j : ℕ ↦ 1 / (2 * (j : ℝ) - 1)) 1 fun j hj ↦ (odd_reciprocal_mem_of_mem_Ioc hj).2
  rw [Nat.card_Ioc, nsmul_eq_mul, mul_one] at h
  rw [evenSineQuotientGram_eq_sum_Ioc]
  exact h.trans (by exact_mod_cast Nat.sub_le (l + k + 2) (max l k - min l k))

/-- **The Gram numbers of the swirl sines are at most one in absolute value**, for all `l`,
`k`: `|angularGram 2 l k| ≤ 1`. The number is half the difference of two moments of the quarter
sine rule (`PDE.Analysis.abs_quarterSinMoment_le_one`). -/
theorem abs_angularGram_two_le_one (l k : ℕ) : |angularGram 2 l k| ≤ 1 := by
  have hG : angularGram 2 l k = (quarterSinMoment (max l k - min l k) -
      quarterSinMoment (l + k + 2)) / 2 := rfl
  obtain ⟨h1l, h1u⟩ := abs_le.mp (abs_quarterSinMoment_le_one (max l k - min l k))
  obtain ⟨h2l, h2u⟩ := abs_le.mp (abs_quarterSinMoment_le_one (l + k + 2))
  rw [hG, abs_le]
  constructor <;> linarith [h1l, h1u, h2l, h2u]

/-- **A bound of the Gram numbers of the three tangential swirl entries**, for all `l`, `k`:
`|swirlGradientGram l k| ≤ (2l+2)(2k+2) + (l + k + 2)`. The moment part is
`(2l+2)(2k+2)/2` times a sum of two moments of absolute value at most `1`, and the Gram number
of the regular quotients is in `[0, l + k + 2]`. -/
theorem abs_swirlGradientGram_le (l k : ℕ) :
    |swirlGradientGram l k| ≤ (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) + ((l : ℝ) + k + 2) := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp (abs_quarterSinMoment_le_one (max l k - min l k))
  obtain ⟨h2l, h2u⟩ := abs_le.mp (abs_quarterSinMoment_le_one (l + k + 2))
  have hE0 := evenSineQuotientGram_nonneg l k
  have hE1 := evenSineQuotientGram_le l k
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  rw [swirlGradientGram, ← hc, abs_le]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h1u hc0, mul_le_mul_of_nonneg_left h1l hc0,
      mul_le_mul_of_nonneg_left h2u hc0, mul_le_mul_of_nonneg_left h2l hc0, hE0, hE1]

/-! ### The constant -/

/-- **The weight of the meridional part in one column**, for every `L` and every column `l`:
`2 μ_l/(4l+3) ≤ 2l + 2` with `μ_l = (2l+1)(2l+2)`, because `2 (2l+1) ≤ 4l+3`. -/
theorem two_mul_angularEigenvalue_div_le {L : ℕ} (l : Fin L) :
    2 * angularEigenvalue l / (4 * (l : ℝ) + 3) ≤ 2 * (l : ℝ) + 2 := by
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 4 * (l : ℝ) + 3 := by positivity
  rw [angularEigenvalue, div_le_iff₀ hd]
  nlinarith [hl]

/-- **A bound of the constant of the row form with five rows**, for every `L`:
`rowFormFiveConstant L ≤ L² (4L² + 2L + 3)`. Term by term: `2 μ_l/(4l+3) ≤ 2L`,
`|angularGram 2 l k| ≤ 1` and `|swirlGradientGram l k| ≤ 4L² + 2L` for `l, k < L`. -/
theorem rowFormFiveConstant_le (L : ℕ) :
    rowFormFiveConstant L ≤ (L : ℝ) ^ 2 * (4 * (L : ℝ) ^ 2 + 2 * L + 3) := by
  have hcast : ∀ l : Fin L, ((l : ℕ) : ℝ) + 1 ≤ L := fun l ↦ by
    have h : (l : ℕ) + 1 ≤ L := Nat.succ_le_of_lt l.isLt
    exact_mod_cast h
  have hdiag : ∀ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3) ≤ 2 * (L : ℝ) :=
    fun l ↦ (two_mul_angularEigenvalue_div_le l).trans (by linarith [hcast l])
  have hoff : ∀ l k : Fin L, |angularGram 2 l k| + |swirlGradientGram l k| ≤
      4 * (L : ℝ) ^ 2 + 2 * L + 1 := fun l k ↦ by
    have hl := hcast l
    have hk := hcast k
    have h1 := abs_angularGram_two_le_one l k
    have h2 := abs_swirlGradientGram_le l k
    have h3 : (2 * ((l : ℕ) : ℝ) + 2) * (2 * ((k : ℕ) : ℝ) + 2) ≤ 2 * (L : ℝ) * (2 * L) :=
      mul_le_mul (by linarith [hl]) (by linarith [hk]) (by positivity) (by positivity)
    nlinarith [h1, h2, h3, hl, hk]
  have h1 : ∑ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3) ≤ (L : ℝ) * (2 * L) := by
    have h := sum_le_card_nsmul univ
      (fun l : Fin L ↦ 2 * angularEigenvalue l / (4 * (l : ℝ) + 3)) (2 * (L : ℝ))
      fun l _ ↦ hdiag l
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hin : ∀ l : Fin L, ∑ k : Fin L, (|angularGram 2 l k| + |swirlGradientGram l k|) ≤
      (L : ℝ) * (4 * (L : ℝ) ^ 2 + 2 * L + 1) := fun l ↦ by
    have h := sum_le_card_nsmul univ
      (fun k : Fin L ↦ |angularGram 2 l k| + |swirlGradientGram l k|)
      (4 * (L : ℝ) ^ 2 + 2 * L + 1) fun k _ ↦ hoff l k
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h2 : ∑ l : Fin L, ∑ k : Fin L, (|angularGram 2 l k| + |swirlGradientGram l k|) ≤
      (L : ℝ) * ((L : ℝ) * (4 * (L : ℝ) ^ 2 + 2 * L + 1)) := by
    have h := sum_le_card_nsmul univ
      (fun l : Fin L ↦ ∑ k : Fin L, (|angularGram 2 l k| + |swirlGradientGram l k|))
      ((L : ℝ) * (4 * (L : ℝ) ^ 2 + 2 * L + 1)) fun l _ ↦ hin l
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [rowFormFiveConstant]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- **The constant of the row form with five rows for 150 columns is at most `2³¹`**:
`rowFormFiveConstant 150 ≤ 2³¹`. It is `rowFormFiveConstant_le` at `L = 150`, where the bound
is `2 031 817 500`. -/
theorem rowFormFiveConstant_le_two_pow : rowFormFiveConstant 150 ≤ 2 ^ 31 := by
  refine (rowFormFiveConstant_le 150).trans ?_
  norm_num

end NavierStokes.SpectralProfile.Eigenpair
