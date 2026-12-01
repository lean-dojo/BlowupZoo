/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.ModeWeightCaps
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveBudgetRows
import Mathlib.Tactic.NormNum

/-!
# The part "modes times table" of the radial bound for the residual of the solve

## Motivation

The rule of the ball for the pairings of the part `T⁰` of the residual of the solve of (4.87)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) with the mode fields takes two numbers: a
bound of the derivative of order `64` and a bound of the first derivative of the radial
function of a pair. The part of these bounds that reads the tables of `T⁰` is
`modeTableBound` at the budgets of the tables. Which numbers bound it at the orders `64` and
`1`, for the band lists of `T⁰` and the row budgets, the rate and the amplitude of the odd
sector of the November data?

## The idea

On a band list of width `64` the part is `32 · 22 · √2 · A` times the sum over the three
tables and over the bands `b` of the mass of the band times the weight of the modes at the
exponent `64 b + 1`. The weight at an exponent is at most a stored natural number, by a
kernel check of forty sums over the table of the row budgets of `Q`
(`modeTableWeight_le_modeWeightCap`, `ModeWeightCaps.lean`). The masses are nonnegative
because the band list is a budget. So the sum is at most a rational number, the sum of the
masses times forty stored natural numbers, and the kernel compares it with a power of ten.

## Main results

* `auxiliaryTablePartCaps_length_le` (one example, the tables of `T⁰`): the band lists have at
  most `40` bands, a kernel check.
* `bandWeightedSum_auxiliaryTablePartCaps_le`, `sum_bandWeightedSum_auxiliaryTablePartCaps_le`,
  `modeTableBound_auxiliaryTablePartCaps_le` (the same tables; all tables of forty natural
  numbers that pass `modeWeightCapsCheck`, all orders): the band sum of the weights of the
  modes on a table, the sum over the three tables and the part "modes times table" from a
  rational bound of the sums of the stored weights.
* `bandNatSum_auxiliaryTablePartCaps_64_le`, `bandNatSum_auxiliaryTablePartCaps_one_le` (one
  example): the sums of the masses times the stored weights are at most `10^125` and `10^9`,
  kernel checks.
* `modeTableBound_auxiliaryTablePartCaps_64_le`, `…_one_le` (the same example): the part
  "modes times table" is at most `11 · 10^130` at the order `64` and `11 · 10^14` at the order
  `1`.

## Relations

`auxiliaryTablePartCaps`, `hasFrequencyBudget_eval_auxiliaryTablePartTrig`
(`SolveBudgetRows.lean`); `bandWeightedSum_le_natCast_bandNatSum`, `modeWeightCap`,
`modeWeightCapsCheck`, `modeTableWeight_le_modeWeightCap`, `modeWeightCaps64`,
`modeWeightCaps1` and their checks (`ModeWeightCaps.lean`); `bandNatSum` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/BandNatSum.lean`);
`modeTableBound`, `modeTableWeight` (`Exact/OddBall/RadialBound.lean`); `oddRowBudget`,
`oddRate`, `oddAmplitude`, `modeTableBound_bandPoly` (`ExactCert/OddBall/BlockRadial.lean`);
`bandWeightedSum` (`BudgetWeightedSum.lean`). The two last statements bound the two parts
"modes times table" of `blockRadialBound` for a block whose column `0` has the tables of `T⁰`
(`blockRadialBound_bandPoly`).

## What stays open

The numerals are upper bounds and are not sharp. The other parts of `blockRadialBound` (the
part "table times table" of a pair of two columns with tables, and the part "modes times
modes", which `modeModeBound_oddRowBudget_64_le` bounds) and the remainder of the rule are not
evaluated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open Real PDE.Analysis
open NavierStokes.Nonuniqueness.Exact.OddPrograms (auxiliaryTablePartCaps
  hasFrequencyBudget_eval_auxiliaryTablePartTrig)

/-! ### The band lists of the tables of the residual of the solve -/

/-- The band lists of the three tables of `T⁰` have at most `40` bands: a kernel evaluation of
the three lists. -/
theorem auxiliaryTablePartCaps_length_le :
    ∀ k < 3, (auxiliaryTablePartCaps k).length ≤ 40 := by
  cega

/-- **The band sum of the weights of the modes on a table of `T⁰` from a table of natural
bounds.** If the table `T` passes `modeWeightCapsCheck` at the order `n`, then for every
component `k` the band sum of the weights `modeTableWeight oddRowBudget oddRate n` on the band
list `auxiliaryTablePartCaps k`, at the exponents `64 b + 1`, is at most the rational number
`bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps k)`. The masses are nonnegative
because the band list is a budget of the table. -/
theorem bandWeightedSum_auxiliaryTablePartCaps_le {T : List ℕ} {n : ℕ}
    (hT : modeWeightCapsCheck T n = true) (k : Fin 3) :
    bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1 (auxiliaryTablePartCaps k) ≤
      ((bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps k) : ℚ) : ℝ) :=
  bandWeightedSum_le_natCast_bandNatSum (by norm_num) 1
    (hasFrequencyBudget_eval_auxiliaryTablePartTrig (η := 0) (by norm_num) k 0).coeff_nonneg
    fun _ hb ↦ modeTableWeight_le_modeWeightCap hT
      (lt_of_lt_of_le hb (auxiliaryTablePartCaps_length_le k k.isLt))

/-- **The sum over the three tables of `T⁰` of the band sums of the weights of the modes from
a rational bound.** If the table `T` passes `modeWeightCapsCheck` at the order `n` and the sum
over the three tables of `bandNatSum (modeWeightCap T) 64 1` is at most the rational number
`N`, then the sum over the three tables of the band sums of the weights
`modeTableWeight oddRowBudget oddRate n` is at most `N`. -/
theorem sum_bandWeightedSum_auxiliaryTablePartCaps_le {T : List ℕ} {n : ℕ}
    (hT : modeWeightCapsCheck T n = true) {N : ℚ}
    (hN : bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 0) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 1) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 2) ≤ N) :
    ∑ i : Fin 3, bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1
        (auxiliaryTablePartCaps i) ≤ (N : ℝ) := by
  have h : ((bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 0) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 1) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 2) : ℚ) : ℝ) ≤ (N : ℝ) :=
    Rat.cast_le.mpr hN
  rw [Rat.cast_add, Rat.cast_add] at h
  rw [Fin.sum_univ_three]
  exact (add_le_add (add_le_add (bandWeightedSum_auxiliaryTablePartCaps_le hT 0)
    (bandWeightedSum_auxiliaryTablePartCaps_le hT 1))
    (bandWeightedSum_auxiliaryTablePartCaps_le hT 2)).trans h

/-- **The part "modes times table" for the tables of `T⁰` from a rational bound.** Under the
hypotheses of `sum_bandWeightedSum_auxiliaryTablePartCaps_le`, the part
`modeTableBound oddRowBudget oddRate oddAmplitude` at the budgets
`bandPoly 64 (auxiliaryTablePartCaps i)` and the order `n` is at most
`32 · 22 · √2 · oddAmplitude · N`. -/
theorem modeTableBound_auxiliaryTablePartCaps_le {T : List ℕ} {n : ℕ}
    (hT : modeWeightCapsCheck T n = true) {N : ℚ}
    (hN : bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 0) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 1) +
      bandNatSum (modeWeightCap T) 64 1 (auxiliaryTablePartCaps 2) ≤ N) :
    modeTableBound oddRowBudget oddRate oddAmplitude
        (fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i)) n ≤
      32 * 22 * √2 * (oddAmplitude * (N : ℝ)) :=
  (modeTableBound_bandPoly oddRowBudget oddRate oddAmplitude 64
    (fun i : Fin 3 ↦ auxiliaryTablePartCaps i) n).trans_le
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_bandWeightedSum_auxiliaryTablePartCaps_le hT hN)
        oddAmplitude_nonneg)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-! ### The two numbers -/

/-- The sum over the three tables of `T⁰` of the masses of the bands times the stored bounds
of the weights at the order `64` is at most `10^125`: a kernel evaluation of the three band
lists in rational numbers. -/
theorem bandNatSum_auxiliaryTablePartCaps_64_le :
    bandNatSum (modeWeightCap modeWeightCaps64) 64 1 (auxiliaryTablePartCaps 0) +
        bandNatSum (modeWeightCap modeWeightCaps64) 64 1 (auxiliaryTablePartCaps 1) +
        bandNatSum (modeWeightCap modeWeightCaps64) 64 1 (auxiliaryTablePartCaps 2) ≤
      10 ^ 125 := by
  cega

/-- The sum over the three tables of `T⁰` of the masses of the bands times the stored bounds
of the weights at the order `1` is at most `10^9`: a kernel evaluation of the three band lists
in rational numbers. -/
theorem bandNatSum_auxiliaryTablePartCaps_one_le :
    bandNatSum (modeWeightCap modeWeightCaps1) 64 1 (auxiliaryTablePartCaps 0) +
        bandNatSum (modeWeightCap modeWeightCaps1) 64 1 (auxiliaryTablePartCaps 1) +
        bandNatSum (modeWeightCap modeWeightCaps1) 64 1 (auxiliaryTablePartCaps 2) ≤
      10 ^ 9 := by
  cega

/-- **The part "modes times table" of the bound of the derivative of order `64` of the radial
function, for the tables of `T⁰`**, at the row budgets, the rate `25/4` and the amplitude
`1030` of the odd sector of the November data: at most `11 · 10^130`. It is
`32 · 22 · √2 · 1030` times the sum of the band sums, with `√2 < 3/2`. -/
theorem modeTableBound_auxiliaryTablePartCaps_64_le :
    modeTableBound oddRowBudget oddRate oddAmplitude
        (fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i)) 64 ≤ 11 * 10 ^ 130 := by
  have h := modeTableBound_auxiliaryTablePartCaps_le modeWeightCaps64_check
    bandNatSum_auxiliaryTablePartCaps_64_le
  rw [Rat.cast_pow, Rat.cast_ofNat] at h
  refine h.trans ?_
  unfold oddAmplitude
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left Real.sqrt_two_lt_three_halves.le (by norm_num))
    (by norm_num)).trans (by norm_num)

/-- **The part "modes times table" of the bound of the first derivative of the radial
function, for the tables of `T⁰`**, at the row budgets, the rate `25/4` and the amplitude
`1030` of the odd sector of the November data: at most `11 · 10^14`. -/
theorem modeTableBound_auxiliaryTablePartCaps_one_le :
    modeTableBound oddRowBudget oddRate oddAmplitude
        (fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i)) 1 ≤ 11 * 10 ^ 14 := by
  have h := modeTableBound_auxiliaryTablePartCaps_le modeWeightCaps1_check
    bandNatSum_auxiliaryTablePartCaps_one_le
  rw [Rat.cast_pow, Rat.cast_ofNat] at h
  refine h.trans ?_
  unfold oddAmplitude
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left Real.sqrt_two_lt_three_halves.le (by norm_num))
    (by norm_num)).trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.OddBall
