/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder
public import CAS.Numerics.Tactic

/-!
# The budgets of the Gram integrand for the November compensation matrix

## Motivation

The remainder of the radial rule for the Gram matrix `∫_Ω ⟪Q ψ̄_j, Q ψ̄_k⟫` behind (4.84) of Hou,
Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a constant times the amplitudes of
the two fields. The constant comes from two double sums over the radial modes of `Q`. How large
are they for the November `Q`, and what is the constant for the rule with `40` panels?

## The idea

For each radial mode `m` the table `gramTable` holds a number `tₘ` in units of `2⁻⁴⁰` with
`∑ₙ |q_{smn}| ≤ tₘ / 2⁴⁰` for the six entries `s`. The kernel checks this against the coefficient
rows of the November `Q`, which hold the numerators of the coefficients over `2¹²⁸`. With
`π < 3927 / 1250` and the base rate `2 / 32 + 25 / 2`, the bound for all pairs of ball modes
below the cut `100`, the double sums of the derivative bounds are natural numbers, which the
kernel evaluates by two loops over the table: at most `2400` at order `1` and `4.5 · 10¹⁰⁹` at
order `64`. The remainder constant of the rule with `40` panels is then at most `2⁻⁶³`.

## Main results

All for one example, the November `Q`.

* `gramTable`, `gramTable_length`, `gramTable_check`: the table of row budgets and its check.
* `gramTableWeight_one_le`, `gramTableWeight_64_le`: the two double sums in natural numbers.
* `gram_remainder_constant_le`: the remainder constant of `40` panels is at most `2⁻⁶³`.
* `gramBudgets_compensation`: `GramBudgets compensation (25 / 2) … 2400 (45 · 10¹⁰⁸) 40 2⁻⁶³`,
  the hypothesis of the statements of `Exact/Forcing/GramRemainder.lean` and
  `Exact/Forcing/GramNodeWeights.lean` for the November `Q`.

## Relations

`coefficientRows`, `rowsOf_compensation` (`ExactCert/Ball/Rows.lean`) and `rowAbsSum`
(`Exact/Ball/Pairing/RadialRows.lean`) are the ball part's; `tableAll` is level 8's;
`tableWeightNat`, `tableBudget`, `tableWeight_le_of_nat`, `sum_abs_coefficient_le_tableBudget`
and `GramBudgets` are those of `Exact/Forcing/GramRemainder.lean`. Level 8 has the same three
checks for its March matrix (`gramQTable_check`, `gramWeightNat_64_le`, `gramWeightNat_one_le`,
`gram_remainder_constant_le`): its double sum of order `64` is `1.7 · 10¹⁰⁹` and its constant
`2⁻⁶⁴`. The two tables agree in `281` of the `300` radial modes. They differ at `m = 0`, where
the November number is larger by `2.2 · 10⁻⁴`, the size of the lift of Section 6.1, and at `18`
of the last `19` modes, where the rows of the entry `23` of the November `Q` are the largest.

## What stays open

Nothing here. The table is written by
`NavierStokes/Nonuniqueness/Computation/Exact/gram-budget-table.py` from the words of
`approx_Q.mat`; nothing is trusted in that step, because `gramTable_check` compares the table
with the coefficient rows in the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Ball (tableAll)

/-- The budgets `tₘ` of the radial modes `m = 0, …, 299` of the November `Q`, in units of
`2 ^ (-40)`: for every entry `s`, `∑ₙ |q_{smn}| ≤ tₘ / 2 ^ 40` (`gramTable_check`). -/
def gramTable : List ℕ := [
  3462823957855, 2133314718834, 1598428994714, 1335802479358, 1061240736479, 531918964454,
  640612872772, 539144339765, 168070440513, 437137840810, 281520824661, 216787840379,
  324885847212, 132179592308, 203875790146, 195055573959, 89495076054, 145948563460,
  102156757725, 69659251020, 96118172976, 50007356122, 54633648383, 55978439689,
  28845359640, 35652355367, 28237229303, 19522769285, 22529587479, 18718865891,
  14957021764, 15936167033, 12871978344, 12566600020, 11765490624, 9095820948,
  10413679720, 8288467811, 8099688122, 7721402303, 6277590953, 6995136147,
  4964852646, 5644154309, 5004599212, 3782192066, 4793728158, 2888994303,
  4065098372, 2946834522, 2977804668, 3304688333, 1833016530, 3076435139,
  1873488271, 2416431148, 2273903337, 1626144757, 2303687744, 1444806404,
  1941014823, 1606090896, 1500849459, 1681028869, 1125718547, 1535023302,
  1182011651, 1281112354, 1287636270, 1053515232, 1190646267, 1006848026,
  1090344619, 979632476, 966210169, 1012646149, 893722908, 937585501,
  823215526, 796199906, 805911178, 793438081, 730568723, 750026173,
  674639810, 681998035, 692924443, 546871524, 684538967, 559970134,
  563161506, 552859129, 426466856, 584552700, 447227091, 506105333,
  429884155, 372638509, 503928450, 360074777, 456057889, 332210610,
  343130476, 408477696, 288392586, 399187052, 270257119, 321009628,
  326361198, 247520732, 332183475, 238812473, 288023974, 274728011,
  238311790, 266778821, 219863563, 237421457, 237309675, 228749560,
  217681382, 212531759, 189296970, 210209096, 191419282, 183298400,
  200816245, 171605399, 194429356, 154440204, 165190502, 171912986,
  150862050, 179153476, 157556282, 155753476, 139974880, 121028532,
  156659592, 146991887, 145241344, 117401324, 101593783, 134464801,
  124358252, 132143156, 101348754, 101412872, 113652128, 100954633,
  116476980, 89317813, 96438558, 101791151, 82157062, 94923404,
  79113021, 93134081, 83545167, 74309777, 77617038, 73014277,
  84583147, 66521995, 70966049, 65335407, 68367248, 73560550,
  57717515, 61557738, 61050415, 61481709, 61746409, 57750491,
  52576214, 59532564, 53882333, 50238138, 54905291, 52971876,
  55467813, 44945997, 45486236, 50298020, 52856784, 48215249,
  41048128, 42618224, 44001317, 51841275, 45699503, 39023736,
  38186347, 41253462, 44779399, 39933867, 37265922, 35948595,
  41287591, 36003394, 32562791, 34956580, 33870415, 37559039,
  27960064, 30416023, 31043989, 32694088, 32000692, 26301355,
  29704028, 27525568, 31124843, 24534947, 22381570, 27108320,
  25175261, 27050270, 19437797, 22109227, 23561105, 22985279,
  21822921, 19170631, 21226353, 20595442, 19856769, 15946309,
  17131823, 19381626, 17917281, 16145700, 14231373, 15584821,
  17416887, 15384719, 12494632, 13182044, 14532389, 15368830,
  12785746, 10997729, 12651846, 13156415, 13078082, 10147730,
  10520448, 11572568, 11693924, 10531075, 8503856, 10113743,
  10390964, 10453816, 7946624, 8504794, 9307859, 9219811,
  8460401, 6730266, 8385116, 7993879, 8037652, 6735898,
  6351834, 7616090, 6633992, 6672430, 5121568, 5922967,
  6366442, 5309476, 5021488, 4016226, 5109714, 4809803,
  4089294, 3715574, 3343273, 4084970, 3389883, 2839505,
  2779375, 2698727, 2866208, 2650842, 2600642, 2577204,
  2537294, 2473798, 2436676, 2431527, 2385433, 2339077,
  2307906, 2273531, 2239038, 2209482, 2178390, 2154390]

/-- The table has one budget for each radial mode. -/
theorem gramTable_length : gramTable.length = 300 := by
  cega

/-- The table check: `∑ₙ |q̂_{smn}| ≤ tₘ 2 ^ 88` for the numerators over `2 ^ 128` of every entry
`s` and every radial mode `m` of the November `Q`. -/
theorem gramTable_check :
    ∀ s : Fin 6, tableAll (fun m t ↦ Nat.ble (rowAbsSum (coefficientRows s) m) (t * 2 ^ 88))
      gramTable 0 = true := by
  cega [fast, batch := 1]

/-- The kernel evaluation of the double sum of order `64` at the base `251250 / 40000`. -/
theorem gramTableWeight_64_le :
    tableWeightNat gramTable 251250 64 ≤ 45 * 10 ^ 108 * 2 ^ 80 * 40000 ^ 64 := by
  cega

/-- The kernel evaluation of the double sum of order `1` at the base `251250 / 40000`. -/
theorem gramTableWeight_one_le :
    tableWeightNat gramTable 251250 1 ≤ 2400 * 2 ^ 80 * 40000 ^ 1 := by
  cega

/-- The remainder constant of the composite rule with `40` panels for the budgets `2400` and
`45 · 10 ^ 108` of the November Gram integrand: at most `2 ^ (-63)`. -/
theorem gram_remainder_constant_le :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 32 ^ 2 * 2400) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * (45 * 10 ^ 108)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 63 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- **The facts about the November `Q`** that the Gram matrix of the fields `Q ψ` needs, for
all pairs of ball modes below the cut `100` (`R = 25 / 2`) and the rule with `40` panels: the
Dirichlet radial family, the row budgets of `gramTable`, the double sums `2400` and
`45 · 10 ^ 108`, and the remainder constant `2 ^ (-63)`. -/
theorem gramBudgets_compensation :
    GramBudgets compensation (25 / 2) (fun m ↦ tableBudget gramTable m) 2400 (45 * 10 ^ 108) 40
      (1 / 2 ^ 63) where
  dirichlet := radialDirichlet_compensation
  rate_nonneg := by norm_num
  row := sum_abs_coefficient_le_tableBudget rowsOf_compensation gramTable_length gramTable_check
  slope := by
    have h := tableWeight_le_of_nat gramTable_length (R := 25 / 2) (by norm_num) (by norm_num)
      gramTableWeight_one_le
    simpa only [Nat.cast_ofNat] using h
  remainder := by
    have h := tableWeight_le_of_nat gramTable_length (R := 25 / 2) (by norm_num) (by norm_num)
      gramTableWeight_64_le
    rw [show ((45 * 10 ^ 108 : ℕ) : ℝ) = 45 * 10 ^ 108 by norm_num] at h
    exact h
  constant := by simpa only [Nat.cast_ofNat] using gram_remainder_constant_le

end NavierStokes.Nonuniqueness.Exact.November
