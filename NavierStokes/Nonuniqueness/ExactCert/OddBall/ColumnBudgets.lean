/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BlockRadial
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnEnclosures
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBudgetRows

/-!
# The frequency budgets of the tables of the columns, and one bound for all pairs of entries

## Motivation

The bounds of the derivatives of the radial function of two entries of a block
(`abs_iteratedDeriv_blockRadialFun_le`) ask a frequency budget in `β`, at every angle `θ`, of
the tables `columnTableTrig j` of the 25 raw residual columns of (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43). The table of a column is the residual table of the stored odd
inverse field `Φ_j` minus the multiplier `μ_j` times the weighted velocity table of the stored
eigenfunction, and both tables have budgets by bands of width `64`. Which band list is a
budget of the table of a column, and which single bound holds for all pairs of entries of all
blocks?

## The idea

A difference `R - μ V` has the budget of `R` plus `|μ|` times the budget of `V`. With
`|μ_j| ≤ 21`, the band list `columnBandList j i` is the entrywise sum of the band list of the
residual table and `21` times the band list of the velocity table, and the table of the column
has its budget at every angle. So the bounds of `BlockRadial.lean` hold at the columns with no
hypothesis.

For one bound for all pairs, `columnBandSum i` is the entrywise sum of the band lists of the 25
columns. Every list has a budget with nonnegative coefficients, so the budget of each list is
at most the budget of the sum, coefficient by coefficient; the budget `0` of an entry without
a table is below it too. The bound `blockRadialBound` is monotone in the budgets, so for all
entries it is at most `columnRadialBound n`, the bound of two entries that both have the
budget of the sum. For band lists this is a sum of rational moments, of band sums of the
weights of the modes, and of the Gram part.

## Main results

* `columnBandList`, `hasFrequencyBudget_eval_columnTableTrig` (the 25 columns of the November
  data, all components, all `θ`): the table of a column has the budget
  `bandPoly 64 (columnBandList j i)`.
* `abs_iteratedDeriv_blockRadialFun_columnTableTrig_le`,
  `abs_deriv_blockRadialFun_columnTableTrig_le` (all blocks and pairs of entries, orders
  `n ≤ 64`, `x ∈ [0, 32]`): the bounds of `BlockRadial.lean` at the columns, with no hypothesis.
* `coeff_bandPoly_foldr_bandAdd_nonneg`, `coeff_bandPoly_le_coeff_bandPoly_foldr_bandAdd` (all
  finite lists of band lists whose budgets have nonnegative coefficients, all widths): each
  budget is at most the budget of the entrywise sum.
* `columnBandSum`, `columnRadialBound`, `blockRadialBound_columnBandList_le`,
  `abs_iteratedDeriv_blockRadialFun_columnTableTrig_le_columnRadialBound`,
  `abs_deriv_blockRadialFun_columnTableTrig_le_columnRadialBound` (all blocks and pairs of
  entries): one bound for all pairs.
* `columnRadialBound_eq`: the bound through rational moments and band sums of the weights.

## Relations

Uses `hasFrequencyBudget_eval_rawResidualTrig_rawInverseOdd`,
`hasFrequencyBudget_eval_weightedVelocityTrig_rawEigenfunction`, `residualTableCaps`
(`ExactCert/OddPrograms/TableBudgetRows.lean`), `seriesCaps`
(`Exact/OddPrograms/BandMass.lean`), `eval_columnTableTrig` (`Exact/OddBall/Columns.lean`),
`OddMatrix.abs_multiplier_le` (`ExactCert/OddMatrix/BallEnclosures.lean`),
`HasFrequencyBudget.add`,
`.const_mul`, `.congr`, `.mono`, `.coeff_nonneg` (`FrequencyBudget.lean`, staged), `bandAdd`,
`bandPoly_bandAdd`, `bandPoly_map_mul` (`RowExprBudget.lean`, staged), and
`abs_iteratedDeriv_blockRadialFun_le`, `blockRadialBound`, `blockBudget`,
`coeff_blockBudget_nonneg`, `tableTableBound_bandPoly`, `modeTableBound_bandPoly`
(`ExactCert/OddBall/BlockRadial.lean`), `tableTableBound_le_tableTableBound`,
`modeTableBound_le_modeTableBound` (`Exact/OddBall/RadialBound.lean`). The band-list form of
the bound of one pair is `blockRadialBound_bandPoly 64 columnBandList a b n`.

## What stays open

No number is evaluated here: the values of `columnRadialBound 64` and `columnRadialBound 1`
need kernel evaluations of the band lists (`RemainderBound.lean`). The two statements about
sums of band lists are general and belong to the staged `FrequencyBudgetBands.lean`. The sum
over the columns is at most 25 times the entrywise maximum; the maximum itself is not defined.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.Analysis PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd multiplier rawEigenfunction
  rawEigenvalue profile)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (residualTableCaps seriesMasses seriesCaps
  eigenSeriesMasses hasFrequencyBudget_eval_rawResidualTrig_rawInverseOdd
  hasFrequencyBudget_eval_weightedVelocityTrig_rawEigenfunction)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The budget of the table of a column -/

/-- **The band list of width `64` of the table of the component `i` of the column `j`**: the
entrywise sum of the band list of the residual table of the stored odd inverse field `Φ_j` and
`21` times the band list of the weighted velocity table of the stored eigenfunction. The
factor `21` bounds the multipliers `|μ_j|`. -/
def columnBandList (j : Fin 25) (i : Fin 3) : List ℚ :=
  bandAdd (residualTableCaps 191 (seriesMasses j) i)
    ((seriesCaps 11 207 eigenSeriesMasses (21 + (i : ℕ))).map fun b ↦ 21 * b)

/-- **The table of a column has the budget of its band list at every angle.** For every column
`j`, every component `i` and every `θ`, the function `β ↦ (columnTableTrig j i).eval β θ` has
the frequency budget `bandPoly 64 (columnBandList j i)`: the table is the residual table of
`Φ_j` minus `μ_j` times the weighted velocity table of the eigenfunction, and `|μ_j| ≤ 21`. -/
theorem hasFrequencyBudget_eval_columnTableTrig (j : Fin 25) (i : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (columnTableTrig j i).eval β θ)
      (bandPoly 64 (columnBandList j i)) := by
  have hR := hasFrequencyBudget_eval_rawResidualTrig_rawInverseOdd j i θ
  have hV := hasFrequencyBudget_eval_weightedVelocityTrig_rawEigenfunction i θ
  have hcol : ∀ β : ℝ, (columnTableTrig j i).eval β θ =
      ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue i :
          TrigPoly2 2007 1001 ℝ).eval β θ +
        -multiplier j * (rawEigenfunction.weightedVelocityTrig i).eval β θ := fun β ↦ by
    rw [eval_columnTableTrig]
    ring
  have hm : |-multiplier j| ≤ ((21 : ℚ) : ℝ) := by
    rw [abs_neg, Rat.cast_ofNat]
    exact OddMatrix.abs_multiplier_le j
  refine ((hR.add (hV.const_mul (-multiplier j))).congr hcol).mono fun k ↦ ?_
  unfold columnBandList
  rw [bandPoly_bandAdd, bandPoly_map_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (hV.coeff_nonneg k))

/-- The budget of the band list of a column has nonnegative coefficients. -/
theorem coeff_bandPoly_columnBandList_nonneg (c : Fin 25) (i : Fin 3) (k : ℕ) :
    0 ≤ (bandPoly 64 (columnBandList c i)).coeff k :=
  (hasFrequencyBudget_eval_columnTableTrig c i 0).coeff_nonneg k

/-- **The derivatives of the radial function of two entries of a block of the columns up to
the order `64`**, with no hypothesis: for every block, every pair of entries, `n ≤ 64` and
`x ∈ [0, 32]`, the derivative of order `n` of `blockRadialFun columnTableTrig g a b` at `x` is
at most `blockRadialBound` of the budgets `bandPoly 64 (columnBandList c i)` in absolute
value. -/
theorem abs_iteratedDeriv_blockRadialFun_columnTableTrig_le (g a b : ℕ) {n : ℕ} (hn : n ≤ 64)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (blockRadialFun columnTableTrig g a b) x| ≤
      blockRadialBound (fun c i ↦ bandPoly 64 (columnBandList c i)) a b n :=
  abs_iteratedDeriv_blockRadialFun_le (S := fun c i ↦ bandPoly 64 (columnBandList c i))
    hasFrequencyBudget_eval_columnTableTrig g a b hn hx

/-- **The first derivative of the radial function of two entries of a block of the columns**
on `[0, 32]`, with no hypothesis: at most `blockRadialBound` of the budgets
`bandPoly 64 (columnBandList c i)` at the order `1`. -/
theorem abs_deriv_blockRadialFun_columnTableTrig_le (g a b : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |deriv (blockRadialFun columnTableTrig g a b) x| ≤
      blockRadialBound (fun c i ↦ bandPoly 64 (columnBandList c i)) a b 1 :=
  abs_deriv_blockRadialFun_le (S := fun c i ↦ bandPoly 64 (columnBandList c i))
    hasFrequencyBudget_eval_columnTableTrig g a b hx

/-! ### Sums of band lists -/

/-- **The budget of an entrywise sum of band lists has nonnegative coefficients** if the
budgets of the lists have: for a list `l` of indices and band lists `f c`, the coefficients of
`bandPoly Δ` of the sum of the `f c`, `c ∈ l`, are nonnegative. -/
theorem coeff_bandPoly_foldr_bandAdd_nonneg {ι : Type*} (Δ : ℕ) (f : ι → List ℚ) (l : List ι)
    (h0 : ∀ c ∈ l, ∀ k, 0 ≤ (bandPoly Δ (f c)).coeff k) (k : ℕ) :
    0 ≤ (bandPoly Δ (l.foldr (fun c acc ↦ bandAdd (f c) acc) [])).coeff k := by
  induction l with
  | nil => exact le_of_eq (by rw [List.foldr_nil, bandPoly, Polynomial.coeff_zero])
  | cons d l ih =>
    rw [List.foldr_cons, bandPoly_bandAdd, Polynomial.coeff_add]
    exact add_nonneg (h0 d (List.mem_cons.mpr (Or.inl rfl)) k)
      (ih fun c hc ↦ h0 c (List.mem_cons.mpr (Or.inr hc)))

/-- **The budget of a band list is at most the budget of an entrywise sum that contains it**,
coefficient by coefficient, if the budgets of all the lists of the sum have nonnegative
coefficients. -/
theorem coeff_bandPoly_le_coeff_bandPoly_foldr_bandAdd {ι : Type*} (Δ : ℕ) (f : ι → List ℚ)
    (l : List ι) (h0 : ∀ c ∈ l, ∀ k, 0 ≤ (bandPoly Δ (f c)).coeff k) {c : ι} (hc : c ∈ l)
    (k : ℕ) :
    (bandPoly Δ (f c)).coeff k ≤
      (bandPoly Δ (l.foldr (fun c acc ↦ bandAdd (f c) acc) [])).coeff k := by
  induction l with
  | nil => cases hc
  | cons d l ih =>
    have hrest := coeff_bandPoly_foldr_bandAdd_nonneg Δ f l
      (fun e he ↦ h0 e (List.mem_cons.mpr (Or.inr he))) k
    have hd := h0 d (List.mem_cons.mpr (Or.inl rfl)) k
    rw [List.foldr_cons, bandPoly_bandAdd, Polynomial.coeff_add]
    rcases List.mem_cons.mp hc with hcd | hcl
    · rw [hcd]
      exact le_add_of_nonneg_right hrest
    · exact (ih (fun e he ↦ h0 e (List.mem_cons.mpr (Or.inr he))) hcl).trans
        (le_add_of_nonneg_left hd)

/-! ### One bound for all pairs of entries -/

/-- **The entrywise sum of the band lists of the 25 columns**, for the component `i`. The
budget of every column, and the budget `0` of an entry without a table, are at most its budget,
coefficient by coefficient. -/
def columnBandSum (i : Fin 3) : List ℚ :=
  (List.finRange 25).foldr (fun c acc ↦ bandAdd (columnBandList c i) acc) []

/-- The budget of the sum of the band lists of the columns has nonnegative coefficients. -/
theorem coeff_bandPoly_columnBandSum_nonneg (i : Fin 3) (k : ℕ) :
    0 ≤ (bandPoly 64 (columnBandSum i)).coeff k :=
  coeff_bandPoly_foldr_bandAdd_nonneg 64 (fun c ↦ columnBandList c i) (List.finRange 25)
    (fun c _ k ↦ coeff_bandPoly_columnBandList_nonneg c i k) k

/-- The budget of the band list of a column is at most the budget of the sum over the columns,
coefficient by coefficient. -/
theorem coeff_bandPoly_columnBandList_le (c : Fin 25) (i : Fin 3) (k : ℕ) :
    (bandPoly 64 (columnBandList c i)).coeff k ≤ (bandPoly 64 (columnBandSum i)).coeff k :=
  coeff_bandPoly_le_coeff_bandPoly_foldr_bandAdd 64 (fun c ↦ columnBandList c i)
    (List.finRange 25) (fun c _ k ↦ coeff_bandPoly_columnBandList_nonneg c i k)
    (List.mem_finRange c) k

/-- **The budget of every entry of a block of the columns is at most the budget of the sum**,
coefficient by coefficient: a column by `coeff_bandPoly_columnBandList_le`, and an entry from
`25` on has the budget `0`. -/
theorem coeff_blockBudget_columnBandList_le (k : ℕ) (i : Fin 3) (j : ℕ) :
    (blockBudget (fun c i ↦ bandPoly 64 (columnBandList c i)) k i).coeff j ≤
      (bandPoly 64 (columnBandSum i)).coeff j := by
  by_cases hk : k < 25
  · rw [blockBudget_of_lt _ hk]
    exact coeff_bandPoly_columnBandList_le ⟨k, hk⟩ i j
  · exact le_of_eq_of_le ((congrArg (fun P : Fin 3 → Polynomial ℝ ↦ (P i).coeff j)
      (blockBudget_of_not_lt (fun c i ↦ bandPoly 64 (columnBandList c i)) hk)).trans
      (Polynomial.coeff_zero j)) (coeff_bandPoly_columnBandSum_nonneg i j)

/-- **One bound of the derivative of order `n` of the radial functions of all pairs of entries
of the blocks of the columns**: the parts "table times table" and "modes times table" at the
budget `bandPoly 64 (columnBandSum i)` for both entries, and the part "modes times modes", at
the constants of the odd sector. -/
def columnRadialBound (n : ℕ) : ℝ :=
  tableTableBound (fun i ↦ bandPoly 64 (columnBandSum i))
      (fun i ↦ bandPoly 64 (columnBandSum i)) n +
    modeTableBound oddRowBudget oddRate oddAmplitude (fun i ↦ bandPoly 64 (columnBandSum i)) n +
    modeTableBound oddRowBudget oddRate oddAmplitude (fun i ↦ bandPoly 64 (columnBandSum i)) n +
    modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n

/-- **The bound of every pair of entries is at most `columnRadialBound`**, for all entries
`a`, `b` and all orders: `blockRadialBound` is monotone in the budgets, and the budget of every
entry is at most the budget of the sum over the columns. -/
theorem blockRadialBound_columnBandList_le (a b n : ℕ) :
    blockRadialBound (fun c i ↦ bandPoly 64 (columnBandList c i)) a b n ≤
      columnRadialBound n := by
  have h0 : ∀ (k : ℕ) (i : Fin 3) (j : ℕ),
      0 ≤ (blockBudget (fun c i ↦ bandPoly 64 (columnBandList c i)) k i).coeff j :=
    coeff_blockBudget_nonneg fun c i j ↦ coeff_bandPoly_columnBandList_nonneg c i j
  have hle := coeff_blockBudget_columnBandList_le
  unfold blockRadialBound columnRadialBound
  exact add_le_add (add_le_add (add_le_add
    (tableTableBound_le_tableTableBound (h0 a) (h0 b) (hle a) (hle b) n)
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg oddAmplitude_nonneg
      le_rfl (h0 a) (hle a) n))
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg oddAmplitude_nonneg
      le_rfl (h0 b) (hle b) n)) le_rfl

/-- **The derivatives of the radial functions of all pairs of entries of the blocks of the
columns up to the order `64`**, with one bound and no hypothesis: for every block, every pair
of entries, `n ≤ 64` and `x ∈ [0, 32]`, the derivative of order `n` of
`blockRadialFun columnTableTrig g a b` at `x` is at most `columnRadialBound n` in absolute
value. -/
theorem abs_iteratedDeriv_blockRadialFun_columnTableTrig_le_columnRadialBound (g a b : ℕ)
    {n : ℕ} (hn : n ≤ 64) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (blockRadialFun columnTableTrig g a b) x| ≤ columnRadialBound n :=
  (abs_iteratedDeriv_blockRadialFun_columnTableTrig_le g a b hn hx).trans
    (blockRadialBound_columnBandList_le a b n)

/-- **The first derivatives of the radial functions of all pairs of entries of the blocks of
the columns** on `[0, 32]` are at most `columnRadialBound 1` in absolute value. -/
theorem abs_deriv_blockRadialFun_columnTableTrig_le_columnRadialBound (g a b : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |deriv (blockRadialFun columnTableTrig g a b) x| ≤ columnRadialBound 1 :=
  (abs_deriv_blockRadialFun_columnTableTrig_le g a b hx).trans
    (blockRadialBound_columnBandList_le a b 1)

/-- **The one bound through band lists**: `columnRadialBound n` is the rational part "table
times table" of the sum of the band lists with itself, twice the part "modes times table" as a
band sum of the weights of the modes, and the part "modes times modes". -/
theorem columnRadialBound_eq (n : ℕ) :
    columnRadialBound n =
      2 * 22 ^ 2 * ∑ i, ((bandMoment 22 n 64 2
          (bandMul (columnBandSum i) (columnBandSum i)) : ℚ) : ℝ) +
        32 * 22 * √2 * (oddAmplitude * ∑ i,
          bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1 (columnBandSum i)) +
        32 * 22 * √2 * (oddAmplitude * ∑ i,
          bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1 (columnBandSum i)) +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  unfold columnRadialBound
  rw [tableTableBound_bandPoly 64 columnBandSum columnBandSum n,
    modeTableBound_bandPoly oddRowBudget oddRate oddAmplitude 64 columnBandSum n]

end NavierStokes.Nonuniqueness.Exact.OddBall
