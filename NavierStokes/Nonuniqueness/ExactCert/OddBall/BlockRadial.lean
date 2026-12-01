/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnNode
public import NavierStokes.Nonuniqueness.Exact.OddBall.Columns
public import NavierStokes.Nonuniqueness.Exact.OddBall.RadialBound
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberAmplitude
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The radial inputs of the rule of the ball for the fields of a block

## Motivation

The kernel family of the raw residual columns of (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) computes, block by block, the pairings over the ball of radius `32`
of the fields `blockField T g k`: a column `T_k + Q ψ̄_k` for `k < 25`, and a field `Q ψ̄_m` of a
retained odd eigenfunction for the entries from `25` on. The rule of the ball
(`BallRule.abs_integral_ball_sub_panelGramValue_le`) asks, for the pairing of two entries, the
invariance under the rotations about the axis, the integrability, a smooth radial function, and
bounds of its derivatives of the orders `64` and `1` on `[0, 32]`. Which statements give these
for every pair of entries of a block, from what a proof knows about the tables of the columns?

## The idea

The field of an entry is a field "table plus modes" (`tableModeField`): the table part is the
column field for `k < 25` and zero from `25` on, and the mode part is `Q` applied to the
combination of the odd Bessel modes with the weights of the retained odd eigenfunction
`blockMode g k`. So the four inputs of the rule are the statements of `RadialFunction.lean` at
these fields, and the bounds of the derivatives are those of `RadialBound.lean`. The zero table
has the budget `0`, so an entry without a table needs no case of its own.

The constants of the mode side are those of the odd chain of the November data: the row budgets
of `Q` from `gramTable`, the bound `25/4` of the radial rate of an odd mode below the cut `100`
(and `25/2` for two), and the bound `1030` of the amplitude of a retained odd eigenfunction.
The parts of the bound are monotone in the amplitudes, so the bound of a pair of entries is one
function `blockRadialBound S a b n` of the budgets of the tables and of the order.

For budgets given by band lists the bound is a sum of rational numbers (the moments of the
products of the band lists), of band sums of the weights of the modes, and of the Gram part,
which the existing budgets bound at the orders `1` and `64`. The weight of the modes at one
exponent is at most a natural number that a kernel sum of the table of the row budgets checks.

## Main results

* `blockField_eq_tableModeField` (scope: all table fields `T`, all blocks and entries): the
  field of an entry is `tableModeField` of its table part `blockTablePart T k` and the weights
  `blockWeight g k`.
* `isInvariantUnderAxisRotation_inner_blockField`, `integrableOn_inner_blockField`,
  `contDiff_blockRadialFun`, `sq_mul_integral_inner_blockField_eq` (all families of fields
  known through tables at the scale `22`, of any degrees and with any pair of parity patterns;
  all blocks and pairs of entries): the four inputs of the rule, with the radial function
  `blockRadialFun`.
* `blockRadialBound`, `abs_iteratedDeriv_blockRadialFun_le`, `abs_deriv_blockRadialFun_le` (all
  tables with a frequency budget at every angle, all blocks and pairs of entries, orders
  `n ≤ 64`, all `x ∈ [0, 32]`): the bound of the derivatives of the radial function.
* `blockRadialBound_le_blockRadialBound` (budgets with nonnegative coefficients): the bound is
  monotone in the budgets.
* `tableTableBound_bandPoly`, `modeTableBound_bandPoly`, `blockRadialBound_bandPoly` (all band
  lists of any width): the parts and the bound for budgets given by band lists.
* `modeTableWeight_oddRowBudget_le`, `modeModeBound_oddRowBudget_one_le`,
  `modeModeBound_oddRowBudget_64_le` (the November data): the weights of the modes from kernel
  sums, and the Gram part at the orders `1` and `64`.
* Two examples at the columns of the November data: the four inputs of the rule with no
  hypothesis left, and the two bounds with the budgets of the tables as the only hypothesis.

## Relations

Uses `blockField`, `blockMode` (`ExactCert/OddBall/ColumnNode.lean`), `tableModeField`,
`tableModeRadialFun`, `tableModeField_oddPsi` and the four statements about them
(`Exact/OddBall/RadialFunction.lean`), `abs_iteratedDeriv_tableModeRadialFun_le`, the parts
`tableTableBound`, `modeTableBound`, `modeModeBound` with their monotonicity,
`budgetMoment_bandPoly_mul`, `modeTableMoment_bandPoly`, `modeTableWeight_le_of_nat`,
`hasFrequencyBudget_eval_zero` (`Exact/OddBall/RadialBound.lean`), `isTableField_zero`
(`TableFieldMeridian.lean`, staged), `bandWeightedSum` (`BudgetWeightedSum.lean`, staged),
`gramBudgets_compensation`, `gramTable`, `gramTable_length`
(`ExactCert/Forcing/GramBudget.lean`), `oddMode_rate_add_le`, `oddPsi_gramAmplitude_le`
(`Exact/Forcing/NovemberAmplitude.lean`), `basisParameters_oddRoot`
(`Ball/RootBasisParameters.lean`), and `columnTableField`, `columnTableTrig`,
`isTableField_columnTableField` (`Exact/OddBall/Columns.lean`). The statements are the inputs
`hrot`, `hF`, `hf`, `hfF`, `hB`, `hD` of `BallRule.abs_integral_ball_sub_panelGramValue_le`
(`Exact/BallRule/PanelRule.lean`). The numbers `25/4`, `25/2`, `1030` and the row budgets are
those that `Exact/Forcing/CrossRadialConstants.lean` uses for the odd sector.

## What stays open

The budgets of the tables of the columns are a hypothesis, and no number is evaluated: no band
list and no kernel sum is here. `tableTableBound_bandPoly` and `modeTableBound_bandPoly` are
general and belong to `RadialBound.lean`. The rational form of a band sum with natural bounds
of the weights is `bandBoundSum` (`RemainderNumbers.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.Analysis PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball (oddMode oddRoot basisParameters_oddRoot basisRadialRate
  gramAmplitude gramAmplitude_nonneg)
open NavierStokes.Nonuniqueness.Exact.Forcing (oddMode_rate_add_le tableBudget tableShiftNat)
open NavierStokes.Nonuniqueness.Exact.November (compensation oddCoeff gramTable gramTable_length
  gramBudgets_compensation oddPsi_gramAmplitude_le)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {Dβ Dθ : ℕ}

/-! ### The constants of the mode side of the odd sector -/

/-- **The row budgets of the November `Q`**: the entries of `gramTable` in units of `2 ^ (-40)`.
The budget of the radial mode `m` bounds the sums of the absolute values of the coefficients of
the six entries of `Q` over the angular modes. -/
def oddRowBudget (m : Fin 300) : ℝ := tableBudget gramTable m

/-- The bound `25/4` of the radial rate `(l + |α|) / 32` of an odd Bessel mode below the cut
`100`. -/
def oddRate : ℝ := 25 / 4

/-- The bound `25/2` of the sum of the radial rates of two odd Bessel modes. -/
def oddRateSum : ℝ := 25 / 2

/-- The bound `1030` of the amplitudes of the retained odd eigenfunctions of the November
data. -/
def oddAmplitude : ℝ := 1030

/-- The row budgets are nonnegative. -/
theorem oddRowBudget_nonneg (m : Fin 300) : 0 ≤ oddRowBudget m := by
  unfold oddRowBudget tableBudget
  positivity

/-- The bound of the rates is nonnegative. -/
theorem oddRate_nonneg : 0 ≤ oddRate := by
  unfold oddRate
  norm_num

/-- The bound of the sums of two rates is nonnegative. -/
theorem oddRateSum_nonneg : 0 ≤ oddRateSum := by
  unfold oddRateSum
  norm_num

/-- The bound of the amplitudes is nonnegative. -/
theorem oddAmplitude_nonneg : 0 ≤ oddAmplitude := by
  unfold oddAmplitude
  norm_num

/-- The sums of the absolute values of the coefficients of the November `Q` over the angular
modes are at most the row budgets: the field `row` of `gramBudgets_compensation`. -/
theorem sum_abs_coefficient_compensation_le :
    ∀ s m, ∑ n, |compensation.coefficient s m n| ≤ oddRowBudget m :=
  gramBudgets_compensation.row

/-- The radial rate of an odd Bessel mode is at most `oddRate`: half of `oddMode_rate_add_le`
at twice the mode. -/
theorem basisRadialRate_oddMode_le (m : Fin 1260) :
    basisRadialRate 32 (oddMode m).degree (oddRoot m) ≤ oddRate := by
  have h := oddMode_rate_add_le m m
  unfold oddRate
  linarith

/-- The radial rates of two odd Bessel modes add up to at most `oddRateSum`:
`oddMode_rate_add_le`. -/
theorem basisRadialRate_oddMode_add_le (m m' : Fin 1260) :
    basisRadialRate 32 (oddMode m).degree (oddRoot m) +
      basisRadialRate 32 (oddMode m').degree (oddRoot m') ≤ oddRateSum :=
  oddMode_rate_add_le m m'

/-! ### The entries of a block -/

/-- **The weights of the mode part of the entry `k` of the block `g`** on the odd Bessel modes:
the coefficients of the retained odd eigenfunction `blockMode g k`. -/
def blockWeight (g k : ℕ) (m : Fin 1260) : ℝ := oddCoeff m (blockMode g k)

/-- **The amplitude of the mode part of an entry is at most `oddAmplitude`**, for every block
and every entry: `oddPsi_gramAmplitude_le` at the retained odd eigenfunction of the entry. -/
theorem gramAmplitude_blockWeight_le (g k : ℕ) :
    gramAmplitude (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree)
      oddRoot (blockWeight g k) ≤ oddAmplitude :=
  oddPsi_gramAmplitude_le (blockMode g k)

/-- **The table part of the field of the entry `k`**: the column field `T k` for `k < 25`, and
zero for the entries from `25` on. -/
def blockTablePart (T : Fin 25 → ℝ^3 → ℝ^3) (k : ℕ) (y : ℝ^3) : ℝ^3 :=
  if h : k < 25 then T ⟨k, h⟩ y else 0

/-- **The tables of the table part of the entry `k`**: the tables `pT k` of the column for
`k < 25`, and the zero tables for the entries from `25` on. -/
def blockTable (pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : ℕ) : Fin 3 → TrigPoly2 Dβ Dθ ℝ :=
  if h : k < 25 then pT ⟨k, h⟩ else 0

/-- **The budgets of the tables of the entry `k`**: the budgets `S k` of the column for
`k < 25`, and the zero budgets for the entries from `25` on. -/
def blockBudget (S : Fin 25 → Fin 3 → Polynomial ℝ) (k : ℕ) : Fin 3 → Polynomial ℝ :=
  if h : k < 25 then S ⟨k, h⟩ else 0

/-- The table part of a column `k < 25` is the column field. -/
theorem blockTablePart_of_lt (T : Fin 25 → ℝ^3 → ℝ^3) {k : ℕ} (hk : k < 25) :
    blockTablePart T k = T ⟨k, hk⟩ :=
  funext fun _ ↦ dite_eq_left hk

/-- The table part of an entry from `25` on is zero. -/
theorem blockTablePart_of_not_lt (T : Fin 25 → ℝ^3 → ℝ^3) {k : ℕ} (hk : ¬k < 25) :
    blockTablePart T k = 0 :=
  funext fun _ ↦ dite_eq_right hk

/-- The tables of a column `k < 25` are the tables of the column. -/
theorem blockTable_of_lt (pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ) {k : ℕ} (hk : k < 25) :
    blockTable pT k = pT ⟨k, hk⟩ :=
  dite_eq_left hk

/-- The tables of an entry from `25` on are zero. -/
theorem blockTable_of_not_lt (pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ) {k : ℕ} (hk : ¬k < 25) :
    blockTable pT k = 0 :=
  dite_eq_right hk

/-- The budgets of a column `k < 25` are the budgets of the column. -/
theorem blockBudget_of_lt (S : Fin 25 → Fin 3 → Polynomial ℝ) {k : ℕ} (hk : k < 25) :
    blockBudget S k = S ⟨k, hk⟩ :=
  dite_eq_left hk

/-- The budgets of an entry from `25` on are zero. -/
theorem blockBudget_of_not_lt (S : Fin 25 → Fin 3 → Polynomial ℝ) {k : ℕ} (hk : ¬k < 25) :
    blockBudget S k = 0 :=
  dite_eq_right hk

/-- **The table part of every entry is known through the tables of the entry**, at the scale
`22` and with the parity patterns of the columns: the column for `k < 25`, and the zero field
with the zero tables from `25` on. -/
theorem isTableField_blockTablePart {e₀ eπ : Fin 3 → Bool} {T : Fin 25 → ℝ^3 → ℝ^3}
    {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : ∀ c, IsTableField 22 e₀ eπ (T c) (pT c))
    (k : ℕ) : IsTableField 22 e₀ eπ (blockTablePart T k) (blockTable pT k) := by
  by_cases hk : k < 25
  · rw [blockTablePart_of_lt T hk, blockTable_of_lt pT hk]
    exact hT ⟨k, hk⟩
  · rw [blockTablePart_of_not_lt T hk, blockTable_of_not_lt pT hk]
    exact isTableField_zero 22 e₀ eπ Dβ Dθ

/-- **The tables of every entry have the budgets of the entry at every angle**: those of the
column for `k < 25`, and the budget `0` of the zero tables from `25` on. -/
theorem hasFrequencyBudget_blockTable {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i θ, HasFrequencyBudget (fun β ↦ (pT c i).eval β θ) (S c i)) (k : ℕ) (i : Fin 3)
    (θ : ℝ) : HasFrequencyBudget (fun β ↦ (blockTable pT k i).eval β θ) (blockBudget S k i) := by
  by_cases hk : k < 25
  · rw [blockTable_of_lt pT hk, blockBudget_of_lt S hk]
    exact hS ⟨k, hk⟩ i θ
  · rw [blockTable_of_not_lt pT hk, blockBudget_of_not_lt S hk]
    exact hasFrequencyBudget_eval_zero i θ

/-- The budgets of an entry have nonnegative coefficients if the budgets of the columns have. -/
theorem coeff_blockBudget_nonneg {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i j, 0 ≤ (S c i).coeff j) (k : ℕ) (i : Fin 3) (j : ℕ) :
    0 ≤ (blockBudget S k i).coeff j := by
  by_cases hk : k < 25
  · rw [blockBudget_of_lt S hk]
    exact hS ⟨k, hk⟩ i j
  · exact le_of_eq ((Polynomial.coeff_zero j).symm.trans
      (congrArg (fun P : Fin 3 → Polynomial ℝ ↦ (P i).coeff j) (blockBudget_of_not_lt S hk).symm))

/-- The budgets of an entry are monotone in the budgets of the columns, coefficient by
coefficient. -/
theorem coeff_blockBudget_le_coeff_blockBudget {S S' : Fin 25 → Fin 3 → Polynomial ℝ}
    (h : ∀ c i j, (S c i).coeff j ≤ (S' c i).coeff j) (k : ℕ) (i : Fin 3) (j : ℕ) :
    (blockBudget S k i).coeff j ≤ (blockBudget S' k i).coeff j := by
  by_cases hk : k < 25
  · rw [blockBudget_of_lt S hk, blockBudget_of_lt S' hk]
    exact h ⟨k, hk⟩ i j
  · exact le_of_eq ((congrArg (fun P : Fin 3 → Polynomial ℝ ↦ (P i).coeff j)
      (blockBudget_of_not_lt S hk)).trans
      (congrArg (fun P : Fin 3 → Polynomial ℝ ↦ (P i).coeff j) (blockBudget_of_not_lt S' hk).symm))

/-- **The field of an entry of a block is a field "table plus modes"**, for all table fields
`T`, all blocks and all entries: its table part is `blockTablePart T k`, and its mode part is
the November `Q` applied to the combination of the odd Bessel modes with the weights
`blockWeight g k` of the retained odd eigenfunction of the entry. -/
theorem blockField_eq_tableModeField (T : Fin 25 → ℝ^3 → ℝ^3) (g k : ℕ) :
    blockField T g k = tableModeField compensation (blockTablePart T k)
      (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
      (blockWeight g k) :=
  funext fun y ↦ (tableModeField_oddPsi (blockTablePart T k) (blockMode g k) y).symm

/-! ### The four inputs of the rule -/

/-- **The radial function of the pairing of two entries of a block**: `tableModeRadialFun` of
the November `Q` at the tables of the two entries, the odd Bessel modes and the weights of the
two entries. For `0 < r < 32` it is `r²` times the integral over `θ` of the pairing of the two
fields at `point r θ 0` against `sin θ` (`sq_mul_integral_inner_blockField_eq`). -/
def blockRadialFun (pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ) (g a b : ℕ) : ℝ → ℝ :=
  tableModeRadialFun compensation (blockTable pT a) (blockTable pT b)
    (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
    (blockWeight g a) (blockWeight g b)

/-- **The pairing of two entries of a block is invariant under the rotations about the axis**,
for every family of column fields known through tables at the scale `22`. -/
theorem isInvariantUnderAxisRotation_inner_blockField {e₀ eπ : Fin 3 → Bool}
    {T : Fin 25 → ℝ^3 → ℝ^3} {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    (hT : ∀ c, IsTableField 22 e₀ eπ (T c) (pT c)) (g a b : ℕ) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪blockField T g a x, blockField T g b x⟫ := by
  rw [blockField_eq_tableModeField T g a, blockField_eq_tableModeField T g b]
  exact isInvariantUnderAxisRotation_inner_tableModeField compensation
    (isTableField_blockTablePart hT a) (isTableField_blockTablePart hT b) _ _ _ _ _

/-- **The pairing of two entries of a block is integrable on the ball of radius `32`**, for
every family of column fields known through tables at the scale `22`. Nothing is asked of the
size of the fields near the origin. -/
theorem integrableOn_inner_blockField {e₀ eπ : Fin 3 → Bool} {T : Fin 25 → ℝ^3 → ℝ^3}
    {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : ∀ c, IsTableField 22 e₀ eπ (T c) (pT c))
    (g a b : ℕ) :
    IntegrableOn (fun x ↦ ⟪blockField T g a x, blockField T g b x⟫) (ball (0 : ℝ^3) 32) := by
  rw [blockField_eq_tableModeField T g a, blockField_eq_tableModeField T g b]
  exact integrableOn_inner_tableModeField compensation gramBudgets_compensation.dirichlet
    (isTableField_blockTablePart hT a) (isTableField_blockTablePart hT b) _ _ _ _ _

/-- **The radial function of two entries of a block is smooth on the line.** -/
theorem contDiff_blockRadialFun (pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ) (g a b : ℕ) :
    ContDiff ℝ ∞ (blockRadialFun pT g a b) :=
  contDiff_tableModeRadialFun compensation (blockTable pT a) (blockTable pT b) _ _ _
    (blockWeight g a) (blockWeight g b)

/-- **The radial function of two entries of a block is the radial integrand of their
pairing.** For every family of column fields known through tables at the scale `22` and
`0 < r < 32`, `r²` times the integral over `θ ∈ (0, π)` of the pairing of the two fields at
`point r θ 0` against `sin θ` is `blockRadialFun pT g a b r`. -/
theorem sq_mul_integral_inner_blockField_eq {e₀ eπ : Fin 3 → Bool} {T : Fin 25 → ℝ^3 → ℝ^3}
    {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : ∀ c, IsTableField 22 e₀ eπ (T c) (pT c))
    (g a b : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π,
        ⟪blockField T g a (point r θ 0), blockField T g b (point r θ 0)⟫ * sin θ =
      blockRadialFun pT g a b r := by
  rw [blockField_eq_tableModeField T g a, blockField_eq_tableModeField T g b]
  exact sq_mul_integral_inner_tableModeField_eq compensation (isTableField_blockTablePart hT a)
    (isTableField_blockTablePart hT b) basisParameters_oddRoot (blockWeight g a)
    (blockWeight g b) hr

/-! ### The bounds of the derivatives -/

/-- **The bound of the derivative of order `n` of the radial function of two entries**, from
the budgets `S` of the tables of the columns: the part "table times table" of the budgets of
the two entries, the two parts "modes times table" and the part "modes times modes", at the
row budgets `oddRowBudget`, the rates `oddRate`, `oddRateSum` and the amplitude `oddAmplitude`
of the odd sector. It does not depend on the block. -/
def blockRadialBound (S : Fin 25 → Fin 3 → Polynomial ℝ) (a b n : ℕ) : ℝ :=
  tableTableBound (blockBudget S a) (blockBudget S b) n +
    modeTableBound oddRowBudget oddRate oddAmplitude (blockBudget S a) n +
    modeTableBound oddRowBudget oddRate oddAmplitude (blockBudget S b) n +
    modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n

/-- **The derivatives of the radial function of two entries of a block up to the order `64`.**
Let the tables `pT c i` of the columns have the frequency budgets `S c i` at every angle. Then
for every block, every pair of entries, `n ≤ 64` and `x ∈ [0, 32]` the derivative of order `n`
of `blockRadialFun pT g a b` at `x` is at most `blockRadialBound S a b n` in absolute value. A
column with the zero table has the budget `0`. -/
theorem abs_iteratedDeriv_blockRadialFun_le {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i θ, HasFrequencyBudget (fun β ↦ (pT c i).eval β θ) (S c i)) (g a b : ℕ) {n : ℕ}
    (hn : n ≤ 64) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (blockRadialFun pT g a b) x| ≤ blockRadialBound S a b n := by
  have h := abs_iteratedDeriv_tableModeRadialFun_le compensation
    (hasFrequencyBudget_blockTable hS a) (hasFrequencyBudget_blockTable hS b)
    (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
    (blockWeight g a) (blockWeight g b) sum_abs_coefficient_compensation_le oddRate_nonneg
    basisRadialRate_oddMode_le oddRateSum_nonneg basisRadialRate_oddMode_add_le hn hx
  have hS0 : ∀ (k : ℕ) (i : Fin 3) (j : ℕ), 0 ≤ (blockBudget S k i).coeff j := fun k i j ↦
    (hasFrequencyBudget_blockTable hS k i 0).coeff_nonneg j
  refine h.trans ?_
  unfold blockRadialBound
  exact add_le_add (add_le_add (add_le_add le_rfl
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg
      (gramAmplitude_nonneg _ _ _ _) (gramAmplitude_blockWeight_le g b) (hS0 a)
      (fun _ _ ↦ le_rfl) n))
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg
      (gramAmplitude_nonneg _ _ _ _) (gramAmplitude_blockWeight_le g a) (hS0 b)
      (fun _ _ ↦ le_rfl) n))
    (modeModeBound_le_modeModeBound oddRowBudget_nonneg (fun _ ↦ le_rfl) oddRateSum_nonneg
      le_rfl (gramAmplitude_nonneg _ _ _ _) (gramAmplitude_nonneg _ _ _ _)
      (gramAmplitude_blockWeight_le g a) (gramAmplitude_blockWeight_le g b) n)

/-- **The first derivative of the radial function of two entries of a block** on `[0, 32]` is
at most `blockRadialBound S a b 1` in absolute value, under the hypothesis of
`abs_iteratedDeriv_blockRadialFun_le`. -/
theorem abs_deriv_blockRadialFun_le {pT : Fin 25 → Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i θ, HasFrequencyBudget (fun β ↦ (pT c i).eval β θ) (S c i)) (g a b : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |deriv (blockRadialFun pT g a b) x| ≤ blockRadialBound S a b 1 := by
  rw [← iteratedDeriv_one]
  exact abs_iteratedDeriv_blockRadialFun_le hS g a b (by norm_num) hx

/-- **The bound is monotone in the budgets of the columns**: for budgets `S` with nonnegative
coefficients that are at most `S'` coefficient by coefficient,
`blockRadialBound S a b n ≤ blockRadialBound S' a b n`. -/
theorem blockRadialBound_le_blockRadialBound {S S' : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i j, 0 ≤ (S c i).coeff j) (h : ∀ c i j, (S c i).coeff j ≤ (S' c i).coeff j)
    (a b n : ℕ) : blockRadialBound S a b n ≤ blockRadialBound S' a b n := by
  have h0 := coeff_blockBudget_nonneg hS
  have hle := coeff_blockBudget_le_coeff_blockBudget h
  unfold blockRadialBound
  exact add_le_add (add_le_add (add_le_add
    (tableTableBound_le_tableTableBound (h0 a) (h0 b) (hle a) (hle b) n)
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg oddAmplitude_nonneg
      le_rfl (h0 a) (hle a) n))
    (modeTableBound_le_modeTableBound oddRowBudget_nonneg oddRate_nonneg oddAmplitude_nonneg
      le_rfl (h0 b) (hle b) n)) le_rfl

/-! ### Band lists -/

/-- **The band lists of the entry `k`**: the band lists `L k` of the column for `k < 25`, and
the empty lists for the entries from `25` on. -/
def blockBandList (L : Fin 25 → Fin 3 → List ℚ) (k : ℕ) : Fin 3 → List ℚ :=
  if h : k < 25 then L ⟨k, h⟩ else fun _ ↦ []

/-- The band lists of a column `k < 25` are the band lists of the column. -/
theorem blockBandList_of_lt (L : Fin 25 → Fin 3 → List ℚ) {k : ℕ} (hk : k < 25) :
    blockBandList L k = L ⟨k, hk⟩ :=
  dite_eq_left hk

/-- The band lists of an entry from `25` on are empty. -/
theorem blockBandList_of_not_lt (L : Fin 25 → Fin 3 → List ℚ) {k : ℕ} (hk : ¬k < 25) :
    blockBandList L k = fun _ ↦ [] :=
  dite_eq_right hk

/-- **The budgets of an entry for band lists**: if the budgets of the columns are the budgets
`bandPoly Δ (L c i)` of band lists, the budgets of the entry `k` are those of the band lists
`blockBandList L k`. The empty list has the budget `0`. -/
theorem blockBudget_bandPoly (Δ : ℕ) (L : Fin 25 → Fin 3 → List ℚ) (k : ℕ) (i : Fin 3) :
    blockBudget (fun c i ↦ bandPoly Δ (L c i)) k i = bandPoly Δ (blockBandList L k i) := by
  by_cases hk : k < 25
  · exact (congrArg (fun P : Fin 3 → Polynomial ℝ ↦ P i)
      (blockBudget_of_lt (fun c i ↦ bandPoly Δ (L c i)) hk)).trans
      (congrArg (fun l : Fin 3 → List ℚ ↦ bandPoly Δ (l i)) (blockBandList_of_lt L hk)).symm
  · exact (congrArg (fun P : Fin 3 → Polynomial ℝ ↦ P i)
      (blockBudget_of_not_lt (fun c i ↦ bandPoly Δ (L c i)) hk)).trans
      (congrArg (fun l : Fin 3 → List ℚ ↦ bandPoly Δ (l i)) (blockBandList_of_not_lt L hk)).symm

/-- **The part "table times table" for band lists is a rational number**: for band lists
`La i`, `Lb i` of the width `Δ`, it is `2 · 22²` times the sum over the frame components of the
moments `bandMoment 22 n Δ 2` of the products `bandMul (La i) (Lb i)`. -/
theorem tableTableBound_bandPoly (Δ : ℕ) (La Lb : Fin 3 → List ℚ) (n : ℕ) :
    tableTableBound (fun i ↦ bandPoly Δ (La i)) (fun i ↦ bandPoly Δ (Lb i)) n =
      2 * 22 ^ 2 * ∑ i, ((bandMoment 22 n Δ 2 (bandMul (La i) (Lb i)) : ℚ) : ℝ) := by
  unfold tableTableBound
  exact congrArg (fun s : ℝ ↦ 2 * 22 ^ 2 * s)
    (Finset.sum_congr rfl fun i _ ↦ budgetMoment_bandPoly_mul n Δ (La i) (Lb i))

/-- **The part "modes times table" for band lists**: for band lists `L i` of the width `Δ`, it
is `32 · 22 · √2 · A` times the sum over the frame components of the band sums of the weights
`modeTableWeight qw ρ₀ n` at the exponents `b Δ + 1` of the bands. -/
theorem modeTableBound_bandPoly {M : ℕ} (qw : Fin M → ℝ) (ρ₀ A : ℝ) (Δ : ℕ)
    (L : Fin 3 → List ℚ) (n : ℕ) :
    modeTableBound qw ρ₀ A (fun i ↦ bandPoly Δ (L i)) n =
      32 * 22 * √2 * (A * ∑ i, bandWeightedSum (modeTableWeight qw ρ₀ n) Δ 1 (L i)) := by
  unfold modeTableBound
  exact congrArg (fun s : ℝ ↦ 32 * 22 * √2 * (A * s))
    (Finset.sum_congr rfl fun i _ ↦ modeTableMoment_bandPoly qw ρ₀ n Δ (L i))

/-- **The bound of two entries for band lists.** If the budgets of the columns are the budgets
`bandPoly Δ (L c i)` of band lists of the width `Δ`, then `blockRadialBound` is the sum of the
rational part "table times table" of the band lists of the two entries, of the two parts
"modes times table" as band sums of the weights of the modes, and of the part "modes times
modes". -/
theorem blockRadialBound_bandPoly (Δ : ℕ) (L : Fin 25 → Fin 3 → List ℚ) (a b n : ℕ) :
    blockRadialBound (fun c i ↦ bandPoly Δ (L c i)) a b n =
      2 * 22 ^ 2 * ∑ i, ((bandMoment 22 n Δ 2
          (bandMul (blockBandList L a i) (blockBandList L b i)) : ℚ) : ℝ) +
        32 * 22 * √2 * (oddAmplitude * ∑ i,
          bandWeightedSum (modeTableWeight oddRowBudget oddRate n) Δ 1 (blockBandList L a i)) +
        32 * 22 * √2 * (oddAmplitude * ∑ i,
          bandWeightedSum (modeTableWeight oddRowBudget oddRate n) Δ 1 (blockBandList L b i)) +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  have ea : blockBudget (fun c i ↦ bandPoly Δ (L c i)) a =
      fun i ↦ bandPoly Δ (blockBandList L a i) := funext fun i ↦ blockBudget_bandPoly Δ L a i
  have eb : blockBudget (fun c i ↦ bandPoly Δ (L c i)) b =
      fun i ↦ bandPoly Δ (blockBandList L b i) := funext fun i ↦ blockBudget_bandPoly Δ L b i
  unfold blockRadialBound
  rw [ea, eb, tableTableBound_bandPoly Δ (blockBandList L a) (blockBandList L b) n,
    modeTableBound_bandPoly oddRowBudget oddRate oddAmplitude Δ (blockBandList L a) n,
    modeTableBound_bandPoly oddRowBudget oddRate oddAmplitude Δ (blockBandList L b) n]

/-- **The weight of the modes at one exponent from a kernel sum.** For a numerator `r` with
`1/32 + oddRate + (e + 126) / 22 ≤ r / 40000`: if
`tableShiftNat gramTable r n ≤ B · 2 ^ 40 · 40000 ^ n`, then the weight
`modeTableWeight oddRowBudget oddRate n e` of the exponent `e` at the order `n` is at most `B`.
It is `modeTableWeight_le_of_nat` at the table of the row budgets of the November `Q`. -/
theorem modeTableWeight_oddRowBudget_le {e r n B : ℕ}
    (hr : 1 / 32 + oddRate + ((e + 2 * 63 : ℕ) : ℝ) / 22 ≤ (r : ℝ) / 40000)
    (h : tableShiftNat gramTable r n ≤ B * 2 ^ 40 * 40000 ^ n) :
    modeTableWeight oddRowBudget oddRate n e ≤ (B : ℝ) :=
  modeTableWeight_le_of_nat gramTable_length oddRate_nonneg hr h

/-- **The part "modes times modes" at the order `1`** is at most
`3 · 32² · oddAmplitude² · 2400`: the double sum of order `1` of `gramBudgets_compensation`. -/
theorem modeModeBound_oddRowBudget_one_le :
    modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude 1 ≤
      3 * 32 ^ 2 * (oddAmplitude * oddAmplitude) * 2400 := by
  unfold modeModeBound
  exact mul_le_mul_of_nonneg_left gramBudgets_compensation.slope
    (mul_nonneg (by norm_num) (mul_nonneg oddAmplitude_nonneg oddAmplitude_nonneg))

/-- **The part "modes times modes" at the order `64`** is at most
`3 · 32² · oddAmplitude² · 45 · 10 ^ 108`: the double sum of order `64` of
`gramBudgets_compensation`. -/
theorem modeModeBound_oddRowBudget_64_le :
    modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude 64 ≤
      3 * 32 ^ 2 * (oddAmplitude * oddAmplitude) * (45 * 10 ^ 108) := by
  unfold modeModeBound
  exact mul_le_mul_of_nonneg_left gramBudgets_compensation.remainder
    (mul_nonneg (by norm_num) (mul_nonneg oddAmplitude_nonneg oddAmplitude_nonneg))

/-! ### The columns of the November data -/

/-- The four inputs of the rule of the ball at the columns of the November data, for every
block and every pair of entries, with no hypothesis: the pairing of the fields
`blockField columnTableField g a` and `blockField columnTableField g b` is invariant under the
rotations about the axis and integrable on the ball of radius `32`, and
`blockRadialFun columnTableTrig g a b` is smooth and is its radial integrand on `(0, 32)`. -/
example (g a b : ℕ) :
    IsInvariantUnderAxisRotation
        (fun x ↦ ⟪blockField columnTableField g a x, blockField columnTableField g b x⟫) ∧
      IntegrableOn (fun x ↦ ⟪blockField columnTableField g a x, blockField columnTableField g b x⟫)
        (ball (0 : ℝ^3) 32) ∧
      ContDiff ℝ ∞ (blockRadialFun columnTableTrig g a b) ∧
      ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π,
          ⟪blockField columnTableField g a (point r θ 0),
            blockField columnTableField g b (point r θ 0)⟫ * sin θ =
        blockRadialFun columnTableTrig g a b r :=
  ⟨isInvariantUnderAxisRotation_inner_blockField isTableField_columnTableField g a b,
    integrableOn_inner_blockField isTableField_columnTableField g a b,
    contDiff_blockRadialFun columnTableTrig g a b,
    fun _ hr ↦ sq_mul_integral_inner_blockField_eq isTableField_columnTableField g a b hr⟩

/-- The two bounds of the rule at the columns of the November data, with the budgets of the
tables as the only hypothesis: `abs_iteratedDeriv_blockRadialFun_le` at the order `64` and
`abs_deriv_blockRadialFun_le`, at `pT = columnTableTrig`. -/
example {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i θ, HasFrequencyBudget (fun β ↦ (columnTableTrig c i).eval β θ) (S c i))
    (g a b : ℕ) :
    (∀ x ∈ Icc (0 : ℝ) 32,
        |iteratedDeriv 64 (blockRadialFun columnTableTrig g a b) x| ≤ blockRadialBound S a b 64) ∧
      ∀ x ∈ Icc (0 : ℝ) 32,
        |deriv (blockRadialFun columnTableTrig g a b) x| ≤ blockRadialBound S a b 1 :=
  ⟨fun _ hx ↦ abs_iteratedDeriv_blockRadialFun_le hS g a b le_rfl hx,
    fun _ hx ↦ abs_deriv_blockRadialFun_le hS g a b hx⟩

end NavierStokes.Nonuniqueness.Exact.OddBall
