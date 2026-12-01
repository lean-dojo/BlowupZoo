/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveBudgets
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.Reduction
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBudgetRows
import Mathlib.Tactic.NormNum

/-!
# The frequency budget of the tables of the residual of the solve of the November data

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) has a part `T⁰` that is known through tables: the adjoint residual of the stored
eigenfunction at the multiplier of the trial plus the Stokes residual of the stored trial at
its mass weight. The radial rule of its pairings with the mode fields over the ball asks, for
each of its three tables `p` and every angle `θ`, for a budget by frequency of the function
`β ↦ p.eval β θ`. Which band lists are budgets of the tables of `T⁰`?

## The idea

Everything is an instance. The 32 exact leaves of a stored odd field whose masses pass their
kernel checks have the band lists of its stored row of the masses of 24 series
(`hasRowBudget_bandPoly_solveLeaves_of_check`); the eigenfunction and the trial pass, with
their rows on the grids `8 · 2^207` and `8 · 2^191` in eleven bands of width `64`, and the ten
leaves of the profile have the band lists of its stored masses in 23 bands. The multiplier of
the trial is `-2.5222…`, at most `81/32` in absolute value, and the mass weight is taken at
most `1/4`. So the table of `T⁰` at every `θ` has the band list of the recursion over the two
row expressions divided by `22² = 484` (`auxiliaryTablePartCaps`), a closed rational program
on three stored rows of natural numbers.

## Main results

For the November data (one example each).

* `abs_auxiliaryMultiplier_le`, `abs_auxiliaryMultiplier_le_ratCast`, `abs_massWeight_le`: the
  multiplier of the trial is at most `81/32` and its mass weight `23187/100000` at most `1/4`
  in absolute value.
* `solveTableLeafCaps`, `hasRowBudget_bandPoly_solveLeaves_rawEigenfunction`,
  `hasRowBudget_bandPoly_solveLeaves_rawAuxiliary` (every `lam` with `|lam| ≤ Λ`, all 32 leaves
  and every index after them): the leaves of the eigenfunction and of the trial at the November
  profile have the band lists `solveTableLeafCaps 207 Λ eigenSeriesMasses i` and
  `solveTableLeafCaps 191 Λ auxiliarySeriesMasses i` at the band width `64`.
* `auxiliaryTablePartCaps`, `hasFrequencyBudget_eval_auxiliaryTablePartTrig` (every mass weight
  `η` with `|η| ≤ 1/4`, every component `k`, every `θ`): the function
  `β ↦ (auxiliaryTablePartTrig η k).eval β θ` has the budget
  `bandPoly 64 (auxiliaryTablePartCaps k)`.

## Relations

`hasRowBudget_bandPoly_solveLeaves_of_check`, `solveLeafMassCaps`, `tablePartBands`,
`hasFrequencyBudget_eval_adjointResidualTrig_add_stokesResidualTrig`
(`Exact/AuxSolve/SolveBudgets.lean`); `November.auxiliaryTablePartTrig`
(`Exact/AuxSolve/Reduction.lean`); `auxiliaryMultiplier_eq` (`SolveRows.lean`);
`eigenFieldRows`, `eigenPressureRows`, `auxiliaryFieldRows`, `auxiliaryPressureRows`
(`ExactCert/OddPrograms/DataSound.lean`); `rowMasses_eigenMassTables`,
`rowMasses_auxiliaryMassTables`, `bandIndex_field_lt` (`FieldBudgetRows.lean`);
`sum_abs_familyLaurent_le_oddColumnSize` (`ColumnSizeSound.lean`); the kernel checks
`eigenSeriesMasses_check`, `auxiliarySeriesMasses_check` (`EigenDataSeriesMasses.lean`,
`AuxiliaryDataSeriesMasses.lean`); `hasRowBudget_bandPoly_residualLeaves_profileCaps`,
`profileLeafCaps`, `profileSeriesMasses` (`TableBudgetRows.lean`, `ProfileBudgets.lean`,
`ProfileSeriesMasses.lean`). The statement about the table is the hypothesis on the tables of
`OddBall.abs_iteratedDeriv_tableModeRadialFun_le` (`Exact/OddBall/RadialBound.lean`). The band
lists are evaluated in `SolveBudgetNumbers.lean`.

## What stays open

No number is computed here. The band lists bound sums of absolute values of the stored
coefficients, so they do not see the cancellation in the residual. The residual of the solve
is not bounded in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen)

/-! ### The multiplier and the mass weight of the trial -/

/-- The multiplier `-1419878944274035 / 2⁴⁹ = -2.5222…` of the trial is at most `81/32` in
absolute value. -/
theorem abs_auxiliaryMultiplier_le : |November.auxiliaryMultiplier| ≤ 81 / 32 := by
  rw [auxiliaryMultiplier_eq, abs_le]
  constructor <;> norm_num

/-- The bound `81/32` of the multiplier of the trial with the cast of the rational number
`81/32`: the form of the hypothesis on `λ` of the budgets of the leaves. -/
theorem abs_auxiliaryMultiplier_le_ratCast :
    |November.auxiliaryMultiplier| ≤ ((81 / 32 : ℚ) : ℝ) :=
  abs_auxiliaryMultiplier_le.trans (le_of_eq (by norm_num))

/-- The mass weight `23187/100000` of the trial is at most `1/4` in absolute value: the
hypothesis on `η` of `hasFrequencyBudget_eval_auxiliaryTablePartTrig`. -/
theorem abs_massWeight_le : |(23187 / 100000 : ℝ)| ≤ 1 / 4 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 23187 / 100000)]
  norm_num

/-! ### The leaves of the two fields -/

/-- The band lists of the 32 exact leaves of a stored odd field at the November profile, for
`|lam| ≤ Λ`, from the stored row `lit` of the masses of the series of the field in eleven
bands on the grid `8 · 2^p`: `solveLeafMassCaps` with the band lists `profileLeafCaps` of the
stored masses of the profile for its ten leaves. Bands of width `64`. -/
def solveTableLeafCaps (p : ℕ) (Λ : ℚ) (lit : ℕ) : ℕ → List ℚ :=
  solveLeafMassCaps 11 p Λ lit (profileLeafCaps 23 200 profileSeriesMasses)

/-- **The exact leaves of the eigenfunction at the November profile, in bands of width
`64`.** For every `lam` with `|lam| ≤ Λ` and every `i`: the leaf `i` of
`solveLeaves rawEigenfunction profile lam β`, as functions of `β`, has the budget of the band
list `solveTableLeafCaps 207 Λ eigenSeriesMasses i` of the stored masses of the eigenfunction,
on the grid `8 · 2^207`, on its `opLeafLen 150 350 i` slots. -/
theorem hasRowBudget_bandPoly_solveLeaves_rawEigenfunction {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ)
    (i : ℕ) :
    HasRowBudget (opLeafLen 150 350 i)
      (fun β ↦ solveLeaves November.rawEigenfunction November.profile lam β i)
      (bandPoly 64 (solveTableLeafCaps 207 Λ eigenSeriesMasses i)) :=
  hasRowBudget_bandPoly_solveLeaves_of_check November.rawEigenfunction_scale eigenFieldRows
    eigenPressureRows rowMasses_eigenMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt eigenSeriesMasses_check November.profile hΛ
    (fun _ h13 h22 ↦
      hasRowBudget_bandPoly_residualLeaves_profileCaps November.rawEigenfunction lam h13 h22) i

/-- **The exact leaves of the trial at the November profile, in bands of width `64`**: for
every `lam` with `|lam| ≤ Λ` and every `i`, the leaf `i` of
`solveLeaves rawAuxiliary profile lam β` has the budget of the band list
`solveTableLeafCaps 191 Λ auxiliarySeriesMasses i` of the stored masses of the trial, on the
grid `8 · 2^191`, on its `opLeafLen 150 350 i` slots. -/
theorem hasRowBudget_bandPoly_solveLeaves_rawAuxiliary {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ)
    (i : ℕ) :
    HasRowBudget (opLeafLen 150 350 i)
      (fun β ↦ solveLeaves November.rawAuxiliary November.profile lam β i)
      (bandPoly 64 (solveTableLeafCaps 191 Λ auxiliarySeriesMasses i)) :=
  hasRowBudget_bandPoly_solveLeaves_of_check November.rawAuxiliary_scale auxiliaryFieldRows
    auxiliaryPressureRows rowMasses_auxiliaryMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt auxiliarySeriesMasses_check November.profile hΛ
    (fun _ h13 h22 ↦
      hasRowBudget_bandPoly_residualLeaves_profileCaps November.rawAuxiliary lam h13 h22) i

/-! ### The tables of the part known through tables -/

/-- The band list of the component `k` of the tables of the part `T⁰` of the residual of the
solve, for mass weights of the trial at most `1/4` in absolute value: `tablePartBands` at the
band lists of the leaves of the eigenfunction with the bound `81/32` of the multiplier and of
the leaves of the trial with the bound `1/4`. Bands of width `64`; the entries are sums and
products of the stored masses over powers of two, every entry over `484`. -/
def auxiliaryTablePartCaps (k : ℕ) : List ℚ :=
  tablePartBands 64 350 (solveTableLeafCaps 207 (81 / 32) eigenSeriesMasses)
    (solveTableLeafCaps 191 (1 / 4) auxiliarySeriesMasses) k

/-- **The tables of the part `T⁰` of the residual of the solve, at every `θ`, in bands of width
`64`.** For every mass weight `η` with `|η| ≤ 1/4`, every component `k` and every `θ`: the
function `β ↦ (auxiliaryTablePartTrig η k).eval β θ`, the table of the degrees `(2007, 1001)`
of the adjoint residual of the stored eigenfunction at the multiplier of the trial plus the
Stokes residual of the stored trial at `η`, has the budget
`bandPoly 64 (auxiliaryTablePartCaps k)`. The mass weight `23187/100000` of the trial is such
an `η`. -/
theorem hasFrequencyBudget_eval_auxiliaryTablePartTrig {η : ℝ} (hη : |η| ≤ 1 / 4) (k : Fin 3)
    (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (November.auxiliaryTablePartTrig η k).eval β θ)
      (bandPoly 64 (auxiliaryTablePartCaps k)) :=
  hasFrequencyBudget_eval_adjointResidualTrig_add_stokesResidualTrig (Nβ := 2007) (Nθ := 1001)
    November.rawEigenfunction_scale November.rawAuxiliary_scale November.profile (by norm_num)
    (by norm_num) (by norm_num) November.auxiliaryMultiplier η (by norm_num)
    (hasRowBudget_bandPoly_solveLeaves_rawEigenfunction abs_auxiliaryMultiplier_le_ratCast)
    (hasRowBudget_bandPoly_solveLeaves_rawAuxiliary (Λ := 1 / 4)
      (hη.trans (le_of_eq (by norm_num)))) k θ

end NavierStokes.Nonuniqueness.Exact.OddPrograms
