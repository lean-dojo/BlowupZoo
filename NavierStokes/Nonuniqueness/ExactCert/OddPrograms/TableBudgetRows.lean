/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileBudgets
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.TableBudget
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.FieldBudgetRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ProfileSeriesMasses
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.InstanceData
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.MeshRows
import Mathlib.Tactic.NormNum

/-!
# The frequency budgets of the tables of the November odd fields

## Motivation

The radial rule of the ball family of (4.78) and of the pairings of (4.87) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) bounds derivatives of high order in `r` of products of the
tables of two fields along `β = arctan (r / 22)`. It asks, for each table `p` of a field and
every angle `θ`, for a budget by frequency of the function `β ↦ p.eval β θ`. Which band lists
are budgets of the residual tables and of the weighted velocity tables of the 25 stored odd
inverse fields, of the eigenfunction and of the trial, at the November profile and the stored
eigenvalue?

## The idea

Everything is an instance. The ten leaves of the profile have the band lists
`profileLeafCaps` of its stored masses: the stored rows of the profile are within `2^-120` of
its coefficients, the stored sizes bound its exact angular rows, and the kernel has checked
its seven tables and the masses of its ten series in 23 bands of width `64`
(`ProfileMasses.lean`, `ProfileSeriesMasses.lean`). The leaves of a field have the band lists
`leafCaps` of its stored masses (`FieldBudgetRows.lean`), with the bound `1/8` of the stored
eigenvalue `-0.1132`. The leaf of `2 cos θ` has the list `[2]`. So all 27 leaves of the row
expression of the residual table have band lists (`tableLeafCaps`), the table at every `θ` has
the band list of the recursion over its row expression divided by `22² = 484`
(`residualTableCaps`), and the weighted velocity table the band list of one stored series.

## Main results

For the November data (one example each field).

* `hasRowBudget_bandPoly_residualLeaves_profileCaps` (every stored odd field, every `lam`):
  the leaves `13 ≤ i ≤ 22` at the November profile have the band lists
  `profileLeafCaps 23 200 profileSeriesMasses i` at the band width `64`, on 1401 slots.
* `abs_rawEigenvalue_le_ratCast`: the stored eigenvalue is at most the rational number `1/8`
  in absolute value, the form with a cast of `abs_rawEigenvalue_le` (`MeshRows.lean`).
* `tableLeafCaps`, `residualTableCaps`, `hasFrequencyBudget_eval_rawResidualTrig_tableCaps`
  (every stored odd field of the scale `22` with 300 radial modes and 150 columns whose leaves
  have the band lists `leafCaps 11 p (1/8) lit`): the residual table at the November profile
  and the stored eigenvalue, with the degrees `(2007, 1001)`, at every `θ`.
* `hasFrequencyBudget_eval_rawResidualTrig_rawInverseOdd`,
  `hasFrequencyBudget_eval_rawResidualTrig_rawEigenfunction`,
  `hasFrequencyBudget_eval_rawResidualTrig_rawAuxiliary`: for every component `k` and every
  `θ`, the function `β ↦ (B.rawResidualTrig profile rawEigenvalue k).eval β θ` has the budget
  `bandPoly 64 (residualTableCaps p lit k)`, with `p = 191` and `lit = seriesMasses j` for the
  inverse field `j`, `207` and `eigenSeriesMasses` for the eigenfunction, `191` and
  `auxiliarySeriesMasses` for the trial.
* `hasFrequencyBudget_eval_weightedVelocityTrig_rawInverseOdd`,
  `hasFrequencyBudget_eval_weightedVelocityTrig_rawEigenfunction`,
  `hasFrequencyBudget_eval_weightedVelocityTrig_rawAuxiliary`: the function
  `β ↦ (B.weightedVelocityTrig k).eval β θ` has the budget
  `bandPoly 64 (seriesCaps 11 p lit (21 + k))`.

## Relations

`hasRowBudget_bandPoly_residualLeaves_profile_of_check`, `profileLeafCaps`
(`Exact/OddPrograms/ProfileBudgets.lean`); `hasFrequencyBudget_eval_rawResidualTrig`,
`hasFrequencyBudget_eval_weightedVelocityTrig_of_check`, `tableLeafBands`,
`hasRowBudget_bandPoly_residualLeaves_tableLeafBands`, `scalarBands`
(`Exact/OddPrograms/TableBudget.lean`); `leafCaps`, `seriesCaps`
(`Exact/OddPrograms/BandMass.lean`); the leaves of the three families and their row masses
(`FieldBudgetRows.lean`); the kernel checks `profileMassTables_check`,
`profileSeriesMasses_check` (`ProfileMasses.lean`, `ProfileSeriesMasses.lean`);
`sum_abs_profileFamilyLaurent_le_profileColumnSize`, `sum_abs_familyLaurent_le_oddColumnSize`
(`ColumnSizeSound.lean`); `November.abs_profile_radial_sub_le`, `abs_profile_swirl_sub_le`
(`ExactCert/OperatorRows/InstanceData.lean`); `abs_rawEigenvalue_le`
(`ExactCert/OddPrograms/MeshRows.lean`); `RowExpr.bandBudget` (`RowExprBudget.lean`). The
statements have the form of the hypotheses `hSa`, `hSb` of the bounds of the radial function
of two table fields (`OddBall.abs_iteratedDeriv_tableModeRadialFun_le`,
`Exact/OddBall/RadialBound.lean`), whose bounds read the band lists through `bandMoment` and
`bandMul` (`RowExprBudget.lean`). The band lists of the 25 inverse fields are equal to lists
of stored numbers (`residualTableCaps_eq_slotQuotients`, `ColumnRemainderChecks.lean`), which
is the form in which a kernel test reads them.

## What stays open

No number is computed from the band lists here: `residualTableCaps` is a closed rational
program on the stored rows of masses, and its moments are evaluated where the rule is applied.
The band lists bound sums of absolute values of the stored coefficients, so they do not see
the cancellation in the residual; the bound of (4.78) and of (4.87) is not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual (velExprOf)
open NavierStokes.Nonuniqueness.Exact.November (opKernel abs_profile_radial_sub_le
  abs_profile_swirl_sub_le)

/-! ### The leaves of the November profile -/

/-- The exponents of the profile with 700 radial rows, at most `1402`, have bands below `23`
at the band width `64`. -/
theorem bandIndex_profile_lt : bandIndex 64 (2 * 700 + 2) < 23 := by decide

/-- **The leaves of the November profile, in bands of width `64`.** For every stored odd field
`B`, every `lam` and every leaf `13 ≤ i ≤ 22`: the 1401 entries of the leaf
`residualLeaves B profile lam β i`, as functions of `β`, have the budget of the band list
`profileLeafCaps 23 200 profileSeriesMasses i` of the stored masses of the profile, on the grid
`8 · 2^200`. -/
theorem hasRowBudget_bandPoly_residualLeaves_profileCaps {M L : ℕ}
    (B : Eigenpair.CandidateCoefficients M L) (lam : ℝ) {i : ℕ} (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    HasRowBudget 1401 (fun β ↦ residualLeaves B November.profile lam β i)
      (bandPoly 64 (profileLeafCaps 23 200 profileSeriesMasses i)) :=
  hasRowBudget_bandPoly_residualLeaves_profile_of_check B November.profile
    (prad := opKernel.prad) (psw := opKernel.psw) abs_profile_radial_sub_le
    abs_profile_swirl_sub_le (fun _ hf l ↦ sum_abs_profileFamilyLaurent_le_profileColumnSize hf l)
    profileMassTables_check (by norm_num) bandIndex_profile_lt profileSeriesMasses_check lam
    h13 h22

/-! ### The residual tables -/

/-- The bound `1/8` of the stored eigenvalue `-0.1132` (`abs_rawEigenvalue_le`) with the cast
of the rational number `1/8`: the form of the hypothesis on `λ` of the budgets of the leaves. -/
theorem abs_rawEigenvalue_le_ratCast : |November.rawEigenvalue| ≤ ((1 / 8 : ℚ) : ℝ) :=
  abs_rawEigenvalue_le.trans (le_of_eq (by norm_num))

/-- The band lists of the 27 leaves of the residual of a stored odd field at the November
profile and the stored eigenvalue, from the stored row `lit` of the masses of the series of
the field on the grid `8 · 2^p`: `leafCaps` with the bound `1/8` of the eigenvalue for the
leaves of the field, `profileLeafCaps` of the stored masses of the profile for its ten leaves,
`[2]` for the row of `2 cos θ`. -/
def tableLeafCaps (p lit : ℕ) : ℕ → List ℚ :=
  tableLeafBands (leafCaps 11 p (1 / 8) lit) (profileLeafCaps 23 200 profileSeriesMasses)

/-- The band list of the component `k` of the residual table of a stored odd field at the
November profile and the stored eigenvalue, from the stored row `lit` of the masses of the
field on the grid `8 · 2^p`: the recursion over the row expression `velExprOf 350 k` at the
band lists of the leaves and of the scalars, every entry over `484`. Bands of width `64`. -/
def residualTableCaps (p lit k : ℕ) : List ℚ :=
  (RowExpr.bandBudget (tableLeafCaps p lit) (scalarBands 64) (velExprOf 350 k)).map fun x ↦
    1 / 484 * x

/-- **The residual table at the November profile and the stored eigenvalue, at every `θ`, from
the band lists of the leaves of the field.** For a stored odd field `B` of the scale `22` with
300 radial modes and 150 columns whose leaves `i ≤ 12` and `24 ≤ i ≤ 26` at the November
profile and the stored eigenvalue have the budgets `bandPoly 64 (leafCaps 11 p (1/8) lit i)`:
for every component `k` and every `θ`, the function
`β ↦ (B.rawResidualTrig profile rawEigenvalue k).eval β θ`, the table with the degrees
`(2007, 1001)`, has the budget `bandPoly 64 (residualTableCaps p lit k)`. The leaves of the
profile and the row of `2 cos θ` need no hypothesis. -/
theorem hasFrequencyBudget_eval_rawResidualTrig_tableCaps
    {B : Eigenpair.CandidateCoefficients 300 150} (hscale : B.scale = 22) {p lit : ℕ}
    (hF : ∀ i, i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26 →
      HasRowBudget 601 (fun β ↦ residualLeaves B November.profile November.rawEigenvalue β i)
        (bandPoly 64 (leafCaps 11 p (1 / 8) lit i)))
    (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ (B.rawResidualTrig November.profile November.rawEigenvalue k :
        TrigPoly2 2007 1001 ℝ).eval β θ)
      (bandPoly 64 (residualTableCaps p lit k)) :=
  hasFrequencyBudget_eval_rawResidualTrig hscale November.profile (by norm_num) (by norm_num)
    November.rawEigenvalue (by norm_num)
    (hasRowBudget_bandPoly_residualLeaves_tableLeafBands November.profile
      November.rawEigenvalue 64 hF fun _ h13 h22 ↦
        hasRowBudget_bandPoly_residualLeaves_profileCaps B November.rawEigenvalue h13 h22) k θ

/-- **The residual table of the inverse field `j`, at every `θ`, in bands of width `64`.** For
every component `k` and every `θ`: the function
`β ↦ ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue k).eval β θ` has the budget
`bandPoly 64 (residualTableCaps 191 (seriesMasses j) k)`. -/
theorem hasFrequencyBudget_eval_rawResidualTrig_rawInverseOdd (j : Fin 25) (k : Fin 3)
    (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ ((November.rawInverseOdd j).rawResidualTrig November.profile
        November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval β θ)
      (bandPoly 64 (residualTableCaps 191 (seriesMasses j) k)) :=
  hasFrequencyBudget_eval_rawResidualTrig_tableCaps (November.rawInverseOdd_scale j)
    (fun _ hi ↦ hasRowBudget_bandPoly_residualLeaves_rawInverseOdd j November.profile
      abs_rawEigenvalue_le_ratCast hi) k θ

/-- **The residual table of the eigenfunction, at every `θ`, in bands of width `64`**: the
function `β ↦ (rawEigenfunction.rawResidualTrig profile rawEigenvalue k).eval β θ` has the
budget `bandPoly 64 (residualTableCaps 207 eigenSeriesMasses k)`. -/
theorem hasFrequencyBudget_eval_rawResidualTrig_rawEigenfunction (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ (November.rawEigenfunction.rawResidualTrig November.profile
        November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval β θ)
      (bandPoly 64 (residualTableCaps 207 eigenSeriesMasses k)) :=
  hasFrequencyBudget_eval_rawResidualTrig_tableCaps November.rawEigenfunction_scale
    (fun _ hi ↦ hasRowBudget_bandPoly_residualLeaves_rawEigenfunction November.profile
      abs_rawEigenvalue_le_ratCast hi) k θ

/-- **The residual table of the trial of (4.87), at every `θ`, in bands of width `64`**: the
function `β ↦ (rawAuxiliary.rawResidualTrig profile rawEigenvalue k).eval β θ` has the budget
`bandPoly 64 (residualTableCaps 191 auxiliarySeriesMasses k)`. -/
theorem hasFrequencyBudget_eval_rawResidualTrig_rawAuxiliary (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ (November.rawAuxiliary.rawResidualTrig November.profile
        November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval β θ)
      (bandPoly 64 (residualTableCaps 191 auxiliarySeriesMasses k)) :=
  hasFrequencyBudget_eval_rawResidualTrig_tableCaps November.rawAuxiliary_scale
    (fun _ hi ↦ hasRowBudget_bandPoly_residualLeaves_rawAuxiliary November.profile
      abs_rawEigenvalue_le_ratCast hi) k θ

/-! ### The weighted velocity tables -/

/-- **The weighted velocity table of the inverse field `j`, at every `θ`, in bands of width
`64`**: the function `β ↦ ((rawInverseOdd j).weightedVelocityTrig k).eval β θ` has the budget
`bandPoly 64 (seriesCaps 11 191 (seriesMasses j) (21 + k))`. -/
theorem hasFrequencyBudget_eval_weightedVelocityTrig_rawInverseOdd (j : Fin 25) (k : Fin 3)
    (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ ((November.rawInverseOdd j).weightedVelocityTrig k).eval β θ)
      (bandPoly 64 (seriesCaps 11 191 (seriesMasses j) (21 + (k : ℕ)))) :=
  hasFrequencyBudget_eval_weightedVelocityTrig_of_check (fieldRows j) (pressureRows j)
    (rowMasses_massTables j.isLt) (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt (seriesMasses_check j j.isLt) k θ

/-- **The weighted velocity table of the eigenfunction, at every `θ`, in bands of width
`64`**: the function `β ↦ (rawEigenfunction.weightedVelocityTrig k).eval β θ` has the budget
`bandPoly 64 (seriesCaps 11 207 eigenSeriesMasses (21 + k))`. -/
theorem hasFrequencyBudget_eval_weightedVelocityTrig_rawEigenfunction (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (November.rawEigenfunction.weightedVelocityTrig k).eval β θ)
      (bandPoly 64 (seriesCaps 11 207 eigenSeriesMasses (21 + (k : ℕ)))) :=
  hasFrequencyBudget_eval_weightedVelocityTrig_of_check eigenFieldRows eigenPressureRows
    rowMasses_eigenMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt eigenSeriesMasses_check k θ

/-- **The weighted velocity table of the trial of (4.87), at every `θ`, in bands of width
`64`**: the function `β ↦ (rawAuxiliary.weightedVelocityTrig k).eval β θ` has the budget
`bandPoly 64 (seriesCaps 11 191 auxiliarySeriesMasses (21 + k))`. -/
theorem hasFrequencyBudget_eval_weightedVelocityTrig_rawAuxiliary (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (November.rawAuxiliary.weightedVelocityTrig k).eval β θ)
      (bandPoly 64 (seriesCaps 11 191 auxiliarySeriesMasses (21 + (k : ℕ)))) :=
  hasFrequencyBudget_eval_weightedVelocityTrig_of_check auxiliaryFieldRows
    auxiliaryPressureRows rowMasses_auxiliaryMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt auxiliarySeriesMasses_check k θ

end NavierStokes.Nonuniqueness.Exact.OddPrograms
