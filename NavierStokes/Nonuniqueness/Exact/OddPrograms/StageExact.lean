/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactLeaves
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageModes
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# What the data sums of the first stages of a stored odd field are

## Motivation

A first stage of the row program of the residual of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) is a rounded sum over the terms `k` of data rows
against integer numbers. The numbers stand for a family of functions of `β`. Which number of
the field is the exact sum of the data, over their grid, against that family: for the radial
rows, for the swirl rows, for the pressure rows, and for the radial rows against the numbers of
the polar stage?

## The idea

The radial sum runs over `2M` terms. The terms `k < M` hold the columns `l ≥ 1` of the radial
row `k`, the terms `k ≥ M` the column `0` of the row `k - M` (`OddFields.stageData`). So the
sum against the merged family of `κE` and `κO` (`mergedMode`) is the column sum of the radial
array against `κO` in column `0` and against `κE` in the other columns. The swirl and the
pressure have `M` terms and one family. With the mode families `laterMode t`, `firstMode M t`
of a transform `t` these are the first-stage values `stageValue B 0 t`, `stageValue B 2 t` and
the column sums of the pressure.

The polar array is not stored. Its stage is the radial sum against the merged family of the
transposed divergence stencils of `κE` and `κO` (`polarMode`). The radial column sum against
the stencil of a family is `-4 μ_l` times the polar column sum against the family,
`μ_l = (2l+1)(2l+2)`, so the sum is `-4 μ_l stageValue B 1 t`. The program takes minus the
stage.

## Main results

* `PressureRows` (scope: all stored odd fields with 150 columns, all `M`, all grids `2^-D`,
  slot widths `w`, bounds `d`): the pressure rows hold the numerators of the pressure array.
* `polarMode` (all `M`, all pairs of families): the family of the terms of the polar stage.
* `sum_stageData_div_mul_mergedMode`, `sum_stageData_div_mul_polarMode`,
  `sum_stageData_two_div_mul`, `sum_pressureRows_div_mul` (all fields with `FieldRows` or
  `PressureRows`, all families, all columns, all `β`): the four data sums as column sums
  `columnSum`.
* `sum_stageData_zero_eq_stageValue`, `sum_stageData_one_eq_neg_stageValue`,
  `sum_stageData_two_eq_stageValue` (the same scope, all transforms): with the mode families
  of a transform the sums are `stageValue B 0 t l β`, `-(4 μ_l stageValue B 1 t l β)` and
  `stageValue B 2 t l β`.

## Relations

`OddFields.sum_signedSlot_stageData_mul`, `sum_signedSlot_stageData_two_mul`
(`Exact/OddFields/GradientRows.lean`) are the sums of the data rows against any numbers, with
the factor `2^D`; the statements here divide by the grid and name the column sums, in the form
of the sum `∑ m : Fin rows, c m * κ m β` of
`InverseResidual.abs_stageEntry_div_sub_sum_fin_le` (`Exact/InverseResidual/StageSound.lean`).
`OddFields.FieldRows` (`Exact/OddFields/StageValues.lean`); `columnSum`, `stageValue`,
`firstMode`, `laterMode` (`ExactLeaves.lean`); `mergedMode`, `stencilMode`, `polarUpper`,
`polarLower`, `four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul_mode`
(`StageModes.lean`). `polarMode` is the family of the numbers `polarCoef` of the program
(`RowPrograms.lean`). The mass rows have the case of the values at a node of their rule
(`OddFields.sum_stageData_mul_stageMode`, `sum_stageData_mul_ballMode`,
`Exact/OddFields/StageSound.lean`, `BallStageSound.lean`), with the scales of that program.
The distances of the rounded stages from these sums are in `StageNear.lean`.

## What stays open

Nothing here. That the pressure rows of the November data satisfy `PressureRows` is a
statement about the instance: `pressureRows`, `eigenPressureRows`, `auxiliaryPressureRows`
(`ExactCert/OddPrograms/DataSound.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients angularEigenvalue)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount stageCount_eq
  sum_signedSlot_stageData_mul sum_signedSlot_stageData_two_mul)

/-- **The pressure rows of a stored odd field.** The rows `pr m` hold the numerators of the
pressure array on the grid `2^-D` in 150 signed slots of width `w`, of absolute value at most
`d`. The companion of `OddFields.FieldRows` for the stored pressure. -/
structure PressureRows {M : ℕ} (B : CandidateCoefficients M 150) (D w d : ℕ) (pr : ℕ → ℕ) :
    Prop where
  /-- Every pressure coefficient is its numerator over `2^D`. -/
  pr_eq : ∀ (m : Fin M) (l : Fin 150), B.pressure m l = (signedSlot w l (pr m) : ℝ) / 2 ^ D
  /-- A pressure row has 150 slots of width `w`. -/
  pr_lt : ∀ m < M, pr m < 2 ^ (w * 150)
  /-- The pressure numerators are at most `d` in absolute value. -/
  pr_le : ∀ m < M, ∀ l < 150, (signedSlot w l (pr m)).natAbs ≤ d

/-- The family of the terms of the polar first stage of a stored odd field with `M` radial
modes, from the family `κE` of the columns `l ≥ 1` and the family `κO` of column `0`: the
transposed divergence stencil `6 κ_i + (2i+3) κ_(i+1) - (2i+1) κ_(i-1)` of `κE` for the terms
`k < M`, and `6 κ_i + (2i+2) κ_(i+1) - 2i κ_(i-1)` of `κO`, at the index `k - M`, after that.
The numbers `polarCoef M cE cO` of the program stand for it. -/
def polarMode (M : ℕ) (κE κO : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  mergedMode M (stencilMode 6 (fun i ↦ 2 * i + 3) (fun i ↦ 2 * i + 1) κE)
    (stencilMode 6 (fun i ↦ 2 * i + 2) (fun i ↦ 2 * i) κO)

variable {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ} {rad sw : ℕ → ℕ}

/-! ### The data sums as column sums -/

/-- **The radial data sum against a merged family.** For a field with `FieldRows`, a source
`c ≠ 2` (the radial rows), every pair of families `κE`, `κO`, every column `l` and every `β`:
the sum over the `2M` terms of the slot `l` of the data row over `2^D`, times the merged family
(`κE k β` for `k < M`, `κO (k - M) β` after that), is the column sum of the radial array
against `κO` for `l = 0` and against `κE` for `l ≥ 1`. -/
theorem sum_stageData_div_mul_mergedMode (hB : FieldRows B D w d rad sw) {c : ℕ} (hc : c ≠ 2)
    (κE κO : ℕ → ℝ → ℝ) (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c k) : ℝ) / 2 ^ D *
        mergedMode M κE κO k β =
      columnSum B.radial (if (l : ℕ) = 0 then κO else κE) l β := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hcount : stageCount M c = 2 * M := by rw [stageCount_eq, ite_eq_right hc]
  have h := sum_signedSlot_stageData_mul hB hc l fun k ↦ mergedMode M κE κO k β
  have e : ∀ k : ℕ, (signedSlot w l (stageData w M rad sw c k) : ℝ) / 2 ^ D *
      mergedMode M κE κO k β =
      (signedSlot w l (stageData w M rad sw c k) : ℝ) * mergedMode M κE κO k β / 2 ^ D :=
    fun k ↦ by ring
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw c k) : ℝ) /
      2 ^ D * mergedMode M κE κO k β) (stageCount M c), hcount,
    sum_congr rfl fun k _ ↦ e k, ← sum_div, h, mul_div_cancel_left₀ _ h2D]
  unfold columnSum
  refine sum_congr rfl fun m _ ↦ ?_
  by_cases hl0 : (l : ℕ) = 0
  · rw [ite_eq_left hl0, ite_eq_left hl0, mergedMode,
      ite_eq_right (by omega : ¬M + (m : ℕ) < M), Nat.add_sub_cancel_left]
  · rw [ite_eq_right hl0, ite_eq_right hl0, mergedMode, ite_eq_left m.isLt]

/-- **The radial data sum against the family of the polar stage.** For a field with
`FieldRows`, a source `c ≠ 2` (the radial rows), every pair of families `κE`, `κO`, every
column `l` and every `β`: the sum over the `2M` terms of the slot `l` of the data row over
`2^D`, times `polarMode M κE κO`, is `-4 μ_l` times the column sum of the overwritten polar
array against `κO` for `l = 0` and against `κE` for `l ≥ 1`, with `μ_l = (2l+1)(2l+2)`. -/
theorem sum_stageData_div_mul_polarMode (hB : FieldRows B D w d rad sw) {c : ℕ} (hc : c ≠ 2)
    (κE κO : ℕ → ℝ → ℝ) (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c k) : ℝ) / 2 ^ D *
        polarMode M κE κO k β =
      -(4 * angularEigenvalue l *
        columnSum B.overwrittenPolar (if (l : ℕ) = 0 then κO else κE) l β) := by
  have h := four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul_mode B l
    (if (l : ℕ) = 0 then κO else κE) β
  rw [polarMode, sum_stageData_div_mul_mergedMode hB hc, columnSum, columnSum, h, neg_neg]
  refine sum_congr rfl fun m _ ↦ ?_
  by_cases hl0 : (l : ℕ) = 0
  · rw [ite_eq_left hl0, ite_eq_left hl0, hl0, polarUpper_zero, polarLower_zero]
  · rw [ite_eq_right hl0, ite_eq_right hl0, polarUpper_of_ne_zero hl0,
      polarLower_of_ne_zero hl0]

/-- **The swirl data sum against a family.** For a field with `FieldRows`, every family `κ`,
every column `l` and every `β`: the sum over the `M` terms of the slot `l` of the swirl row
over `2^D`, times `κ k β`, is the column sum of the swirl array against `κ`. -/
theorem sum_stageData_two_div_mul (hB : FieldRows B D w d rad sw) (κ : ℕ → ℝ → ℝ)
    (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) / 2 ^ D *
        κ k β = columnSum B.swirl κ l β := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hcount : stageCount M 2 = M := rfl
  have h := sum_signedSlot_stageData_two_mul hB l fun k ↦ κ k β
  have e : ∀ k : ℕ, (signedSlot w l (stageData w M rad sw 2 k) : ℝ) / 2 ^ D * κ k β =
      (signedSlot w l (stageData w M rad sw 2 k) : ℝ) * κ k β / 2 ^ D := fun k ↦ by ring
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw 2 k) : ℝ) /
      2 ^ D * κ k β) (stageCount M 2), hcount, sum_congr rfl fun k _ ↦ e k, ← sum_div, h,
    mul_div_cancel_left₀ _ h2D]
  rfl

/-- **The pressure data sum against a family.** For a field with `PressureRows`, every family
`κ`, every column `l` and every `β`: the sum over the `M` rows of the slot `l` of the pressure
row over `2^D`, times `κ m β`, is the column sum of the pressure array against `κ`. -/
theorem sum_pressureRows_div_mul {pr : ℕ → ℕ} (hP : PressureRows B D w d pr)
    (κ : ℕ → ℝ → ℝ) (l : Fin 150) (β : ℝ) :
    ∑ m : Fin M, (signedSlot w l (pr m) : ℝ) / 2 ^ D * κ m β = columnSum B.pressure κ l β := by
  unfold columnSum
  exact sum_congr rfl fun m _ ↦ by rw [hP.pr_eq m l]

/-! ### The data sums as first-stage values -/

/-- **The radial data sum is the radial first-stage value.** For a field with `FieldRows`,
every transform `t`, column `l` and `β`: the sum of the radial data over `2^D` against the
merged family of `laterMode t` and `firstMode M t` is `stageValue B 0 t l β`. -/
theorem sum_stageData_zero_eq_stageValue (hB : FieldRows B D w d rad sw) (t : StageKind)
    (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M 0), (signedSlot w l (stageData w M rad sw 0 k) : ℝ) / 2 ^ D *
        mergedMode M (laterMode t) (firstMode M t) k β = stageValue B 0 t l β :=
  sum_stageData_div_mul_mergedMode (c := 0) hB (by norm_num) (laterMode t) (firstMode M t) l β

/-- **The polar data sum is `-4 μ_l` times the polar first-stage value.** For a field with
`FieldRows`, every transform `t`, column `l` and `β`: the sum of the radial data over `2^D`
against the family `polarMode M (laterMode t) (firstMode M t)` of the polar stage is
`-(4 μ_l stageValue B 1 t l β)`. The polar stage of the program is minus the rounded sum, so
it stands for `4 μ_l stageValue B 1 t l β`. -/
theorem sum_stageData_one_eq_neg_stageValue (hB : FieldRows B D w d rad sw) (t : StageKind)
    (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M 1), (signedSlot w l (stageData w M rad sw 1 k) : ℝ) / 2 ^ D *
        polarMode M (laterMode t) (firstMode M t) k β =
      -(4 * angularEigenvalue l * stageValue B 1 t l β) :=
  sum_stageData_div_mul_polarMode (c := 1) hB (by norm_num) (laterMode t) (firstMode M t) l β

/-- **The swirl data sum is the swirl first-stage value.** For a field with `FieldRows`, every
transform `t`, column `l` and `β`: the sum of the swirl data over `2^D` against the mode family
`laterMode t` is `stageValue B 2 t l β`. -/
theorem sum_stageData_two_eq_stageValue (hB : FieldRows B D w d rad sw) (t : StageKind)
    (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) / 2 ^ D *
        laterMode t k β = stageValue B 2 t l β :=
  sum_stageData_two_div_mul hB (laterMode t) l β

end NavierStokes.Nonuniqueness.Exact.OddPrograms
