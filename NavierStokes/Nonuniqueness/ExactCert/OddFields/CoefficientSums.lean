/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.MassFamily
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryFields
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables

/-!
# The node errors of the rounded mass rows of the November fields, from the sums of the numerators

## Motivation

The tests of (4.78) and of `Θ_s^v` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
pp. 43-44, and p. 46) ask for `|b_j| ≤ 1.9·10⁻⁵` and for every entry of the Gram matrix of the
25 odd inverse fields within `0.0099` of its centre. Both come from mass pairings of rounded
rows, and their errors are multiples of the node error of the rows. The bound of the node error
from the bound `d` of every numerator is `7.8·10⁻⁹` for the 25 fields, which is too large for
both. How small is the node error for the stored coefficients?

## The idea

The first part of the node error is the error of the 64-bit words times the sum of the absolute
values of the scaled coefficients of a field. The stored coefficients decay, so that sum is far
below `150 · 600` times the largest coefficient: the kernel adds the absolute values of the
numerators of the 300 radial rows and of the 300 swirl rows of each field. For the 25 odd
inverse fields each sum is at most `2¹¹⁵` on the grid `2⁻¹¹¹`, that is at most `16`; for the
eigenfunction at most `2¹²⁶` on the grid `2⁻¹²⁷`, that is at most `1/2`; for the trial of (4.87)
at most `2¹¹³` on the grid `2⁻¹¹¹`, that is at most `4`. The first part of the node error is then
below `3·10⁻¹²`, and the second part, the rounding of the rows to the grid `2⁻⁵²`, is
`1.7053·10⁻¹¹` for every field.

## Main results

All for one example, the November data.

* `fieldAbsSum_check` (the 25 odd inverse fields): the rows pass `stageAbsSumCheck 186 (2^115)`,
  25 kernel checks.
* `eigenAbsSum_check` (the stored eigenfunction): the rows pass `stageAbsSumCheck 202 (2^126)`.
* `auxiliaryAbsSum_check` (the trial of (4.87)): the rows pass `stageAbsSumCheck 186 (2^113)`.
* `abs_massNodeValue_sub_roundedPartV_rawInverseOdd_le` (all 25 fields, all six tables, all
  nodes of the mass rule): every table is within `2·10⁻¹¹` of the node value of the rounded
  rows.
* `abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le` (all six tables, all nodes): the same
  for the eigenfunction, within `1.72·10⁻¹¹`.
* `abs_massNodeValue_sub_roundedPartV_rawAuxiliary_le` (all six tables, all nodes): the same
  for the trial of (4.87), within `1.78·10⁻¹¹`.

## Relations

`stageAbsSumCheck`, `partNodeErrorOf`, `abs_massNodeValue_sub_roundedPartV_le_of_sum` and
`sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck` are of
`Exact/OddFields/StageSound.lean`, and the statement for one field,
`abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck`, is of
`Exact/OddFields/MassFamily.lean`; `fieldRows` (`Bounds.lean`), `eigenFieldRows`
(`EigenFields.lean`) and `auxiliaryFieldRows` (`AuxiliaryFields.lean`) are the data rows;
`wordsSound_trigTableLiteral606` is level 8's (`Profile/FiniteRank/InteractionTables.lean`).
`ExactCert/OddFields/CrossFinal.lean` uses the first two node errors for the 26 fields of the
pairings with the eigenfunction, and `AuxiliaryMassFinal.lean` the last two for the trial with
the eigenfunction. The bound from the
numerator bound alone, `partNodeError 111 59 (2^110)`, is still what
`ExactCert/OddFields/MassFinal.lean` uses for (4.81), where it is enough.

## What stays open

The node errors are now the rounding of the rows to the grid `2⁻⁵²`, up to one part in six. A
smaller node error needs rows on a finer grid, that is new families of batches. Read by the
interpreter, which is not a proof, the largest sum of the absolute values of the radial
coefficients of a field is `15.005` and of the swirl coefficients `1.42`; for the eigenfunction
they are `0.35` and `0.0023`, for the trial `2.969` and `0.0925`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd rawEigenfunction rawAuxiliary)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open NavierStokes.SpectralProfile.Eigenpair (stageWeight)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- The kernel adds 90,000 numerators a field: the 25 checks exceed the default heartbeat limit.
/-- **The numerators of an odd inverse field add up to at most `2¹¹⁵` in absolute value**, for
the radial rows and for the swirl rows of each of the 25 fields: 25 kernel checks. On the grid
`2⁻¹¹¹` the sum of the absolute values of the coefficients is at most `16`. -/
theorem fieldAbsSum_check : ∀ j < 25, stageAbsSumCheck 186 (2 ^ 115) (rad j) (sw j) = true := by
  intro j hj
  interval_cases j <;> cega

set_option maxRecDepth 100000 in
-- the kernel adds 90,000 numerators
/-- **The numerators of the stored eigenfunction add up to at most `2¹²⁶` in absolute value**,
for the radial rows and for the swirl rows: a kernel check. On the grid `2⁻¹²⁷` the sum of the
absolute values of the coefficients is at most `1/2`. -/
theorem eigenAbsSum_check : stageAbsSumCheck 202 (2 ^ 126) eigenRad eigenSw = true := by
  cega

/-- **The numerators of the trial of (4.87) add up to at most `2¹¹³` in absolute value**, for the
radial rows and for the swirl rows: a kernel check. On the grid `2⁻¹¹¹` the sum of the absolute
values of the coefficients is at most `4`. -/
theorem auxiliaryAbsSum_check :
    stageAbsSumCheck 186 (2 ^ 113) auxiliaryRad auxiliarySw = true := by
  cega [fast]

/-- **The node error of the rounded mass rows of the 25 odd inverse fields is at most
`2·10⁻¹¹`.** For every field `j`, every table `p` and every node `(a, b)` of the mass rule,
`massNodeValue` is within `2·10⁻¹¹` of the node value of the rows `rowStage 186 59` on the grid
`2⁻⁵²`. It is `abs_massNodeValue_sub_roundedPartV_le_of_sum` with the bound `2¹⁰ · 2¹¹⁵ / 2¹¹¹` of
the sums from the kernel check `fieldAbsSum_check`; the bound is `2¹⁴` times the error of a
word plus the rounding of the rows, `2.75·10⁻¹² + 1.7053·10⁻¹¹`. -/
theorem abs_massNodeValue_sub_roundedPartV_rawInverseOdd_le (j : Fin 25) (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |(rawInverseOdd j).massNodeValue p a b -
        roundedPartV (111 - 59) (rowStage 186 59 trigTableLiteral606 rad sw) j p a b| ≤
      2 / 10 ^ 11 := by
  have hnum : partNodeErrorOf (2 ^ 10 * ((2 ^ 115 : ℕ) : ℝ) / 2 ^ 111) (111 - 59) ≤
      2 / 10 ^ 11 := by
    unfold partNodeErrorOf stageWeight
    push_cast
    norm_num
  exact (abs_massNodeValue_sub_roundedPartV_le_of_sum (F := rawInverseOdd)
    (D := 111) (w := 186) (r := 59) (d := 2 ^ 110) (rad := rad) (sw := sw) fieldRows
    wordsSound_trigTableLiteral606 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) j (fun c ↦ sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck
      (fieldAbsSum_check j j.isLt) 111 c) p a b).trans hnum

/-- **The node error of the rounded mass rows of the stored eigenfunction is at most
`1.72·10⁻¹¹`.** For every table `p` and every node `(a, b)` of the mass rule, `massNodeValue` is
within `1.72·10⁻¹¹` of the node value of the rows `rowStage 202 75` on the grid `2⁻⁵²`, for the
eigenfunction as a family of one field. It is the statement for one field,
`abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck`, at the kernel check
`eigenAbsSum_check`, with the bound `2¹⁰ · 2¹²⁶ / 2¹²⁷` of the sums; the bound is `2⁹` times the
error of a word plus the rounding of the rows, `8.6·10⁻¹⁴ + 1.7053·10⁻¹¹`. -/
theorem abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |rawEigenfunction.massNodeValue p a b -
        roundedPartV (127 - 75)
          (rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw))
          (⟨0, Nat.one_pos⟩ : Fin 1) p a b| ≤ 172 / 10 ^ 13 := by
  have hnum : partNodeErrorOf (2 ^ 10 * ((2 ^ 126 : ℕ) : ℝ) / 2 ^ 127) (127 - 75) ≤
      172 / 10 ^ 13 := by
    unfold partNodeErrorOf stageWeight
    push_cast
    norm_num
  exact (abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck (r := 75) eigenFieldRows
    wordsSound_trigTableLiteral606 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) eigenAbsSum_check p a b).trans hnum

/-- **The node error of the rounded mass rows of the trial of (4.87) is at most `1.78·10⁻¹¹`.**
For every table `p` and every node `(a, b)` of the mass rule, `massNodeValue` is within
`1.78·10⁻¹¹` of the node value of the rows `rowStage 186 59` on the grid `2⁻⁵²`, for the trial
as a family of one field. It is the statement for one field at the kernel check
`auxiliaryAbsSum_check`, with the bound `2¹⁰ · 2¹¹³ / 2¹¹¹` of the sums; the bound is `2¹²` times
the error of a word plus the rounding of the rows, `6.9·10⁻¹³ + 1.7053·10⁻¹¹`. -/
theorem abs_massNodeValue_sub_roundedPartV_rawAuxiliary_le (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |rawAuxiliary.massNodeValue p a b -
        roundedPartV (111 - 59)
          (rowStage 186 59 trigTableLiteral606 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw))
          (⟨0, Nat.one_pos⟩ : Fin 1) p a b| ≤ 178 / 10 ^ 13 := by
  have hnum : partNodeErrorOf (2 ^ 10 * ((2 ^ 113 : ℕ) : ℝ) / 2 ^ 111) (111 - 59) ≤
      178 / 10 ^ 13 := by
    unfold partNodeErrorOf stageWeight
    push_cast
    norm_num
  exact (abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck (r := 59) auxiliaryFieldRows
    wordsSound_trigTableLiteral606 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) auxiliaryAbsSum_check p a b).trans hnum

end NavierStokes.Nonuniqueness.Exact.OddFields
