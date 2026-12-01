/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeavesCleared
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowsNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstBounds
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsError
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer leaves of the row program of the operator are near the exact leaves

## Motivation

The kernel program of a row of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) holds
27 integer rows, the leaves of its three row expressions. How far is each leaf, over its grid,
from the exact leaf (a series of the even field, of the profile or of the table at the node
`β`) in the sum of the absolute differences of the entries, in terms of the distances of the
first stages, of the two words of `sin β` and `cos β`, and of the stored angular rows?

## The idea

Every exact leaf is a combination `∑_l H_l R_l` of angular rows `R_l` with scalars `H_l`, or a
sum of two such, and the program holds the same sum of products of integers: scalars `s_l` on
the grid `2^-a` and entries `Λ_l k` of the stored angular rows on the grid `2^-b`. Slot by
slot, `s Λ - H R = (s - H) Λ + H (Λ - R)`. Summed over the slots this gives, for each column
`l`, the distance of the scalar times the sum of the absolute values of the stored row, plus
the size of the exact scalar times the distance of the stored row from the exact row in the
sum of absolute values; no factor counts the slots. Rounding the sum by `r` bits adds half a
unit of the grid `2^-p` in each slot, `a + b = r + p`, and moving it up by `u` bits changes
nothing. The scalars of the program are themselves rounded sums of products of a node constant
and a first stage, each within the bound of a product plus half a unit. Three things make the
exact side the sum that the program holds: the polar series are combinations of the stages
`4 μ_l H_l` with the rows `(1 / (4 μ_l)) R_l` (the sign of the stored polar numerators of the
fields); the field-only parts times `s²` are two combinations each with integer factors on the
stages; and the node constants times `s² = 22²` are polynomials in `sin β`, `cos β` that the
program evaluates from the two words, with the error of level 8's monomials and half a unit of
rounding.

All distances are written as the integer of the program over its grid minus the exact value.

## Main results

General (all sizes, all grids, all real and integer data):

* `abs_div_sub_le_of_abs_sub_mul_le`, `abs_zShift_div_sub_le_of_abs_sub_le`,
  `abs_round_div_sub_le`, `cast_two_pow_mul_div`, `cast_sum_mul_div`: rounding and scales.
* `sum_abs_sub_comm`, `sum_abs_sub_le_of_entries`, `sum_abs_sub_le_of_entries_of_sum`,
  `sum_abs_cast_div_le`, `sum_mul_add_mul_const`: sums of absolute values over the slots.
* `sum_abs_cast_sum_div_sub_rowCombination_le`, `sum_abs_round_div_sub_rowCombination_le`,
  `sum_abs_cast_mul_div_sub_rowCombination_le`, `sum_abs_cast_mul_div_sub_add_le`: the integer
  sums of a program against a combination in the sum of absolute values, exact, rounded,
  moved up, and for a sum of two combinations, with a bound for each column.
* `sum_abs_round_div_sub_le_of_stored`, `sum_abs_cast_mul_div_sub_le_of_stored`,
  `sum_abs_cast_mul_div_sub_add_le_of_stored`: the same with numbers, from an integer bound
  `A₁ 2 ^ b` of the sums of absolute values of the stored rows and an entry distance `η` of the
  stored rows: `E A₁ + Hs (n η)`, plus `n / 2 ^ (p + 1)` for a rounded leaf.
* `SeriesNear` (structure): the six hypotheses of these statements on one series, as one
  record `SeriesNear a b n s Λ H R E Hs A₁ η` with the exact scalars `H` and the exact rows
  `R` as parameters; every statement about a leaf takes one such record.
* `abs_round_mul_sub_le`, `abs_round_neg_mul_sub_le`, `abs_round_mul_sub_mul_sub_le`,
  `abs_round_three_mul_sub_le`, `abs_round_three_mul_add_half_sub_le`,
  `abs_cast_mul_add_div_sub_le`, `abs_cast_add_mul_div_sub_le`, `abs_mul_add_le_of_le`: the
  rounded sums of products that the scalars of the program are.
* `rowCombination_rescale`, `rowCombination_add_congr_left` (all nonzero factors, all rows).

The exact leaves in the form of the program (all even fields, all `β`; scale `≠ 0` where it is
cleared):

* `evFieldU_one_eq_scaled`, `evFieldW_one_eq_scaled`, `evFieldDθ_one_eq_scaled`,
  `evFieldF_one_eq_scaled`: the polar series with the stages `4 μ_l fieldRow B 1 κ l β`.
* `sq_smul_evFieldF_zero_series`, `sq_smul_evFieldF_one_series`,
  `sq_smul_evFieldF_two_series`: `B.scale ^ 2` times the field-only parts as the two series of
  the program.
* `smul_tableLaurentRow`: a multiple of a row of the table.

Node constants (all integers `S`, `C` within one unit of `2^62 s`, `2^62 c`; then all program
records and nodes):

* `abs_word_sub_le`, `nodeWords_of_abs_sub_le`, `abs_word_div_sub_le`: the two words.
* `abs_nodeC0_sub_le`, `abs_mul_cosWord_sub_le`, `abs_zShift_sub_nodeU_le`,
  `abs_zShift_sub_nodeD1_le`, `abs_zShift_sub_nodeD2_le`, `abs_zShift_sub_sq_le`: the seven
  constants within `45`, `22`, `11`, `497`, `501`, `5`, `3` units of `2^-62`; `abs_nodeU_le`,
  `abs_nodeD1_le`, `abs_nodeD2_le`: the sizes `245`, `246`, `1` of the exact constants.
* `OperatorKernel.abs_scal_sub_opScalars_le` (scope: example, the scale `22`): the five
  scalars of the expressions against `opScalars 22 β`, with the distances `opScalarErr`.
* `OperatorKernel.abs_cu_sub_nodeU_le`, `abs_cd1_sub_nodeD1_le`, `abs_cd2_sub_nodeD2_le`,
  `abs_sinSq_sub_sq_le`, `abs_cu_sub_coefU_le`, `abs_cd1_sub_coefD1_le`,
  `abs_cd2_sub_coefD2_le`.
* `OperatorKernel.abs_weightedVec_sub_le`, `abs_driftVec_sub_le`, `abs_driftQuot_sub_le`,
  `abs_cos_mul_sub_le`, `abs_neg_cos_mul_sub_le`, `abs_pressure_sub_le`: an entry of each kind
  of vector of scalars of `scalarsOf` against its exact value.

The leaves (all even fields, profiles and tables, all `β`, all integer data):

* `sum_abs_leaf_three_sub_le`, `sum_abs_leaf_four_sub_le`, `sum_abs_leaf_five_sub_le`: the
  three velocity series of the field, rounded, against `opLeaves B A c β 3`, `4`, `5`.

The other leaves follow from the same general statements with the exact identity, the scalars
of `scalarsOf` and the angular family of each (`U`: rounded by `r₂` and read on `2^-80`,
`sum_abs_round_div_sub_le_of_stored`; `F`: exact, moved up by `62` bits and read on `2^-222`,
`sum_abs_cast_mul_div_sub_le_of_stored` or, for two series,
`sum_abs_cast_mul_div_sub_add_le_of_stored`):

* `0`: `sq_smul_evFieldF_zero_series`, scalars `6` and `7`, families `0` and `2`, `F`;
* `1`: `sq_smul_evFieldF_one_series`, scalars `8` and `9`, families `3` and `5`, `F`;
* `2`: `sq_smul_evFieldF_two_series`, scalars `10` and `11`, families `6` and `9`, `F`;
* `6`, `8`: `evFieldW_zero`, `evFieldW_two`, scalars `3`, `5`, families `0`, `6`, `U`;
* `7`: `evFieldW_one_eq_scaled`, scalars `4`, family `3`, `U`;
* `9`, `11`: the definition of `evFieldDθ`, scalars `0`, `2`, families `1`, `7`, `U`;
* `10`: `evFieldDθ_one_eq_scaled`, scalars `1`, family `4`, `U`;
* `12`: the definition of `evFieldQ`, scalars `2`, family `8`, `U`;
* `13`, `15`, `16`, `18`, `19`, `21`, `22`: the definitions of `profU`, `profW`, `profDθ`,
  `profQ`, scalars `17`, `19`, `20`, `22`, `17`, `19`, `19`, profile families `0`, `4`, `0`,
  `4`, `1`, `5`, `6`, `U`;
* `14`, `17`, `20`: `profU_one_eq`, `profW_one_eq`, `profDθ_one_eq`, scalars `18`, `21`, `18`,
  profile families `2`, `2`, `3`, `U`;
* `23`: exact, `OperatorKernel.leaf_twentyThree` with `twoCosRow`;
* `24`, `25`, `26`: `smul_tableLaurentRow`, scalars `12`, `13`, `14`, families `10`, `11`, `6`,
  `F`.

## Relations

`rowCombination` (`Profile/FiniteRank/Odd/RowForms.lean`); `abs_rowCombination_sub_le`
(`Exact/InverseResidual/RowPerturbation.lean`); `abs_mul_sub_mul_le_of_near`,
`rowCombination_congr_left`, `smul_rowCombination`, `stencil_mul_one_div`,
`evenAngularEigenvalue_pos`, `sq_mul_coefNq`, `profU_one_eq`, `profW_one_eq`, `profDθ_one_eq`
(`Exact/InverseResidual/OperatorSeriesNear.lean`, whose `evFieldU_one_eq`, `evFieldF_one_eq`
carry the other sign of the polar stage); `nodeU`, `nodeD1`, `nodeD2`, `fieldOnlyLeaf`,
`sq_smul_evFieldF_zero`, `sq_smul_evFieldF_two`, `sq_mul_coefU_eq`, `sq_mul_coefD1_eq`,
`sq_mul_coefD2_eq` (`Exact/InverseResidual/OperatorLeavesCleared.lean`); `opLeaves`,
`opScalars` (`Exact/InverseResidual/OperatorRowsNear.lean`); `tableLaurentRow`
(`Exact/InverseResidual/OperatorRows.lean`); `opScalarScale`, `OperatorKernel.leafU_zPack`,
`leafF_zPack`, `seriesOf_zPack` (`Exact/InverseResidual/OperatorRowSpec.lean`, the integers
that the statements here are about); `OperatorKernel.cu`, `cd1`, `cd2`, `c0`, `c1`, `c4`,
`sinSq`, `scal`, `scalarsOf` (`Exact/InverseResidual/OperatorRowPrograms.lean`); level 8's
`Determinant.NodeWords` with `eSC`, `eS2`, `eSC3`, `eC4`, `eS2C2`
(`Determinant/ResidualNodeConstBounds.lean`); `Ball.abs_zShift_div_sub_le`
(`Ball/QGram/FieldRowsError.lean`); SymLean's `zShift`, `zShift_eq`;
`abs_mul_le_of_abs_le_one` (`Exact/Transport/RowValues.lean`). The distance of the entries of
the three row expressions at leaves within these distances is `RowExpr.sum_abs_coeff_sub_le`
(`Upstream/SymLean/Numerics/RowExprL1.lean`).

## What stays open

The statements are about integers given as sums and rounded quotients: that the vectors of
scalars and the leaves of the program are the packed rows of these integers (the fits of
`zRound_zPack` for the 23 vectors of `scalarsOf`, then `seriesOf_zPack`, `leafU_zPack`,
`leafF_zPack`) is not proved here. The leaves other than `3`, `4`, `5` are stated in
`Exact/InverseResidual/OperatorLeafSums.lean`. The first stages and the stored angular rows
enter as hypotheses.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_mul_le_of_abs_le_one)
open NavierStokes.Nonuniqueness.Determinant (NodeWords profScalarLaurent profPolarLaurent
  profPolarDerivLaurent profSwirlLaurent coefU coefD1 coefD2)
open NavierStokes.Nonuniqueness.Ball (abs_zShift_div_sub_le)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### Rounding and scales -/

/-- A quotient is within `E / den` of a number `t` when its numerator is within `E` of
`t den`, for `den > 0`. -/
theorem abs_div_sub_le_of_abs_sub_mul_le {num den t E : ℝ} (hd : 0 < den)
    (h : |num - t * den| ≤ E) : |num / den - t| ≤ E / den := by
  have e : num / den - t = (num - t * den) / den := by
    rw [sub_div, mul_div_cancel_right₀ t hd.ne']
  rw [e, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right h hd.le

/-- **A rounded integer against a number.** If the integer `V` is within `E` of
`t 2 ^ (g + m)`, then `V` rounded from `2 ^ g` to `1`, over `2 ^ m`, is within
`1 / 2 ^ (m + 1) + E / 2 ^ (g + m)` of `t`: half a unit of the grid `2^-m` and the distance of
the numerator. -/
theorem abs_zShift_div_sub_le_of_abs_sub_le {g : ℕ} (hg : 1 ≤ g) (m : ℕ) {V : ℤ} {t E : ℝ}
    (h : |(V : ℝ) - t * 2 ^ (g + m)| ≤ E) :
    |(zShift g V : ℝ) / 2 ^ m - t| ≤ 1 / 2 ^ (m + 1) + E / 2 ^ (g + m) :=
  (abs_sub_le _ _ _).trans (add_le_add (abs_zShift_div_sub_le hg m V)
    (abs_div_sub_le_of_abs_sub_mul_le (by positivity) h))

/-- **The rounding of an entry of a packed row**: the integer `(x + 2 ^ (r - 1)) / 2 ^ r` of
`zRound_zPack`, over `2 ^ p`, is within half a unit of the grid `2^-p` of `x` over
`2 ^ (r + p)`, for `r ≥ 1`. -/
theorem abs_round_div_sub_le {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (x : ℤ) :
    |(((x + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p - (x : ℝ) / 2 ^ (r + p)| ≤
      1 / 2 ^ (p + 1) := by
  rw [← zShift_eq r x]
  exact abs_zShift_div_sub_le hr p x

/-- An integer moved up by `u` bits, over the grid `2^-(m + u)`, is the integer over the grid
`2^-m`. -/
theorem cast_two_pow_mul_div (u m : ℕ) (x : ℤ) :
    ((2 ^ u * x : ℤ) : ℝ) / 2 ^ (m + u) = (x : ℝ) / 2 ^ m := by
  have h1 : (2 : ℝ) ^ (m + u) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  push_cast
  ring

/-- **An integer sum of products over the product of the grids** is the sum of the products of
the two factors over their grids. -/
theorem cast_sum_mul_div (L a b : ℕ) (s Λ : ℕ → ℤ) :
    ((∑ l ∈ range L, s l * Λ l : ℤ) : ℝ) / 2 ^ (a + b) =
      ∑ l : Fin L, (s l : ℝ) / 2 ^ a * ((Λ l : ℝ) / 2 ^ b) := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (s l : ℝ) / 2 ^ a * ((Λ l : ℝ) / 2 ^ b)) L,
    Int.cast_sum, Finset.sum_div]
  exact sum_congr rfl fun l _ ↦ by
    push_cast
    ring

/-! ### Sums of absolute values over the slots -/

/-- The sum of the absolute differences of two rows on `n` slots does not depend on the order
of the rows. -/
theorem sum_abs_sub_comm (n : ℕ) (x y : ℕ → ℝ) :
    ∑ k ∈ range n, |x k - y k| = ∑ k ∈ range n, |y k - x k| :=
  sum_congr rfl fun k _ ↦ abs_sub_comm (x k) (y k)

/-- Rows that are entrywise within `η` on `n` slots are within `n η` in the sum of the
absolute differences. -/
theorem sum_abs_sub_le_of_entries {n : ℕ} {x y : ℕ → ℝ} {η : ℝ}
    (h : ∀ k < n, |x k - y k| ≤ η) : ∑ k ∈ range n, |x k - y k| ≤ n * η := by
  calc ∑ k ∈ range n, |x k - y k| ≤ ∑ _k ∈ range n, η :=
        sum_le_sum fun k hk ↦ h k (mem_range.mp hk)
    _ = n * η := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **A row entrywise near a second row that is near a third**: if `x` is entrywise within `η`
of `y` on `n` slots and the sum of the absolute differences of `y` and `z` is at most `D`, the
sum of the absolute differences of `x` and `z` is at most `D + n η`. -/
theorem sum_abs_sub_le_of_entries_of_sum {n : ℕ} {x y z : ℕ → ℝ} {η D : ℝ}
    (hxy : ∀ k < n, |x k - y k| ≤ η) (hyz : ∑ k ∈ range n, |y k - z k| ≤ D) :
    ∑ k ∈ range n, |x k - z k| ≤ D + n * η := by
  have h1 := sum_abs_sub_le_of_entries hxy
  have h2 : ∑ k ∈ range n, |x k - z k| ≤
      ∑ k ∈ range n, |x k - y k| + ∑ k ∈ range n, |y k - z k| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ ↦ abs_sub_le (x k) (y k) (z k)
  linarith

/-- **The sum of the absolute values of an integer row over its grid**, from the integer bound
that a kernel check gives: if `∑_k |Λ_k| ≤ A 2 ^ b` then `∑_k |Λ_k / 2 ^ b| ≤ A`. -/
theorem sum_abs_cast_div_le {n b : ℕ} {Λ : ℕ → ℤ} {A : ℤ}
    (h : ∑ k ∈ range n, |Λ k| ≤ A * 2 ^ b) : ∑ k ∈ range n, |(Λ k : ℝ) / 2 ^ b| ≤ A := by
  have hp : (0 : ℝ) < 2 ^ b := by positivity
  have e : ∑ k ∈ range n, |(Λ k : ℝ) / 2 ^ b| = (∑ k ∈ range n, |(Λ k : ℝ)|) / 2 ^ b := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun k _ ↦ by rw [abs_div, abs_of_pos hp]
  rw [e, div_le_iff₀ hp]
  exact_mod_cast h

/-- A sum over the columns of `e_l A + h_l η` with constant `A`, `η` is
`(∑_l e_l) A + (∑_l h_l) η`. -/
theorem sum_mul_add_mul_const {L : ℕ} (e h : Fin L → ℝ) (A η : ℝ) :
    ∑ l : Fin L, (e l * A + h l * η) = (∑ l : Fin L, e l) * A + (∑ l : Fin L, h l) * η := by
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]

/-! ### The integer sums of a program against a combination -/

section Series

variable {L a b n : ℕ} {H e h A η : Fin L → ℝ} {R : Fin L → ℕ → ℝ} {s : ℕ → ℤ}
  {Λ : ℕ → ℕ → ℤ}

/-- **The integer sums of a program against a combination, in the sum of absolute values.**
Let the integers `s_l` over `2 ^ a` be within `e_l` of the scalars `H_l`, of sizes at most
`h_l`; let the stored rows `Λ_l` over `2 ^ b` have sums of absolute values at most `A_l` on
the `n` slots and be within `η_l` of the rows `R_l` in the sum of the absolute differences.
Then the sums `∑_l s_l Λ_l k` over `2 ^ (a + b)` are within `∑_l (e_l A_l + h_l η_l)` of the
combination, in the sum over the `n` slots. -/
theorem sum_abs_cast_sum_div_sub_rowCombination_le
    (hH : ∀ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ e l)
    (hh : ∀ l : Fin L, |H l| ≤ h l)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b| ≤ A l)
    (hη : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η l) :
    ∑ k ∈ range n,
        |((∑ l ∈ range L, s l * Λ l k : ℤ) : ℝ) / 2 ^ (a + b) - rowCombination H R k| ≤
      ∑ l : Fin L, (e l * A l + h l * η l) := by
  have hterm : ∀ k ∈ range n,
      |((∑ l ∈ range L, s l * Λ l k : ℤ) : ℝ) / 2 ^ (a + b) - rowCombination H R k| ≤
        ∑ l : Fin L, (|(s l : ℝ) / 2 ^ a - H l| * |(Λ l k : ℝ) / 2 ^ b| +
          |H l| * |(Λ l k : ℝ) / 2 ^ b - R l k|) := fun k _ ↦ by
    rw [cast_sum_mul_div L a b s fun l ↦ Λ l k]
    exact abs_rowCombination_sub_le (fun l : Fin L ↦ (s l : ℝ) / 2 ^ a) H
      (fun (l : Fin L) (k : ℕ) ↦ (Λ l k : ℝ) / 2 ^ b) R k
  refine (sum_le_sum hterm).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ ↦ ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add
    (mul_le_mul (hH l) (hA l) (sum_nonneg fun _ _ ↦ abs_nonneg _)
      ((abs_nonneg _).trans (hH l)))
    (mul_le_mul (hh l) (hη l) (sum_nonneg fun _ _ ↦ abs_nonneg _)
      ((abs_nonneg _).trans (hh l)))

/-- **A rounded leaf against a combination, in the sum of absolute values.** Under the
hypotheses of `sum_abs_cast_sum_div_sub_rowCombination_le`, the integer sums rounded by
`r ≥ 1` bits, as in `OperatorKernel.leafU_zPack`, over `2 ^ p` with `a + b = r + p`, are
within `∑_l (e_l A_l + h_l η_l) + n / 2 ^ (p + 1)` of the combination: half a unit of the grid
in each of the `n` slots is added. -/
theorem sum_abs_round_div_sub_rowCombination_le {r p : ℕ} (hr : 1 ≤ r) (hp : a + b = r + p)
    (hH : ∀ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ e l)
    (hh : ∀ l : Fin L, |H l| ≤ h l)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b| ≤ A l)
    (hη : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η l) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          rowCombination H R k| ≤
      ∑ l : Fin L, (e l * A l + h l * η l) + n / 2 ^ (p + 1) := by
  have hxy : ∀ k < n,
      |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
        ((∑ l ∈ range L, s l * Λ l k : ℤ) : ℝ) / 2 ^ (a + b)| ≤ 1 / 2 ^ (p + 1) :=
    fun k _ ↦ by
      rw [hp]
      exact abs_round_div_sub_le hr p _
  have h1 := sum_abs_sub_le_of_entries_of_sum hxy
    (sum_abs_cast_sum_div_sub_rowCombination_le hH hh hA hη)
  rw [show (n : ℝ) / 2 ^ (p + 1) = n * (1 / 2 ^ (p + 1)) by ring]
  exact h1

/-- **A leaf moved up by `u` bits against a combination, in the sum of absolute values**, as
in `OperatorKernel.leafF_zPack`: the bound of `sum_abs_cast_sum_div_sub_rowCombination_le`,
with the integers `2 ^ u ∑_l s_l Λ_l k` over `2 ^ (a + b + u)`. -/
theorem sum_abs_cast_mul_div_sub_rowCombination_le (u : ℕ)
    (hH : ∀ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ e l)
    (hh : ∀ l : Fin L, |H l| ≤ h l)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b| ≤ A l)
    (hη : ∀ l : Fin L, ∑ k ∈ range n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η l) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          rowCombination H R k| ≤
      ∑ l : Fin L, (e l * A l + h l * η l) := by
  exact le_of_eq_of_le (sum_congr rfl fun k _ ↦ by rw [cast_two_pow_mul_div])
    (sum_abs_cast_sum_div_sub_rowCombination_le hH hh hA hη)

end Series

/-- **A sum of two series moved up by `u` bits against the sum of two combinations, in the sum
of absolute values**: the leaves `0, 1, 2` of the program. The two bounds of
`sum_abs_cast_sum_div_sub_rowCombination_le` add, with the integers
`2 ^ u (∑_l s₁_l Λ₁_l k + ∑_l s₂_l Λ₂_l k)` over `2 ^ (a + b + u)`. -/
theorem sum_abs_cast_mul_div_sub_add_le {L a b n : ℕ} (u : ℕ)
    {H₁ H₂ e₁ e₂ h₁ h₂ A₁ A₂ η₁ η₂ : Fin L → ℝ} {R₁ R₂ : Fin L → ℕ → ℝ}
    {s₁ s₂ : ℕ → ℤ} {Λ₁ Λ₂ : ℕ → ℕ → ℤ}
    (hH₁ : ∀ l : Fin L, |(s₁ l : ℝ) / 2 ^ a - H₁ l| ≤ e₁ l)
    (hh₁ : ∀ l : Fin L, |H₁ l| ≤ h₁ l)
    (hA₁ : ∀ l : Fin L, ∑ k ∈ range n, |(Λ₁ l k : ℝ) / 2 ^ b| ≤ A₁ l)
    (hη₁ : ∀ l : Fin L, ∑ k ∈ range n, |(Λ₁ l k : ℝ) / 2 ^ b - R₁ l k| ≤ η₁ l)
    (hH₂ : ∀ l : Fin L, |(s₂ l : ℝ) / 2 ^ a - H₂ l| ≤ e₂ l)
    (hh₂ : ∀ l : Fin L, |H₂ l| ≤ h₂ l)
    (hA₂ : ∀ l : Fin L, ∑ k ∈ range n, |(Λ₂ l k : ℝ) / 2 ^ b| ≤ A₂ l)
    (hη₂ : ∀ l : Fin L, ∑ k ∈ range n, |(Λ₂ l k : ℝ) / 2 ^ b - R₂ l k| ≤ η₂ l) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
            2 ^ (a + b + u) - (rowCombination H₁ R₁ + rowCombination H₂ R₂) k| ≤
      ∑ l : Fin L, (e₁ l * A₁ l + h₁ l * η₁ l) + ∑ l : Fin L, (e₂ l * A₂ l + h₂ l * η₂ l) := by
  have h1 := sum_abs_cast_sum_div_sub_rowCombination_le hH₁ hh₁ hA₁ hη₁
  have h2 := sum_abs_cast_sum_div_sub_rowCombination_le hH₂ hh₂ hA₂ hη₂
  have h3 : ∀ k ∈ range n,
      |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
          2 ^ (a + b + u) - (rowCombination H₁ R₁ + rowCombination H₂ R₂) k| ≤
        |((∑ l ∈ range L, s₁ l * Λ₁ l k : ℤ) : ℝ) / 2 ^ (a + b) - rowCombination H₁ R₁ k| +
          |((∑ l ∈ range L, s₂ l * Λ₂ l k : ℤ) : ℝ) / 2 ^ (a + b) - rowCombination H₂ R₂ k| :=
    fun k _ ↦ by
      rw [cast_two_pow_mul_div, Int.cast_add, add_div, Pi.add_apply, add_sub_add_comm]
      exact abs_add_le _ _
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib]
  exact add_le_add h1 h2

/-! ### The same bounds with numbers, from the stored rows -/

section Stored

variable {L a b n : ℕ} {H : Fin L → ℝ} {R : Fin L → ℕ → ℝ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ}
  {E Hs η : ℝ} {A₁ : ℤ}

/-- **A rounded leaf with numbers.** Let the sum over the columns of the distances of the
integers `s_l` over `2 ^ a` from the scalars `H_l` be at most `E`, the sum of the sizes of the
scalars at most `Hs`, the sums of the absolute values of the integers of every stored row on
the `n` slots at most `A₁ 2 ^ b`, and every entry of a stored row over `2 ^ b` within `η` of
the entry of the exact row. Then the rounded leaf over `2 ^ p`, `a + b = r + p`, is within
`E A₁ + Hs (n η) + n / 2 ^ (p + 1)` of the combination, in the sum over the `n` slots. -/
theorem sum_abs_round_div_sub_le_of_stored {r p : ℕ} (hr : 1 ≤ r) (hp : a + b = r + p)
    (hE : ∑ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ E) (hHs : ∑ l : Fin L, |H l| ≤ Hs)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |Λ l k| ≤ A₁ * 2 ^ b) (hA₁ : 0 ≤ A₁)
    (hη : ∀ l : Fin L, ∀ k < n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η) (hη₀ : 0 ≤ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          rowCombination H R k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  have h1 := sum_abs_round_div_sub_rowCombination_le (e := fun l ↦ |(s l : ℝ) / 2 ^ a - H l|)
    (h := fun l ↦ |H l|) (A := fun _ ↦ (A₁ : ℝ)) (η := fun _ ↦ (n : ℝ) * η) hr hp
    (fun _ ↦ le_refl _) (fun _ ↦ le_refl _) (fun l ↦ sum_abs_cast_div_le (hA l))
    (fun l ↦ sum_abs_sub_le_of_entries (hη l))
  rw [sum_mul_add_mul_const] at h1
  have hA₁' : (0 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA₁
  have h2 := mul_le_mul_of_nonneg_right hE hA₁'
  have h3 := mul_le_mul_of_nonneg_right hHs (mul_nonneg (Nat.cast_nonneg n) hη₀)
  linarith

/-- **A leaf moved up by `u` bits with numbers**: under the hypotheses of
`sum_abs_round_div_sub_le_of_stored` on the scalars and on the stored rows, the integers
`2 ^ u ∑_l s_l Λ_l k` over `2 ^ (a + b + u)` are within `E A₁ + Hs (n η)` of the combination,
in the sum over the `n` slots. -/
theorem sum_abs_cast_mul_div_sub_le_of_stored (u : ℕ)
    (hE : ∑ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ E) (hHs : ∑ l : Fin L, |H l| ≤ Hs)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |Λ l k| ≤ A₁ * 2 ^ b) (hA₁ : 0 ≤ A₁)
    (hη : ∀ l : Fin L, ∀ k < n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η) (hη₀ : 0 ≤ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          rowCombination H R k| ≤
      E * A₁ + Hs * (n * η) := by
  have h1 := sum_abs_cast_mul_div_sub_rowCombination_le
    (e := fun l ↦ |(s l : ℝ) / 2 ^ a - H l|) (h := fun l ↦ |H l|) (A := fun _ ↦ (A₁ : ℝ))
    (η := fun _ ↦ (n : ℝ) * η) u (fun _ ↦ le_refl _) (fun _ ↦ le_refl _)
    (fun l ↦ sum_abs_cast_div_le (hA l)) (fun l ↦ sum_abs_sub_le_of_entries (hη l))
  rw [sum_mul_add_mul_const] at h1
  have hA₁' : (0 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA₁
  have h2 := mul_le_mul_of_nonneg_right hE hA₁'
  have h3 := mul_le_mul_of_nonneg_right hHs (mul_nonneg (Nat.cast_nonneg n) hη₀)
  linarith

end Stored

/-- **A sum of two series moved up by `u` bits with numbers**: the two bounds of
`sum_abs_cast_mul_div_sub_le_of_stored` add. -/
theorem sum_abs_cast_mul_div_sub_add_le_of_stored {L a b n : ℕ} (u : ℕ)
    {H₁ H₂ : Fin L → ℝ} {R₁ R₂ : Fin L → ℕ → ℝ} {s₁ s₂ : ℕ → ℤ} {Λ₁ Λ₂ : ℕ → ℕ → ℤ}
    {E₁ E₂ Hs₁ Hs₂ η₁ η₂ : ℝ} {A₁ A₂ : ℤ}
    (hE₁ : ∑ l : Fin L, |(s₁ l : ℝ) / 2 ^ a - H₁ l| ≤ E₁) (hHs₁ : ∑ l : Fin L, |H₁ l| ≤ Hs₁)
    (hA₁ : ∀ l : Fin L, ∑ k ∈ range n, |Λ₁ l k| ≤ A₁ * 2 ^ b) (hA₁₀ : 0 ≤ A₁)
    (hη₁ : ∀ l : Fin L, ∀ k < n, |(Λ₁ l k : ℝ) / 2 ^ b - R₁ l k| ≤ η₁) (hη₁₀ : 0 ≤ η₁)
    (hE₂ : ∑ l : Fin L, |(s₂ l : ℝ) / 2 ^ a - H₂ l| ≤ E₂) (hHs₂ : ∑ l : Fin L, |H₂ l| ≤ Hs₂)
    (hA₂ : ∀ l : Fin L, ∑ k ∈ range n, |Λ₂ l k| ≤ A₂ * 2 ^ b) (hA₂₀ : 0 ≤ A₂)
    (hη₂ : ∀ l : Fin L, ∀ k < n, |(Λ₂ l k : ℝ) / 2 ^ b - R₂ l k| ≤ η₂) (hη₂₀ : 0 ≤ η₂) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
            2 ^ (a + b + u) - (rowCombination H₁ R₁ + rowCombination H₂ R₂) k| ≤
      E₁ * A₁ + Hs₁ * (n * η₁) + (E₂ * A₂ + Hs₂ * (n * η₂)) := by
  have h1 := sum_abs_cast_mul_div_sub_add_le (e₁ := fun l ↦ |(s₁ l : ℝ) / 2 ^ a - H₁ l|)
    (h₁ := fun l ↦ |H₁ l|) (A₁ := fun _ ↦ (A₁ : ℝ)) (η₁ := fun _ ↦ (n : ℝ) * η₁)
    (e₂ := fun l ↦ |(s₂ l : ℝ) / 2 ^ a - H₂ l|) (h₂ := fun l ↦ |H₂ l|)
    (A₂ := fun _ ↦ (A₂ : ℝ)) (η₂ := fun _ ↦ (n : ℝ) * η₂) u
    (fun _ ↦ le_refl _) (fun _ ↦ le_refl _) (fun l ↦ sum_abs_cast_div_le (hA₁ l))
    (fun l ↦ sum_abs_sub_le_of_entries (hη₁ l))
    (fun _ ↦ le_refl _) (fun _ ↦ le_refl _) (fun l ↦ sum_abs_cast_div_le (hA₂ l))
    (fun l ↦ sum_abs_sub_le_of_entries (hη₂ l))
  rw [sum_mul_add_mul_const, sum_mul_add_mul_const] at h1
  have hA₁' : (0 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA₁₀
  have hA₂' : (0 : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA₂₀
  have h2 := mul_le_mul_of_nonneg_right hE₁ hA₁'
  have h3 := mul_le_mul_of_nonneg_right hHs₁ (mul_nonneg (Nat.cast_nonneg n) hη₁₀)
  have h4 := mul_le_mul_of_nonneg_right hE₂ hA₂'
  have h5 := mul_le_mul_of_nonneg_right hHs₂ (mul_nonneg (Nat.cast_nonneg n) hη₂₀)
  linarith

/-! ### The numbers of one series as one record -/

/-- **The numbers of one series of a program against its exact series**: the hypotheses of
`sum_abs_round_div_sub_le_of_stored` and of `sum_abs_cast_mul_div_sub_le_of_stored` as one
record. For integer scalars `s_l` on the grid `2 ^ -a` and integer stored rows `Λ_l` on the
grid `2 ^ -b`, against exact scalars `H_l` and exact rows `R_l` on `n` slots: the distances of
`s_l / 2 ^ a` from `H_l` sum to at most `E`, the sizes `|H_l|` sum to at most `Hs`, every
stored row has `∑_k |Λ_l k| ≤ A₁ 2 ^ b`, and every entry of a stored row over `2 ^ b` is within
`η` of the entry of the exact row. -/
structure SeriesNear {L : ℕ} (a b n : ℕ) (s : ℕ → ℤ) (Λ : ℕ → ℕ → ℤ) (H : Fin L → ℝ)
    (R : Fin L → ℕ → ℝ) (E Hs : ℝ) (A₁ : ℤ) (η : ℝ) : Prop where
  /-- The distances of the integer scalars over `2 ^ a` from the exact scalars sum to at most
  `E`. -/
  scal : ∑ l : Fin L, |(s l : ℝ) / 2 ^ a - H l| ≤ E
  /-- The exact scalars sum to at most `Hs` in absolute value. -/
  size : ∑ l : Fin L, |H l| ≤ Hs
  /-- The integers of every stored row sum to at most `A₁ 2 ^ b` in absolute value. -/
  rows : ∀ l : Fin L, ∑ k ∈ range n, |Λ l k| ≤ A₁ * 2 ^ b
  /-- The bound `A₁` of the stored rows is not negative. -/
  rows_nonneg : 0 ≤ A₁
  /-- Every entry of a stored row over `2 ^ b` is within `η` of the entry of the exact row. -/
  near : ∀ l : Fin L, ∀ k < n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η
  /-- The distance `η` of the stored rows is not negative. -/
  near_nonneg : 0 ≤ η

/-! ### Rounded sums of products: the scalars of a program -/

section Scalars

variable {u m r p : ℕ}

/-- **A rounded product.** For an integer `C` over `2 ^ u` within `δ` of a constant `c` of
size at most `γ`, and an integer `x` over `2 ^ m` within `e` of a number `X` of size at most
`ξ`: `C x` rounded by `r ≥ 1` bits, over `2 ^ p` with `u + m = r + p`, is within
`δ (ξ + e) + γ e + 1 / 2 ^ (p + 1)` of `c X`. -/
theorem abs_round_mul_sub_le (hr : 1 ≤ r) (hp : u + m = r + p) {c X δ γ e ξ : ℝ} {C x : ℤ}
    (hc : |(C : ℝ) / 2 ^ u - c| ≤ δ) (hγ : |c| ≤ γ)
    (hX : |(x : ℝ) / 2 ^ m - X| ≤ e) (hξ : |X| ≤ ξ) :
    |(((C * x + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p - c * X| ≤
      δ * (ξ + e) + γ * e + 1 / 2 ^ (p + 1) := by
  have a1 := abs_le.mp (abs_mul_sub_mul_le_of_near hc hγ hX hξ)
  have a2 := abs_le.mp (abs_round_div_sub_le hr p (C * x))
  have hcast : ((C * x : ℤ) : ℝ) / 2 ^ (r + p) = (C : ℝ) / 2 ^ u * ((x : ℝ) / 2 ^ m) := by
    rw [← hp]
    push_cast
    ring
  rw [hcast] at a2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **A rounded negated product**: the statement of `abs_round_mul_sub_le` for the integer
`-(C x)` and the number `-(c X)`. -/
theorem abs_round_neg_mul_sub_le (hr : 1 ≤ r) (hp : u + m = r + p) {c X δ γ e ξ : ℝ}
    {C x : ℤ} (hc : |(C : ℝ) / 2 ^ u - c| ≤ δ) (hγ : |c| ≤ γ)
    (hX : |(x : ℝ) / 2 ^ m - X| ≤ e) (hξ : |X| ≤ ξ) :
    |(((-(C * x) + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p - -(c * X)| ≤
      δ * (ξ + e) + γ * e + 1 / 2 ^ (p + 1) := by
  have hc' : |((-C : ℤ) : ℝ) / 2 ^ u - -c| ≤ δ := by
    rw [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
    exact hc
  have h := abs_round_mul_sub_le hr hp hc' (le_of_eq_of_le (abs_neg c) hγ) hX hξ
  rw [neg_mul, neg_mul] at h
  exact h

/-- **A rounded difference of two products**, `C₁ x₁ - C₂ x₂` rounded by `r ≥ 1` bits against
`c₁ X₁ - c₂ X₂`: the two bounds of the products and half a unit of the grid `2^-p`. This is
the entry of a weighted derivative `cos β ∂_β U - sin β U` of `scalarsOf`. -/
theorem abs_round_mul_sub_mul_sub_le (hr : 1 ≤ r) (hp : u + m = r + p)
    {c₁ c₂ X₁ X₂ δ₁ δ₂ γ₁ γ₂ e₁ e₂ ξ₁ ξ₂ : ℝ} {C₁ C₂ x₁ x₂ : ℤ}
    (hc₁ : |(C₁ : ℝ) / 2 ^ u - c₁| ≤ δ₁) (hγ₁ : |c₁| ≤ γ₁)
    (hX₁ : |(x₁ : ℝ) / 2 ^ m - X₁| ≤ e₁) (hξ₁ : |X₁| ≤ ξ₁)
    (hc₂ : |(C₂ : ℝ) / 2 ^ u - c₂| ≤ δ₂) (hγ₂ : |c₂| ≤ γ₂)
    (hX₂ : |(x₂ : ℝ) / 2 ^ m - X₂| ≤ e₂) (hξ₂ : |X₂| ≤ ξ₂) :
    |(((C₁ * x₁ - C₂ * x₂ + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p - (c₁ * X₁ - c₂ * X₂)| ≤
      δ₁ * (ξ₁ + e₁) + γ₁ * e₁ + (δ₂ * (ξ₂ + e₂) + γ₂ * e₂) + 1 / 2 ^ (p + 1) := by
  have a1 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₁ hγ₁ hX₁ hξ₁)
  have a2 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₂ hγ₂ hX₂ hξ₂)
  have a3 := abs_le.mp (abs_round_div_sub_le hr p (C₁ * x₁ - C₂ * x₂))
  have hcast : ((C₁ * x₁ - C₂ * x₂ : ℤ) : ℝ) / 2 ^ (r + p) =
      (C₁ : ℝ) / 2 ^ u * ((x₁ : ℝ) / 2 ^ m) - (C₂ : ℝ) / 2 ^ u * ((x₂ : ℝ) / 2 ^ m) := by
    rw [← hp]
    push_cast
    ring
  rw [hcast] at a3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **A rounded sum of three products**, `C₁ x₁ + C₂ x₂ + C₃ x₃` rounded by `r ≥ 1` bits
against `c₁ X₁ + c₂ X₂ + c₃ X₃`: the three bounds of the products and half a unit of the grid
`2^-p`. This is the entry of a drift `cu U + cd1 ∂U + cd2 ∂²U` of `scalarsOf`. -/
theorem abs_round_three_mul_sub_le (hr : 1 ≤ r) (hp : u + m = r + p)
    {c₁ c₂ c₃ X₁ X₂ X₃ δ₁ δ₂ δ₃ γ₁ γ₂ γ₃ e₁ e₂ e₃ ξ₁ ξ₂ ξ₃ : ℝ} {C₁ C₂ C₃ x₁ x₂ x₃ : ℤ}
    (hc₁ : |(C₁ : ℝ) / 2 ^ u - c₁| ≤ δ₁) (hγ₁ : |c₁| ≤ γ₁)
    (hX₁ : |(x₁ : ℝ) / 2 ^ m - X₁| ≤ e₁) (hξ₁ : |X₁| ≤ ξ₁)
    (hc₂ : |(C₂ : ℝ) / 2 ^ u - c₂| ≤ δ₂) (hγ₂ : |c₂| ≤ γ₂)
    (hX₂ : |(x₂ : ℝ) / 2 ^ m - X₂| ≤ e₂) (hξ₂ : |X₂| ≤ ξ₂)
    (hc₃ : |(C₃ : ℝ) / 2 ^ u - c₃| ≤ δ₃) (hγ₃ : |c₃| ≤ γ₃)
    (hX₃ : |(x₃ : ℝ) / 2 ^ m - X₃| ≤ e₃) (hξ₃ : |X₃| ≤ ξ₃) :
    |(((C₁ * x₁ + C₂ * x₂ + C₃ * x₃ + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
        (c₁ * X₁ + c₂ * X₂ + c₃ * X₃)| ≤
      δ₁ * (ξ₁ + e₁) + γ₁ * e₁ + (δ₂ * (ξ₂ + e₂) + γ₂ * e₂) + (δ₃ * (ξ₃ + e₃) + γ₃ * e₃) +
        1 / 2 ^ (p + 1) := by
  have a1 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₁ hγ₁ hX₁ hξ₁)
  have a2 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₂ hγ₂ hX₂ hξ₂)
  have a3 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₃ hγ₃ hX₃ hξ₃)
  have a4 := abs_le.mp (abs_round_div_sub_le hr p (C₁ * x₁ + C₂ * x₂ + C₃ * x₃))
  have hcast : ((C₁ * x₁ + C₂ * x₂ + C₃ * x₃ : ℤ) : ℝ) / 2 ^ (r + p) =
      (C₁ : ℝ) / 2 ^ u * ((x₁ : ℝ) / 2 ^ m) + (C₂ : ℝ) / 2 ^ u * ((x₂ : ℝ) / 2 ^ m) +
        (C₃ : ℝ) / 2 ^ u * ((x₃ : ℝ) / 2 ^ m) := by
    rw [← hp]
    push_cast
    ring
  rw [hcast] at a4
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **A rounded sum of three products and half a fourth**,
`2 (C₁ x₁ + C₂ x₂ + C₃ x₃) + C₄ y` rounded by `r ≥ 1` bits against
`c₁ X₁ + c₂ X₂ + c₃ X₃ + c₄ Y / 2`, where `u + m + 1 = r + p`: the three bounds, half the
fourth and half a unit of the grid `2^-p`. This is the entry of the vector `6` of
`scalarsOf`. -/
theorem abs_round_three_mul_add_half_sub_le (hr : 1 ≤ r) (hp : u + m + 1 = r + p)
    {c₁ c₂ c₃ c₄ X₁ X₂ X₃ Y δ₁ δ₂ δ₃ δ₄ γ₁ γ₂ γ₃ γ₄ e₁ e₂ e₃ e₄ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    {C₁ C₂ C₃ C₄ x₁ x₂ x₃ y : ℤ}
    (hc₁ : |(C₁ : ℝ) / 2 ^ u - c₁| ≤ δ₁) (hγ₁ : |c₁| ≤ γ₁)
    (hX₁ : |(x₁ : ℝ) / 2 ^ m - X₁| ≤ e₁) (hξ₁ : |X₁| ≤ ξ₁)
    (hc₂ : |(C₂ : ℝ) / 2 ^ u - c₂| ≤ δ₂) (hγ₂ : |c₂| ≤ γ₂)
    (hX₂ : |(x₂ : ℝ) / 2 ^ m - X₂| ≤ e₂) (hξ₂ : |X₂| ≤ ξ₂)
    (hc₃ : |(C₃ : ℝ) / 2 ^ u - c₃| ≤ δ₃) (hγ₃ : |c₃| ≤ γ₃)
    (hX₃ : |(x₃ : ℝ) / 2 ^ m - X₃| ≤ e₃) (hξ₃ : |X₃| ≤ ξ₃)
    (hc₄ : |(C₄ : ℝ) / 2 ^ u - c₄| ≤ δ₄) (hγ₄ : |c₄| ≤ γ₄)
    (hY : |(y : ℝ) / 2 ^ m - Y| ≤ e₄) (hξ₄ : |Y| ≤ ξ₄) :
    |(((2 * (C₁ * x₁ + C₂ * x₂ + C₃ * x₃) + C₄ * y + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
        (c₁ * X₁ + c₂ * X₂ + c₃ * X₃ + c₄ * Y / 2)| ≤
      δ₁ * (ξ₁ + e₁) + γ₁ * e₁ + (δ₂ * (ξ₂ + e₂) + γ₂ * e₂) + (δ₃ * (ξ₃ + e₃) + γ₃ * e₃) +
        (δ₄ * (ξ₄ + e₄) + γ₄ * e₄) / 2 + 1 / 2 ^ (p + 1) := by
  have a1 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₁ hγ₁ hX₁ hξ₁)
  have a2 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₂ hγ₂ hX₂ hξ₂)
  have a3 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₃ hγ₃ hX₃ hξ₃)
  have a4 := abs_le.mp (abs_mul_sub_mul_le_of_near hc₄ hγ₄ hY hξ₄)
  have a5 := abs_le.mp (abs_round_div_sub_le hr p
    (2 * (C₁ * x₁ + C₂ * x₂ + C₃ * x₃) + C₄ * y))
  have hcast : ((2 * (C₁ * x₁ + C₂ * x₂ + C₃ * x₃) + C₄ * y : ℤ) : ℝ) / 2 ^ (r + p) =
      (C₁ : ℝ) / 2 ^ u * ((x₁ : ℝ) / 2 ^ m) + (C₂ : ℝ) / 2 ^ u * ((x₂ : ℝ) / 2 ^ m) +
        (C₃ : ℝ) / 2 ^ u * ((x₃ : ℝ) / 2 ^ m) +
        (C₄ : ℝ) / 2 ^ u * ((y : ℝ) / 2 ^ m) / 2 := by
    rw [← hp]
    push_cast
    ring
  rw [hcast] at a5
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

/-- **The integer `k q₀ + q₁` over its grid against `w Q₀ + Q₁`**, for an integer weight `k`
with `(k : ℝ) = w ≥ 0`: within `w e₀ + e₁`. -/
theorem abs_cast_mul_add_div_sub_le {k : ℤ} {w Q₀ Q₁ e₀ e₁ : ℝ} {q₀ q₁ : ℤ}
    (hk : (k : ℝ) = w) (hw : 0 ≤ w) (h₀ : |(q₀ : ℝ) / 2 ^ m - Q₀| ≤ e₀)
    (h₁ : |(q₁ : ℝ) / 2 ^ m - Q₁| ≤ e₁) :
    |((k * q₀ + q₁ : ℤ) : ℝ) / 2 ^ m - (w * Q₀ + Q₁)| ≤ w * e₀ + e₁ := by
  have hcast : ((k * q₀ + q₁ : ℤ) : ℝ) / 2 ^ m - (w * Q₀ + Q₁) =
      w * ((q₀ : ℝ) / 2 ^ m - Q₀) + ((q₁ : ℝ) / 2 ^ m - Q₁) := by
    rw [Int.cast_add, Int.cast_mul, hk]
    ring
  rw [hcast]
  refine (abs_add_le _ _).trans (add_le_add ?_ h₁)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left h₀ hw

/-- The integer `q₁ + k q₀` over its grid against `Q₁ + w Q₀`:
`abs_cast_mul_add_div_sub_le` with the two terms in the other order. -/
theorem abs_cast_add_mul_div_sub_le {k : ℤ} {w Q₀ Q₁ e₀ e₁ : ℝ} {q₀ q₁ : ℤ}
    (hk : (k : ℝ) = w) (hw : 0 ≤ w) (h₀ : |(q₀ : ℝ) / 2 ^ m - Q₀| ≤ e₀)
    (h₁ : |(q₁ : ℝ) / 2 ^ m - Q₁| ≤ e₁) :
    |((q₁ + k * q₀ : ℤ) : ℝ) / 2 ^ m - (Q₁ + w * Q₀)| ≤ e₁ + w * e₀ := by
  rw [add_comm q₁, add_comm Q₁, add_comm e₁]
  exact abs_cast_mul_add_div_sub_le hk hw h₀ h₁

/-- The size of `w Q₀ + Q₁` is at most `w ξ₀ + ξ₁`, for `w ≥ 0`. -/
theorem abs_mul_add_le_of_le {w Q₀ Q₁ ξ₀ ξ₁ : ℝ} (hw : 0 ≤ w) (h₀ : |Q₀| ≤ ξ₀)
    (h₁ : |Q₁| ≤ ξ₁) : |w * Q₀ + Q₁| ≤ w * ξ₀ + ξ₁ := by
  refine (abs_add_le _ _).trans (add_le_add ?_ h₁)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left h₀ hw

end Scalars

/-! ### The exact leaves in the form of the program -/

/-- **A combination with rescaled first stages**: for factors `a_l ≠ 0`, the combination of
the first stages `H_l` with the rows `K_l` is the combination of `a_l H_l` with the rows
`(1 / a_l) K_l`. -/
theorem rowCombination_rescale {L : ℕ} {a : Fin L → ℝ} (ha : ∀ l, a l ≠ 0) (H : Fin L → ℝ)
    (K : Fin L → ℕ → ℝ) :
    rowCombination H K = rowCombination (fun l ↦ a l * H l) (fun l ↦ (1 / a l) • K l) := by
  funext i
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination (-(H l * K l i)) * mul_one_div_cancel (ha l)

/-- Equal first stages give equal sums of two combinations. -/
theorem rowCombination_add_congr_left {L : ℕ} {H₁ H₁' H₂ H₂' : Fin L → ℝ}
    (h₁ : ∀ l, H₁ l = H₁' l) (h₂ : ∀ l, H₂ l = H₂' l) (K₁ K₂ : Fin L → ℕ → ℝ) :
    rowCombination H₁ K₁ + rowCombination H₂ K₂ =
      rowCombination H₁' K₁ + rowCombination H₂' K₂ := by
  rw [funext h₁, funext h₂]

/-- The scale `4 μ_l` of the stored polar numerators of an even field is not zero. -/
theorem four_mul_evenAngularEigenvalue_ne_zero (l : ℕ) : 4 * evenAngularEigenvalue l ≠ 0 :=
  mul_ne_zero four_ne_zero (evenAngularEigenvalue_pos l).ne'

section Field

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- **The polar velocity series of an even field in the form of the program**: the
combination of the stages `4 μ_l fieldRow B 1 evenMode l β` with the rows `1 / (4 μ_l)` times
the polar rows. -/
theorem evFieldU_one_eq_scaled (β : ℝ) :
    evFieldU B 1 β =
      rowCombination (fun l ↦ 4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β)
        (fun l ↦ (1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) :=
  rowCombination_rescale (fun l ↦ four_mul_evenAngularEigenvalue_ne_zero l) _ _

/-- **The weighted `β` derivative of the polar series of an even field in the form of the
program**, with the stages `4 μ_l fieldRow B 1 κ l β` of the mode and of its derivative. -/
theorem evFieldW_one_eq_scaled (β : ℝ) :
    evFieldW B 1 β =
      rowCombination (fun l ↦
          Real.cos β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) -
            Real.sin β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β))
        (fun l ↦ (1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) :=
  (rowCombination_rescale (fun l ↦ four_mul_evenAngularEigenvalue_ne_zero l) _ _).trans
    (rowCombination_congr_left (fun l ↦ by ring) _)

/-- **The `θ` derivative of the polar series of an even field in the form of the program**:
the combination of the stages `4 μ_l fieldRow B 1 evenMode l β` with the rows `1 / (4 μ_l)`
times the derivatives of the polar rows. -/
theorem evFieldDθ_one_eq_scaled (β : ℝ) :
    evFieldDθ B 1 β =
      rowCombination (fun l ↦ 4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β)
        (fun l ↦ (1 / (4 * evenAngularEigenvalue l)) • profPolarDerivLaurent L l) :=
  rowCombination_rescale (fun l ↦ four_mul_evenAngularEigenvalue_ne_zero l) _ _

/-- **The polar field-only part with the stages of the program.** With the stages
`Z_l = 4 μ_l fieldRow B 1 κ l β` of the mode, its two derivatives and its quotient, the polar
field-only part is the combination of `cU Z + cD1 Z' + cD2 Z''` with the rows `1 / (4 μ_l)`
times the polar rows plus the combination of `-cN (Z_Q + 8 R)` with a quarter of the polar
rows (`μ_l` times the first rows), where `R` is the radial first stage of the quotient and
`cN = coefNq B.scale β`. -/
theorem evFieldF_one_eq_scaled (β : ℝ) :
    evFieldF B 1 β =
      rowCombination (fun l ↦
          coefU B.scale β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β) +
          coefD1 B.scale β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) +
          coefD2 B.scale β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv2 l β))
        (fun l ↦ (1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) +
      rowCombination (fun l ↦ -(coefNq B.scale β *
          (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
            8 * fieldRow B 0 evenModeQuot l β)))
        (fun l ↦ (1 / 4 : ℝ) • profPolarLaurent L l) := by
  funext i
  rw [evFieldF_one, Pi.add_apply]
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination (-((coefU B.scale β * fieldRow B 1 evenMode l β +
    coefD1 B.scale β * fieldRow B 1 evenModeDeriv l β +
    coefD2 B.scale β * fieldRow B 1 evenModeDeriv2 l β) * profPolarLaurent L l i)) *
    stencil_mul_one_div four_ne_zero l

/-- **The leaf `0`: the radial field-only part as the two series of the program.**
`B.scale ^ 2` times the radial field-only part is the combination of
`nodeU H + nodeD1 H' + nodeD2 H'' + (cos β / 2) (4 R + Z_Q)` with the scalar rows plus the
combination of `cos β R` with `μ_l` times the scalar rows, where `H`, `H'`, `H''`, `R` are the
radial first stages of the mode, its two derivatives and its quotient and
`Z_Q = 4 μ_l fieldRow B 1 evenModeQuot l β`. -/
theorem sq_smul_evFieldF_zero_series (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 0 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) * fieldRow B 0 evenMode l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * fieldRow B 0 evenModeDeriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * fieldRow B 0 evenModeDeriv2 l β +
          Real.cos β / 2 * (4 * fieldRow B 0 evenModeQuot l β +
            4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β))
        (profScalarLaurent L) +
      rowCombination (fun l ↦ Real.cos β * fieldRow B 0 evenModeQuot l β)
        (fun l ↦ evenAngularEigenvalue l • profScalarLaurent L l) := by
  rw [sq_smul_evFieldF_zero B hs β]
  unfold fieldOnlyLeaf
  exact rowCombination_add_congr_left (fun l ↦ by ring) (fun l ↦ by ring) _ _

/-- **The leaf `1`: the polar field-only part as the two series of the program.**
`B.scale ^ 2` times the polar field-only part is the combination of
`nodeU Z + nodeD1 Z' + nodeD2 Z''` with the rows `1 / (4 μ_l)` times the polar rows plus the
combination of `cos β (Z_Q + 8 R)` with a quarter of the polar rows, where
`Z = 4 μ_l fieldRow B 1 κ l β` are the stages of the mode, its two derivatives and its
quotient and `R` is the radial first stage of the quotient. -/
theorem sq_smul_evFieldF_one_series (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 1 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β) +
          nodeD1 B.scale (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) +
          nodeD2 (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv2 l β))
        (fun l ↦ (1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) +
      rowCombination (fun l ↦ Real.cos β *
          (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
            8 * fieldRow B 0 evenModeQuot l β))
        (fun l ↦ (1 / 4 : ℝ) • profPolarLaurent L l) := by
  have hU := sq_mul_coefU_eq hs β
  have hD1 := sq_mul_coefD1_eq hs β
  have hD2 := sq_mul_coefD2_eq hs β
  have hN := sq_mul_coefNq hs β
  rw [evFieldF_one_eq_scaled, smul_add, smul_rowCombination, smul_rowCombination]
  exact rowCombination_add_congr_left
    (fun l ↦ by
      linear_combination
        (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β) * hU +
        (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) * hD1 +
        (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv2 l β) * hD2)
    (fun l ↦ by
      linear_combination (-(4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
        8 * fieldRow B 0 evenModeQuot l β)) * hN) _ _

/-- **The leaf `2`: the azimuthal field-only part as the two series of the program.**
`B.scale ^ 2` times the azimuthal field-only part is the combination of
`nodeU H + nodeD1 H' + nodeD2 H''` with the swirl rows plus the combination of `-(cos β R)`
with the rows of the angular Laplacian, for the swirl first stages. -/
theorem sq_smul_evFieldF_two_series (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 2 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) * fieldRow B 2 evenMode l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * fieldRow B 2 evenModeDeriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * fieldRow B 2 evenModeDeriv2 l β)
        (profSwirlLaurent L) +
      rowCombination (fun l ↦ -(Real.cos β * fieldRow B 2 evenModeQuot l β))
        (evenSwirlLapLaurent L) := by
  rw [sq_smul_evFieldF_two B hs β]
  unfold fieldOnlyLeaf
  exact rowCombination_add_congr_left (fun l ↦ by ring) (fun l ↦ by ring) _ _

end Field

/-- **A multiple of a row of a table** is the combination of the multiples of its first
stages `∑_m c k m l cos (2mβ)` with the angular rows of the component. -/
theorem smul_tableLaurentRow {Kt L : ℕ} (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) (x : ℝ)
    (k : Fin 3) (β : ℝ) :
    x • tableLaurentRow c k β =
      rowCombination (fun l ↦ x * ∑ m : Fin (Kt + 1), c k m l * Real.cos (2 * m * β))
        (tabTheta L k) :=
  smul_rowCombination x _ _

/-! ### The node constants from the two words -/

/-- An integer over `2 ^ 62` within `1 / 2 ^ 62` of `x` is within one unit of `2 ^ 62 x`. -/
theorem abs_word_sub_le {X : ℤ} {x : ℝ} (h : |x - (X : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62) :
    |(X : ℝ) - 2 ^ 62 * x| ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ 62 := by positivity
  have e : (X : ℝ) - 2 ^ 62 * x = -(2 ^ 62 * (x - (X : ℝ) / 2 ^ 62)) := by
    rw [mul_sub, mul_div_cancel₀ (X : ℝ) hp.ne', neg_sub]
  rw [e, abs_neg, abs_mul, abs_of_pos hp]
  calc (2 : ℝ) ^ 62 * |x - (X : ℝ) / 2 ^ 62| ≤ 2 ^ 62 * (1 / 2 ^ 62) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = 1 := mul_one_div_cancel hp.ne'

/-- **The two words of a node**: integers `S`, `C` over `2 ^ 62` within `1 / 2 ^ 62` of
`sin β`, `cos β` are node words of level 8. -/
theorem nodeWords_of_abs_sub_le {S C : ℤ} {β : ℝ}
    (hS : |Real.sin β - (S : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62)
    (hC : |Real.cos β - (C : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62) :
    NodeWords S C (Real.sin β) (Real.cos β) where
  sin := abs_word_sub_le hS
  cos := abs_word_sub_le hC
  hs := Real.abs_sin_le_one β
  hc := Real.abs_cos_le_one β

/-- A word over `2 ^ 62` is within `1 / 2 ^ 62` of its number. -/
theorem abs_word_div_sub_le {X : ℤ} {x : ℝ} (h : |(X : ℝ) - 2 ^ 62 * x| ≤ 1) :
    |(X : ℝ) / 2 ^ 62 - x| ≤ 1 / 2 ^ 62 := by
  rw [mul_comm] at h
  exact abs_div_sub_le_of_abs_sub_mul_le (by positivity) h

/-- `nodeU` at the scale `22`: `-242 x y + 3 x y³`. -/
theorem nodeU_twentyTwo (x y : ℝ) : nodeU 22 x y = -242 * (x * y) + 3 * x * y ^ 3 := by
  unfold nodeU
  ring

/-- `nodeD1` at the scale `22`: `-242 x² - (2 y⁴ - 2 x² y²)`. -/
theorem nodeD1_twentyTwo (x y : ℝ) :
    nodeD1 22 x y = -242 * x ^ 2 - (2 * y ^ 4 - 2 * x ^ 2 * y ^ 2) := by
  unfold nodeD1
  ring

/-- `|nodeU 22 x y| ≤ 245` for `|x|, |y| ≤ 1`. -/
theorem abs_nodeU_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |nodeU 22 x y| ≤ 245 := by
  have hy3 : |y ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg y) hy
  have h1 := abs_le.mp (abs_mul_le_of_abs_le_one hx hy)
  have h2 := abs_le.mp (abs_mul_le_of_abs_le_one hx hy3)
  rw [nodeU_twentyTwo, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `|nodeD1 22 x y| ≤ 246` for `|x|, |y| ≤ 1`. -/
theorem abs_nodeD1_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |nodeD1 22 x y| ≤ 246 := by
  have hx2 : |x ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx
  have hy2 : |y ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg y) hy
  have hy4 : |y ^ 4| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg y) hy
  have h1 := abs_le.mp hx2
  have h2 := abs_le.mp hy4
  have h3 := abs_le.mp (abs_mul_le_of_abs_le_one hx2 hy2)
  rw [nodeD1_twentyTwo, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `|nodeD2 x y| ≤ 1` for `|x|, |y| ≤ 1`. -/
theorem abs_nodeD2_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |nodeD2 x y| ≤ 1 := by
  have hy3 : |y ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg y) hy
  unfold nodeD2
  rw [abs_neg]
  exact abs_mul_le_of_abs_le_one hx hy3

section Words

variable {S C : ℤ} {s c : ℝ}

/-- **The scalar `22 sin β cos β` from the two words**: `22 S C` rounded from `2 ^ 62` to `1`,
over `2 ^ 62`, is within `45 / 2 ^ 62` of `22 s c`. -/
theorem abs_nodeC0_sub_le (h : NodeWords S C s c) :
    |(zShift 62 (22 * (S * C)) : ℝ) / 2 ^ 62 - 22 * s * c| ≤ 45 / 2 ^ 62 := by
  have hV : |((22 * (S * C) : ℤ) : ℝ) - 22 * s * c * 2 ^ (62 + 62)| ≤ 22 * (2 ^ 63 + 1) := by
    have e : ((22 * (S * C) : ℤ) : ℝ) - 22 * s * c * 2 ^ (62 + 62) =
        22 * ((S : ℝ) * C - 2 ^ 62 * s * (2 ^ 62 * c)) := by
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    exact mul_le_mul_of_nonneg_left h.eSC (by norm_num)
  exact (abs_zShift_div_sub_le_of_abs_sub_le (by norm_num) 62 hV).trans (by norm_num)

/-- **A multiple of the cosine from its word**: for an integer `k` with `(k : ℝ) = w ≥ 0`,
`k C` over `2 ^ 62` is within `w / 2 ^ 62` of `w c`. -/
theorem abs_mul_cosWord_sub_le (h : NodeWords S C s c) {k : ℤ} {w : ℝ} (hk : (k : ℝ) = w)
    (hw : 0 ≤ w) : |((k * C : ℤ) : ℝ) / 2 ^ 62 - w * c| ≤ w / 2 ^ 62 := by
  have hV : |((k * C : ℤ) : ℝ) - w * c * 2 ^ 62| ≤ w := by
    have e : ((k * C : ℤ) : ℝ) - w * c * 2 ^ 62 = w * ((C : ℝ) - 2 ^ 62 * c) := by
      rw [Int.cast_mul, hk]
      ring
    rw [e, abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw h.cos
  exact abs_div_sub_le_of_abs_sub_mul_le (by positivity) hV

/-- **The node constant of the velocity from the two words**: the integer of
`OperatorKernel.cu`, over `2 ^ 62`, is within `497 / 2 ^ 62` of `nodeU 22 s c`. -/
theorem abs_zShift_sub_nodeU_le (h : NodeWords S C s c) :
    |(zShift 186 (-242 * (S * C) * ((2 ^ 124 : ℕ) : ℤ) + 3 * (S * (C * (C * C)))) : ℝ) /
        2 ^ 62 - nodeU 22 s c| ≤ 497 / 2 ^ 62 := by
  have hV : |((-242 * (S * C) * ((2 ^ 124 : ℕ) : ℤ) + 3 * (S * (C * (C * C))) : ℤ) : ℝ) -
      nodeU 22 s c * 2 ^ (186 + 62)| ≤
      242 * 2 ^ 124 * (2 ^ 63 + 1) +
        3 * ((2 ^ 62 + 1) ^ 3 + 2 ^ 62 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) + 2 ^ 124)) := by
    have e : ((-242 * (S * C) * ((2 ^ 124 : ℕ) : ℤ) + 3 * (S * (C * (C * C))) : ℤ) : ℝ) -
        nodeU 22 s c * 2 ^ (186 + 62) =
        -(242 * 2 ^ 124) * ((S : ℝ) * C - 2 ^ 62 * s * (2 ^ 62 * c)) +
          3 * ((S : ℝ) * C ^ 3 - 2 ^ 62 * s * (2 ^ 62 * c) ^ 3) := by
      rw [nodeU_twentyTwo]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 242 * 2 ^ 124),
      abs_of_pos (by positivity : (0 : ℝ) < 3)]
    gcongr
    · exact h.eSC
    · exact h.eSC3
  exact (abs_zShift_div_sub_le_of_abs_sub_le (by norm_num) 62 hV).trans (by norm_num)

/-- **The node constant of the `β` derivative from the two words**: the integer of
`OperatorKernel.cd1`, over `2 ^ 62`, is within `501 / 2 ^ 62` of `nodeD1 22 s c`. -/
theorem abs_zShift_sub_nodeD1_le (h : NodeWords S C s c) :
    |(zShift 186 (-242 * (S * S) * ((2 ^ 124 : ℕ) : ℤ) -
        2 * (C * C * (C * C - S * S))) : ℝ) / 2 ^ 62 - nodeD1 22 s c| ≤ 501 / 2 ^ 62 := by
  have hV : |((-242 * (S * S) * ((2 ^ 124 : ℕ) : ℤ) -
      2 * (C * C * (C * C - S * S)) : ℤ) : ℝ) - nodeD1 22 s c * 2 ^ (186 + 62)| ≤
      242 * 2 ^ 124 * (2 ^ 63 + 1) +
        2 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1)) +
        2 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1)) := by
    have e : ((-242 * (S * S) * ((2 ^ 124 : ℕ) : ℤ) -
        2 * (C * C * (C * C - S * S)) : ℤ) : ℝ) - nodeD1 22 s c * 2 ^ (186 + 62) =
        -(242 * 2 ^ 124) * ((S : ℝ) ^ 2 - (2 ^ 62 * s) ^ 2) +
          (-2) * ((C : ℝ) ^ 4 - (2 ^ 62 * c) ^ 4) +
          2 * ((S : ℝ) ^ 2 * C ^ 2 - (2 ^ 62 * s) ^ 2 * (2 ^ 62 * c) ^ 2) := by
      rw [nodeD1_twentyTwo]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_mul, abs_neg, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 242 * 2 ^ 124),
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      gcongr
      · exact h.eS2
      · exact h.eC4
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      gcongr
      exact h.eS2C2
  exact (abs_zShift_div_sub_le_of_abs_sub_le (by norm_num) 62 hV).trans (by norm_num)

/-- **The node constant of the second `β` derivative from the two words**: the integer of
`OperatorKernel.cd2`, over `2 ^ 62`, is within `5 / 2 ^ 62` of `nodeD2 s c`. -/
theorem abs_zShift_sub_nodeD2_le (h : NodeWords S C s c) :
    |(zShift 186 (-(S * (C * (C * C)))) : ℝ) / 2 ^ 62 - nodeD2 s c| ≤ 5 / 2 ^ 62 := by
  have hV : |((-(S * (C * (C * C))) : ℤ) : ℝ) - nodeD2 s c * 2 ^ (186 + 62)| ≤
      (2 ^ 62 + 1) ^ 3 + 2 ^ 62 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) + 2 ^ 124) := by
    have e : ((-(S * (C * (C * C))) : ℤ) : ℝ) - nodeD2 s c * 2 ^ (186 + 62) =
        -((S : ℝ) * C ^ 3 - 2 ^ 62 * s * (2 ^ 62 * c) ^ 3) := by
      unfold nodeD2
      push_cast
      ring
    rw [e, abs_neg]
    exact h.eSC3
  exact (abs_zShift_div_sub_le_of_abs_sub_le (by norm_num) 62 hV).trans (by norm_num)

/-- **The square of the sine from its word**: the integer of `OperatorKernel.sinSq`, over
`2 ^ 62`, is within `3 / 2 ^ 62` of `s ^ 2`. -/
theorem abs_zShift_sub_sq_le (h : NodeWords S C s c) :
    |(zShift 62 (S * S) : ℝ) / 2 ^ 62 - s ^ 2| ≤ 3 / 2 ^ 62 := by
  have hV : |((S * S : ℤ) : ℝ) - s ^ 2 * 2 ^ (62 + 62)| ≤ 2 ^ 63 + 1 := by
    have e : ((S * S : ℤ) : ℝ) - s ^ 2 * 2 ^ (62 + 62) = (S : ℝ) ^ 2 - (2 ^ 62 * s) ^ 2 := by
      push_cast
      ring
    rw [e]
    exact h.eS2
  exact (abs_zShift_div_sub_le_of_abs_sub_le (by norm_num) 62 hV).trans (by norm_num)

end Words

/-! ### The node constants and the scalars of a program -/

/-- The distances of the five scalars of the row expressions of a program from the exact
scalars at the scale `22`: `45`, `22` and `11` units of `2^-62` for `22 sin β cos β`,
`22 cos β` and `11 cos β`, and `0` for the integers `-1` and `2`. -/
def opScalarErr (k : ℕ) : ℝ :=
  match k with
  | 0 => 45 / 2 ^ 62
  | 1 => 22 / 2 ^ 62
  | 4 => 11 / 2 ^ 62
  | _ => 0

namespace OperatorKernel

variable (K : OperatorKernel) {a : ℕ} {β : ℝ}

/-- **The node constant of the velocity of a program** is within `497 / 2 ^ 62` of
`nodeU 22 (sin β) (cos β)`, for node words of `β`. -/
theorem abs_cu_sub_nodeU_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cu a : ℝ) / 2 ^ 62 - nodeU 22 (Real.sin β) (Real.cos β)| ≤ 497 / 2 ^ 62 :=
  abs_zShift_sub_nodeU_le h

/-- **The node constant of the `β` derivative of a program** is within `501 / 2 ^ 62` of
`nodeD1 22 (sin β) (cos β)`, for node words of `β`. -/
theorem abs_cd1_sub_nodeD1_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cd1 a : ℝ) / 2 ^ 62 - nodeD1 22 (Real.sin β) (Real.cos β)| ≤ 501 / 2 ^ 62 :=
  abs_zShift_sub_nodeD1_le h

/-- **The node constant of the second `β` derivative of a program** is within `5 / 2 ^ 62` of
`nodeD2 (sin β) (cos β)`, for node words of `β`. -/
theorem abs_cd2_sub_nodeD2_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cd2 a : ℝ) / 2 ^ 62 - nodeD2 (Real.sin β) (Real.cos β)| ≤ 5 / 2 ^ 62 :=
  abs_zShift_sub_nodeD2_le h

/-- **The square of the sine of a program** is within `3 / 2 ^ 62` of `sin² β`, for node
words of `β`. -/
theorem abs_sinSq_sub_sq_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.sinSq a : ℝ) / 2 ^ 62 - Real.sin β ^ 2| ≤ 3 / 2 ^ 62 :=
  abs_zShift_sub_sq_le h

/-- The node constant `cu` of a program over `2 ^ 62` is within `497 / 2 ^ 62` of
`22² coefU 22 β`. -/
theorem abs_cu_sub_coefU_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cu a : ℝ) / 2 ^ 62 - 22 ^ 2 * coefU 22 β| ≤ 497 / 2 ^ 62 := by
  rw [sq_mul_coefU_eq (by norm_num : (22 : ℝ) ≠ 0) β]
  exact K.abs_cu_sub_nodeU_le h

/-- The node constant `cd1` of a program over `2 ^ 62` is within `501 / 2 ^ 62` of
`22² coefD1 22 β`. -/
theorem abs_cd1_sub_coefD1_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cd1 a : ℝ) / 2 ^ 62 - 22 ^ 2 * coefD1 22 β| ≤ 501 / 2 ^ 62 := by
  rw [sq_mul_coefD1_eq (by norm_num : (22 : ℝ) ≠ 0) β]
  exact K.abs_cd1_sub_nodeD1_le h

/-- The node constant `cd2` of a program over `2 ^ 62` is within `5 / 2 ^ 62` of
`22² coefD2 22 β`. -/
theorem abs_cd2_sub_coefD2_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |(K.cd2 a : ℝ) / 2 ^ 62 - 22 ^ 2 * coefD2 22 β| ≤ 5 / 2 ^ 62 := by
  rw [sq_mul_coefD2_eq (by norm_num : (22 : ℝ) ≠ 0) β]
  exact K.abs_cd2_sub_nodeD2_le h

/-- **The five scalars of the row expressions of a program** over their grids are within
`opScalarErr` of the exact scalars `opScalars 22 β`, for node words of `β`; the scalars past
the fifth are `0` on both sides. -/
theorem abs_scal_sub_opScalars_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) (k : ℕ) :
    |(K.scal a k : ℝ) / 2 ^ opScalarScale k - opScalars 22 β k| ≤ opScalarErr k := by
  match k with
  | 0 =>
    change |(K.c0 a : ℝ) / 2 ^ 62 - 22 * Real.sin β * Real.cos β| ≤ 45 / 2 ^ 62
    exact abs_nodeC0_sub_le h
  | 1 =>
    change |(K.c1 a : ℝ) / 2 ^ 62 - 22 * Real.cos β| ≤ 22 / 2 ^ 62
    exact abs_mul_cosWord_sub_le h (k := 22) (w := 22) (by norm_num) (by norm_num)
  | 2 =>
    change |((-1 : ℤ) : ℝ) / 2 ^ 0 - (-1 : ℝ)| ≤ 0
    norm_num
  | 3 =>
    change |((2 : ℤ) : ℝ) / 2 ^ 0 - (2 : ℝ)| ≤ 0
    norm_num
  | 4 =>
    change |(K.c4 a : ℝ) / 2 ^ 62 - 22 * Real.cos β / 2| ≤ 11 / 2 ^ 62
    have h4 := abs_mul_cosWord_sub_le h (k := 11) (w := 11) (by norm_num) (by norm_num)
    rw [show (11 : ℝ) * Real.cos β = 22 * Real.cos β / 2 by ring] at h4
    exact h4
  | n + 5 =>
    change |((0 : ℤ) : ℝ) / 2 ^ opScalarScale (n + 5) - (0 : ℝ)| ≤ 0
    norm_num

section Stages

variable {m : ℕ}

/-- **An entry of a weighted derivative** (the vectors `3, 4, 5` and `20, 21, 22` of
`scalarsOf`): `cosB d - sinB e` rounded by `62` bits against `cos β D - sin β E`, for integers
`d`, `e` over `2 ^ m` within `ed`, `ee` of stages `D`, `E` of sizes at most `ξd`, `ξe`. -/
theorem abs_weightedVec_sub_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {D E ed ee ξd ξe : ℝ} {d e : ℤ}
    (hD : |(d : ℝ) / 2 ^ m - D| ≤ ed) (hξd : |D| ≤ ξd)
    (hE : |(e : ℝ) / 2 ^ m - E| ≤ ee) (hξe : |E| ≤ ξe) :
    |(((K.cosB a * d - K.sinB a * e + 2 ^ (62 - 1)) / 2 ^ 62 : ℤ) : ℝ) / 2 ^ m -
        (Real.cos β * D - Real.sin β * E)| ≤
      (ξd + ed) / 2 ^ 62 + ed + ((ξe + ee) / 2 ^ 62 + ee) + 1 / 2 ^ (m + 1) :=
  (abs_round_mul_sub_mul_sub_le (u := 62) (m := m) (r := 62) (p := m) (by norm_num) rfl
    (abs_word_div_sub_le h.cos) h.hc hD hξd (abs_word_div_sub_le h.sin) h.hs hE hξe).trans
    (le_of_eq (by ring))

/-- **An entry of a drift** (the vectors `8` and `10` of `scalarsOf`):
`cu x₁ + cd1 x₂ + cd2 x₃` rounded by `62` bits against `nodeU X₁ + nodeD1 X₂ + nodeD2 X₃` at
the scale `22`, for integers `x_i` over `2 ^ m` within `e_i` of stages `X_i` of sizes at most
`ξ_i`. -/
theorem abs_driftVec_sub_le (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X₁ X₂ X₃ e₁ e₂ e₃ ξ₁ ξ₂ ξ₃ : ℝ} {x₁ x₂ x₃ : ℤ}
    (hX₁ : |(x₁ : ℝ) / 2 ^ m - X₁| ≤ e₁) (hξ₁ : |X₁| ≤ ξ₁)
    (hX₂ : |(x₂ : ℝ) / 2 ^ m - X₂| ≤ e₂) (hξ₂ : |X₂| ≤ ξ₂)
    (hX₃ : |(x₃ : ℝ) / 2 ^ m - X₃| ≤ e₃) (hξ₃ : |X₃| ≤ ξ₃) :
    |(((K.cu a * x₁ + K.cd1 a * x₂ + K.cd2 a * x₃ + 2 ^ (62 - 1)) / 2 ^ 62 : ℤ) : ℝ) /
          2 ^ m -
        (nodeU 22 (Real.sin β) (Real.cos β) * X₁ + nodeD1 22 (Real.sin β) (Real.cos β) * X₂ +
          nodeD2 (Real.sin β) (Real.cos β) * X₃)| ≤
      497 / 2 ^ 62 * (ξ₁ + e₁) + 245 * e₁ + (501 / 2 ^ 62 * (ξ₂ + e₂) + 246 * e₂) +
        (5 / 2 ^ 62 * (ξ₃ + e₃) + e₃) + 1 / 2 ^ (m + 1) :=
  (abs_round_three_mul_sub_le (u := 62) (m := m) (r := 62) (p := m) (by norm_num) rfl
    (K.abs_cu_sub_nodeU_le h) (abs_nodeU_le h.hs h.hc) hX₁ hξ₁
    (K.abs_cd1_sub_nodeD1_le h) (abs_nodeD1_le h.hs h.hc) hX₂ hξ₂
    (K.abs_cd2_sub_nodeD2_le h) (abs_nodeD2_le h.hs h.hc) hX₃ hξ₃).trans
    (le_of_eq (by ring))

/-- **An entry of the radial field-only vector** (the vector `6` of `scalarsOf`):
`2 (cu x₁ + cd1 x₂ + cd2 x₃) + cosB y` rounded by `63` bits against
`nodeU X₁ + nodeD1 X₂ + nodeD2 X₃ + (cos β / 2) Y` at the scale `22`, for integers `x_i`, `y`
over `2 ^ m` within `e_i`, `e₄` of stages `X_i`, `Y` of sizes at most `ξ_i`, `ξ₄`. In the
program `y = 4 q₀ + q₁`. -/
theorem abs_driftQuot_sub_le (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X₁ X₂ X₃ Y e₁ e₂ e₃ e₄ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ} {x₁ x₂ x₃ y : ℤ}
    (hX₁ : |(x₁ : ℝ) / 2 ^ m - X₁| ≤ e₁) (hξ₁ : |X₁| ≤ ξ₁)
    (hX₂ : |(x₂ : ℝ) / 2 ^ m - X₂| ≤ e₂) (hξ₂ : |X₂| ≤ ξ₂)
    (hX₃ : |(x₃ : ℝ) / 2 ^ m - X₃| ≤ e₃) (hξ₃ : |X₃| ≤ ξ₃)
    (hY : |(y : ℝ) / 2 ^ m - Y| ≤ e₄) (hξ₄ : |Y| ≤ ξ₄) :
    |(((2 * (K.cu a * x₁ + K.cd1 a * x₂ + K.cd2 a * x₃) + K.cosB a * y +
          2 ^ (63 - 1)) / 2 ^ 63 : ℤ) : ℝ) / 2 ^ m -
        (nodeU 22 (Real.sin β) (Real.cos β) * X₁ + nodeD1 22 (Real.sin β) (Real.cos β) * X₂ +
          nodeD2 (Real.sin β) (Real.cos β) * X₃ + Real.cos β / 2 * Y)| ≤
      497 / 2 ^ 62 * (ξ₁ + e₁) + 245 * e₁ + (501 / 2 ^ 62 * (ξ₂ + e₂) + 246 * e₂) +
        (5 / 2 ^ 62 * (ξ₃ + e₃) + e₃) + ((ξ₄ + e₄) / 2 ^ 62 + e₄) / 2 +
        1 / 2 ^ (m + 1) := by
  rw [show Real.cos β / 2 * Y = Real.cos β * Y / 2 by ring]
  exact (abs_round_three_mul_add_half_sub_le (u := 62) (m := m) (r := 63) (p := m)
    (by norm_num) (by omega)
    (K.abs_cu_sub_nodeU_le h) (abs_nodeU_le h.hs h.hc) hX₁ hξ₁
    (K.abs_cd1_sub_nodeD1_le h) (abs_nodeD1_le h.hs h.hc) hX₂ hξ₂
    (K.abs_cd2_sub_nodeD2_le h) (abs_nodeD2_le h.hs h.hc) hX₃ hξ₃
    (abs_word_div_sub_le h.cos) h.hc hY hξ₄).trans (le_of_eq (by ring))

/-- **An entry of a stage times `cos β`** (the vectors `7` and `9` of `scalarsOf`): `cosB x`
rounded by `62` bits against `cos β X`, for an integer `x` over `2 ^ m` within `e` of a stage
`X` of size at most `ξ`. In the program `x = q₀` or `x = q₁ + 8 q₀`. -/
theorem abs_cos_mul_sub_le (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X e ξ : ℝ} {x : ℤ} (hX : |(x : ℝ) / 2 ^ m - X| ≤ e) (hξ : |X| ≤ ξ) :
    |(((K.cosB a * x + 2 ^ (62 - 1)) / 2 ^ 62 : ℤ) : ℝ) / 2 ^ m - Real.cos β * X| ≤
      (ξ + e) / 2 ^ 62 + e + 1 / 2 ^ (m + 1) :=
  (abs_round_mul_sub_le (u := 62) (m := m) (r := 62) (p := m) (by norm_num) rfl
    (abs_word_div_sub_le h.cos) h.hc hX hξ).trans (le_of_eq (by ring))

/-- **An entry of minus a stage times `cos β`** (the vector `11` of `scalarsOf`):
`-(cosB x)` rounded by `62` bits against `-(cos β X)`. -/
theorem abs_neg_cos_mul_sub_le
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X e ξ : ℝ} {x : ℤ} (hX : |(x : ℝ) / 2 ^ m - X| ≤ e) (hξ : |X| ≤ ξ) :
    |(((-(K.cosB a * x) + 2 ^ (62 - 1)) / 2 ^ 62 : ℤ) : ℝ) / 2 ^ m - -(Real.cos β * X)| ≤
      (ξ + e) / 2 ^ 62 + e + 1 / 2 ^ (m + 1) :=
  (abs_round_neg_mul_sub_le (u := 62) (m := m) (r := 62) (p := m) (by norm_num) rfl
    (abs_word_div_sub_le h.cos) h.hc hX hξ).trans (le_of_eq (by ring))

/-- **An entry of the radial pressure vector** (the vector `15` of `scalarsOf`):
`sinB p - sinSq q` rounded by `62` bits against `sin β P - sin² β Q`, for integers `p`, `q`
over `2 ^ m` within `e₁`, `e₂` of stages `P`, `Q` of sizes at most `ξ₁`, `ξ₂`. -/
theorem abs_pressure_sub_le (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {P Q e₁ e₂ ξ₁ ξ₂ : ℝ} {p q : ℤ}
    (hP : |(p : ℝ) / 2 ^ m - P| ≤ e₁) (hξ₁ : |P| ≤ ξ₁)
    (hQ : |(q : ℝ) / 2 ^ m - Q| ≤ e₂) (hξ₂ : |Q| ≤ ξ₂) :
    |(((K.sinB a * p - K.sinSq a * q + 2 ^ (62 - 1)) / 2 ^ 62 : ℤ) : ℝ) / 2 ^ m -
        (Real.sin β * P - Real.sin β ^ 2 * Q)| ≤
      (ξ₁ + e₁) / 2 ^ 62 + e₁ + (3 / 2 ^ 62 * (ξ₂ + e₂) + e₂) + 1 / 2 ^ (m + 1) := by
  have hsq : |Real.sin β ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h.hs
  exact (abs_round_mul_sub_mul_sub_le (u := 62) (m := m) (r := 62) (p := m) (by norm_num) rfl
    (abs_word_div_sub_le h.sin) h.hs hP hξ₁ (K.abs_sinSq_sub_sq_le h) hsq hQ hξ₂).trans
    (le_of_eq (by ring))

end Stages

end OperatorKernel

/-! ### The velocity series of the field: the leaves `3`, `4`, `5` -/

section FieldVelocityLeaves

variable {M L N K Kt : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) {β : ℝ} {a b r p n : ℕ} {s : ℕ → ℤ}
  {Λ : ℕ → ℕ → ℤ} {E Hs η : ℝ} {A₁ : ℤ}

/-- **The leaf `3`: the radial velocity series of the field.** Let `s_l` be the integers of
the scalars of the field (the vector `0` of `scalarsOf`) and `Λ_l k` the integers of the
stored scalar rows (family `0`), with the numbers of `SeriesNear` against the radial first
stages `fieldRow B 0 evenMode l β` and the rows `profScalarLaurent L l`: the distances of
`s_l / 2 ^ a` from the first stages sum to at most `E`, the first stages sum to at most `Hs`
in absolute value, every stored row has `∑_k |Λ_l k| ≤ A₁ 2 ^ b` on the `n` slots and every
entry of a stored row over `2 ^ b` is within `η` of the entry of the exact row. Then the
rounded leaf over `2 ^ p`, `a + b = r + p`, is within `E A₁ + Hs (n η) + n / 2 ^ (p + 1)` of
`opLeaves B A c β 3`, in the sum over the `n` slots. -/
theorem sum_abs_leaf_three_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ fieldRow B 0 evenMode l β)
      (profScalarLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 3 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `4`: the polar velocity series of the field.** As
`sum_abs_leaf_three_sub_le`, with the integers of the vector `1` of `scalarsOf` against the
stages `4 μ_l fieldRow B 1 evenMode l β` of the stored polar numerators, and the stored rows
of the family `3` against `1 / (4 μ_l)` times the polar rows. -/
theorem sum_abs_leaf_four_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ
      (fun l : Fin L ↦ 4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β)
      (fun (l : Fin L) (k : ℕ) ↦ 1 / (4 * evenAngularEigenvalue l) * profPolarLaurent L l k)
      E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 4 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 4 = evFieldU B 1 β from rfl, evFieldU_one_eq_scaled]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `5`: the azimuthal velocity series of the field.** As
`sum_abs_leaf_three_sub_le`, with the integers of the vector `2` of `scalarsOf` against the
swirl first stages `fieldRow B 2 evenMode l β`, and the stored rows of the family `6` against
the swirl rows. -/
theorem sum_abs_leaf_five_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ fieldRow B 2 evenMode l β)
      (profSwirlLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 5 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

end FieldVelocityLeaves

end NavierStokes.Nonuniqueness.Exact.InverseResidual
