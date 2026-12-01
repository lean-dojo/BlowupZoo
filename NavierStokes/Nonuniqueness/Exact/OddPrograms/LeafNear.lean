/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSums
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VectorNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The integer leaves of the row program of stored odd fields are near the exact leaves

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) holds 27 integer rows for a field at a node, the
leaves of its three row expressions. How far is each leaf, over its grid, from the exact leaf
`residualLeaves`, in the sum of the absolute differences of the entries, when the first stages
and the stored angular rows are near their exact values?

## The idea

A leaf is a series of a vector of scalars on a family of stored rows, or a sum of two, and the
exact leaf is the same series of the exact vector on the exact rows (`VectorNear.lean`). For
one series the even program has the bound `E A₁ + Hs (n η)`: `E` bounds the summed distance
of the scalars and `Hs` their summed size, `A₁ 2 ^ b` bounds the sums of absolute values of the
stored rows, and `η` the distance of an entry of a stored row from the exact row
(`seriesBound`). A rounded leaf adds half a unit of its grid in each of its `n` slots, and a
leaf moved up adds nothing. So each kind of leaf has one statement, with the record
`SeriesNear` of its series as hypothesis.

The record of a series comes from two sources. The numbers of a vector are the numbers
`vecErr`, `vecSize` that the rules of the even program give from the numbers `E s`, `Ξ s` of
the first stages (`OperatorKernel.vecRow_colsNear`, `vecRow_profColsNear`). The numbers of the
stored rows do not depend on the node or on the field and are one record of the program
(`RowKernel.AngularNear`). Put together they give one bound `leafErr` for every leaf.

## Main results

General (all sizes).

* `opLeafLen_of_field`, `opLeafLen_of_profile`, `opLeafScale_of_moved`,
  `opLeafScale_of_rounded`: the lengths and the grids of the leaves by kind.
* `sum_abs_cast_ite_div_sub_twoCosRow`: the integers `(1, 0, 1)` over the grid `1` are the row
  of `2 cos θ`. The statement of the even family for its leaf `23` is a case; an `example`
  derives it.

For every record `K : RowKernel`, stored odd field `B`, profile `A`, `λ`, `β`, field index `j`
and all integer entries `x v` of the vectors (scope: all; the leaves `0, 1, 2` of the
field-only part and the leaves `24, 25, 26` of the eigenvalue term and the pressure for fields
of the scale `22`).

* `seriesBound`, `leafErr`: the bound of one series, and the bound of the leaf `i` from the
  numbers of the first stages and of the stored rows.
* `RowKernel.AngularNear`: the stored angular rows of the fields and of the profile against
  `familyLaurent` and `profileFamilyLaurent`: sums of absolute values and distances.
* `RowKernel.sum_abs_leafRow_sub_le_of_moved_two` (`i = 0, 1, 2, 24, 25`),
  `sum_abs_leafRow_sub_le_of_rounded_field` (`3 ≤ i ≤ 12`),
  `sum_abs_leafRow_sub_le_of_rounded_profile` (`13 ≤ i ≤ 22`),
  `sum_abs_leafRow_twentySix_sub_le`, `sum_abs_leafRow_twentyThree_sub`,
  `sum_abs_leafRow_sub_of_le` (`27 ≤ i`): the distance of the integers `leafRow x j i` over a
  grid from the exact leaf `i`, by kind, from the records `SeriesNear` of the series.
* `RowKernel.sum_abs_leafRow_div_sub_le`: at a node with node words, for a field of the scale
  `22`, from the records `ColsNear` of the 23 first stages on the grid `2^-m` and the record
  `AngularNear` on the grid `2^-b`, `m + b = 160`, `r₂ = 80`: for every `i` the integers
  `leafRow (K.base.vecRow a st) j i` over `2 ^ opLeafScale i` are within `leafErr … i` of
  `residualLeaves B A lam β i`, in the sum over the `opLeafLen L K i` slots.

## Relations

`RowKernel.leafRow`, `leafVec`, `leafFam`, `leafVec₂`, `leafFam₂`, `OperatorKernel.fieldSum`,
`profSum` (`LeafRows.lean`); `residualLeaves_eq_rowCombination_of_rounded`,
`residualLeaves_eq_rowCombination_of_profile`, `residualLeaves_eq_add_of_moved`,
`residualLeaves_twentySix_eq`, `profileStageReals`, `familyLaurent`,
`profileFamilyLaurent` (`VectorNear.lean`); `stageReals` (`StageNear.lean`); `SeriesNear`,
`sum_abs_round_div_sub_le_of_stored`, `sum_abs_cast_mul_div_sub_le_of_stored`,
`sum_abs_cast_mul_div_sub_add_le_of_stored` (`Exact/InverseResidual/OperatorLeafNear.lean`);
`ColsNear`, `SeriesNear.of_colsNear` (`OperatorVecSums.lean`); `vecErr`, `vecSize`
(`OperatorVecDefs.lean`); `OperatorKernel.vecRow_colsNear`, `vecRow_profColsNear`
(`OperatorVecSpec.lean`); `sum_abs_leaf_twentyThree_sub` (`OperatorLeafSums.lean`). The even
family has one statement a leaf (`sum_abs_leaf_zero_sub_le`, …, `OperatorLeafNear.lean`,
`OperatorLeafSums.lean`) and one record a leaf for its data (`November.OpLeafNear`,
`ExactCert/OperatorRows/`). The conclusion of `sum_abs_leafRow_div_sub_le` is the hypothesis
`hρ` of `RowExpr.sum_abs_cast_coeff_div_sub_le` (`Upstream/SymLean/Numerics/RowExprGrid.lean`)
at the leaves `residualLeaves`; the sizes of the leaves, its hypothesis `hS`, are in
`LeafSizes.lean`.

## What stays open

The records of the first stages and of the stored rows are hypotheses. No number is evaluated:
`leafErr` is a formula in the numbers of the stages and of the stored rows.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset

/-! ### The lengths and the grids of the leaves, by kind -/

/-- A leaf `i ≤ 12` or `24 ≤ i ≤ 26` has `4L + 1` slots. -/
theorem opLeafLen_of_field {L K i : ℕ} (h : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    opLeafLen L K i = 4 * L + 1 := by
  rcases h with h | ⟨h, h'⟩ <;> interval_cases i <;> rfl

/-- A leaf `13 ≤ i ≤ 22` has `4K + 1` slots. -/
theorem opLeafLen_of_profile {L K i : ℕ} (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    opLeafLen L K i = 4 * K + 1 := by
  interval_cases i <;> rfl

/-- A leaf `i ≤ 2` or `24 ≤ i ≤ 26`, a series moved up, has the grid `2^-222`. -/
theorem opLeafScale_of_moved {i : ℕ} (h : i ≤ 2 ∨ 24 ≤ i ∧ i ≤ 26) : opLeafScale i = 222 := by
  rcases h with h | ⟨h, h'⟩ <;> interval_cases i <;> rfl

/-- A leaf `3 ≤ i ≤ 22`, a rounded series, has the grid `2^-80`. -/
theorem opLeafScale_of_rounded {i : ℕ} (h3 : 3 ≤ i) (h22 : i ≤ 22) : opLeafScale i = 80 := by
  interval_cases i <;> rfl

/-! ### The row of `2 cos θ` -/

/-- **The integers `(1, 0, 1)` over the grid `1` are the row of `2 cos θ`**: the sum of the
absolute differences over any number of slots is `0`. -/
theorem sum_abs_cast_ite_div_sub_twoCosRow (n : ℕ) :
    ∑ k ∈ range n, |((if k = 0 ∨ k = 2 then 1 else 0 : ℤ) : ℝ) / 2 ^ 0 - twoCosRow k| = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  have e : ((if k = 0 ∨ k = 2 then 1 else 0 : ℤ) : ℝ) / 2 ^ 0 = twoCosRow k := by
    unfold twoCosRow
    by_cases hk : k = 0 ∨ k = 2
    · rw [ite_eq_left hk, ite_eq_left hk, Int.cast_one, pow_zero, div_one]
    · rw [ite_eq_right hk, ite_eq_right hk, Int.cast_zero, zero_div]
  rw [e, sub_self, abs_zero]

/-- The statement of the even family for its leaf `23`, `sum_abs_leaf_twentyThree_sub`, is
`sum_abs_cast_ite_div_sub_twoCosRow`: its exact leaf `23` is `twoCosRow` by definition. -/
example : type_of% @sum_abs_leaf_twentyThree_sub := by
  intros
  exact sum_abs_cast_ite_div_sub_twoCosRow _

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The bounds -/

/-- **The bound of the distance of one series**: `E A₁ + Hs (n η)`, for scalars at summed
distance `E` from exact scalars of summed size `Hs`, and stored rows on `n` slots with sums of
absolute values at most `A₁` over their grid, each entry within `η` of the exact row. -/
def seriesBound (E Hs : ℝ) (A₁ : ℤ) (n : ℕ) (η : ℝ) : ℝ := E * A₁ + Hs * (n * η)

/-- **The bound of the distance of the leaf `i`** from the exact leaf over its grid, in the
sum of absolute values, from the numbers `E s`, `Ξ s` of the first stages on the grid `2^-m`,
the numbers `A₁ f`, `η f` of the stored rows of the fields on `4L + 1` slots and `P₁ f`,
`ηP f` of the stored rows of the profile on `4K + 1` slots:

* `i = 0, 1, 2, 24, 25`: the bounds `seriesBound` of the two series;
* `3 ≤ i ≤ 12`: the bound of the series plus `(4L + 1) / 2 ^ 81`, the rounding;
* `13 ≤ i ≤ 22`: the bound of the series of the profile plus `(4K + 1) / 2 ^ 81`;
* `i = 26`: the bound of the series;
* `0` for `i = 23` and from the 27th on. -/
def leafErr (m L K : ℕ) (E Ξ : ℕ → ℝ) (A₁ : ℕ → ℤ) (η : ℕ → ℝ) (P₁ : ℕ → ℤ) (ηP : ℕ → ℝ)
    (i : ℕ) : ℝ :=
  if i ≤ 2 ∨ i = 24 ∨ i = 25 then
    seriesBound (vecErr m L E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (A₁ (leafFam i))
        (4 * L + 1) (η (leafFam i)) +
      seriesBound (vecErr m L E Ξ (leafVec₂ i)) (vecSize Ξ (leafVec₂ i)) (A₁ (leafFam₂ i))
        (4 * L + 1) (η (leafFam₂ i))
  else if i ≤ 12 then
    seriesBound (vecErr m L E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (A₁ (leafFam i))
        (4 * L + 1) (η (leafFam i)) + ((4 * L + 1 : ℕ) : ℝ) / 2 ^ (80 + 1)
  else if i ≤ 22 then
    seriesBound (vecErr m K E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (P₁ (leafFam i))
        (4 * K + 1) (ηP (leafFam i)) + ((4 * K + 1 : ℕ) : ℝ) / 2 ^ (80 + 1)
  else if i = 26 then
    seriesBound (vecErr m L E Ξ 14) (vecSize Ξ 14) (A₁ 6) (4 * L + 1) (η 6)
  else 0

section LeafErr

variable {m L K : ℕ} {E Ξ : ℕ → ℝ} {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} {i : ℕ}

/-- The bound of a leaf `0, 1, 2, 24, 25`: the bounds of its two series. -/
theorem leafErr_of_moved_two (h : i ≤ 2 ∨ i = 24 ∨ i = 25) :
    leafErr m L K E Ξ A₁ η P₁ ηP i =
      seriesBound (vecErr m L E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (A₁ (leafFam i))
          (4 * L + 1) (η (leafFam i)) +
        seriesBound (vecErr m L E Ξ (leafVec₂ i)) (vecSize Ξ (leafVec₂ i)) (A₁ (leafFam₂ i))
          (4 * L + 1) (η (leafFam₂ i)) := by
  unfold leafErr
  rw [ite_eq_left h]

/-- The bound of a leaf `3` to `12`: the bound of its series and the rounding. -/
theorem leafErr_of_rounded_field (h3 : 3 ≤ i) (h12 : i ≤ 12) :
    leafErr m L K E Ξ A₁ η P₁ ηP i =
      seriesBound (vecErr m L E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (A₁ (leafFam i))
        (4 * L + 1) (η (leafFam i)) + ((4 * L + 1 : ℕ) : ℝ) / 2 ^ (80 + 1) := by
  unfold leafErr
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega), ite_eq_left h12]

/-- The bound of a leaf `13` to `22`: the bound of its series of the profile and the
rounding. -/
theorem leafErr_of_rounded_profile (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    leafErr m L K E Ξ A₁ η P₁ ηP i =
      seriesBound (vecErr m K E Ξ (leafVec i)) (vecSize Ξ (leafVec i)) (P₁ (leafFam i))
        (4 * K + 1) (ηP (leafFam i)) + ((4 * K + 1 : ℕ) : ℝ) / 2 ^ (80 + 1) := by
  unfold leafErr
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega),
    ite_eq_right (show ¬i ≤ 12 by omega), ite_eq_left h22]

/-- The bound of the leaf `23` is `0`. -/
theorem leafErr_twentyThree : leafErr m L K E Ξ A₁ η P₁ ηP 23 = 0 := by
  unfold leafErr
  rw [ite_eq_right (show ¬((23 : ℕ) ≤ 2 ∨ (23 : ℕ) = 24 ∨ (23 : ℕ) = 25) by omega),
    ite_eq_right (show ¬(23 : ℕ) ≤ 12 by omega), ite_eq_right (show ¬(23 : ℕ) ≤ 22 by omega),
    ite_eq_right (show ¬(23 : ℕ) = 26 by omega)]

/-- The bound of the leaf `26`: the bound of its series. -/
theorem leafErr_twentySix :
    leafErr m L K E Ξ A₁ η P₁ ηP 26 =
      seriesBound (vecErr m L E Ξ 14) (vecSize Ξ 14) (A₁ 6) (4 * L + 1) (η 6) := by
  unfold leafErr
  rw [ite_eq_right (show ¬((26 : ℕ) ≤ 2 ∨ (26 : ℕ) = 24 ∨ (26 : ℕ) = 25) by omega),
    ite_eq_right (show ¬(26 : ℕ) ≤ 12 by omega), ite_eq_right (show ¬(26 : ℕ) ≤ 22 by omega),
    ite_eq_left (rfl : (26 : ℕ) = 26)]

/-- The bound of a leaf index from `27` on is `0`. -/
theorem leafErr_of_le (h : 27 ≤ i) : leafErr m L K E Ξ A₁ η P₁ ηP i = 0 := by
  unfold leafErr
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega),
    ite_eq_right (show ¬i ≤ 12 by omega), ite_eq_right (show ¬i ≤ 22 by omega),
    ite_eq_right (show ¬i = 26 by omega)]

end LeafErr

namespace RowKernel

variable (K : RowKernel)

/-- **The stored angular rows of a program against the exact rows of the odd layout.** For
the families `f < 13` of the fields, on `4L + 1` slots: the integers of every stored row have
absolute values that add up to at most `A₁ f 2 ^ b`, and every entry over `2 ^ b` is within
`η f` of the entry of the exact row `familyLaurent L f`. For the families `f < 7` of the
profile, on `4K + 1` slots: the same with `P₁ f`, `ηP f` and `profileFamilyLaurent K f`. These
are the hypotheses on the stored rows of the records `SeriesNear` of all series of the
program; nothing here depends on a node or on a field. -/
structure AngularNear (L Kp b : ℕ) (A₁ : ℕ → ℤ) (η : ℕ → ℝ) (P₁ : ℕ → ℤ) (ηP : ℕ → ℝ) :
    Prop where
  /-- The integers of a stored row of the fields add up to at most `A₁ f 2 ^ b`. -/
  rows : ∀ f < 13, ∀ l : Fin L,
    ∑ k ∈ range (4 * L + 1), |signedSlot K.base.W₂ k (K.base.lam f l)| ≤ A₁ f * 2 ^ b
  /-- The bounds `A₁ f` are not negative. -/
  rows_nonneg : ∀ f < 13, 0 ≤ A₁ f
  /-- An entry of a stored row of the fields is within `η f` of the exact row. -/
  near : ∀ f < 13, ∀ l : Fin L, ∀ k < 4 * L + 1,
    |(signedSlot K.base.W₂ k (K.base.lam f l) : ℝ) / 2 ^ b - familyLaurent L f l k| ≤ η f
  /-- The distances `η f` are not negative. -/
  near_nonneg : ∀ f < 13, 0 ≤ η f
  /-- The integers of a stored row of the profile add up to at most `P₁ f 2 ^ b`. -/
  prows : ∀ f < 7, ∀ l : Fin Kp,
    ∑ k ∈ range (4 * Kp + 1), |signedSlot K.base.W₂ k (K.base.plam f l)| ≤ P₁ f * 2 ^ b
  /-- The bounds `P₁ f` are not negative. -/
  prows_nonneg : ∀ f < 7, 0 ≤ P₁ f
  /-- An entry of a stored row of the profile is within `ηP f` of the exact row. -/
  pnear : ∀ f < 7, ∀ l : Fin Kp, ∀ k < 4 * Kp + 1,
    |(signedSlot K.base.W₂ k (K.base.plam f l) : ℝ) / 2 ^ b -
      profileFamilyLaurent Kp f l k| ≤ ηP f
  /-- The distances `ηP f` are not negative. -/
  pnear_nonneg : ∀ f < 7, 0 ≤ ηP f

variable {M L N Kp : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ}

/-! ### The distance of a leaf, by kind -/

/-- **A leaf of two series moved up** (`i = 0, 1, 2, 24, 25`). For a field of the scale `22`
and a record with `L` columns: let the two series of the leaf have the records `SeriesNear`
of their integer scalars `x (leafVec i)`, `x (leafVec₂ i)` on the columns of the field `j` and
of their stored rows, against the exact vectors and the exact rows of their families. Then the
integers `leafRow x j i` over the grid `2 ^ g`, `g = m + b + 62`, are within the sum of the
two bounds `seriesBound` of the exact leaf `i`, in the sum over the `n` slots. -/
theorem sum_abs_leafRow_sub_le_of_moved_two (hL : K.base.L = L) (hB : B.scale = 22)
    {m b g n : ℕ} (hg : m + b + 62 = g) {x : ℕ → ℕ → ℤ} {j i : ℕ}
    (hi : i ≤ 2 ∨ i = 24 ∨ i = 25) {E₁ E₂ Hs₁ Hs₂ η₁ η₂ : ℝ} {A₁ A₂ : ℤ}
    (h₁ : SeriesNear m b n (fun l ↦ x (leafVec i) (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam i) l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) (leafVec i))
      (familyLaurent L (leafFam i)) E₁ Hs₁ A₁ η₁)
    (h₂ : SeriesNear m b n (fun l ↦ x (leafVec₂ i) (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam₂ i) l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) (leafVec₂ i))
      (familyLaurent L (leafFam₂ i)) E₂ Hs₂ A₂ η₂) :
    ∑ k ∈ range n, |(K.leafRow x j i k : ℝ) / 2 ^ g - residualLeaves B A lam β i k| ≤
      seriesBound E₁ Hs₁ A₁ n η₁ + seriesBound E₂ Hs₂ A₂ n η₂ := by
  subst hL hg
  rw [K.leafRow_of_moved_two x j hi, residualLeaves_eq_add_of_moved B A hB lam β hi]
  simp only [OperatorKernel.fieldSum]
  exact sum_abs_cast_mul_div_sub_add_le_of_stored
    (s₁ := fun l ↦ x (leafVec i) (K.base.L * j + l))
    (Λ₁ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam i) l))
    (s₂ := fun l ↦ x (leafVec₂ i) (K.base.L * j + l))
    (Λ₂ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam₂ i) l)) 62
    h₁.scal h₁.size h₁.rows h₁.rows_nonneg h₁.near h₁.near_nonneg
    h₂.scal h₂.size h₂.rows h₂.rows_nonneg h₂.near h₂.near_nonneg

/-- **A rounded leaf of a field** (`3 ≤ i ≤ 12`). For a record with `L` columns and
`1 ≤ r₂`: let the series of the leaf have the record `SeriesNear` of its integer scalars
`x (leafVec i)` on the columns of the field `j` and of its stored rows, against the exact
vector and the exact rows of its family. Then the integers `leafRow x j i` over the grid
`2 ^ p`, `m + b = r₂ + p`, are within `seriesBound + n / 2 ^ (p + 1)` of the exact leaf `i`, in
the sum over the `n` slots. -/
theorem sum_abs_leafRow_sub_le_of_rounded_field (hL : K.base.L = L) {m b p n : ℕ}
    (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {x : ℕ → ℕ → ℤ} {j i : ℕ}
    (h3 : 3 ≤ i) (h12 : i ≤ 12) {E Hs η : ℝ} {A₁ : ℤ}
    (h : SeriesNear m b n (fun l ↦ x (leafVec i) (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam i) l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) (leafVec i))
      (familyLaurent L (leafFam i)) E Hs A₁ η) :
    ∑ k ∈ range n, |(K.leafRow x j i k : ℝ) / 2 ^ p - residualLeaves B A lam β i k| ≤
      seriesBound E Hs A₁ n η + n / 2 ^ (p + 1) := by
  subst hL
  rw [K.leafRow_of_rounded_field x j h3 h12,
    residualLeaves_eq_rowCombination_of_rounded B A lam β h3 h12]
  simp only [OperatorKernel.fieldSum]
  exact sum_abs_round_div_sub_le_of_stored
    (s := fun l ↦ x (leafVec i) (K.base.L * j + l))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (leafFam i) l)) hr hp
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **A rounded leaf of the profile** (`13 ≤ i ≤ 22`). For a record with `Kp` columns of the
profile and `1 ≤ r₂`: let the series of the leaf have the record `SeriesNear` of its integer
scalars `x (leafVec i)` and of its stored rows, against the exact vector of the profile and
the exact rows of its family. Then the integers `leafRow x j i` over the grid `2 ^ p`,
`m + b = r₂ + p`, are within `seriesBound + n / 2 ^ (p + 1)` of the exact leaf `i`, in the sum
over the `n` slots. -/
theorem sum_abs_leafRow_sub_le_of_rounded_profile (hK : K.base.K = Kp) {m b p n : ℕ}
    (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {x : ℕ → ℕ → ℤ} (j : ℕ) {i : ℕ}
    (h13 : 13 ≤ i) (h22 : i ≤ 22) {E Hs η : ℝ} {A₁ : ℤ}
    (h : SeriesNear m b n (x (leafVec i))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.plam (leafFam i) l))
      (profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) (leafVec i))
      (profileFamilyLaurent Kp (leafFam i)) E Hs A₁ η) :
    ∑ k ∈ range n, |(K.leafRow x j i k : ℝ) / 2 ^ p - residualLeaves B A lam β i k| ≤
      seriesBound E Hs A₁ n η + n / 2 ^ (p + 1) := by
  subst hK
  rw [K.leafRow_of_rounded_profile x j h13 h22,
    residualLeaves_eq_rowCombination_of_profile B A lam β h13 h22]
  simp only [OperatorKernel.profSum]
  exact sum_abs_round_div_sub_le_of_stored (s := x (leafVec i))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.plam (leafFam i) l)) hr hp
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **The leaf `26`, one series moved up.** For a field of the scale `22` and a record with
`L` columns: let the series of the vector `14` on the family `6` have the record `SeriesNear`.
Then the integers `leafRow x j 26` over the grid `2 ^ g`, `g = m + b + 62`, are within
`seriesBound` of the exact leaf `26`, in the sum over the `n` slots. -/
theorem sum_abs_leafRow_twentySix_sub_le (hL : K.base.L = L) (hB : B.scale = 22)
    {m b g n : ℕ} (hg : m + b + 62 = g) {x : ℕ → ℕ → ℤ} {j : ℕ} {E Hs η : ℝ} {A₁ : ℤ}
    (h : SeriesNear m b n (fun l ↦ x 14 (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam 6 l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) 14)
      (familyLaurent L 6) E Hs A₁ η) :
    ∑ k ∈ range n, |(K.leafRow x j 26 k : ℝ) / 2 ^ g - residualLeaves B A lam β 26 k| ≤
      seriesBound E Hs A₁ n η := by
  subst hL hg
  rw [K.leafRow_twentySix x j, residualLeaves_twentySix_eq B A hB lam β]
  simp only [OperatorKernel.fieldSum]
  exact sum_abs_cast_mul_div_sub_le_of_stored (s := fun l ↦ x 14 (K.base.L * j + l))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam 6 l)) 62
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **The leaf `23` is exact**: the integers `leafRow x j 23` over the grid `1` are the
entries of the exact leaf `23`, the row of `2 cos θ`. -/
theorem sum_abs_leafRow_twentyThree_sub (x : ℕ → ℕ → ℤ) (j n : ℕ) :
    ∑ k ∈ range n, |(K.leafRow x j 23 k : ℝ) / 2 ^ 0 - residualLeaves B A lam β 23 k| = 0 := by
  rw [K.leafRow_twentyThree x j, residualLeaves_twentyThree B A lam β]
  exact sum_abs_cast_ite_div_sub_twoCosRow n

/-- **The leaves from the 27th on are zero on both sides**: the integers `leafRow x j i` and
the exact leaf `i` vanish for `i ≥ 27`, over every grid. -/
theorem sum_abs_leafRow_sub_of_le (x : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : 27 ≤ i) (n g : ℕ) :
    ∑ k ∈ range n, |(K.leafRow x j i k : ℝ) / 2 ^ g - residualLeaves B A lam β i k| = 0 := by
  rw [K.leafRow_of_le x j h, residualLeaves_of_le B A lam β h]
  simp only [Int.cast_zero, zero_div, Pi.zero_apply, sub_zero, abs_zero, sum_const_zero]

/-! ### Every leaf, from the first stages and the stored rows -/

/-- **The 27 leaves of a field at a node are near the exact leaves.** At a node with node
words, for a field `B` of the scale `22` and a record with `L` columns of the fields and `Kp`
of the profile, with `r₂ = 80`: let the first stages `s < 17` of the field `j` have the
records `ColsNear` on the grid `2^-m` against `stageReals B lam β s`, with the numbers `E s`,
`Ξ s`, the first stages `17 ≤ s < 23` of the profile the records against
`profileStageReals A β s`, and the stored angular rows the record `AngularNear` on the grid
`2^-b`, with `m + b = 160`. Then for every `i` the integers
`leafRow (K.base.vecRow a st) j i`, over the grid `2 ^ opLeafScale i` of the leaf, are within
`leafErr m L Kp E Ξ A₁ η P₁ ηP i` of the exact leaf `residualLeaves B A lam β i`, in the sum
over the `opLeafLen L Kp i` slots. The vectors carry the numbers `vecErr`, `vecSize` of the
rules of the even program; each leaf is the statement of its kind. -/
theorem sum_abs_leafRow_div_sub_le {a j : ℕ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hL : K.base.L = L) (hK : K.base.K = Kp) (hB : B.scale = 22) {m b : ℕ}
    (hmb : m + b = 160) (hr₂ : K.base.r₂ = 80) {st : ℕ → ℕ → ℤ} {E Ξ : ℕ → ℝ}
    (hst : ∀ s < 17, ColsNear m (fun l : Fin L ↦ st s (K.base.L * j + l))
      (stageReals B lam β s) (E s) (Ξ s))
    (hpr : ∀ s, 17 ≤ s → s < 23 → ColsNear m (fun l : Fin Kp ↦ st s l)
      (profileStageReals A β s) (E s) (Ξ s))
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear L Kp b A₁ η P₁ ηP) (i : ℕ) :
    ∑ q ∈ range (opLeafLen L Kp i),
        |(K.leafRow (K.base.vecRow a st) j i q : ℝ) / 2 ^ opLeafScale i -
          residualLeaves B A lam β i q| ≤
      leafErr m L Kp E Ξ A₁ η P₁ ηP i := by
  -- the vectors of the field and of the profile
  have hcF : ∀ v < 17, ColsNear m (fun l : Fin L ↦ K.base.vecRow a st v (K.base.L * j + l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) v)
      (vecErr m L E Ξ v) (vecSize Ξ v) := fun v hv ↦
    K.base.vecRow_colsNear hw hB (idx := fun l : Fin L ↦ K.base.L * j + l)
      (X := stageReals B lam β) hst hv
  have hcP : ∀ v, 17 ≤ v → v < 23 → ColsNear m (fun l : Fin Kp ↦ K.base.vecRow a st v l)
      (profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) v)
      (vecErr m Kp E Ξ v) (vecSize Ξ v) := fun v h17 hv ↦
    K.base.vecRow_profColsNear hw (idx := fun l : Fin Kp ↦ (l : ℕ))
      (X := profileStageReals A β) hpr h17 hv
  -- the series of the field and of the profile
  have hsF : ∀ v < 17, ∀ f < 13, SeriesNear m b (4 * L + 1)
      (fun l ↦ K.base.vecRow a st v (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam f l))
      (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) v)
      (familyLaurent L f) (vecErr m L E Ξ v) (vecSize Ξ v) (A₁ f) (η f) :=
    fun v hv f hf ↦ SeriesNear.of_colsNear
      (s := fun l ↦ K.base.vecRow a st v (K.base.L * j + l))
      (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam f l)) (hcF v hv) (hN.rows f hf)
      (hN.rows_nonneg f hf) (hN.near f hf) (hN.near_nonneg f hf)
  have hsP : ∀ v, 17 ≤ v → v < 23 → ∀ f < 7, SeriesNear m b (4 * Kp + 1)
      (K.base.vecRow a st v) (fun l k ↦ signedSlot K.base.W₂ k (K.base.plam f l))
      (profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) v)
      (profileFamilyLaurent Kp f) (vecErr m Kp E Ξ v) (vecSize Ξ v) (P₁ f) (ηP f) :=
    fun v h17 hv f hf ↦ SeriesNear.of_colsNear (s := K.base.vecRow a st v)
      (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.plam f l)) (hcP v h17 hv)
      (hN.prows f hf) (hN.prows_nonneg f hf) (hN.pnear f hf) (hN.pnear_nonneg f hf)
  by_cases h27 : 27 ≤ i
  · -- past the 27th: zero on both sides
    rw [leafErr_of_le h27]
    exact le_of_eq (K.sum_abs_leafRow_sub_of_le B A (K.base.vecRow a st) j h27 _ _)
  by_cases hA : i ≤ 2 ∨ i = 24 ∨ i = 25
  · -- two series, moved up
    obtain ⟨hv₁, hf₁, hv₂, hf₂⟩ := leafVec_lt_of_moved hA
    rw [opLeafLen_of_field (i := i) (by omega), opLeafScale_of_moved (i := i) (by omega),
      leafErr_of_moved_two hA]
    exact K.sum_abs_leafRow_sub_le_of_moved_two B A hL hB (by omega) hA (hsF _ hv₁ _ hf₁)
      (hsF _ hv₂ _ hf₂)
  by_cases h12 : i ≤ 12
  · -- one series of a field, rounded
    have h3 : 3 ≤ i := by omega
    obtain ⟨hv, hf⟩ := leafVec_lt_of_rounded h3 h12
    rw [opLeafLen_of_field (i := i) (Or.inl h12), opLeafScale_of_rounded h3 (by omega),
      leafErr_of_rounded_field h3 h12]
    exact K.sum_abs_leafRow_sub_le_of_rounded_field B A hL (by omega) (by omega) h3 h12
      (hsF _ hv _ hf)
  by_cases h22 : i ≤ 22
  · -- one series of the profile, rounded
    have h13 : 13 ≤ i := by omega
    obtain ⟨h17, hv, hf⟩ := leafVec_of_profile h13 h22
    rw [opLeafLen_of_profile h13 h22, opLeafScale_of_rounded (by omega) h22,
      leafErr_of_rounded_profile h13 h22]
    exact K.sum_abs_leafRow_sub_le_of_rounded_profile B A hK (by omega) (by omega) j h13 h22
      (hsP _ h17 hv _ hf)
  by_cases h23 : i = 23
  · -- the row of `2 cos θ`
    subst h23
    rw [leafErr_twentyThree, show opLeafScale 23 = 0 from rfl]
    exact le_of_eq (K.sum_abs_leafRow_twentyThree_sub B A (K.base.vecRow a st) j _)
  -- one series of a field, moved up
  have h26 : i = 26 := by omega
  subst h26
  rw [opLeafLen_of_field (i := 26) (Or.inr ⟨by norm_num, le_rfl⟩),
    opLeafScale_of_moved (i := 26) (Or.inr ⟨by norm_num, le_rfl⟩), leafErr_twentySix]
  exact K.sum_abs_leafRow_twentySix_sub_le B A hL hB (by omega)
    (hsF 14 (by norm_num) 6 (by norm_num))

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
