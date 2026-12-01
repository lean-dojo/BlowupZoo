/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSpec
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The 27 leaves of the row program of the residual of stored odd fields, as packed rows

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of the stored odd fields of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) holds, for a field at a node, 27 integers:
the leaves of its three row expressions. The statements about the distance of a leaf from the
exact leaf are about integer entries. Which integers are the entries of the 27 leaves, in terms
of the entries of the 23 vectors of scalars and of the stored angular rows, and under which
sizes is every leaf the packed row of these integers?

## The idea

Every leaf but one is a series: a sum over the angular columns `l` of the entry of a vector of
scalars at the column times the stored row of the column in a family of angular rows. Before
any rounding the entry at the slot `k` is the integer `∑_l x (L j + l) Λ_{l k}` for a field
`j` (`fieldSum`) and `∑_l x l Λ_{l k}` for the profile (`profSum`). There are five kinds of
leaves, and the kind is read from the program by `rfl`:

* the leaves `0, 1, 2, 24, 25`: the sum of two series of a field, moved up by `62` bits;
* the leaves `3` to `12`: one series of a field, rounded by `r₂` bits;
* the leaves `13` to `22`: one series of the profile, rounded by `r₂` bits;
* the leaf `23`: the row `(1, 0, 1)` of `2 cos θ`;
* the leaf `26`: one series of a field, moved up by `62` bits.

Two tables say which vector and which family a leaf reads (`leafVec`, `leafFam`, and
`leafVec₂`, `leafFam₂` for the second series), so each kind is stated once. The even program
has a statement for each kind at any packed vector of scalars
(`OperatorKernel.leafF_series_add_zPack`, `leafU_seriesOf_zPack`, `leafU_pseries_zPack`,
`leafF_seriesOf_zPack`); the leaves of the odd program are cases of them. What these
statements ask of the record and of the stored rows does not depend on the node or on the
field, and is collected in one record (`OperatorKernel.LeafSlots`). The statements are for any
list of scalars, so they hold for the scalars of a node and for the scalars that compiled code
forms from prefix rows.

## Main results

Definitions (scope: all records).

* `OperatorKernel.fieldSum`, `profSum`: the entries of a series of a field and of the profile
  before rounding.
* `OperatorKernel.LeafSlots`: the sizes that the leaves ask of a record and of its stored
  angular rows, with the bounds `2 ^ gS`, `2 ^ gP` of the entries of the vectors and `2 ^ gΛ`,
  `2 ^ gΛP` of the entries of the stored rows.
* `leafVec`, `leafFam`, `leafVec₂`, `leafFam₂`: the vector and the family of the series of each
  leaf of the odd program.
* `RowKernel.leafRow`: the integer entries of the leaf `i` of the field `j` from the entries of
  the 23 vectors.

Statements (scope: all records with 13 families of the fields and 7 of the profile, all lists
of scalars, all fields `j < F`, all leaves).

* `OperatorKernel.opLeafLen_eq_nA`, `opLeafLen_eq_nP`: the lengths of the leaves.
* `leafVec_lt_of_moved`, `leafVec_lt_of_rounded`, `leafVec_of_profile`: the tables stay in the
  ranges of the vectors and of the families.
* `RowKernel.leafList_getD_eq_leafF_series_add`, `leafList_getD_eq_leafU_series`,
  `leafList_getD_eq_leafU_pseries`, `leafList_getD_twentyThree`, `leafList_getD_twentySix`,
  `leafList_getD_eq_zero`: the leaves as the program forms them, by kind.
* `RowKernel.leafRow_of_moved_two`, `leafRow_of_rounded_field`, `leafRow_of_rounded_profile`,
  `leafRow_twentyThree`, `leafRow_twentySix`, `leafRow_of_le`: the integer entries by kind.
* `RowKernel.leafList_getD_eq_zPack`: every leaf made from a list `s` of scalars is the packed
  row of `leafRow x j i` on `opLeafLen L K i` slots, when the vectors of `s` are the packed
  rows of `x v` and fit. `RowKernel.leaf_eq_zPack`: the case of the scalars of a node.

## Relations

`RowKernel.leafList`, `leaf`, `scalars` (`RowPrograms.lean`); `OperatorKernel.leafList`,
`profLeaves`, `series`, `pseries`, `leafU`, `leafF`
(`Exact/InverseResidual/OperatorRowPrograms.lean`);
`OperatorKernel.leafF_series_add_zPack`, `leafU_seriesOf_zPack`, `leafU_pseries_zPack`,
`leafF_seriesOf_zPack` (`OperatorLeafSpec.lean`), `OperatorKernel.leaf_twentyThree`
(`OperatorRowSpec.lean`), `opLeafLen` (`OperatorExprs.lean`); SymLean's `zPack`, `ZFits`,
`signedSlot`, `zPack_zero`. The vectors as packed rows are
`OperatorKernel.scalarsOf_getD_eq_zPack_of_lt`, `_of_le` (`VectorRows.lean`). The record
`November.opLeafRow` of the even family (`ExactCert/OperatorRows/NodeDefs.lean`) lists the same
kinds of entries for one record. The distances of these integers from the exact leaves are in
`LeafNear.lean`; the rows of the expressions at leaves that are packed rows are
`RowExpr.pack_eq_zPack` (`Upstream/SymLean/Numerics/RowExpr.lean`).

## What stays open

The vectors as packed rows, the bounds of their entries and the record `LeafSlots` are
hypotheses: for a record they come from the first stages, from the guards of
`RowKernel.rowCheck` and from kernel checks of the stored rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

namespace OperatorKernel

variable (K : OperatorKernel)

/-- **The entries of a series of a field before rounding.** For a vector `x` over the columns
of all fields, the family `f` of stored angular rows and the field `j`: at the slot `k` the sum
over the `L` columns of the entry `x (L j + l)` times the entry `k` of the stored row of the
column `l`. -/
def fieldSum (x : ℕ → ℤ) (f j k : ℕ) : ℤ :=
  ∑ l ∈ range K.L, x (K.L * j + l) * signedSlot K.W₂ k (K.lam f l)

/-- **The entries of a series of the profile before rounding.** For a vector `x` over the
columns of the profile and the family `f` of its stored angular rows: at the slot `k` the sum
over the `K` columns of the entry `x l` times the entry `k` of the stored row of the column
`l`. -/
def profSum (x : ℕ → ℤ) (f k : ℕ) : ℤ :=
  ∑ l ∈ range K.K, x l * signedSlot K.W₂ k (K.plam f l)

/-- **The sizes that the leaves ask of a record and of its stored angular rows.** With bounds
`2 ^ gS`, `2 ^ gP` of the entries of the vectors of the fields and of the profile and
`2 ^ gΛ`, `2 ^ gΛP` of the entries of their stored rows: the slots are not empty, a series can be
rounded and spread, the stored rows have no bit past their slots, their entries are within the
bounds, and the sums of products fit the slots of the series. Nothing here depends on a node
or on a field. -/
structure LeafSlots (gS gP gΛ gΛP : ℕ) : Prop where
  /-- The slots of the vectors of the fields are not empty. -/
  w_pos : 0 < K.w
  /-- The slots of the vectors of the profile are not empty. -/
  v_pos : 0 < K.v
  /-- A series can be rounded in place. -/
  round : K.r₂ + 1 ≤ K.W₂
  /-- The slots of the rows are at least as wide as the slots of a series. -/
  wide : K.W₂ ≤ K.W
  /-- The spreading steps cover a series of a field. -/
  spreadA : K.nA ≤ 2 ^ K.lg
  /-- The spreading steps cover a series of the profile. -/
  spreadP : K.nP ≤ 2 ^ K.lg
  /-- The stored rows of the fields have no bit past their slots. -/
  rows : ∀ f < 13, ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA)
  /-- The stored rows of the profile have no bit past their slots. -/
  prows : ∀ f < 7, ∀ l < K.K, K.plam f l < 2 ^ (K.W₂ * K.nP)
  /-- The entries of the stored rows of the fields are at most `2 ^ gΛ`. -/
  entries : ∀ f < 13, ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f l)| ≤ 2 ^ gΛ
  /-- The entries of the stored rows of the profile are at most `2 ^ gΛP`. -/
  pentries : ∀ f < 7, ∀ l < K.K, ∀ k < K.nP, |signedSlot K.W₂ k (K.plam f l)| ≤ 2 ^ gΛP
  /-- A sum of products of a field fits a biased slot of a series. -/
  fit : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂
  /-- A sum of products of the profile fits a biased slot of a series. -/
  pfit : 2 * K.K * 2 ^ gP * 2 ^ gΛP < 2 ^ K.W₂
  /-- Two series of a field and the rounding offset fit a signed slot of a series. -/
  size : (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) + (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) + 2 ^ (K.r₂ - 1) <
    2 ^ (K.W₂ - 1)
  /-- A series of the profile and the rounding offset fit a signed slot of a series. -/
  psize : (K.K : ℤ) * (2 ^ gP * 2 ^ gΛP) + 2 ^ (K.r₂ - 1) < 2 ^ (K.W₂ - 1)

/-- A leaf `i ≤ 12` or `24 ≤ i ≤ 26` has the slots of a series of a field. -/
theorem opLeafLen_eq_nA {i : ℕ} (h : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    opLeafLen K.L K.K i = K.nA := by
  rcases h with h | ⟨h, h'⟩ <;> interval_cases i <;> rfl

/-- A leaf `13 ≤ i ≤ 22` has the slots of a series of the profile. -/
theorem opLeafLen_eq_nP {i : ℕ} (h13 : 13 ≤ i) (h22 : i ≤ 22) : opLeafLen K.L K.K i = K.nP := by
  interval_cases i <;> rfl

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### Which vector and which family a leaf reads -/

/-- The vector of scalars that the first series of the leaf `i` of the odd program reads: `6`,
`8`, `10` for the field-only leaves `0, 1, 2`; `0, 1, 2`, `3, 4, 5`, `0, 1, 2, 2` for the
leaves `3` to `12`; `17, 18, 19`, `20, 21, 22`, `17, 18, 19, 19` for the leaves `13` to `22` of
the profile; `12, 13, 14` for the leaves `24, 25, 26`. The leaf `23` has no series; it is
listed with `0`, as every index from `27` on. -/
def leafVec (i : ℕ) : ℕ :=
  List.getD [6, 8, 10, 0, 1, 2, 3, 4, 5, 0, 1, 2, 2, 17, 18, 19, 20, 21, 22, 17, 18, 19, 19, 0,
    12, 13, 14] i 0

/-- The family of stored angular rows that the first series of the leaf `i` of the odd program
reads: `0, 3, 6` for the leaves `0, 1, 2`; `0, 3, 6`, `0, 3, 6`, `1, 4, 7, 8` for the leaves
`3` to `12`; the families `0, 2, 4`, `0, 2, 4`, `1, 3, 5, 6` of the profile for the leaves `13`
to `22`; `0, 3, 6` for the leaves `24, 25, 26`. The leaf `23` has no series; it is listed with
`0`, as every index from `27` on. -/
def leafFam (i : ℕ) : ℕ :=
  List.getD [0, 3, 6, 0, 3, 6, 0, 3, 6, 1, 4, 7, 8, 0, 2, 4, 0, 2, 4, 1, 3, 5, 6, 0,
    0, 3, 6] i 0

/-- The vector of scalars that the second series of the leaf `i` reads: `7, 9, 11` for the
field-only leaves `0, 1, 2` and `15, 16` for the leaves `24, 25`. The other leaves have no
second series; they are listed with `0`. -/
def leafVec₂ : ℕ → ℕ
  | 0 => 7
  | 1 => 9
  | 2 => 11
  | 24 => 15
  | 25 => 16
  | _ => 0

/-- The family of stored angular rows that the second series of the leaf `i` reads: `2, 5, 9`
for the field-only leaves `0, 1, 2` and `10, 12` for the leaves `24, 25`. The other leaves
have no second series; they are listed with `0`. -/
def leafFam₂ : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 9
  | 24 => 10
  | 25 => 12
  | _ => 0

/-- The two series of a leaf `0, 1, 2, 24, 25` read vectors of the fields and families of the
fields. -/
theorem leafVec_lt_of_moved {i : ℕ} (h : i ≤ 2 ∨ i = 24 ∨ i = 25) :
    leafVec i < 17 ∧ leafFam i < 13 ∧ leafVec₂ i < 17 ∧ leafFam₂ i < 13 := by
  rcases h with h | rfl | rfl
  · interval_cases i <;> decide
  · decide
  · decide

/-- The series of a leaf `3` to `12` reads a vector of the fields and a family of the
fields. -/
theorem leafVec_lt_of_rounded {i : ℕ} (h3 : 3 ≤ i) (h12 : i ≤ 12) :
    leafVec i < 17 ∧ leafFam i < 13 := by
  interval_cases i <;> decide

/-- The series of a leaf `13` to `22` reads a vector of the profile and a family of the
profile. -/
theorem leafVec_of_profile {i : ℕ} (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    17 ≤ leafVec i ∧ leafVec i < 23 ∧ leafFam i < 7 := by
  interval_cases i <;> decide

namespace RowKernel

variable (K : RowKernel)

/-! ### The leaves as the program forms them -/

/-- **The leaves `0, 1, 2, 24, 25`, as the program forms them**: the series of the vector
`leafVec i` on the family `leafFam i` plus the series of the vector `leafVec₂ i` on the family
`leafFam₂ i`, moved up, for every list `s` of scalars. -/
theorem leafList_getD_eq_leafF_series_add (j : ℕ) (s : List ℤ) {i : ℕ}
    (h : i ≤ 2 ∨ i = 24 ∨ i = 25) :
    (K.leafList j s (K.base.profLeaves s)).getD i 0 =
      K.base.leafF K.base.nA (Int.add (K.base.series (leafFam i) (s.getD (leafVec i) 0) j)
        (K.base.series (leafFam₂ i) (s.getD (leafVec₂ i) 0) j)) := by
  rcases h with h | rfl | rfl
  · interval_cases i <;> rfl
  · rfl
  · rfl

/-- **The leaves `3` to `12`, as the program forms them**: the series of the vector `leafVec i`
of a field on the family `leafFam i`, rounded, for every list `s` of scalars. -/
theorem leafList_getD_eq_leafU_series (j : ℕ) (s : List ℤ) {i : ℕ} (h3 : 3 ≤ i)
    (h12 : i ≤ 12) :
    (K.leafList j s (K.base.profLeaves s)).getD i 0 =
      K.base.leafU K.base.nA (K.base.series (leafFam i) (s.getD (leafVec i) 0) j) := by
  interval_cases i <;> rfl

/-- **The leaves `13` to `22`, as the program forms them**: the series of the vector
`leafVec i` of the profile on the family `leafFam i` of the profile, rounded, for every list
`s` of scalars. They do not depend on the field. -/
theorem leafList_getD_eq_leafU_pseries (j : ℕ) (s : List ℤ) {i : ℕ} (h13 : 13 ≤ i)
    (h22 : i ≤ 22) :
    (K.leafList j s (K.base.profLeaves s)).getD i 0 =
      K.base.leafU K.base.nP (K.base.pseries (leafFam i) (s.getD (leafVec i) 0)) := by
  interval_cases i <;> rfl

/-- **The leaf `23` is the row `(1, 0, 1)`** of `2 cos θ`, for every list `s` of scalars. It
is the leaf `23` of the even program. -/
theorem leafList_getD_twentyThree (j : ℕ) (s : List ℤ) :
    (K.leafList j s (K.base.profLeaves s)).getD 23 0 =
      zPack K.base.W 3 fun i ↦ if i = 0 ∨ i = 2 then 1 else 0 := by
  have h : (K.leafList j s (K.base.profLeaves s)).getD 23 0 =
      ((1 + 2 ^ (2 * K.base.W) : ℕ) : ℤ) := rfl
  have h' : K.base.leaf 0 j 23 = ((1 + 2 ^ (2 * K.base.W) : ℕ) : ℤ) := rfl
  exact h.trans (h'.symm.trans (K.base.leaf_twentyThree 0 j))

/-- **The leaf `26`, as the program forms it**: the series of the vector `14` on the family
`6`, moved up, for every list `s` of scalars. -/
theorem leafList_getD_twentySix (j : ℕ) (s : List ℤ) :
    (K.leafList j s (K.base.profLeaves s)).getD 26 0 =
      K.base.leafF K.base.nA (K.base.series 6 (s.getD 14 0) j) := rfl

/-- **The leaves past the 27th are zero**, the default of the list of the 27 leaves, for every
list `s` of scalars. -/
theorem leafList_getD_eq_zero (j : ℕ) (s : List ℤ) {i : ℕ} (h : 27 ≤ i) :
    (K.leafList j s (K.base.profLeaves s)).getD i 0 = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-! ### The integer entries of the leaves -/

/-- **The integer entries of the leaf `i` of the field `j`**, from the entries `x v` of the 23
vectors of scalars, in the order of `RowKernel.leafList`:

* `i = 0, 1, 2, 24, 25`: `2 ^ 62` times the sum of the series of the vector `leafVec i` on the
  family `leafFam i` and of the vector `leafVec₂ i` on the family `leafFam₂ i`;
* `3 ≤ i ≤ 12`: the series of the vector `leafVec i` on the family `leafFam i`, rounded by
  `r₂` bits;
* `13 ≤ i ≤ 22`: the series of the vector `leafVec i` of the profile on the family `leafFam i`
  of the profile, rounded by `r₂` bits;
* `i = 23`: the row `(1, 0, 1)` of `2 cos θ`;
* `i = 26`: `2 ^ 62` times the series of the vector `14` on the family `6`;
* zero from the 27th on. -/
def leafRow (x : ℕ → ℕ → ℤ) (j i k : ℕ) : ℤ :=
  if i ≤ 2 ∨ i = 24 ∨ i = 25 then
    2 ^ 62 * (K.base.fieldSum (x (leafVec i)) (leafFam i) j k +
      K.base.fieldSum (x (leafVec₂ i)) (leafFam₂ i) j k)
  else if i ≤ 12 then
    (K.base.fieldSum (x (leafVec i)) (leafFam i) j k + 2 ^ (K.base.r₂ - 1)) / 2 ^ K.base.r₂
  else if i ≤ 22 then
    (K.base.profSum (x (leafVec i)) (leafFam i) k + 2 ^ (K.base.r₂ - 1)) / 2 ^ K.base.r₂
  else if i = 23 then (if k = 0 ∨ k = 2 then 1 else 0)
  else if i = 26 then 2 ^ 62 * K.base.fieldSum (x 14) 6 j k
  else 0

/-- The entries of a leaf `0, 1, 2, 24, 25`: `2 ^ 62` times the sum of its two series. -/
theorem leafRow_of_moved_two (x : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : i ≤ 2 ∨ i = 24 ∨ i = 25) :
    K.leafRow x j i = fun k ↦
      2 ^ 62 * (K.base.fieldSum (x (leafVec i)) (leafFam i) j k +
        K.base.fieldSum (x (leafVec₂ i)) (leafFam₂ i) j k) := by
  funext k
  unfold leafRow
  rw [ite_eq_left h]

/-- The entries of a leaf `3` to `12`: its series of a field, rounded by `r₂` bits. -/
theorem leafRow_of_rounded_field (x : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h3 : 3 ≤ i) (h12 : i ≤ 12) :
    K.leafRow x j i = fun k ↦
      (K.base.fieldSum (x (leafVec i)) (leafFam i) j k + 2 ^ (K.base.r₂ - 1)) /
        2 ^ K.base.r₂ := by
  funext k
  unfold leafRow
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega), ite_eq_left h12]

/-- The entries of a leaf `13` to `22`: its series of the profile, rounded by `r₂` bits. -/
theorem leafRow_of_rounded_profile (x : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h13 : 13 ≤ i)
    (h22 : i ≤ 22) :
    K.leafRow x j i = fun k ↦
      (K.base.profSum (x (leafVec i)) (leafFam i) k + 2 ^ (K.base.r₂ - 1)) /
        2 ^ K.base.r₂ := by
  funext k
  unfold leafRow
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega), ite_eq_right (show ¬i ≤ 12 by omega),
    ite_eq_left h22]

/-- The entries of the leaf `23`: the row `(1, 0, 1)` of `2 cos θ`. -/
theorem leafRow_twentyThree (x : ℕ → ℕ → ℤ) (j : ℕ) :
    K.leafRow x j 23 = fun k ↦ if k = 0 ∨ k = 2 then 1 else 0 := by
  funext k
  unfold leafRow
  rw [ite_eq_right (show ¬((23 : ℕ) ≤ 2 ∨ (23 : ℕ) = 24 ∨ (23 : ℕ) = 25) by omega),
    ite_eq_right (show ¬(23 : ℕ) ≤ 12 by omega), ite_eq_right (show ¬(23 : ℕ) ≤ 22 by omega),
    ite_eq_left (rfl : (23 : ℕ) = 23)]

/-- The entries of the leaf `26`: `2 ^ 62` times the series of the vector `14` on the family
`6`. -/
theorem leafRow_twentySix (x : ℕ → ℕ → ℤ) (j : ℕ) :
    K.leafRow x j 26 = fun k ↦ 2 ^ 62 * K.base.fieldSum (x 14) 6 j k := by
  funext k
  unfold leafRow
  rw [ite_eq_right (show ¬((26 : ℕ) ≤ 2 ∨ (26 : ℕ) = 24 ∨ (26 : ℕ) = 25) by omega),
    ite_eq_right (show ¬(26 : ℕ) ≤ 12 by omega), ite_eq_right (show ¬(26 : ℕ) ≤ 22 by omega),
    ite_eq_right (show ¬(26 : ℕ) = 23 by omega), ite_eq_left (rfl : (26 : ℕ) = 26)]

/-- The entries of a leaf index from `27` on are zero. -/
theorem leafRow_of_le (x : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : 27 ≤ i) :
    K.leafRow x j i = fun _ ↦ 0 := by
  funext k
  unfold leafRow
  rw [ite_eq_right (show ¬(i ≤ 2 ∨ i = 24 ∨ i = 25) by omega), ite_eq_right (show ¬i ≤ 12 by omega),
    ite_eq_right (show ¬i ≤ 22 by omega), ite_eq_right (show ¬i = 23 by omega),
    ite_eq_right (show ¬i = 26 by omega)]

/-! ### The 27 leaves as packed rows -/

/-- **The leaves made from a list of scalars are the packed rows of `leafRow`.** For a record
with the sizes `LeafSlots` at bounds `2 ^ gS`, `2 ^ gP`, `2 ^ gΛ`, `2 ^ gΛP`, a field `j < F`
and a list `s` of scalars: let the vectors `v < 17` of `s` be the packed rows of integers `x v`
that fit the slots of the fields, with entries at most `2 ^ gS` on the columns of the field
`j`, and the vectors `17 ≤ v < 23` the packed rows of integers `x v` that fit the slots of the
profile, with entries at most `2 ^ gP`. Then every leaf `i` made from `s` is the packed row, in
the slots of the rows, of the integers `leafRow x j i` on `opLeafLen L K i` slots. For
`i ≥ 27` both sides are zero. Each kind of leaf is the statement of the even program for the
kind, at the vector and the family that the tables name. -/
theorem leafList_getD_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    {s : List ℤ} {x : ℕ → ℕ → ℤ} {j : ℕ} (hj : j < K.base.F)
    (hF : ∀ v < 17, s.getD v 0 = zPack K.base.w K.base.nF (x v) ∧
      ZFits K.base.w K.base.nF (x v))
    (hP : ∀ v, 17 ≤ v → v < 23 → s.getD v 0 = zPack K.base.v K.base.K (x v) ∧
      ZFits K.base.v K.base.K (x v))
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP) (i : ℕ) :
    (K.leafList j s (K.base.profLeaves s)).getD i 0 =
      zPack K.base.W (opLeafLen K.base.L K.base.K i) (K.leafRow x j i) := by
  have hW₂ : 0 < K.base.W₂ := by
    have := h.round
    omega
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hr0 : (0 : ℤ) ≤ 2 ^ (K.base.r₂ - 1) := by positivity
  have hsize := h.size
  by_cases h27 : 27 ≤ i
  · -- past the 27th: zero on both sides
    rw [K.leafList_getD_eq_zero j s h27, K.leafRow_of_le x j h27, zPack_zero]
  by_cases hA : i ≤ 2 ∨ i = 24 ∨ i = 25
  · -- two series, moved up
    obtain ⟨hv₁, hf₁, hv₂, hf₂⟩ := leafVec_lt_of_moved hA
    rw [K.leafList_getD_eq_leafF_series_add j s hA, (hF _ hv₁).1, (hF _ hv₂).1,
      K.base.opLeafLen_eq_nA (i := i) (by omega), K.leafRow_of_moved_two x j hA]
    exact K.base.leafF_series_add_zPack h.w_pos hW₂ h.wide h.spreadA (hF _ hv₁).2
      (hF _ hv₂).2 hj (h.rows _ hf₁) (h.rows _ hf₂) (hbF _ hv₁) (hbF _ hv₂)
      (h.entries _ hf₁) (h.entries _ hf₂) h.fit h.fit (by linarith)
  by_cases h12 : i ≤ 12
  · -- one series of a field, rounded
    have h3 : 3 ≤ i := by omega
    obtain ⟨hv, hf⟩ := leafVec_lt_of_rounded h3 h12
    rw [K.leafList_getD_eq_leafU_series j s h3 h12, (hF _ hv).1,
      K.base.opLeafLen_eq_nA (Or.inl h12), K.leafRow_of_rounded_field x j h3 h12]
    exact K.base.leafU_seriesOf_zPack h.w_pos h.round h.wide h.spreadA (hF _ hv).2 hj
      (h.rows _ hf) (hbF _ hv) (h.entries _ hf) h.fit (by linarith)
  by_cases h22 : i ≤ 22
  · -- one series of the profile, rounded
    have h13 : 13 ≤ i := by omega
    obtain ⟨h17, hv, hf⟩ := leafVec_of_profile h13 h22
    rw [K.leafList_getD_eq_leafU_pseries j s h13 h22, (hP _ h17 hv).1,
      K.base.opLeafLen_eq_nP h13 h22, K.leafRow_of_rounded_profile x j h13 h22]
    exact K.base.leafU_pseries_zPack h.v_pos h.round h.wide h.spreadP (hP _ h17 hv).2
      (h.prows _ hf) (hbP _ h17 hv) (h.pentries _ hf) h.pfit h.psize
  by_cases h23 : i = 23
  · -- the row of `2 cos θ`
    subst h23
    rw [K.leafRow_twentyThree x j]
    exact K.leafList_getD_twentyThree j s
  -- one series of a field, moved up
  have h26 : i = 26 := by omega
  subst h26
  rw [K.leafList_getD_twentySix j s, (hF 14 (by norm_num)).1,
    K.base.opLeafLen_eq_nA (i := 26) (Or.inr ⟨by norm_num, le_rfl⟩),
    K.leafRow_twentySix x j]
  exact K.base.leafF_seriesOf_zPack h.w_pos hW₂ h.wide h.spreadA (hF 14 (by norm_num)).2 hj
    (h.rows 6 (by norm_num)) (hbF 14 (by norm_num)) (h.entries 6 (by norm_num)) h.fit
    (by linarith)

/-- **The 27 leaves of a field at a node are the packed rows of `leafRow`**: the statement
`leafList_getD_eq_zPack` at the scalars `K.scalars a` of the node `a`. With the vectors of
`VectorRows.lean` the integers are `x v = K.base.vecRow a st v`. This is the hypothesis `hx` of
`RowExpr.pack_eq_zPack` for the three rows `K.residualRow a j k`. -/
theorem leaf_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP) {a j : ℕ}
    {x : ℕ → ℕ → ℤ} (hj : j < K.base.F)
    (hF : ∀ v < 17, (K.scalars a).getD v 0 = zPack K.base.w K.base.nF (x v) ∧
      ZFits K.base.w K.base.nF (x v))
    (hP : ∀ v, 17 ≤ v → v < 23 → (K.scalars a).getD v 0 = zPack K.base.v K.base.K (x v) ∧
      ZFits K.base.v K.base.K (x v))
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP) (i : ℕ) :
    K.leaf a j i = zPack K.base.W (opLeafLen K.base.L K.base.K i) (K.leafRow x j i) :=
  K.leafList_getD_eq_zPack h hj hF hP hbF hbP i

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
