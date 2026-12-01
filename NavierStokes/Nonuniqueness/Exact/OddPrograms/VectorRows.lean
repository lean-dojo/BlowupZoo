/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The 23 vectors of scalars of a row program, from any list of first stages

## Motivation

The row program of the residual of the stored odd fields of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) forms its 23 vectors of scalars with the function
of the even program, `OperatorKernel.scalarsOf`, at a list of first stages of its own. The even
family states which packed rows the vectors are for its own list of stages only. Which packed
rows are the 23 vectors for any list of stages, so that every program that calls `scalarsOf`
shares one statement?

## The idea

`scalarsOf a S` reads the list `S` through `List.getD` only, and each vector is a first stage
or one of six kinds of rounded combinations of first stages with the words of the node. The
statement of each kind (`OperatorVecSpec.lean`) asks that the stages it reads are packed rows
with entries below a power of two. So the proof for the even program's own list is a proof for
every list: it never looks at how a stage was made. The odd program differs from the even one
in one place. Its stages `14, 15, 16` are the scalars of the eigenvalue term and sit in the
slots of the fields, where the even program has the stages of the tables in slots of their own
width `wt`. For a record with `wt = w` all stages and vectors below the 17th sit in slots of
the width `w`, and the statement takes the form that the series of the leaves read.

## Main results

All for every record `K : OperatorKernel`, every node with node words and every list of
stages (scope: all).

* `OperatorKernel.stageWidth_of_lt`, `vecWidth_of_lt`, `stageWidth_of_le`, `vecWidth_of_le`:
  for `wt = w` the slot width of a stage or a vector below the 17th is `w`; from the 17th on
  it is `v`, for every record.
* `OperatorKernel.getD_eq_zPack_stageWidth`: for `wt = w`, a list whose entries below the
  17th are packed rows of `nF` slots of width `w` and whose entries `17` to `22` are packed
  rows of `K` slots of width `v` has the form that `scalarsOf_getD_eq_zPack` asks.
* `OperatorKernel.scalarsOf_getD_eq_zPack`: every vector `v < 23` of `scalarsOf a S` is the
  packed row of `vecRow a st v`, and these entries fit their slots, when the 23 entries of `S`
  are the packed rows of `st s` with entries below `2 ^ bF`, `2 ^ bT`, `2 ^ bP`. The statement
  of the even program is the case `S = K.stageList a`; an `example` derives it.
* `OperatorKernel.scalarsOf_getD_eq_zPack_of_lt`, `scalarsOf_getD_eq_zPack_of_le`: the same
  for `v < 17` in the slots `w`, `nF` (for `wt = w`) and for `17 ≤ v < 23` in the slots `v`,
  `K`.

## Relations

`OperatorKernel.scalarsOf`, `stageList`, `scalars`
(`Exact/InverseResidual/OperatorRowPrograms.lean`);
`OperatorKernel.vecRow`, `stageWidth`, `vecWidth`, `vecLen` (`OperatorVecDefs.lean`);
`OperatorKernel.scalarsOf_getD_zero` to `scalarsOf_getD_twentyTwo` (`OperatorLeafSpec.lean`);
`OperatorKernel.stageVec_zPack_of_le`, `weightedVec_zPack_of_le`, `zRound_mul_zPack_of_le`,
`zRound_neg_mul_zPack_of_le`, `zRound_mul_add_mul_zPack_of_le`, `zRound_driftVec_zPack_of_le`,
`zRound_driftQuot_zPack_of_le`, `abs_nodeWords_le`, `abs_cu_le`, `abs_cd1_le`, `abs_cd2_le`,
`abs_sinSq_le`, `vecLen_of_lt`, `vecLen_of_le` and `scalars_getD_eq_zPack`
(`OperatorVecSpec.lean`), which the first statements here generalize; `RowKernel.stageList`,
`stageListFrom`, `scalars` (`RowPrograms.lean`). The leaves of the odd program read the vectors
in this form (`LeafRows.lean`).

## What stays open

The stages as packed rows and the bounds of their entries are hypotheses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (NodeWords)

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### The slot widths of the stages and of the vectors -/

/-- For a record whose tables sit in the slots of the fields (`wt = w`), a first stage below
the 17th sits in slots of the width `w`. -/
theorem stageWidth_of_lt (hwt : K.wt = K.w) {s : ℕ} (hs : s < 17) : K.stageWidth s = K.w := by
  interval_cases s <;> first | rfl | exact hwt

/-- For a record whose tables sit in the slots of the fields (`wt = w`), a vector of scalars
below the 17th sits in slots of the width `w`. -/
theorem vecWidth_of_lt (hwt : K.wt = K.w) {v : ℕ} (hv : v < 17) : K.vecWidth v = K.w := by
  interval_cases v <;> first | rfl | exact hwt

/-- A first stage from the 17th on sits in the slots of the profile, of the width `v`. -/
theorem stageWidth_of_le {s : ℕ} (hs : 17 ≤ s) : K.stageWidth s = K.v := by
  have h16 : Nat.ble s 16 = false := by
    cases hb : Nat.ble s 16
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  rw [stageWidth, h16, Bool.and_false, Bool.cond_false, Nat.ble_eq_true_of_le hs,
    Bool.cond_true]

/-- A vector of scalars from the 17th on sits in the slots of the profile, of the width `v`. -/
theorem vecWidth_of_le {v : ℕ} (hv : 17 ≤ v) : K.vecWidth v = K.v := by
  have h14 : Nat.ble v 14 = false := by
    cases hb : Nat.ble v 14
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  rw [vecWidth, h14, Bool.and_false, Bool.cond_false, Nat.ble_eq_true_of_le hv,
    Bool.cond_true]

/-- **A list of stages in the slots of the fields and of the profile has the form that
`scalarsOf_getD_eq_zPack` asks.** For a record with `wt = w`: if the entries `s < 17` of a list
`S` are packed rows of `nF` slots of the width `w` and the entries `17 ≤ s < 23` are packed
rows of `K` slots of the width `v`, then every entry `s < 23` is the packed row of its integers
in `K.vecLen s` slots of the width `K.stageWidth s`. -/
theorem getD_eq_zPack_stageWidth (hwt : K.wt = K.w) {S : List ℤ} {st : ℕ → ℕ → ℤ}
    (hF : ∀ s < 17, S.getD s 0 = zPack K.w K.nF (st s))
    (hP : ∀ s, 17 ≤ s → s < 23 → S.getD s 0 = zPack K.v K.K (st s)) {s : ℕ} (hs : s < 23) :
    S.getD s 0 = zPack (K.stageWidth s) (K.vecLen s) (st s) := by
  by_cases h : s < 17
  · rw [K.stageWidth_of_lt hwt h, K.vecLen_of_lt h]
    exact hF s h
  · rw [K.stageWidth_of_le (by omega), K.vecLen_of_le (by omega)]
    exact hP s (by omega) hs

/-! ### The 23 vectors of any list of stages -/

/-- **The 23 vectors of scalars of any list of stages, as packed rows that fit.** At a node
with node words, let the entries `s < 23` of a list `S` of integers be the packed rows of
integers `st s` in their slots (`hst`), with entries at most `2 ^ bF` for `s < 14`, `2 ^ bT`
for `14 ≤ s < 17` and `2 ^ bP` for `17 ≤ s < 23`, and let the slots be wide enough:
`bF + 80 ≤ K.w`, `bT + 2 ≤ K.wt`, `bP + 70 ≤ K.v`. Then every vector `v < 23` of
`K.scalarsOf a S` is the packed row of the integers `vecRow a st v` in its slots, and these
integers fit the slots. The list is arbitrary: nothing is asked of how its entries were made.
The statement for the stages of the even program, `OperatorKernel.scalars_getD_eq_zPack`, is
the case `S = K.stageList a`. Each case is the statement of the kind of the vector at the
stages it reads. -/
theorem scalarsOf_getD_eq_zPack {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {S : List ℤ}
    {st : ℕ → ℕ → ℤ} {bF bT bP : ℕ}
    (hst : ∀ s < 23, S.getD s 0 = zPack (K.stageWidth s) (K.vecLen s) (st s))
    (hbF : ∀ s < 14, ∀ k < K.nF, |st s k| ≤ 2 ^ bF)
    (hbT : ∀ s, 14 ≤ s → s < 17 → ∀ k < K.nF, |st s k| ≤ 2 ^ bT)
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.K, |st s k| ≤ 2 ^ bP)
    (hwF : bF + 80 ≤ K.w) (hwT : bT + 2 ≤ K.wt) (hwP : bP + 70 ≤ K.v) {v : ℕ} (hv : v < 23) :
    (K.scalarsOf a S).getD v 0 = zPack (K.vecWidth v) (K.vecLen v) (K.vecRow a st v) ∧
      ZFits (K.vecWidth v) (K.vecLen v) (K.vecRow a st v) := by
  -- the constants of the node
  have hS : |K.sinB a| ≤ 2 ^ 63 := (abs_nodeWords_le hw).1.trans (by norm_num)
  have hC : |K.cosB a| ≤ 2 ^ 63 := (abs_nodeWords_le hw).2.trans (by norm_num)
  have hQ : |K.sinSq a| ≤ 2 ^ 63 := (K.abs_sinSq_le hw).trans (by norm_num)
  have hU : |K.cu a| ≤ 2 ^ 70 := (K.abs_cu_le hw).trans (by norm_num)
  have hD1 : |K.cd1 a| ≤ 2 ^ 70 := (K.abs_cd1_le hw).trans (by norm_num)
  have hD2 : |K.cd2 a| ≤ 2 ^ 70 := (K.abs_cd2_le hw).trans (by norm_num)
  -- the widths
  have wF1 : bF + 1 < K.w := by omega
  have wF70 : bF + 70 ≤ K.w := by omega
  have wT1 : bT + 1 < K.wt := by omega
  have wP1 : bP + 1 < K.v := by omega
  interval_cases v
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_zero a S)
      (hst 0 (by norm_num)) (hbF 0 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_one a S)
      (hst 1 (by norm_num)) (hbF 1 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_two a S)
      (hst 2 (by norm_num)) (hbF 2 (by norm_num)) wF1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_three a S)
      (hst 3 (by norm_num)) (hst 0 (by norm_num)) hC hS (hbF 3 (by norm_num))
      (hbF 0 (by norm_num)) wF70
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_four a S)
      (hst 4 (by norm_num)) (hst 1 (by norm_num)) hC hS (hbF 4 (by norm_num))
      (hbF 1 (by norm_num)) wF70
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_five a S)
      (hst 5 (by norm_num)) (hst 2 (by norm_num)) hC hS (hbF 5 (by norm_num))
      (hbF 2 (by norm_num)) wF70
  · exact zRound_driftQuot_zPack_of_le (K.scalarsOf_getD_six a S)
      (hst 0 (by norm_num)) (hst 3 (by norm_num)) (hst 6 (by norm_num)) (hst 9 (by norm_num))
      (hst 10 (by norm_num)) hU hD1 hD2 hC (hbF 0 (by norm_num)) (hbF 3 (by norm_num))
      (hbF 6 (by norm_num)) (hbF 9 (by norm_num)) (hbF 10 (by norm_num)) hwF
  · exact zRound_mul_zPack_of_le (K.scalarsOf_getD_seven a S)
      (hst 9 (by norm_num)) hC (hbF 9 (by norm_num)) wF70
  · exact zRound_driftVec_zPack_of_le (K.scalarsOf_getD_eight a S)
      (hst 1 (by norm_num)) (hst 4 (by norm_num)) (hst 7 (by norm_num)) hU hD1 hD2
      (hbF 1 (by norm_num)) (hbF 4 (by norm_num)) (hbF 7 (by norm_num)) hwF
  · exact zRound_mul_add_mul_zPack_of_le (K.scalarsOf_getD_nine a S)
      (hst 10 (by norm_num)) (hst 9 (by norm_num)) hC (hbF 10 (by norm_num))
      (hbF 9 (by norm_num)) wF70
  · exact zRound_driftVec_zPack_of_le (K.scalarsOf_getD_ten a S)
      (hst 2 (by norm_num)) (hst 5 (by norm_num)) (hst 8 (by norm_num)) hU hD1 hD2
      (hbF 2 (by norm_num)) (hbF 5 (by norm_num)) (hbF 8 (by norm_num)) hwF
  · exact zRound_neg_mul_zPack_of_le (K.scalarsOf_getD_eleven a S)
      (hst 11 (by norm_num)) hC (hbF 11 (by norm_num)) wF70
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_twelve a S)
      (hst 14 (by norm_num)) (hbT 14 (by norm_num) (by norm_num)) wT1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_thirteen a S)
      (hst 15 (by norm_num)) (hbT 15 (by norm_num) (by norm_num)) wT1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_fourteen a S)
      (hst 16 (by norm_num)) (hbT 16 (by norm_num) (by norm_num)) wT1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_fifteen a S)
      (hst 12 (by norm_num)) (hst 13 (by norm_num)) hS hQ (hbF 12 (by norm_num))
      (hbF 13 (by norm_num)) wF70
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_sixteen a S)
      (hst 13 (by norm_num)) (hbF 13 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_seventeen a S)
      (hst 17 (by norm_num)) (hbP 17 (by norm_num) (by norm_num)) wP1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_eighteen a S)
      (hst 18 (by norm_num)) (hbP 18 (by norm_num) (by norm_num)) wP1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_nineteen a S)
      (hst 19 (by norm_num)) (hbP 19 (by norm_num) (by norm_num)) wP1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twenty a S)
      (hst 20 (by norm_num)) (hst 17 (by norm_num)) hC hS (hbP 20 (by norm_num) (by norm_num))
      (hbP 17 (by norm_num) (by norm_num)) hwP
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twentyOne a S)
      (hst 21 (by norm_num)) (hst 18 (by norm_num)) hC hS (hbP 21 (by norm_num) (by norm_num))
      (hbP 18 (by norm_num) (by norm_num)) hwP
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twentyTwo a S)
      (hst 22 (by norm_num)) (hst 19 (by norm_num)) hC hS (hbP 22 (by norm_num) (by norm_num))
      (hbP 19 (by norm_num) (by norm_num)) hwP

/-- The statement of the even program for its own stages,
`OperatorKernel.scalars_getD_eq_zPack`, is `scalarsOf_getD_eq_zPack` at the list
`K.stageList a`. -/
example : type_of% @OperatorKernel.scalars_getD_eq_zPack := by
  intro K a β hw st bF bT bP hst hbF hbT hbP hwF hwT hwP v hv
  exact K.scalarsOf_getD_eq_zPack hw hst hbF hbT hbP hwF hwT hwP hv

/-- **The vectors of the fields in the slots of the fields.** Under the hypotheses of
`scalarsOf_getD_eq_zPack`, for a record with `wt = w`: every vector `v < 17` of
`K.scalarsOf a S` is the packed row of the integers `vecRow a st v` in `nF` slots of the width
`w`, and these integers fit the slots. This is the form that a series of a field reads. -/
theorem scalarsOf_getD_eq_zPack_of_lt (hwt : K.wt = K.w) {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {S : List ℤ}
    {st : ℕ → ℕ → ℤ} {bF bT bP : ℕ}
    (hst : ∀ s < 23, S.getD s 0 = zPack (K.stageWidth s) (K.vecLen s) (st s))
    (hbF : ∀ s < 14, ∀ k < K.nF, |st s k| ≤ 2 ^ bF)
    (hbT : ∀ s, 14 ≤ s → s < 17 → ∀ k < K.nF, |st s k| ≤ 2 ^ bT)
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.K, |st s k| ≤ 2 ^ bP)
    (hwF : bF + 80 ≤ K.w) (hwT : bT + 2 ≤ K.wt) (hwP : bP + 70 ≤ K.v) {v : ℕ} (hv : v < 17) :
    (K.scalarsOf a S).getD v 0 = zPack K.w K.nF (K.vecRow a st v) ∧
      ZFits K.w K.nF (K.vecRow a st v) := by
  have h := K.scalarsOf_getD_eq_zPack hw hst hbF hbT hbP hwF hwT hwP (v := v) (by omega)
  rwa [K.vecWidth_of_lt hwt hv, K.vecLen_of_lt hv] at h

/-- **The vectors of the profile in the slots of the profile.** Under the hypotheses of
`scalarsOf_getD_eq_zPack`: every vector `17 ≤ v < 23` of `K.scalarsOf a S` is the packed row of
the integers `vecRow a st v` in `K` slots of the width `v`, and these integers fit the slots.
This is the form that a series of the profile reads. -/
theorem scalarsOf_getD_eq_zPack_of_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {S : List ℤ}
    {st : ℕ → ℕ → ℤ} {bF bT bP : ℕ}
    (hst : ∀ s < 23, S.getD s 0 = zPack (K.stageWidth s) (K.vecLen s) (st s))
    (hbF : ∀ s < 14, ∀ k < K.nF, |st s k| ≤ 2 ^ bF)
    (hbT : ∀ s, 14 ≤ s → s < 17 → ∀ k < K.nF, |st s k| ≤ 2 ^ bT)
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.K, |st s k| ≤ 2 ^ bP)
    (hwF : bF + 80 ≤ K.w) (hwT : bT + 2 ≤ K.wt) (hwP : bP + 70 ≤ K.v) {v : ℕ} (h17 : 17 ≤ v)
    (hv : v < 23) :
    (K.scalarsOf a S).getD v 0 = zPack K.v K.K (K.vecRow a st v) ∧
      ZFits K.v K.K (K.vecRow a st v) := by
  have h := K.scalarsOf_getD_eq_zPack hw hst hbF hbT hbP hwF hwT hwP hv
  rwa [K.vecWidth_of_le h17, K.vecLen_of_le h17] at h

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
