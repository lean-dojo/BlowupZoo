/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.NodeStages
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The 23 vectors of scalars of the November record at a mesh node

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms 23
vectors of scalars at each node of the mesh, and every leaf is a series of one of them. For
the record of the November data: is each vector the packed row of the integers `opVecRow`,
how large are these integers, and how far are they from the exact vectors, summed over the
columns?

## The idea

Nothing new is computed. The statements about every record (`OperatorVecSpec.lean`) are
applied to the record of the November data with the statements about its first stages
(`NodeStages.lean`).

* Packed rows. The stages are packed rows with entries at most `2^100` (fields and pressure)
  and `2^121` (tables and profile) in slots of `186`, `144` and `224` bits, which leaves the
  `80`, `2` and `70` bits that `OperatorKernel.scalars_getD_eq_zPack` asks for.
* Sizes. The check of a mesh row in the kernel tests every vector against its guard width
  (`opKernel_scalarGuards`); for a packed row whose entries fit, a passing guard bounds every
  entry by `2^(g - 1)`.
* Distances. The rules give the numbers `vecErr`, `vecSize` of a vector from the numbers
  `opStageErr`, `opStageSize` of the stages. The named numbers `opVecErr`, `opVecSize` are
  powers of two above them: 46 and 23 inequalities between explicit rational numbers.

## Main results

One example (the November data), all nodes `a`, all fields `j`.

* `vecErr_opStage_le`, `vecSize_opStage_le`: the numbers of the rules are at most `opVecErr v`
  and `opVecSize v`, for `v < 23` and the two numbers of columns `150` and `350`.
* `opVecRow_spec`, with its two parts `opKernel_scalars_eq_zPack` and `zFits_opVecRow`: the
  vector `v < 23` of the record is the packed row of `opVecRow a v`, whose entries fit.
* `abs_opVecRow_le`: for a node `a ≤ 1410` of the mesh, every entry of the vector `v` is at
  most `2 ^ (opScalarGuard v - 1)` in absolute value.
* `opVec_colsNear`: the record `ColsNear` of the vector `v < 17` of the field `j` on the grid
  `2^-80`, with the exact vector `opVecExact` and the numbers `opVecErr v`, `opVecSize v`.
* `opProfVec_colsNear`: the same for the vectors `17 ≤ v < 23` of the profile, with the exact
  vector `opProfVecExact`.

## Relations

`OperatorKernel.scalars_getD_eq_zPack`, `vecRow_colsNear`, `vecRow_profColsNear`,
`vecLen_of_lt`, `vecLen_of_le` (`Exact/InverseResidual/OperatorVecSpec.lean`); `ColsNear.mono`
(`Exact/InverseResidual/OperatorVecSums.lean`); `opKernel_stageList_eq_zPack`,
`abs_opStageRow_le`, `opStage_colsNear`, `opProfStage_colsNear` (`NodeStages.lean`);
`opVecRow`, `opVecExact`, `opProfVecExact`, `opVecErr`, `opVecSize`, `opStageErr`,
`opStageSize` (`NodeDefs.lean`); `opKernel_nodeWords` (`RowNear.lean`); `opKernel_scalarGuards`
(`Instance.lean`); `opScalarGuard` (`Exact/InverseResidual/NovemberOperator.lean`);
`operatorEven_scale` (`Exact/Candidates/ResidualSplit.lean`); SymLean's `abs_le_of_zGuard`. The
leaves read these statements in `LeafRounded.lean` and `LeafMoved.lean`.

## What stays open

Nothing in this module. The records of the 27 leaves and of the two pressure rows
(`LeafRounded.lean`, `LeafMoved.lean`) read these statements; (4.77) is `November.even_residual_le`
(`EvenResidualBound.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-! ### The named numbers are above the numbers of the rules -/

/-- **The summed distance of every vector is at most its named number.** For the two numbers
of columns of the record, `150` for a field and `350` for the profile, and every vector
`v < 23`: the number `vecErr` that the rules give on the grid `2^-80` from the numbers
`opStageErr`, `opStageSize` of the stages is at most `opVecErr v`. Each case is an inequality
between explicit rational numbers. -/
theorem vecErr_opStage_le {L v : ℕ} (hL : L = 150 ∨ L = 350) (hv : v < 23) :
    vecErr 80 L opStageErr opStageSize v ≤ opVecErr v := by
  rcases hL with rfl | rfl <;> interval_cases v <;>
    simp only [vecErr, opStageErr, opStageSize] <;> norm_num [opVecErr]

/-- **The summed size of every exact vector is at most its named number**: for `v < 23`, the
number `vecSize` that the rules give from the sizes `opStageSize` of the stages is at most
`opVecSize v`. Each case is an inequality between explicit rational numbers. -/
theorem vecSize_opStage_le {v : ℕ} (hv : v < 23) : vecSize opStageSize v ≤ opVecSize v := by
  interval_cases v <;> simp only [vecSize, opStageSize] <;> norm_num [opVecSize]

/-! ### The vectors as packed rows -/

/-- **The 23 vectors of scalars of the record as packed rows that fit.** At every node `a`,
the vector `v < 23` of the program is the packed row of the integers `opVecRow a v` in its
slots, and these integers fit the slots. It is `OperatorKernel.scalars_getD_eq_zPack` with the
stages of `NodeStages.lean`: entries at most `2^100`, `2^121`, `2^121` in slots of `186`,
`144`, `224` bits. -/
theorem opVecRow_spec (a : ℕ) {v : ℕ} (hv : v < 23) :
    (opKernel.scalars a).getD v 0 =
        zPack (opKernel.vecWidth v) (opKernel.vecLen v) (opVecRow a v) ∧
      ZFits (opKernel.vecWidth v) (opKernel.vecLen v) (opVecRow a v) := by
  have hwF : 100 + 80 ≤ opKernel.w := by decide
  have hwT : 121 + 2 ≤ opKernel.wt := by decide
  have hwP : 121 + 70 ≤ opKernel.v := by decide
  rw [opVecRow]
  exact opKernel.scalars_getD_eq_zPack (opKernel_nodeWords a) (st := opStageRow a)
    (fun s hs ↦ opKernel_stageList_eq_zPack a hs) (abs_opStageRow_le a).1
    (abs_opStageRow_le a).2.1 (abs_opStageRow_le a).2.2 hwF hwT hwP hv

/-- **Every vector of scalars of the record is the packed row of its integers**: the vector
`v < 23` at the node `a` is the row of `opVecRow a v` in its slots. The series of the leaves
read their scalars from it. -/
theorem opKernel_scalars_eq_zPack (a : ℕ) {v : ℕ} (hv : v < 23) :
    (opKernel.scalars a).getD v 0 =
      zPack (opKernel.vecWidth v) (opKernel.vecLen v) (opVecRow a v) :=
  (opVecRow_spec a hv).1

/-- **The integers of every vector of scalars of the record fit their slots.** -/
theorem zFits_opVecRow (a : ℕ) {v : ℕ} (hv : v < 23) :
    ZFits (opKernel.vecWidth v) (opKernel.vecLen v) (opVecRow a v) :=
  (opVecRow_spec a hv).2

/-! ### The sizes of the entries, from the guards of the kernel -/

/-- **The entries of every vector of scalars are below their guard.** At a node `a ≤ 1410` of
the mesh, every entry of the vector `v < 23` is at most `2 ^ (opScalarGuard v - 1)` in
absolute value: the check of the mesh row in the kernel passes the guard of the vector, and the
vector is a packed row whose entries fit. The fits of the series of the leaves use this
bound. -/
theorem abs_opVecRow_le {a : ℕ} (ha : a ≤ 1410) {v : ℕ} (hv : v < 23) {q : ℕ}
    (hq : q < opKernel.vecLen v) : |opVecRow a v q| ≤ 2 ^ (opScalarGuard v - 1) := by
  have hG : zGuard (opKernel.vecWidth v) (opKernel.vecLen v) (opKernel.gS v)
      ((opKernel.scalars a).getD v 0) = true := by
    rcases Nat.lt_or_ge v 17 with h17 | h17
    · have hvw : opKernel.vecWidth v =
          cond (Nat.ble 12 v && Nat.ble v 14) opKernel.wt opKernel.w := by
        interval_cases v <;> rfl
      rw [hvw, opKernel.vecLen_of_lt h17]
      exact (opKernel_scalarGuards ha).1 v h17
    · have hvw : opKernel.vecWidth v = opKernel.v := by interval_cases v <;> rfl
      have e : 17 + (v - 17) = v := by omega
      have h := (opKernel_scalarGuards ha).2 (v - 17) (by omega)
      rw [e] at h
      rw [hvw, opKernel.vecLen_of_le h17]
      exact h
  have e3 : opKernel.gS v = opScalarGuard v := rfl
  rw [e3, opKernel_scalars_eq_zPack a hv] at hG
  exact abs_le_of_zGuard (zFits_opVecRow a hv) hG hq

/-! ### The two numbers of every vector -/

/-- **The vectors of a field of the record against their exact values, summed over the
columns.** For every node `a`, every field `j` and every vector `v < 17`: on the grid `2^-80`
the entries of the vector at the 150 columns of the field are within `opVecErr v` of the exact
vector `opVecExact j β_a v` in the sum of the distances, and the exact vector has a sum of
absolute values of at most `opVecSize v`. It is `OperatorKernel.vecRow_colsNear` with the
records of the stages and the scale `22` of the field. -/
theorem opVec_colsNear (a : ℕ) (j : Fin 18) {v : ℕ} (hv : v < 17) :
    ColsNear 80 (fun l : Fin 150 ↦ opVecRow a v (150 * j + l))
      (opVecExact j (betaNode 1410 a) v) (opVecErr v) (opVecSize v) := by
  rw [opVecRow, opVecExact]
  exact (opKernel.vecRow_colsNear (opKernel_nodeWords a) (operatorEven_scale j) (m := 80)
    (st := opStageRow a) (idx := fun l : Fin 150 ↦ 150 * j + l)
    (X := opStageExact j (betaNode 1410 a)) (E := opStageErr) (Ξ := opStageSize)
    (fun s hs ↦ opStage_colsNear a j hs) hv).mono
    (vecErr_opStage_le (Or.inl rfl) (by omega)) (vecSize_opStage_le (by omega))

/-- **The vectors of the profile of the record against their exact values, summed over the
columns.** For every node `a` and every vector `17 ≤ v < 23`: on the grid `2^-80` the entries
of the vector at the 350 columns are within `opVecErr v` of the exact vector
`opProfVecExact β_a v` in the sum of the distances, and the exact vector has a sum of absolute
values of at most `opVecSize v`. It is `OperatorKernel.vecRow_profColsNear` with the records
of the stages of the profile. -/
theorem opProfVec_colsNear (a : ℕ) {v : ℕ} (h17 : 17 ≤ v) (hv : v < 23) :
    ColsNear 80 (fun l : Fin 350 ↦ opVecRow a v l) (opProfVecExact (betaNode 1410 a) v)
      (opVecErr v) (opVecSize v) := by
  rw [opVecRow, opProfVecExact]
  exact (opKernel.vecRow_profColsNear (opKernel_nodeWords a) (m := 80) (st := opStageRow a)
    (idx := fun l : Fin 350 ↦ (l : ℕ)) (X := opProfExact (betaNode 1410 a)) (E := opStageErr)
    (Ξ := opStageSize) (fun s h1 h2 ↦ opProfStage_colsNear a h1 h2) h17 hv).mono
    (vecErr_opStage_le (Or.inr rfl) hv) (vecSize_opStage_le hv)

end NavierStokes.Nonuniqueness.Exact.November
