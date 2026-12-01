/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstScalars
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows -- shake: keep

/-!
# The stored rows of column 0 of the November eigenfunction fit their first stages

## Motivation

`EigenResidual.FirstScalars` compares the ten numbers of column 0 of the row program with the
exact variables for rows of one slot that fit (`FirstRows`): every signed value is at most `D`,
and a sum of products with the coefficients of the odd layout fits a slot. Do the stored rows
of the November eigenfunction fit?

## The idea

A row is one slot of width 224, so it is below `2^224` by its definition. The kernel compares
each of the 300 radial and 301 polar stored numbers with `2^128` (`cega`), and
`2 n (2M+3)² 2^63 · 2^128 < 2^224` for `M = 300` and `n ≤ 301` is a comparison of natural
numbers.

## Main results

* `firstRowTest`, `natAbs_signedSlot_le_of_firstRowTest` (scope: all rows and bounds): the
  Boolean test of one row and what it gives.
* `eigenA0_firstRows`, `eigenB0_firstRows` (one example, the November eigenfunction): the 300
  rows `eigenA0` and the 301 rows `eigenB0` satisfy `FirstRows` with `M = 300` and
  `D = 2^128`.

## Relations

`FirstRows` is the hypothesis `hrows` of `abs_eigenExactVars_firstRadial_sub_le` and
`abs_eigenExactVars_firstPolar_sub_le` (`EigenResidual.FirstScalars`); this module shows that
it holds for the stored rows `eigenA0` and `eigenB0` (`EigenResidual.EigenA0Rows`,
`EigenB0Rows`). The size `2^128` on the grid `2^-120` says that every stored number of column 0
is at most `256` in absolute value.

## What stays open

Nothing here. The three norms of each family of rows are in `EigenResidual.FirstNorms`, and
the distance of column 0 of the stored eigenpair from the rows in `EigenResidual.EigenArrays`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The Boolean test that the signed value of the row `m` is at most `D` in absolute value:
the slot is at most the bias plus `D`, and the bias is at most the slot plus `D`. -/
def firstRowTest (rows : ℕ → ℕ) (D m : ℕ) : Bool :=
  Nat.ble (slot 224 0 (rows m)) (slotBias 224 + D) &&
    Nat.ble (slotBias 224) (slot 224 0 (rows m) + D)

/-- A passing test of the row `m` bounds its signed value by `D`, for all rows and bounds. -/
theorem natAbs_signedSlot_le_of_firstRowTest {rows : ℕ → ℕ} {D m : ℕ}
    (h : firstRowTest rows D m = true) : (signedSlot 224 0 (rows m)).natAbs ≤ D := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have h₁' := Nat.le_of_ble_eq_true h₁
  have h₂' := Nat.le_of_ble_eq_true h₂
  rw [signedSlot]
  omega

/-- For all 300 radial rows of column 0, the signed value is at most `2^128`. -/
theorem eigenA0_test : ∀ m : Fin 300, firstRowTest eigenA0 (2 ^ 128) m = true := by
  cega [fast, batch := 50]

/-- For all 301 polar rows of column 0, the signed value is at most `2^128`. -/
theorem eigenB0_test : ∀ m : Fin 301, firstRowTest eigenB0 (2 ^ 128) m = true := by
  cega [fast, batch := 50]

/-- **The radial rows of column 0 of the November eigenfunction fit**: `FirstRows` for the 300
rows `eigenA0`, with `M = 300` and `D = 2^128`. -/
theorem eigenA0_firstRows : FirstRows 300 300 eigenA0 (2 ^ 128) where
  lt _ _ := slot_lt 224 0 _
  natAbs_le m hm := natAbs_signedSlot_le_of_firstRowTest (eigenA0_test ⟨m, hm⟩)
  fits := by norm_num

/-- **The polar rows of column 0 of the November eigenfunction fit**: `FirstRows` for the 301
rows `eigenB0`, with `M = 300` and `D = 2^128`. -/
theorem eigenB0_firstRows : FirstRows 301 300 eigenB0 (2 ^ 128) where
  lt _ _ := slot_lt 224 0 _
  natAbs_le m hm := natAbs_signedSlot_le_of_firstRowTest (eigenB0_test ⟨m, hm⟩)
  fits := by norm_num

end NavierStokes.Nonuniqueness.Exact.EigenResidual
