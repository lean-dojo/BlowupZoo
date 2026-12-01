/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData

/-!
# Gram rows `6` to `11` of the even centre on the eigenvectors

## Motivation

Are the stored Gram rows `6` to `11` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `evenSumG_check_06` to `evenSumG_check_11` (one example).

## Relations

`evenSumGRows`, `evenSumT`, `evenSumCt` (`SumData.lean`); `packedMatMulRow` (SymLean). `Sums.lean`
joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The Gram row `6` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_06 : ∀ i : Fin 18, 6 ≤ i.val → i.val < 7 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `7` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_07 : ∀ i : Fin 18, 7 ≤ i.val → i.val < 8 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `8` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_08 : ∀ i : Fin 18, 8 ≤ i.val → i.val < 9 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `9` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_09 : ∀ i : Fin 18, 9 ≤ i.val → i.val < 10 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `10` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_10 : ∀ i : Fin 18, 10 ≤ i.val → i.val < 11 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `11` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_11 : ∀ i : Fin 18, 11 ≤ i.val → i.val < 12 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
