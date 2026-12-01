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
# Gram rows `0` to `5` of the even centre on the eigenvectors

## Motivation

Are the stored Gram rows `0` to `5` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `evenSumG_check_00` to `evenSumG_check_05` (one example).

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

/-- The Gram row `0` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_00 : ∀ i : Fin 18, 0 ≤ i.val → i.val < 1 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `1` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_01 : ∀ i : Fin 18, 1 ≤ i.val → i.val < 2 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `2` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_02 : ∀ i : Fin 18, 2 ≤ i.val → i.val < 3 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `3` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_03 : ∀ i : Fin 18, 3 ≤ i.val → i.val < 4 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `4` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_04 : ∀ i : Fin 18, 4 ≤ i.val → i.val < 5 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `5` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_05 : ∀ i : Fin 18, 5 ≤ i.val → i.val < 6 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
