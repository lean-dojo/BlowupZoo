/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData

/-!
# Gram rows `0` to `7` of the odd centre on the eigenvectors

## Motivation

Are the stored Gram rows `0` to `7` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `oddSumG_check_00` to `oddSumG_check_07` (one example).

## Relations

`oddSumGRows`, `oddSumT`, `oddSumCt` (`SumData.lean`); `packedMatMulRow` (SymLean). `Sums.lean`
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
theorem oddSumG_check_00 : ∀ i : Fin 25, 0 ≤ i.val → i.val < 1 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `1` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_01 : ∀ i : Fin 25, 1 ≤ i.val → i.val < 2 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `2` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_02 : ∀ i : Fin 25, 2 ≤ i.val → i.val < 3 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `3` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_03 : ∀ i : Fin 25, 3 ≤ i.val → i.val < 4 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `4` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_04 : ∀ i : Fin 25, 4 ≤ i.val → i.val < 5 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `5` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_05 : ∀ i : Fin 25, 5 ≤ i.val → i.val < 6 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `6` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_06 : ∀ i : Fin 25, 6 ≤ i.val → i.val < 7 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `7` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_07 : ∀ i : Fin 25, 7 ≤ i.val → i.val < 8 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
