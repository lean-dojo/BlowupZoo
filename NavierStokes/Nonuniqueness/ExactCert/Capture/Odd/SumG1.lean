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
# Gram rows `8` to `16` of the odd centre on the eigenvectors

## Motivation

Are the stored Gram rows `8` to `16` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `oddSumG_check_08` to `oddSumG_check_16` (one example).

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

/-- The Gram row `8` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_08 : ∀ i : Fin 25, 8 ≤ i.val → i.val < 9 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `9` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_09 : ∀ i : Fin 25, 9 ≤ i.val → i.val < 10 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `10` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_10 : ∀ i : Fin 25, 10 ≤ i.val → i.val < 11 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `11` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_11 : ∀ i : Fin 25, 11 ≤ i.val → i.val < 12 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `12` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_12 : ∀ i : Fin 25, 12 ≤ i.val → i.val < 13 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `13` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_13 : ∀ i : Fin 25, 13 ≤ i.val → i.val < 14 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `14` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_14 : ∀ i : Fin 25, 14 ≤ i.val → i.val < 15 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `15` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_15 : ∀ i : Fin 25, 15 ≤ i.val → i.val < 16 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `16` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_16 : ∀ i : Fin 25, 16 ≤ i.val → i.val < 17 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
