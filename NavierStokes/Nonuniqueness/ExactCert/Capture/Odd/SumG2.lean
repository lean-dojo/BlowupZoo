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
# Gram rows `17` to `24` of the odd centre on the eigenvectors

## Motivation

Are the stored Gram rows `17` to `24` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `oddSumG_check_17` to `oddSumG_check_24` (one example).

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

/-- The Gram row `17` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_17 : ∀ i : Fin 25, 17 ≤ i.val → i.val < 18 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `18` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_18 : ∀ i : Fin 25, 18 ≤ i.val → i.val < 19 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `19` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_19 : ∀ i : Fin 25, 19 ≤ i.val → i.val < 20 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `20` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_20 : ∀ i : Fin 25, 20 ≤ i.val → i.val < 21 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `21` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_21 : ∀ i : Fin 25, 21 ≤ i.val → i.val < 22 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `22` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_22 : ∀ i : Fin 25, 22 ≤ i.val → i.val < 23 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `23` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_23 : ∀ i : Fin 25, 23 ≤ i.val → i.val < 24 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

/-- The Gram row `24` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem oddSumG_check_24 : ∀ i : Fin 25, 24 ≤ i.val → i.val < 25 →
    oddSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
