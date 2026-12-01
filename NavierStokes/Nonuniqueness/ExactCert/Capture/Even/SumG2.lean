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
# Gram rows `12` to `17` of the even centre on the eigenvectors

## Motivation

Are the stored Gram rows `12` to `17` of the centre on the scaled eigenvectors the exact products?

## The idea

The kernel computes each row again from the scaled eigenvectors and the exact products of the
centre, and compares.

## Main results

* `evenSumG_check_12` to `evenSumG_check_17` (one example).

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

/-- The Gram row `12` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_12 : ∀ i : Fin 18, 12 ≤ i.val → i.val < 13 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `13` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_13 : ∀ i : Fin 18, 13 ≤ i.val → i.val < 14 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `14` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_14 : ∀ i : Fin 18, 14 ≤ i.val → i.val < 15 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `15` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_15 : ∀ i : Fin 18, 15 ≤ i.val → i.val < 16 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `16` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_16 : ∀ i : Fin 18, 16 ≤ i.val → i.val < 17 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

/-- The Gram row `17` is the exact packed product. One row for each theorem: the kernel
work of a row stays inside the default heartbeat limit of a declaration. -/
theorem evenSumG_check_17 : ∀ i : Fin 18, 17 ≤ i.val → i.val < 18 →
    evenSumGRows i.val = packedMatMulRow 267
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
      (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
