/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountData

/-!
# Gram rows `0` to `7` of the lower bound of the retained odd eigenvalues, table 2

## Motivation

Are the stored Gram rows `0` to `7` the exact products?

## The idea

The kernel computes each row again from the stored columns and compares.

## Main results

* `oddCountG2Rows_eq_0` (one example).

## Relations

`oddCountG2Rows` (`CountData.lean`); `Count.lean` joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The Gram rows `0 ≤ i < 8` are the exact packed products. -/
theorem oddCountG2Rows_eq_0 : ∀ i : Fin 25, 0 ≤ i.val → i.val < 8 →
    oddCountG2Rows i.val = packedMatMulRow 299
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
      (fun (k : Fin 1260) (j : Fin 25) ↦
      oddCountDg k * (oddK6Cnum k j * 2 ^ oddCapP k)) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
