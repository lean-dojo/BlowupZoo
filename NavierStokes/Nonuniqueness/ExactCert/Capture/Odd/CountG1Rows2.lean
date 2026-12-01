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
# Gram rows `17` to `24` of the lower bound of the retained odd eigenvalues, table 1

## Motivation

Are the stored Gram rows `17` to `24` the exact products?

## The idea

The kernel computes each row again from the stored columns and compares.

## Main results

* `oddCountG1Rows_eq_2` (one example).

## Relations

`oddCountG1Rows` (`CountData.lean`); `Count.lean` joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The Gram rows `17 ≤ i < 25` are the exact packed products. -/
theorem oddCountG1Rows_eq_2 : ∀ i : Fin 25, 17 ≤ i.val → i.val < 25 →
    oddCountG1Rows i.val = packedMatMulRow 156
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
      (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 107 k.val (oddK6V.getNat j.val)) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
