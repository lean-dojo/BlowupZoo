/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountData

/-!
# Gram rows `12` to `17` of the lower bound of the retained even eigenvalues, table 1

## Motivation

Are the stored Gram rows `12` to `17` the exact products?

## The idea

The kernel computes each row again from the stored columns and compares.

## Main results

* `evenCountG1Rows_eq_2` (one example).

## Relations

`evenCountG1Rows` (`CountData.lean`); `Count.lean` joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The Gram rows `12 ≤ i < 18` are the exact packed products. -/
theorem evenCountG1Rows_eq_2 : ∀ i : Fin 18, 12 ≤ i.val → i.val < 18 →
    evenCountG1Rows i.val = packedMatMulRow 159
      (fun (i : Fin 18) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
      (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val)) i := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
