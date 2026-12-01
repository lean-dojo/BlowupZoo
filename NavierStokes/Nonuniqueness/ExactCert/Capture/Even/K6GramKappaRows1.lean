/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaData

/-!
# Gram rows `6` to `11` of the products V, even certificate of (4.74)

## Motivation

Are the stored Gram rows `6` to `11` the exact products?

## The idea

The kernel computes each row again from the stored columns and compares.

## Main results

* `evenK6GkRows_eq_1` (one example).

## Relations

`evenK6GkRows` (`K6GramKappaData.lean`); `K6.lean` joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The Gram rows `6 ≤ i < 12` are the exact packed products. -/
theorem evenK6GkRows_eq_1 : ∀ i : Fin 18, 6 ≤ i.val → i.val < 12 →
    evenK6GkRows i.val = packedMatMulRow 76
      (fun (i : Fin 18) (k : Fin 1257) ↦ signedSlot 104 k.val (evenK6V.getNat i.val))
      (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val)) i := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
