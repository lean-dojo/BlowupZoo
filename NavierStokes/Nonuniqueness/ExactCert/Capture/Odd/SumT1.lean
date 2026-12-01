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
# Limb rows `17` to `32` of the products of the odd centre with the eigenvectors

## Motivation

Are the stored limb rows `17` to `32` the exact packed products of the centre with the limbs of
the scaled eigenvectors?

## The idea

The kernel computes each row again, one packed combination of the centre rows, and compares.

## Main results

* `oddSumT_check_1` (one example).

## Relations

`oddSumTRow`, `oddSumTLit` (`SumData.lean`); `limbRow` (`Capture/SumPrograms.lean`). `Sums.lean`
joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The limb rows `17 ≤ r < 33` are the exact packed products. -/
theorem oddSumT_check_1 : ∀ r : Fin 50, 17 ≤ r.val → r.val < 33 →
    slot (107 * 1260) r.val oddSumTLit = oddSumTRow r.val := by
  cega [fast, batch := 6]

end NavierStokes.Nonuniqueness.Exact.November
