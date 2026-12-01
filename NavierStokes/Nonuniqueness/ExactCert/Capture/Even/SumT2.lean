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
# Limb rows `24` to `35` of the products of the even centre with the eigenvectors

## Motivation

Are the stored limb rows `24` to `35` the exact packed products of the centre with the limbs of
the scaled eigenvectors?

## The idea

The kernel computes each row again, one packed combination of the centre rows, and compares.

## Main results

* `evenSumT_check_2` (one example).

## Relations

`evenSumTRow`, `evenSumTLit` (`SumData.lean`); `limbRow` (`Capture/SumPrograms.lean`). `Sums.lean`
joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The limb rows `24 ≤ r < 36` are the exact packed products. -/
theorem evenSumT_check_2 : ∀ r : Fin 36, 24 ≤ r.val → r.val < 36 →
    slot (104 * 1257) r.val evenSumTLit = evenSumTRow r.val := by
  cega [fast, batch := 6]

end NavierStokes.Nonuniqueness.Exact.November
