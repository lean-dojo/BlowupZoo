/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data

/-!
# The squared norms of the even modes `1242` to `1256`

## Motivation

Do the two stored bounds enclose the squared norms of the even modes `1242` to `1256`?

## The idea

The kernel evaluates level 8's enclosure on the root interval of half width `2⁻⁴⁸` of each mode
and compares its two ends with the stored bounds, 9 modes at a time.

## Main results

* `evenNorm_46` (one example).

## Relations

`evenNormOk` (`Data.lean`); `All.lean` joins the shards.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-norms.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The check of the stored bounds holds for the even modes `1242` to `1256`. -/
theorem evenNorm_46 : ∀ a : Fin 15, evenNormOk ((1242 + a.val)) = true := by
  cega [fast, batch := 9]

end NavierStokes.Nonuniqueness.Exact.November
