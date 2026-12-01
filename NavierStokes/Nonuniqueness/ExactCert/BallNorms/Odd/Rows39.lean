/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data

/-!
# The squared norms of the odd modes `1054` to `1080`

## Motivation

Do the two stored bounds enclose the squared norms of the odd modes `1054` to `1080`?

## The idea

The kernel evaluates level 8's enclosure on the root interval of half width `2⁻⁴⁸` of each mode
and compares its two ends with the stored bounds, 9 modes at a time.

## Main results

* `oddNorm_39` (one example).

## Relations

`oddNormOk` (`Data.lean`); `All.lean` joins the shards.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-norms.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The check of the stored bounds holds for the odd modes `1054` to `1080`. -/
theorem oddNorm_39 : ∀ a : Fin 27, oddNormOk (1 + (1053 + a.val)) = true := by
  cega [fast, batch := 9]

end NavierStokes.Nonuniqueness.Exact.November
