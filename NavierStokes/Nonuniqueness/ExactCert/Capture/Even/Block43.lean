/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Rows
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block39
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Rows

/-!
# The even centre against the certified entries, row groups `86` to `95`

## Motivation

Are the stored centre entries of the modes `1238` to `1256` the roundings of the certified entries
of the November matrix?

## The idea

For each of these row groups and each of the `96` column groups the kernel reads the block from
its tile literal and tests `|m_a m_b E_ab - c_ab 2 ^ 147| ≤ 2 ^ 146` for every pair of modes.

## Main results

* `evenCenterBlock_43` (one example, the November `Q`).

## Relations

`evenCenterBlock` (`Rows.lean`); `Blocks.lean` collects the shards. The import of an earlier shard
only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of the row groups `86 + g`, `g < 10`, against all `96` column
groups. -/
theorem evenCenterBlock_43 : ∀ g : Fin 10, ∀ gB : Fin 96,
    evenCenterBlock (86 + g.val) gB = true := by
  cega [fast, batch := 96]

end NavierStokes.Nonuniqueness.Exact.November
