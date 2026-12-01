/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Rows
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block16
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Rows

/-!
# The even centre against the certified entries, row groups `31` to `37`

## Motivation

Are the stored centre entries of the modes `574` to `610` the roundings of the certified entries
of the November matrix?

## The idea

For each of these row groups and each of the `96` column groups the kernel reads the block from
its tile literal and tests `|m_a m_b E_ab - c_ab 2 ^ 147| ≤ 2 ^ 146` for every pair of modes.

## Main results

* `evenCenterBlock_20` (one example, the November `Q`).

## Relations

`evenCenterBlock` (`Rows.lean`); `Blocks.lean` collects the shards. The import of an earlier shard
only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of the row groups `31 + g`, `g < 7`, against all `96` column
groups. -/
theorem evenCenterBlock_20 : ∀ g : Fin 7, ∀ gB : Fin 96,
    evenCenterBlock (31 + g.val) gB = true := by
  cega [fast, batch := 96]

end NavierStokes.Nonuniqueness.Exact.November
