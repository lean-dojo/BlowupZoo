/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Rows
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block25
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Rows

/-!
# The odd centre against the certified entries, row groups `55` to `55`

## Motivation

Are the stored centre entries of the modes `843` to `866` the roundings of the certified entries
of the November matrix?

## The idea

For each of these row groups and each of the `95` column groups the kernel reads the block from
its tile literal and tests `|m_a m_b E_ab - c_ab 2 ^ 149| ≤ 2 ^ 148` for every pair of modes.

## Main results

* `oddCenterBlock_29` (one example, the November `Q`).

## Relations

`oddCenterBlock` (`Rows.lean`); `Blocks.lean` collects the shards. The import of an earlier shard
only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of the row groups `55 + g`, `g < 1`, against all `95` column
groups. -/
theorem oddCenterBlock_29 : ∀ g : Fin 1, ∀ gB : Fin 95,
    oddCenterBlock (55 + g.val) gB = true := by
  cega [fast, batch := 95]

end NavierStokes.Nonuniqueness.Exact.November
