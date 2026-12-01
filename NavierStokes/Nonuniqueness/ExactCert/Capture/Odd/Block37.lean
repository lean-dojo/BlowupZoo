/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Rows
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block33
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Rows

/-!
# The odd centre against the certified entries, row groups `66` to `67`

## Motivation

Are the stored centre entries of the modes `1064` to `1092` the roundings of the certified entries
of the November matrix?

## The idea

For each of these row groups and each of the `95` column groups the kernel reads the block from
its tile literal and tests `|m_a m_b E_ab - c_ab 2 ^ 149| ≤ 2 ^ 148` for every pair of modes.

## Main results

* `oddCenterBlock_37` (one example, the November `Q`).

## Relations

`oddCenterBlock` (`Rows.lean`); `Blocks.lean` collects the shards. The import of an earlier shard
only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of the row groups `66 + g`, `g < 2`, against all `95` column
groups. -/
theorem oddCenterBlock_37 : ∀ g : Fin 2, ∀ gB : Fin 95,
    oddCenterBlock (66 + g.val) gB = true := by
  cega [fast, batch := 95]

end NavierStokes.Nonuniqueness.Exact.November
