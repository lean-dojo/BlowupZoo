/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.TrigTableLiteral
public import CAS.Numerics.Binary64
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedSlots
meta import CAS.Numerics.PackedSlots
meta import Upstream.SymLean.Numerics.TrigTableLiteral

/-!
# The trigonometric table at the nodes `k π / 2820`

## Motivation

The exact rule for the residual of the November profile, with 700 radial and 350 angular modes,
integrates on 1411 nodes in each variable, `j π / 2820`. The row program reads
`2^62 cos` and `2^62 sin` of the multiples of `π / 2820` from a table. Which table?

## The idea

The table `trigTable 1410 62` of SymLean, computed once during elaboration and kept as a packed
literal of 11282 words of 64 bits. One table serves both variables, since the two rules have
the same nodes.

## Main results

* `trigTableLiteral1410`, `trigTableWords1410` (one example, `N = 1410`): the packed words and
  the lookup tree that the row program reads.

## Relations

The words are `CAS.Numerics.trigTableWord 1410 62` (staged in `Upstream/`). Level 8 has such
tables for `N = 606`, `612` and `2406`, read from files (`Profile/TrigTableData.lean`). The
check of every entry against `trigTable 1410 62` is in `TrigTable1410.lean`.

## What stays open

Nothing is proved here; this module only stores the words.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics

/-- The packed words of `trigTable 1410 62`: 5641 pairs, cosine then sine, each plus `2^63`. -/
def trigTableLiteral1410 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 1410 + 1)) (trigTableWord 1410 62))

/-- The stored table as a lookup tree. -/
def trigTableWords1410 : Binary64WordTree (2 * (4 * 1410 + 1)) :=
  Binary64WordTree.ofPacked 64 (2 * (4 * 1410 + 1)) trigTableLiteral1410

end NavierStokes.Nonuniqueness.Exact.Residual
