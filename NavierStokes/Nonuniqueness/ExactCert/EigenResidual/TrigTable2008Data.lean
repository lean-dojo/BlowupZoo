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
# The trigonometric table at the nodes `k π / 4016`

## Motivation

The period rule for the residual of the November eigenpair has the 8032 nodes `j π / 4016`
in `β`. The row program reads `2^62 cos` and `2^62 sin` of the multiples of `π / 4016` from a
table. Which table?

## The idea

The table `trigTable 2008 62` of SymLean, computed once during elaboration and kept as a packed
literal of 16066 words of 64 bits. The nodes in `θ` keep the table of mesh 1410 of the
certificate of the profile.

## Main results

* `trigTableLiteral2008`, `trigTableWords2008` (one example, `N = 2008`): the packed words and
  the lookup tree that the row program reads.

## Relations

The words are `CAS.Numerics.trigTableWord 2008 62` (staged in `Upstream/`). The (4.65)
certificate has the table of mesh 1410 (`ExactCert/Residual/TrigTable1410Data.lean`).
`EigenResidual.RowBounds` reads the literal.

## What stays open

Nothing is proved here; this module only stores the words. The check of every entry against
`trigTable 2008 62` is `trigTableWords2008_eq` (`EigenResidual.TrigTable2008`).

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The packed words of `trigTable 2008 62`: 8033 pairs, cosine then sine, each plus `2^63`. -/
def trigTableLiteral2008 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 2008 + 1)) (trigTableWord 2008 62))

/-- The stored table as a lookup tree. -/
def trigTableWords2008 : Binary64WordTree (2 * (4 * 2008 + 1)) :=
  Binary64WordTree.ofPacked 64 (2 * (4 * 2008 + 1)) trigTableLiteral2008

end NavierStokes.Nonuniqueness.Exact.EigenResidual
