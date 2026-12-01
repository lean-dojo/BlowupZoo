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
# The stored table of cosines and sines at the nodes `k π / 2424`

## Motivation

The Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) is a sum over the rows `β_i = i π / 2424`, `1 ≤ i ≤ 1211`, of the exact period rule
(`Exact/Transport/RawForcing.lean`). Which stored numbers give the cosines and sines at these
nodes to the row programs?

## The idea

The table `trigTable 1212 62` of SymLean has, for `0 ≤ k ≤ 4 · 1212`, integers within one unit
of `2⁶² cos (k π / 2424)` and `2⁶² sin (k π / 2424)`. Its 4849 pairs are stored as one number,
64 bits a word with the offset `2⁶³`, computed by compiled code when this module is elaborated.
Nothing is trusted in that step: `TrigTable1212.lean` lets the kernel compute every entry and
compare.

## Main results

Definitions only (one example, the mesh `1212`).

* `trigTableLiteral1212`: the packed words.
* `trigTableWords1212`: the same table as a lookup tree.

## Relations

`trigTableWord` (staged, `Upstream/SymLean/Numerics/TrigTableLiteral.lean`) is the word of an
entry; the twin for the mesh `1410` is `ExactCert/Residual/TrigTable1410Data.lean`, and level 8
stores its tables for the meshes `606` and `612` in `Profile/TrigTableData.lean`. The check of
every entry against `trigTable 1212 62` is in `TrigTable1212.lean`.

## What stays open

Nothing is proved here; this module only stores the words.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The packed words of `trigTable 1212 62`: 4849 pairs, cosine then sine, each plus `2^63`. -/
def trigTableLiteral1212 : ℕ :=
  nat_literal% (packSlots 64 (2 * (4 * 1212 + 1)) (trigTableWord 1212 62))

/-- The stored table as a lookup tree. -/
def trigTableWords1212 : Binary64WordTree (2 * (4 * 1212 + 1)) :=
  Binary64WordTree.ofPacked 64 (2 * (4 * 1212 + 1)) trigTableLiteral1212

end NavierStokes.Nonuniqueness.Exact.November
