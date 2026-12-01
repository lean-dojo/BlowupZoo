/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothPrograms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating this stored block.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothPrograms -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data -- shake: keep

/-!
# The stored sawtooth word sums of the mesh 2008, points 1004 to 2007

## Motivation

Which numbers do the weights of an interval between two nodes of the mesh `2008` read as the
sawtooth word sums of the points `m π / 4016`, `1004 ≤ m ≤ 2007`?

## The idea

The word sum of a point is `sawtoothWordSum 2008 trigTableLiteral2008 8 m`, a sum of 4016
rounded quotients of the stored sine words, below `2^80`. The block holds the 1004 sums of
its points in slots of 96 bits. It is one literal, computed from the definition by compiled
code when this module is elaborated (`nat_literal%`). The literal proves nothing: the kernel
evaluates the sum of every point again in `SawtoothChecks1.lean`.

## Main results

* `sawtoothLit1` (one example, the mesh `2008` with 8 guard bits): the block.

## Relations

`sawtoothWordSum` (`SawtoothPrograms.lean`), `EigenResidual.trigTableLiteral2008`
(`ExactCert/EigenResidual/TrigTable2008Data.lean`). `SawtoothRow.lean` selects the block of a
point. The stored weights of the quarter period are kept the same way
(`ExactCert/EigenResidual/PeriodWeightRows0.lean`).

## What stays open

The stored numbers are not shown here to be the word sums: that is the test of
`SawtoothChecks1.lean`.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The stored sawtooth word sums of the points `1004` to `2007`: the slot `m - 1004` of 96
bits is `sawtoothWordSum 2008 trigTableLiteral2008 8 m`. -/
def sawtoothLit1 : ℕ :=
  nat_literal% (packSlots 96 1004
    (fun s ↦ sawtoothWordSum 2008 trigTableLiteral2008 8 (Nat.add 1004 s)))

end NavierStokes.Nonuniqueness.Exact.OddPairing
