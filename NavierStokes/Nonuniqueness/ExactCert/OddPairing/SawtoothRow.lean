/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows0
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows1
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows2
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows3
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows4
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows5
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows6
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRows7

/-!
# The stored row of the sawtooth word sums of the mesh 2008

## Motivation

The weights of an interval between two nodes read two sawtooth word sums each. A sum of 4016
terms is too slow to run again in every sum over the nodes that reads a weight. Where is the
stored sum of a point, and what does the kernel test?

## The idea

The 8032 stored sums sit in 8 blocks of 1004 points. `sawtoothRow m` selects the
block of the point `m` and reads its slot of 96 bits. The test of a point evaluates
`sawtoothWordSum 2008 trigTableLiteral2008 8 m` from the table of the mesh and compares it
with the stored number (`sawtoothTest`).

## Main results

For one example, the mesh `2008` with 8 guard bits.

* `sawtoothRow`: the stored sum of a point `m < 8032`.
* `sawtoothRowTest`: the kernel test of a point.

## Relations

`sawtoothTest`, `sawtoothWordSum_eq_of_test` (`SawtoothPrograms.lean`),
`intervalPeriodWeight_nodes_mem` (`SawtoothWeights.lean`); the blocks `sawtoothLit0` to
`sawtoothLit7` (`SawtoothRows0.lean` to `SawtoothRows7.lean`); the tests are in
`SawtoothChecks0.lean` to `SawtoothChecks7.lean`, and `SawtoothAll.lean` joins them.

## What stays open

Nothing is proved here about the stored numbers.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The stored sawtooth word sum of the point `m < 8032` of the mesh `2008`. -/
def sawtoothRow (m : ℕ) : ℕ :=
  cond (Nat.blt m 1004) (slot 96 (Nat.sub m 0) sawtoothLit0)
    (cond (Nat.blt m 2008) (slot 96 (Nat.sub m 1004) sawtoothLit1)
    (cond (Nat.blt m 3012) (slot 96 (Nat.sub m 2008) sawtoothLit2)
    (cond (Nat.blt m 4016) (slot 96 (Nat.sub m 3012) sawtoothLit3)
    (cond (Nat.blt m 5020) (slot 96 (Nat.sub m 4016) sawtoothLit4)
    (cond (Nat.blt m 6024) (slot 96 (Nat.sub m 5020) sawtoothLit5)
    (cond (Nat.blt m 7028) (slot 96 (Nat.sub m 6024) sawtoothLit6)
    (slot 96 (Nat.sub m 7028) sawtoothLit7)))))))

/-- The kernel test of the point `m`: the stored number is the word sum of the point, computed
from the table of the mesh `2008` with 8 guard bits. -/
def sawtoothRowTest (m : ℕ) : Bool :=
  sawtoothTest 2008 trigTableLiteral2008 8 sawtoothRow m

end NavierStokes.Nonuniqueness.Exact.OddPairing
