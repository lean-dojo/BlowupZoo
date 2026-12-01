/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks0
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks1
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks2
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks3
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks4
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks5
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks6
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothChecks7

/-!
# Every stored sawtooth word sum of the mesh 2008 is checked

## Motivation

The weights of an interval between two nodes of the mesh `2008` read the stored row
`sawtoothRow` at two points. Is every stored number the word sum of its point?

## The idea

Yes: the tests of the 8 blocks (`SawtoothChecks0.lean` to `SawtoothChecks7.lean`)
cover the 8032 points, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `sawtoothRow_check` (one example, the mesh `2008`): every point `m < 8032` passes
  `sawtoothRowTest`.
* `sawtoothWordSum_eq_sawtoothRow`: for every `m < 8032`, the word sum of the point is the
  stored number, the hypothesis of `intervalPeriodWeight_nodes_mem`.

## Relations

`sawtoothRowTest` (`SawtoothRow.lean`), `sawtoothWordSum_eq_of_test`
(`SawtoothPrograms.lean`), `CAS.Numerics.rangeAll_append`, `forall_of_rangeAll` (SymLean).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- **Every point passes the test**: for every `m < 8032` the stored number `sawtoothRow m`
is the sawtooth word sum of the point, evaluated by the kernel. -/
theorem sawtoothRow_check : ∀ m : Fin 8032, sawtoothRowTest m = true := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 2008 := rangeAll_append sawtoothRow_block0 sawtoothRow_block1
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 2008 := rangeAll_append sawtoothRow_block2 sawtoothRow_block3
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 2008 := rangeAll_append sawtoothRow_block4 sawtoothRow_block5
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 2008 := rangeAll_append sawtoothRow_block6 sawtoothRow_block7
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 4016 := rangeAll_append h0 h1
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 4016 := rangeAll_append h2 h3
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 8032 := rangeAll_append h4 h5
  exact forall_of_rangeAll h6

/-- The word sum of every point `m < 8032` is the stored number of the point. -/
theorem sawtoothWordSum_eq_sawtoothRow {m : ℕ} (hm : m < 8032) :
    sawtoothWordSum 2008 trigTableLiteral2008 8 m = sawtoothRow m :=
  sawtoothWordSum_eq_of_test (sawtoothRow_check ⟨m, hm⟩)

end NavierStokes.Nonuniqueness.Exact.OddPairing
