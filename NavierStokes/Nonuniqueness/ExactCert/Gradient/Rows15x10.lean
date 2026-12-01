/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows15x04
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 15: rows 960 to 1054

## Motivation

Do the node tests of the gradient of field 15 of the November data pass on these rows?

## The idea

Yes. For each row `β = 2 a π / 2820`, `480 ≤ a ≤ 527`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 15 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows15x04` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows15x10` (one example): the rows of the range.

## Relations

The test is `fieldRowCheck` of `Checks.lean`, which is level 8's
`FiniteRank.gradientTraceNodesCheck` for one field. `Rows.lean` joins the ranges.

## What stays open

Nothing here. Written by `Computation/Exact/generate-gradient.py`; do not edit.
-/

@[expose] public section

-- checked one declaration after the other, to keep the peak memory at that of one
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.Gradient

open CAS.Numerics

/-- The node tests of field `15` pass on the rows `480 ≤ a < 496` of its 706 tested rows. -/
theorem rows15x10_0 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 15 a = true) 480 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `15` pass on the rows `496 ≤ a < 512` of its 706 tested rows. -/
theorem rows15x10_1 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 15 a = true) 496 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `15` pass on the rows `512 ≤ a < 528` of its 706 tested rows. -/
theorem rows15x10_2 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 15 a = true) 512 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `15` pass on the rows `480 ≤ a < 528` of its 706 tested rows. -/
theorem rows15x10 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 15 a = true) 480 48 := by
  have h1 : RangeAll (fun a : Fin 706 ↦ fieldRowCheck 15 a = true)
      480 32 :=
    rangeAll_append rows15x10_0 rows15x10_1
  exact rangeAll_append h1 rows15x10_2

end NavierStokes.Nonuniqueness.Exact.Gradient
