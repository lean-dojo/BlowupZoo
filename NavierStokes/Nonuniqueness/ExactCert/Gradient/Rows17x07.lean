/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows17x01
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 17: rows 1008 to 1149

## Motivation

Do the node tests of the gradient of field 17 of the November data pass on these rows?

## The idea

Yes. For each row `β = 3 a π / 2820`, `336 ≤ a ≤ 383`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 17 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows17x01` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows17x07` (one example): the rows of the range.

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

/-- The node tests of field `17` pass on the rows `336 ≤ a < 352` of its 471 tested rows. -/
theorem rows17x07_0 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 17 a = true) 336 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `17` pass on the rows `352 ≤ a < 368` of its 471 tested rows. -/
theorem rows17x07_1 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 17 a = true) 352 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `17` pass on the rows `368 ≤ a < 384` of its 471 tested rows. -/
theorem rows17x07_2 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 17 a = true) 368 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `17` pass on the rows `336 ≤ a < 384` of its 471 tested rows. -/
theorem rows17x07 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 17 a = true) 336 48 := by
  have h1 : RangeAll (fun a : Fin 471 ↦ fieldRowCheck 17 a = true)
      336 32 :=
    rangeAll_append rows17x07_0 rows17x07_1
  exact rangeAll_append h1 rows17x07_2

end NavierStokes.Nonuniqueness.Exact.Gradient
