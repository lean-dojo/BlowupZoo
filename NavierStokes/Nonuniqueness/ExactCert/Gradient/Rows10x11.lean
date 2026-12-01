/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows10x05
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 10: rows 1056 to 1150

## Motivation

Do the node tests of the gradient of field 10 of the November data pass on these rows?

## The idea

Yes. For each row `β = 2 a π / 2820`, `528 ≤ a ≤ 575`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 10 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows10x05` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows10x11` (one example): the rows of the range.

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

/-- The node tests of field `10` pass on the rows `528 ≤ a < 544` of its 706 tested rows. -/
theorem rows10x11_0 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 10 a = true) 528 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `10` pass on the rows `544 ≤ a < 560` of its 706 tested rows. -/
theorem rows10x11_1 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 10 a = true) 544 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `10` pass on the rows `560 ≤ a < 576` of its 706 tested rows. -/
theorem rows10x11_2 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 10 a = true) 560 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `10` pass on the rows `528 ≤ a < 576` of its 706 tested rows. -/
theorem rows10x11 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 10 a = true) 528 48 := by
  have h1 : RangeAll (fun a : Fin 706 ↦ fieldRowCheck 10 a = true)
      528 32 :=
    rangeAll_append rows10x11_0 rows10x11_1
  exact rangeAll_append h1 rows10x11_2

end NavierStokes.Nonuniqueness.Exact.Gradient
