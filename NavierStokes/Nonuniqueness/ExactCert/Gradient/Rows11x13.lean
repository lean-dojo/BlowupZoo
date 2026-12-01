/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows11x07
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 11: rows 1248 to 1342

## Motivation

Do the node tests of the gradient of field 11 of the November data pass on these rows?

## The idea

Yes. For each row `β = 2 a π / 2820`, `624 ≤ a ≤ 671`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 11 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows11x07` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows11x13` (one example): the rows of the range.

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

/-- The node tests of field `11` pass on the rows `624 ≤ a < 640` of its 706 tested rows. -/
theorem rows11x13_0 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 11 a = true) 624 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `11` pass on the rows `640 ≤ a < 656` of its 706 tested rows. -/
theorem rows11x13_1 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 11 a = true) 640 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `11` pass on the rows `656 ≤ a < 672` of its 706 tested rows. -/
theorem rows11x13_2 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 11 a = true) 656 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `11` pass on the rows `624 ≤ a < 672` of its 706 tested rows. -/
theorem rows11x13 :
    RangeAll (fun a : Fin 706 ↦ fieldRowCheck 11 a = true) 624 48 := by
  have h1 : RangeAll (fun a : Fin 706 ↦ fieldRowCheck 11 a = true)
      624 32 :=
    rangeAll_append rows11x13_0 rows11x13_1
  exact rangeAll_append h1 rows11x13_2

end NavierStokes.Nonuniqueness.Exact.Gradient
