/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows12x09
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 13: rows 0 to 141

## Motivation

Do the node tests of the gradient of field 13 of the November data pass on these rows?

## The idea

Yes. For each row `β = 3 a π / 2820`, `0 ≤ a ≤ 47`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 13 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows12x09` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows13x00` (one example): the rows of the range.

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

/-- The node tests of field `13` pass on the rows `0 ≤ a < 16` of its 471 tested rows. -/
theorem rows13x00_0 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 13 a = true) 0 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `13` pass on the rows `16 ≤ a < 32` of its 471 tested rows. -/
theorem rows13x00_1 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 13 a = true) 16 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `13` pass on the rows `32 ≤ a < 48` of its 471 tested rows. -/
theorem rows13x00_2 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 13 a = true) 32 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `13` pass on the rows `0 ≤ a < 48` of its 471 tested rows. -/
theorem rows13x00 :
    RangeAll (fun a : Fin 471 ↦ fieldRowCheck 13 a = true) 0 48 := by
  have h1 : RangeAll (fun a : Fin 471 ↦ fieldRowCheck 13 a = true)
      0 32 :=
    rangeAll_append rows13x00_0 rows13x00_1
  exact rangeAll_append h1 rows13x00_2

end NavierStokes.Nonuniqueness.Exact.Gradient
