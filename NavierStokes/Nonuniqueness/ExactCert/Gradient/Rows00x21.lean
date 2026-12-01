/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows00x15
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks -- shake: keep

/-!
# Node tests of the gradient of the even inverse field 0: rows 1008 to 1055

## Motivation

Do the node tests of the gradient of field 0 of the November data pass on these rows?

## The idea

Yes. For each row `β = a π / 2820`, `1008 ≤ a ≤ 1055`, the kernel forms the ten factor rows of the
gradient at the 613 nodes in `θ`, assembles the node matrices and compares the sum of their nine
squared entries with `sigma 0 ^ 2`. The rows are checked in batches of 4, at most 16 rows in a
declaration, one declaration after the other. This module imports `Rows00x15` only to be built after
it: a row test holds several gigabytes in the kernel, and the chains of modules bound the number of
tests that run at the same time.

## Main results

* `rows00x21` (one example): the rows of the range.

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

/-- The node tests of field `0` pass on the rows `1008 ≤ a < 1024` of its 1411 tested rows. -/
theorem rows00x21_0 :
    RangeAll (fun a : Fin 1411 ↦ fieldRowCheck 0 a = true) 1008 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `0` pass on the rows `1024 ≤ a < 1040` of its 1411 tested rows. -/
theorem rows00x21_1 :
    RangeAll (fun a : Fin 1411 ↦ fieldRowCheck 0 a = true) 1024 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `0` pass on the rows `1040 ≤ a < 1056` of its 1411 tested rows. -/
theorem rows00x21_2 :
    RangeAll (fun a : Fin 1411 ↦ fieldRowCheck 0 a = true) 1040 16 := by
  unfold RangeAll
  cega [fast, batch := 4]

/-- The node tests of field `0` pass on the rows `1008 ≤ a < 1056` of its 1411 tested rows. -/
theorem rows00x21 :
    RangeAll (fun a : Fin 1411 ↦ fieldRowCheck 0 a = true) 1008 48 := by
  have h1 : RangeAll (fun a : Fin 1411 ↦ fieldRowCheck 0 a = true)
      1008 32 :=
    rangeAll_append rows00x21_0 rows00x21_1
  exact rangeAll_append h1 rows00x21_2

end NavierStokes.Nonuniqueness.Exact.Gradient
