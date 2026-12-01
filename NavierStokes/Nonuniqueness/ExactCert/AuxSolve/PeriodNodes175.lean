/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes163
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5600 to 5631 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5600 ≤ a ≤ 5631`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `163` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds175`: the stored words of the 32 nodes.
* `periodNodeOk_node5600` to `periodNodeOk_node5631`: one node each.
* `periodNodeOk_block175`: the 32 nodes together.

## Relations

The test is `periodNodeOk` of `ExactCert/AuxSolve/PeriodCheck.lean`. The stored words come from
a computation in floating point that is not trusted: a word that is wrong fails the test.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-solve-period.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The stored words of the nodes `5600` to `5631`: four words of 64 bits a node, a node a line. -/
def periodBounds175 : List ℕ := [
  0x000000a6eec946a7, 0x000000a6eed5da3f, 0x0000000008e3cdf7, 0x00000000003ee1f9,
  0x000000a5fab9262b, 0x000000a5fac5b9c3, 0x0000000008c02b1e, 0x00000000003ee1f9,
  0x000000a5091099bf, 0x000000a5091d2d57, 0x00000000089d1454, 0x00000000003ee1f9,
  0x000000a419fbbf73, 0x000000a41a08530b, 0x00000000087a8337, 0x00000000003ee1f9,
  0x000000a32d4ee6bd, 0x000000a32d5b7a55, 0x00000000085871bf, 0x00000000003ee1f8,
  0x000000a242907191, 0x000000a2429d0529, 0x000000000836db1e, 0x00000000003ee1f8,
  0x000000a15913b5ea, 0x000000a159204982, 0x000000000815bc5e, 0x00000000003ee1f8,
  0x000000a0701ee64f, 0x000000a0702b79e7, 0x0000000007f51493, 0x00000000003ee1f8,
  0x0000009f87139094, 0x0000009f8720242c, 0x0000000007d4e499, 0x00000000003ee1f8,
  0x0000009e9d90baa5, 0x0000009e9d9d4e3d, 0x0000000007b52e7c, 0x00000000003ee1f8,
  0x0000009db3872e6d, 0x0000009db393c205, 0x000000000795f493, 0x00000000003ee1f7,
  0x0000009cc93bb692, 0x0000009cc9484a2a, 0x00000000077738a1, 0x00000000003ee1f7,
  0x0000009bdf37175e, 0x0000009bdf43aaf6, 0x000000000758fb0a, 0x00000000003ee1f7,
  0x0000009af62780be, 0x0000009af6341456, 0x00000000073b3a68, 0x00000000003ee1f7,
  0x0000009a0eba3ba9, 0x0000009a0ec6cf41, 0x00000000071df381, 0x00000000003ee1f7,
  0x000000992975dfac, 0x0000009929827344, 0x000000000701219d, 0x00000000003ee1f7,
  0x00000098469d2d24, 0x0000009846a9c0bc, 0x0000000006e4bf3f, 0x00000000003ee1f7,
  0x000000976620cc0f, 0x00000097662d5fa7, 0x0000000006c8c6f7, 0x00000000003ee1f7,
  0x0000009687a2fe5e, 0x0000009687af91f6, 0x0000000006ad343d, 0x00000000003ee1f7,
  0x00000095aa8c6e58, 0x00000095aa9901f0, 0x000000000692040f, 0x00000000003ee1f6,
  0x00000094ce2d7999, 0x00000094ce3a0d31, 0x000000000677353b, 0x00000000003ee1f6,
  0x00000093f1e49045, 0x00000093f1f123dd, 0x00000000065cc843, 0x00000000003ee1f6,
  0x0000009315412525, 0x00000093154db8bd, 0x000000000642bee8, 0x00000000003ee1f6,
  0x00000092381b8646, 0x00000092382819df, 0x0000000006291b6b, 0x00000000003ee1f6,
  0x000000915a9c8a28, 0x000000915aa91dc0, 0x00000000060fdfbe, 0x00000000003ee1f6,
  0x000000907d33a3c4, 0x000000907d40375c, 0x0000000005f70cc7, 0x00000000003ee1f6,
  0x0000008fa07dc7c3, 0x0000008fa08a5b5b, 0x0000000005dea1e5, 0x00000000003ee1f6,
  0x0000008ec522c101, 0x0000008ec52f5499, 0x0000000005c69cc8, 0x00000000003ee1f6,
  0x0000008debb08238, 0x0000008debbd15d0, 0x0000000005aef9ad, 0x00000000003ee1f6,
  0x0000008d147c59c2, 0x0000008d1488ed5a, 0x000000000597b3ea, 0x00000000003ee1f5,
  0x0000008c3f90a106, 0x0000008c3f9d349e, 0x000000000580c6a8, 0x00000000003ee1f5,
  0x0000008b6caad3d4, 0x0000008b6cb7676c, 0x00000000056a2da9, 0x00000000003ee1f5]

/-- The node `a = 5600` passes its test. -/
theorem periodNodeOk_node5600 : periodNodeOk periodBounds175 5600 = true := by
  cega

/-- The node `a = 5601` passes its test. -/
theorem periodNodeOk_node5601 : periodNodeOk periodBounds175 5601 = true := by
  cega

/-- The node `a = 5602` passes its test. -/
theorem periodNodeOk_node5602 : periodNodeOk periodBounds175 5602 = true := by
  cega

/-- The node `a = 5603` passes its test. -/
theorem periodNodeOk_node5603 : periodNodeOk periodBounds175 5603 = true := by
  cega

/-- The node `a = 5604` passes its test. -/
theorem periodNodeOk_node5604 : periodNodeOk periodBounds175 5604 = true := by
  cega

/-- The node `a = 5605` passes its test. -/
theorem periodNodeOk_node5605 : periodNodeOk periodBounds175 5605 = true := by
  cega

/-- The node `a = 5606` passes its test. -/
theorem periodNodeOk_node5606 : periodNodeOk periodBounds175 5606 = true := by
  cega

/-- The node `a = 5607` passes its test. -/
theorem periodNodeOk_node5607 : periodNodeOk periodBounds175 5607 = true := by
  cega

/-- The node `a = 5608` passes its test. -/
theorem periodNodeOk_node5608 : periodNodeOk periodBounds175 5608 = true := by
  cega

/-- The node `a = 5609` passes its test. -/
theorem periodNodeOk_node5609 : periodNodeOk periodBounds175 5609 = true := by
  cega

/-- The node `a = 5610` passes its test. -/
theorem periodNodeOk_node5610 : periodNodeOk periodBounds175 5610 = true := by
  cega

/-- The node `a = 5611` passes its test. -/
theorem periodNodeOk_node5611 : periodNodeOk periodBounds175 5611 = true := by
  cega

/-- The node `a = 5612` passes its test. -/
theorem periodNodeOk_node5612 : periodNodeOk periodBounds175 5612 = true := by
  cega

/-- The node `a = 5613` passes its test. -/
theorem periodNodeOk_node5613 : periodNodeOk periodBounds175 5613 = true := by
  cega

/-- The node `a = 5614` passes its test. -/
theorem periodNodeOk_node5614 : periodNodeOk periodBounds175 5614 = true := by
  cega

/-- The node `a = 5615` passes its test. -/
theorem periodNodeOk_node5615 : periodNodeOk periodBounds175 5615 = true := by
  cega

/-- The node `a = 5616` passes its test. -/
theorem periodNodeOk_node5616 : periodNodeOk periodBounds175 5616 = true := by
  cega

/-- The node `a = 5617` passes its test. -/
theorem periodNodeOk_node5617 : periodNodeOk periodBounds175 5617 = true := by
  cega

/-- The node `a = 5618` passes its test. -/
theorem periodNodeOk_node5618 : periodNodeOk periodBounds175 5618 = true := by
  cega

/-- The node `a = 5619` passes its test. -/
theorem periodNodeOk_node5619 : periodNodeOk periodBounds175 5619 = true := by
  cega

/-- The node `a = 5620` passes its test. -/
theorem periodNodeOk_node5620 : periodNodeOk periodBounds175 5620 = true := by
  cega

/-- The node `a = 5621` passes its test. -/
theorem periodNodeOk_node5621 : periodNodeOk periodBounds175 5621 = true := by
  cega

/-- The node `a = 5622` passes its test. -/
theorem periodNodeOk_node5622 : periodNodeOk periodBounds175 5622 = true := by
  cega

/-- The node `a = 5623` passes its test. -/
theorem periodNodeOk_node5623 : periodNodeOk periodBounds175 5623 = true := by
  cega

/-- The node `a = 5624` passes its test. -/
theorem periodNodeOk_node5624 : periodNodeOk periodBounds175 5624 = true := by
  cega

/-- The node `a = 5625` passes its test. -/
theorem periodNodeOk_node5625 : periodNodeOk periodBounds175 5625 = true := by
  cega

/-- The node `a = 5626` passes its test. -/
theorem periodNodeOk_node5626 : periodNodeOk periodBounds175 5626 = true := by
  cega

/-- The node `a = 5627` passes its test. -/
theorem periodNodeOk_node5627 : periodNodeOk periodBounds175 5627 = true := by
  cega

/-- The node `a = 5628` passes its test. -/
theorem periodNodeOk_node5628 : periodNodeOk periodBounds175 5628 = true := by
  cega

/-- The node `a = 5629` passes its test. -/
theorem periodNodeOk_node5629 : periodNodeOk periodBounds175 5629 = true := by
  cega

/-- The node `a = 5630` passes its test. -/
theorem periodNodeOk_node5630 : periodNodeOk periodBounds175 5630 = true := by
  cega

/-- The node `a = 5631` passes its test. -/
theorem periodNodeOk_node5631 : periodNodeOk periodBounds175 5631 = true := by
  cega

/-- The nodes `5600 ≤ a ≤ 5631` pass their tests. -/
theorem periodNodeOk_block175 (a : ℕ) (h₁ : 5600 ≤ a) (h₂ : a < 5632) :
    periodNodeOk periodBounds175 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5600, periodNodeOk_node5601, periodNodeOk_node5602, periodNodeOk_node5603,
    periodNodeOk_node5604, periodNodeOk_node5605, periodNodeOk_node5606, periodNodeOk_node5607,
    periodNodeOk_node5608, periodNodeOk_node5609, periodNodeOk_node5610, periodNodeOk_node5611,
    periodNodeOk_node5612, periodNodeOk_node5613, periodNodeOk_node5614, periodNodeOk_node5615,
    periodNodeOk_node5616, periodNodeOk_node5617, periodNodeOk_node5618, periodNodeOk_node5619,
    periodNodeOk_node5620, periodNodeOk_node5621, periodNodeOk_node5622, periodNodeOk_node5623,
    periodNodeOk_node5624, periodNodeOk_node5625, periodNodeOk_node5626, periodNodeOk_node5627,
    periodNodeOk_node5628, periodNodeOk_node5629, periodNodeOk_node5630, periodNodeOk_node5631]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
