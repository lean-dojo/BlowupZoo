/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes224
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7552 to 7583 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7552 ≤ a ≤ 7583`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `224` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds236`: the stored words of the 32 nodes.
* `periodNodeOk_node7552` to `periodNodeOk_node7583`: one node each.
* `periodNodeOk_block236`: the 32 nodes together.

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

/-- The stored words of the nodes `7552` to `7583`: four words of 64 bits a node, a node a line. -/
def periodBounds236 : List ℕ := [
  0x0004051e1fd48c57, 0x0004051e1fe11fef, 0x000000442c509592, 0x0000000115262dbf,
  0x000406ec08954977, 0x000406ec08a1dd0f, 0x00000042b97a0dc9, 0x000000010b4d689b,
  0x000408b0d20bcf57, 0x000408b0d21862ef, 0x00000041504c9199, 0x0000000101c209a8,
  0x00040a6d8547e449, 0x00040a6d855477e1, 0x0000003ff08d3f8d, 0x00000000f882519b,
  0x00040c2325f5828e, 0x00040c2326021626, 0x0000003e9a01d10b, 0x00000000ef8c86d1,
  0x00040dd2a3e07f50, 0x00040dd2a3ed12e8, 0x0000003d4c70e9b8, 0x00000000e6def15e,
  0x00040f7cd616bcea, 0x00040f7cd6235082, 0x0000003c07a277fd, 0x00000000de77d8e2,
  0x000411228037b83c, 0x0004112280444bd4, 0x0000003acb600ffa, 0x00000000d655849f,
  0x000412c460504481, 0x000412c4605cd819, 0x0000003997752bc0, 0x00000000ce763da6,
  0x00041463420013dd, 0x00041463420ca775, 0x000000386baf41e5, 0x00000000c6d852ab,
  0x0004160012bb63b6, 0x0004160012c7f74e, 0x0000003747ddacc2, 0x00000000bf7a1c8d,
  0x0004179bf2ceb613, 0x0004179bf2db49ab, 0x000000362bd16710, 0x00000000b85a0291,
  0x000419383f6593e5, 0x000419383f72277d, 0x00000035175cabb7, 0x00000000b1767d56,
  0x00041ad6933b048b, 0x00041ad693479823, 0x000000340a528ca5, 0x00000000aace17c8,
  0x00041c78bda4dce1, 0x00041c78bdb17079, 0x0000003304869637, 0x00000000a45f6de2,
  0x00041e20b1eee61a, 0x00041e20b1fb79b2, 0x0000003205cc91ac, 0x000000009e29296e,
  0x00041fd072d76703, 0x00041fd072e3fa9b, 0x000000310df8721c, 0x000000009829fd7c,
  0x00042189fedd2f86, 0x00042189fee9c31e, 0x000000301cde6e30, 0x000000009260a186,
  0x0004234f41acedd1, 0x0004234f41b98169, 0x0000002f32533f18, 0x000000008ccbcd48,
  0x000425220d89ce97, 0x000425220d96622f, 0x0000002e4e2c756b, 0x00000000876a3625,
  0x000427041d933004, 0x000427041d9fc39c, 0x0000002d7040d017, 0x00000000823a8eac,
  0x000428f71fda95dd, 0x000428f71fe72975, 0x0000002c98688189, 0x000000007d3b8843,
  0x00042afcc4bcb472, 0x00042afcc4c9480a, 0x0000002bc67d5355, 0x00000000786bd697,
  0x00042d16d001adfa, 0x00042d16d00e4192, 0x0000002afa5aa025, 0x0000000073ca3402,
  0x00042f4727efdd1b, 0x00042f4727fc70b3, 0x0000002a33dd24f9, 0x000000006f5565fa,
  0x0004318fdec5828f, 0x0004318fded21627, 0x0000002972e2b36e, 0x000000006b0c406a,
  0x000433f3340f3c97, 0x000433f3341bd02f, 0x00000028b749d54b, 0x0000000066eda74e,
  0x000436738d07d38d, 0x000436738d146725, 0x0000002800f17496, 0x0000000062f88e16,
  0x00043913654ff701, 0x00043913655c8a99, 0x000000274fb89a15, 0x000000005f2bf506,
  0x00043bd53b4691d8, 0x00043bd53b532570, 0x00000026a37e4f1c, 0x000000005b86e504,
  0x00043ebb7c750863, 0x00043ebb7c819bfb, 0x00000025fc21a7a7, 0x0000000058086ad7,
  0x000441c87674d64f, 0x000441c8768169e7, 0x000000255981f125, 0x0000000054af92c6]

/-- The node `a = 7552` passes its test. -/
theorem periodNodeOk_node7552 : periodNodeOk periodBounds236 7552 = true := by
  cega

/-- The node `a = 7553` passes its test. -/
theorem periodNodeOk_node7553 : periodNodeOk periodBounds236 7553 = true := by
  cega

/-- The node `a = 7554` passes its test. -/
theorem periodNodeOk_node7554 : periodNodeOk periodBounds236 7554 = true := by
  cega

/-- The node `a = 7555` passes its test. -/
theorem periodNodeOk_node7555 : periodNodeOk periodBounds236 7555 = true := by
  cega

/-- The node `a = 7556` passes its test. -/
theorem periodNodeOk_node7556 : periodNodeOk periodBounds236 7556 = true := by
  cega

/-- The node `a = 7557` passes its test. -/
theorem periodNodeOk_node7557 : periodNodeOk periodBounds236 7557 = true := by
  cega

/-- The node `a = 7558` passes its test. -/
theorem periodNodeOk_node7558 : periodNodeOk periodBounds236 7558 = true := by
  cega

/-- The node `a = 7559` passes its test. -/
theorem periodNodeOk_node7559 : periodNodeOk periodBounds236 7559 = true := by
  cega

/-- The node `a = 7560` passes its test. -/
theorem periodNodeOk_node7560 : periodNodeOk periodBounds236 7560 = true := by
  cega

/-- The node `a = 7561` passes its test. -/
theorem periodNodeOk_node7561 : periodNodeOk periodBounds236 7561 = true := by
  cega

/-- The node `a = 7562` passes its test. -/
theorem periodNodeOk_node7562 : periodNodeOk periodBounds236 7562 = true := by
  cega

/-- The node `a = 7563` passes its test. -/
theorem periodNodeOk_node7563 : periodNodeOk periodBounds236 7563 = true := by
  cega

/-- The node `a = 7564` passes its test. -/
theorem periodNodeOk_node7564 : periodNodeOk periodBounds236 7564 = true := by
  cega

/-- The node `a = 7565` passes its test. -/
theorem periodNodeOk_node7565 : periodNodeOk periodBounds236 7565 = true := by
  cega

/-- The node `a = 7566` passes its test. -/
theorem periodNodeOk_node7566 : periodNodeOk periodBounds236 7566 = true := by
  cega

/-- The node `a = 7567` passes its test. -/
theorem periodNodeOk_node7567 : periodNodeOk periodBounds236 7567 = true := by
  cega

/-- The node `a = 7568` passes its test. -/
theorem periodNodeOk_node7568 : periodNodeOk periodBounds236 7568 = true := by
  cega

/-- The node `a = 7569` passes its test. -/
theorem periodNodeOk_node7569 : periodNodeOk periodBounds236 7569 = true := by
  cega

/-- The node `a = 7570` passes its test. -/
theorem periodNodeOk_node7570 : periodNodeOk periodBounds236 7570 = true := by
  cega

/-- The node `a = 7571` passes its test. -/
theorem periodNodeOk_node7571 : periodNodeOk periodBounds236 7571 = true := by
  cega

/-- The node `a = 7572` passes its test. -/
theorem periodNodeOk_node7572 : periodNodeOk periodBounds236 7572 = true := by
  cega

/-- The node `a = 7573` passes its test. -/
theorem periodNodeOk_node7573 : periodNodeOk periodBounds236 7573 = true := by
  cega

/-- The node `a = 7574` passes its test. -/
theorem periodNodeOk_node7574 : periodNodeOk periodBounds236 7574 = true := by
  cega

/-- The node `a = 7575` passes its test. -/
theorem periodNodeOk_node7575 : periodNodeOk periodBounds236 7575 = true := by
  cega

/-- The node `a = 7576` passes its test. -/
theorem periodNodeOk_node7576 : periodNodeOk periodBounds236 7576 = true := by
  cega

/-- The node `a = 7577` passes its test. -/
theorem periodNodeOk_node7577 : periodNodeOk periodBounds236 7577 = true := by
  cega

/-- The node `a = 7578` passes its test. -/
theorem periodNodeOk_node7578 : periodNodeOk periodBounds236 7578 = true := by
  cega

/-- The node `a = 7579` passes its test. -/
theorem periodNodeOk_node7579 : periodNodeOk periodBounds236 7579 = true := by
  cega

/-- The node `a = 7580` passes its test. -/
theorem periodNodeOk_node7580 : periodNodeOk periodBounds236 7580 = true := by
  cega

/-- The node `a = 7581` passes its test. -/
theorem periodNodeOk_node7581 : periodNodeOk periodBounds236 7581 = true := by
  cega

/-- The node `a = 7582` passes its test. -/
theorem periodNodeOk_node7582 : periodNodeOk periodBounds236 7582 = true := by
  cega

/-- The node `a = 7583` passes its test. -/
theorem periodNodeOk_node7583 : periodNodeOk periodBounds236 7583 = true := by
  cega

/-- The nodes `7552 ≤ a ≤ 7583` pass their tests. -/
theorem periodNodeOk_block236 (a : ℕ) (h₁ : 7552 ≤ a) (h₂ : a < 7584) :
    periodNodeOk periodBounds236 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7552, periodNodeOk_node7553, periodNodeOk_node7554, periodNodeOk_node7555,
    periodNodeOk_node7556, periodNodeOk_node7557, periodNodeOk_node7558, periodNodeOk_node7559,
    periodNodeOk_node7560, periodNodeOk_node7561, periodNodeOk_node7562, periodNodeOk_node7563,
    periodNodeOk_node7564, periodNodeOk_node7565, periodNodeOk_node7566, periodNodeOk_node7567,
    periodNodeOk_node7568, periodNodeOk_node7569, periodNodeOk_node7570, periodNodeOk_node7571,
    periodNodeOk_node7572, periodNodeOk_node7573, periodNodeOk_node7574, periodNodeOk_node7575,
    periodNodeOk_node7576, periodNodeOk_node7577, periodNodeOk_node7578, periodNodeOk_node7579,
    periodNodeOk_node7580, periodNodeOk_node7581, periodNodeOk_node7582, periodNodeOk_node7583]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
