/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes192
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6528 to 6559 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6528 ≤ a ≤ 6559`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `192` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds204`: the stored words of the 32 nodes.
* `periodNodeOk_node6528` to `periodNodeOk_node6559`: one node each.
* `periodNodeOk_block204`: the 32 nodes together.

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

/-- The stored words of the nodes `6528` to `6559`: four words of 64 bits a node, a node a line. -/
def periodBounds204 : List ℕ := [
  0x000002901ec25d16, 0x000002901ecef0ae, 0x000000001ebfad17, 0x00000000003ee246,
  0x000002999b34d697, 0x000002999b416a30, 0x000000001f39e50c, 0x00000000003ee248,
  0x000002a33ed26adb, 0x000002a33edefe73, 0x000000001fb61b4c, 0x00000000003ee24b,
  0x000002ad06dd83c1, 0x000002ad06ea175a, 0x000000002034577a, 0x00000000003ee24e,
  0x000002b6efac5426, 0x000002b6efb8e7bf, 0x0000000020b49da0, 0x00000000003ee251,
  0x000002c0f58a7d05, 0x000002c0f597109d, 0x000000002136ef21, 0x00000000003ee255,
  0x000002cb15a2a1e0, 0x000002cb15af3578, 0x0000000021bb4c49, 0x00000000003ee259,
  0x000002d54ebc31c9, 0x000002d54ec8c561, 0x000000002241b62a, 0x00000000003ee25c,
  0x000002dfa1a2189d, 0x000002dfa1aeac35, 0x0000000022ca305f, 0x00000000003ee260,
  0x000002ea11197f6f, 0x000002ea11261307, 0x000000002354c252, 0x00000000003ee264,
  0x000002f4a168475a, 0x000002f4a174daf2, 0x0000000023e177b6, 0x00000000003ee267,
  0x000002ff5783fb73, 0x000002ff57908f0b, 0x000000002470601b, 0x00000000003ee26b,
  0x0000030a3815df9a, 0x0000030a38227332, 0x0000000025018daf, 0x00000000003ee26e,
  0x00000315468b00da, 0x0000031546979472, 0x0000000025951376, 0x00000000003ee271,
  0x0000032084657724, 0x0000032084720abc, 0x00000000262b0349, 0x00000000003ee275,
  0x0000032bf0f6b1c4, 0x0000032bf103455c, 0x0000000026c36c2a, 0x00000000003ee279,
  0x00000337899470be, 0x0000033789a10456, 0x00000000275e5936, 0x00000000003ee27d,
  0x000003434a3f87fb, 0x000003434a4c1b93, 0x0000000027fbd178, 0x00000000003ee282,
  0x0000034f2e9a447f, 0x0000034f2ea6d817, 0x00000000289bd8ba, 0x00000000003ee287,
  0x0000035b32f9c9e4, 0x0000035b33065d7c, 0x00000000293e710c, 0x00000000003ee28d,
  0x0000036755565811, 0x000003675562eba9, 0x0000000029e39cd0, 0x00000000003ee293,
  0x0000037395e43b18, 0x0000037395f0ceb0, 0x000000002a8b60bb, 0x00000000003ee298,
  0x0000037ff7315e0f, 0x0000037ff73df1a7, 0x000000002b35c56f, 0x00000000003ee29e,
  0x0000038c7dbe49df, 0x0000038c7dcadd77, 0x000000002be2d849, 0x00000000003ee2a3,
  0x000003992f26ca60, 0x000003992f335df8, 0x000000002c92ab2c, 0x00000000003ee2a9,
  0x000003a61107d63a, 0x000003a6111469d2, 0x000000002d455365, 0x00000000003ee2ae,
  0x000003b327dfe593, 0x000003b327ec792b, 0x000000002dfae7ca, 0x00000000003ee2b3,
  0x000003c076292316, 0x000003c07635b6ae, 0x000000002eb37e92, 0x00000000003ee2b9,
  0x000003cdfbe148ed, 0x000003cdfbeddc85, 0x000000002f6f2b53, 0x00000000003ee2be,
  0x000003dbb69bed47, 0x000003dbb6a880df, 0x00000000302dfd98, 0x00000000003ee2c5,
  0x000003e9a21e414c, 0x000003e9a22ad4e4, 0x0000000030f00074, 0x00000000003ee2cc,
  0x000003f7b965056f, 0x000003f7b9719907, 0x0000000031b53b0d, 0x00000000003ee2d4]

/-- The node `a = 6528` passes its test. -/
theorem periodNodeOk_node6528 : periodNodeOk periodBounds204 6528 = true := by
  cega

/-- The node `a = 6529` passes its test. -/
theorem periodNodeOk_node6529 : periodNodeOk periodBounds204 6529 = true := by
  cega

/-- The node `a = 6530` passes its test. -/
theorem periodNodeOk_node6530 : periodNodeOk periodBounds204 6530 = true := by
  cega

/-- The node `a = 6531` passes its test. -/
theorem periodNodeOk_node6531 : periodNodeOk periodBounds204 6531 = true := by
  cega

/-- The node `a = 6532` passes its test. -/
theorem periodNodeOk_node6532 : periodNodeOk periodBounds204 6532 = true := by
  cega

/-- The node `a = 6533` passes its test. -/
theorem periodNodeOk_node6533 : periodNodeOk periodBounds204 6533 = true := by
  cega

/-- The node `a = 6534` passes its test. -/
theorem periodNodeOk_node6534 : periodNodeOk periodBounds204 6534 = true := by
  cega

/-- The node `a = 6535` passes its test. -/
theorem periodNodeOk_node6535 : periodNodeOk periodBounds204 6535 = true := by
  cega

/-- The node `a = 6536` passes its test. -/
theorem periodNodeOk_node6536 : periodNodeOk periodBounds204 6536 = true := by
  cega

/-- The node `a = 6537` passes its test. -/
theorem periodNodeOk_node6537 : periodNodeOk periodBounds204 6537 = true := by
  cega

/-- The node `a = 6538` passes its test. -/
theorem periodNodeOk_node6538 : periodNodeOk periodBounds204 6538 = true := by
  cega

/-- The node `a = 6539` passes its test. -/
theorem periodNodeOk_node6539 : periodNodeOk periodBounds204 6539 = true := by
  cega

/-- The node `a = 6540` passes its test. -/
theorem periodNodeOk_node6540 : periodNodeOk periodBounds204 6540 = true := by
  cega

/-- The node `a = 6541` passes its test. -/
theorem periodNodeOk_node6541 : periodNodeOk periodBounds204 6541 = true := by
  cega

/-- The node `a = 6542` passes its test. -/
theorem periodNodeOk_node6542 : periodNodeOk periodBounds204 6542 = true := by
  cega

/-- The node `a = 6543` passes its test. -/
theorem periodNodeOk_node6543 : periodNodeOk periodBounds204 6543 = true := by
  cega

/-- The node `a = 6544` passes its test. -/
theorem periodNodeOk_node6544 : periodNodeOk periodBounds204 6544 = true := by
  cega

/-- The node `a = 6545` passes its test. -/
theorem periodNodeOk_node6545 : periodNodeOk periodBounds204 6545 = true := by
  cega

/-- The node `a = 6546` passes its test. -/
theorem periodNodeOk_node6546 : periodNodeOk periodBounds204 6546 = true := by
  cega

/-- The node `a = 6547` passes its test. -/
theorem periodNodeOk_node6547 : periodNodeOk periodBounds204 6547 = true := by
  cega

/-- The node `a = 6548` passes its test. -/
theorem periodNodeOk_node6548 : periodNodeOk periodBounds204 6548 = true := by
  cega

/-- The node `a = 6549` passes its test. -/
theorem periodNodeOk_node6549 : periodNodeOk periodBounds204 6549 = true := by
  cega

/-- The node `a = 6550` passes its test. -/
theorem periodNodeOk_node6550 : periodNodeOk periodBounds204 6550 = true := by
  cega

/-- The node `a = 6551` passes its test. -/
theorem periodNodeOk_node6551 : periodNodeOk periodBounds204 6551 = true := by
  cega

/-- The node `a = 6552` passes its test. -/
theorem periodNodeOk_node6552 : periodNodeOk periodBounds204 6552 = true := by
  cega

/-- The node `a = 6553` passes its test. -/
theorem periodNodeOk_node6553 : periodNodeOk periodBounds204 6553 = true := by
  cega

/-- The node `a = 6554` passes its test. -/
theorem periodNodeOk_node6554 : periodNodeOk periodBounds204 6554 = true := by
  cega

/-- The node `a = 6555` passes its test. -/
theorem periodNodeOk_node6555 : periodNodeOk periodBounds204 6555 = true := by
  cega

/-- The node `a = 6556` passes its test. -/
theorem periodNodeOk_node6556 : periodNodeOk periodBounds204 6556 = true := by
  cega

/-- The node `a = 6557` passes its test. -/
theorem periodNodeOk_node6557 : periodNodeOk periodBounds204 6557 = true := by
  cega

/-- The node `a = 6558` passes its test. -/
theorem periodNodeOk_node6558 : periodNodeOk periodBounds204 6558 = true := by
  cega

/-- The node `a = 6559` passes its test. -/
theorem periodNodeOk_node6559 : periodNodeOk periodBounds204 6559 = true := by
  cega

/-- The nodes `6528 ≤ a ≤ 6559` pass their tests. -/
theorem periodNodeOk_block204 (a : ℕ) (h₁ : 6528 ≤ a) (h₂ : a < 6560) :
    periodNodeOk periodBounds204 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6528, periodNodeOk_node6529, periodNodeOk_node6530, periodNodeOk_node6531,
    periodNodeOk_node6532, periodNodeOk_node6533, periodNodeOk_node6534, periodNodeOk_node6535,
    periodNodeOk_node6536, periodNodeOk_node6537, periodNodeOk_node6538, periodNodeOk_node6539,
    periodNodeOk_node6540, periodNodeOk_node6541, periodNodeOk_node6542, periodNodeOk_node6543,
    periodNodeOk_node6544, periodNodeOk_node6545, periodNodeOk_node6546, periodNodeOk_node6547,
    periodNodeOk_node6548, periodNodeOk_node6549, periodNodeOk_node6550, periodNodeOk_node6551,
    periodNodeOk_node6552, periodNodeOk_node6553, periodNodeOk_node6554, periodNodeOk_node6555,
    periodNodeOk_node6556, periodNodeOk_node6557, periodNodeOk_node6558, periodNodeOk_node6559]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
