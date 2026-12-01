/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes194
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6592 to 6623 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6592 ≤ a ≤ 6623`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `194` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds206`: the stored words of the 32 nodes.
* `periodNodeOk_node6592` to `periodNodeOk_node6623`: one node each.
* `periodNodeOk_block206`: the 32 nodes together.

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

/-- The stored words of the nodes `6592` to `6623`: four words of 64 bits a node, a node a line. -/
def periodBounds206 : List ℕ := [
  0x0000063b71c80f74, 0x0000063b71d4a30c, 0x0000000053c8d7f1, 0x00000000003ee477,
  0x00000651112ef63b, 0x00000651113b89d3, 0x0000000055245976, 0x00000000003ee48a,
  0x00000667075e98f1, 0x00000667076b2c89, 0x000000005685ee2f, 0x00000000003ee49d,
  0x0000067d57cf42b7, 0x0000067d57dbd64f, 0x0000000057edbfa8, 0x00000000003ee4b1,
  0x00000694023331dc, 0x00000694023fc574, 0x00000000595bf3c5, 0x00000000003ee4c6,
  0x000006ab02a90bf7, 0x000006ab02b59f8f, 0x000000005ad0ab19, 0x00000000003ee4dc,
  0x000006c252ba7ce7, 0x000006c252c7107f, 0x000000005c4c007b, 0x00000000003ee4f4,
  0x000006d9eaf330d0, 0x000006d9eaffc468, 0x000000005dce0a10, 0x00000000003ee50d,
  0x000006f1c4b975cd, 0x000006f1c4c60965, 0x000000005f56db7f, 0x00000000003ee528,
  0x00000709dc0123e1, 0x00000709dc0db779, 0x0000000060e688ef, 0x00000000003ee545,
  0x0000072230775283, 0x000007223083e61b, 0x00000000627d2a13, 0x00000000003ee562,
  0x0000073ac5e1567a, 0x0000073ac5edea12, 0x00000000641adca5, 0x00000000003ee580,
  0x00000753a395c962, 0x00000753a3a25cfa, 0x0000000065bfc5c5, 0x00000000003ee59e,
  0x0000076cd3293655, 0x0000076cd335c9ed, 0x00000000676c11e0, 0x00000000003ee5bb,
  0x000007865e95f8bc, 0x000007865ea28c54, 0x00000000691ff327, 0x00000000003ee5d8,
  0x000007a04e4577ee, 0x000007a04e520b87, 0x000000006adb9ee6, 0x00000000003ee5f5,
  0x000007baa7694d5a, 0x000007baa775e0f2, 0x000000006c9f4a52, 0x00000000003ee613,
  0x000007d56b031b3f, 0x000007d56b0faed7, 0x000000006e6b277c, 0x00000000003ee632,
  0x000007f095d52932, 0x000007f095e1bcca, 0x00000000703f631e, 0x00000000003ee653,
  0x0000080c2143e0f3, 0x0000080c2150748b, 0x00000000721c23c0, 0x00000000003ee676,
  0x0000082804fb77fe, 0x0000082805080b96, 0x0000000074018a6c, 0x00000000003ee69c,
  0x000008443900c289, 0x00000844390d5621, 0x0000000075efb4d1, 0x00000000003ee6c4,
  0x00000860b7ba50ae, 0x00000860b7c6e446, 0x0000000077e6c065, 0x00000000003ee6ee,
  0x0000087d7f7df192, 0x0000087d7f8a852a, 0x0000000079e6cdd5, 0x00000000003ee71a,
  0x0000089a9347a25f, 0x0000089a935435f8, 0x000000007bf00402, 0x00000000003ee746,
  0x000008b7fa6ceab8, 0x000008b7fa797e50, 0x000000007e0291eb, 0x00000000003ee773,
  0x000008d5bf58bbfc, 0x000008d5bf654f94, 0x00000000801eaf0a, 0x00000000003ee7a0,
  0x000008f3ed93424f, 0x000008f3ed9fd5e7, 0x0000000082449a0f, 0x00000000003ee7cc,
  0x000009128f822a57, 0x000009128f8ebdef, 0x0000000084749639, 0x00000000003ee7f9,
  0x00000931ac5f6579, 0x00000931ac6bf911, 0x0000000086aee7e3, 0x00000000003ee826,
  0x0000095146da7727, 0x0000095146e70abf, 0x0000000088f3d10c, 0x00000000003ee855,
  0x000009715cb4d3c8, 0x000009715cc16760, 0x000000008b438e8e, 0x00000000003ee886]

/-- The node `a = 6592` passes its test. -/
theorem periodNodeOk_node6592 : periodNodeOk periodBounds206 6592 = true := by
  cega

/-- The node `a = 6593` passes its test. -/
theorem periodNodeOk_node6593 : periodNodeOk periodBounds206 6593 = true := by
  cega

/-- The node `a = 6594` passes its test. -/
theorem periodNodeOk_node6594 : periodNodeOk periodBounds206 6594 = true := by
  cega

/-- The node `a = 6595` passes its test. -/
theorem periodNodeOk_node6595 : periodNodeOk periodBounds206 6595 = true := by
  cega

/-- The node `a = 6596` passes its test. -/
theorem periodNodeOk_node6596 : periodNodeOk periodBounds206 6596 = true := by
  cega

/-- The node `a = 6597` passes its test. -/
theorem periodNodeOk_node6597 : periodNodeOk periodBounds206 6597 = true := by
  cega

/-- The node `a = 6598` passes its test. -/
theorem periodNodeOk_node6598 : periodNodeOk periodBounds206 6598 = true := by
  cega

/-- The node `a = 6599` passes its test. -/
theorem periodNodeOk_node6599 : periodNodeOk periodBounds206 6599 = true := by
  cega

/-- The node `a = 6600` passes its test. -/
theorem periodNodeOk_node6600 : periodNodeOk periodBounds206 6600 = true := by
  cega

/-- The node `a = 6601` passes its test. -/
theorem periodNodeOk_node6601 : periodNodeOk periodBounds206 6601 = true := by
  cega

/-- The node `a = 6602` passes its test. -/
theorem periodNodeOk_node6602 : periodNodeOk periodBounds206 6602 = true := by
  cega

/-- The node `a = 6603` passes its test. -/
theorem periodNodeOk_node6603 : periodNodeOk periodBounds206 6603 = true := by
  cega

/-- The node `a = 6604` passes its test. -/
theorem periodNodeOk_node6604 : periodNodeOk periodBounds206 6604 = true := by
  cega

/-- The node `a = 6605` passes its test. -/
theorem periodNodeOk_node6605 : periodNodeOk periodBounds206 6605 = true := by
  cega

/-- The node `a = 6606` passes its test. -/
theorem periodNodeOk_node6606 : periodNodeOk periodBounds206 6606 = true := by
  cega

/-- The node `a = 6607` passes its test. -/
theorem periodNodeOk_node6607 : periodNodeOk periodBounds206 6607 = true := by
  cega

/-- The node `a = 6608` passes its test. -/
theorem periodNodeOk_node6608 : periodNodeOk periodBounds206 6608 = true := by
  cega

/-- The node `a = 6609` passes its test. -/
theorem periodNodeOk_node6609 : periodNodeOk periodBounds206 6609 = true := by
  cega

/-- The node `a = 6610` passes its test. -/
theorem periodNodeOk_node6610 : periodNodeOk periodBounds206 6610 = true := by
  cega

/-- The node `a = 6611` passes its test. -/
theorem periodNodeOk_node6611 : periodNodeOk periodBounds206 6611 = true := by
  cega

/-- The node `a = 6612` passes its test. -/
theorem periodNodeOk_node6612 : periodNodeOk periodBounds206 6612 = true := by
  cega

/-- The node `a = 6613` passes its test. -/
theorem periodNodeOk_node6613 : periodNodeOk periodBounds206 6613 = true := by
  cega

/-- The node `a = 6614` passes its test. -/
theorem periodNodeOk_node6614 : periodNodeOk periodBounds206 6614 = true := by
  cega

/-- The node `a = 6615` passes its test. -/
theorem periodNodeOk_node6615 : periodNodeOk periodBounds206 6615 = true := by
  cega

/-- The node `a = 6616` passes its test. -/
theorem periodNodeOk_node6616 : periodNodeOk periodBounds206 6616 = true := by
  cega

/-- The node `a = 6617` passes its test. -/
theorem periodNodeOk_node6617 : periodNodeOk periodBounds206 6617 = true := by
  cega

/-- The node `a = 6618` passes its test. -/
theorem periodNodeOk_node6618 : periodNodeOk periodBounds206 6618 = true := by
  cega

/-- The node `a = 6619` passes its test. -/
theorem periodNodeOk_node6619 : periodNodeOk periodBounds206 6619 = true := by
  cega

/-- The node `a = 6620` passes its test. -/
theorem periodNodeOk_node6620 : periodNodeOk periodBounds206 6620 = true := by
  cega

/-- The node `a = 6621` passes its test. -/
theorem periodNodeOk_node6621 : periodNodeOk periodBounds206 6621 = true := by
  cega

/-- The node `a = 6622` passes its test. -/
theorem periodNodeOk_node6622 : periodNodeOk periodBounds206 6622 = true := by
  cega

/-- The node `a = 6623` passes its test. -/
theorem periodNodeOk_node6623 : periodNodeOk periodBounds206 6623 = true := by
  cega

/-- The nodes `6592 ≤ a ≤ 6623` pass their tests. -/
theorem periodNodeOk_block206 (a : ℕ) (h₁ : 6592 ≤ a) (h₂ : a < 6624) :
    periodNodeOk periodBounds206 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6592, periodNodeOk_node6593, periodNodeOk_node6594, periodNodeOk_node6595,
    periodNodeOk_node6596, periodNodeOk_node6597, periodNodeOk_node6598, periodNodeOk_node6599,
    periodNodeOk_node6600, periodNodeOk_node6601, periodNodeOk_node6602, periodNodeOk_node6603,
    periodNodeOk_node6604, periodNodeOk_node6605, periodNodeOk_node6606, periodNodeOk_node6607,
    periodNodeOk_node6608, periodNodeOk_node6609, periodNodeOk_node6610, periodNodeOk_node6611,
    periodNodeOk_node6612, periodNodeOk_node6613, periodNodeOk_node6614, periodNodeOk_node6615,
    periodNodeOk_node6616, periodNodeOk_node6617, periodNodeOk_node6618, periodNodeOk_node6619,
    periodNodeOk_node6620, periodNodeOk_node6621, periodNodeOk_node6622, periodNodeOk_node6623]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
