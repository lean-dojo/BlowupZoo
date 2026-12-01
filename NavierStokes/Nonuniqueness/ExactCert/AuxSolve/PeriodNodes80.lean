/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes68
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2560 to 2591 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2560 ≤ a ≤ 2591`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `68` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds80`: the stored words of the 32 nodes.
* `periodNodeOk_node2560` to `periodNodeOk_node2591`: one node each.
* `periodNodeOk_block80`: the 32 nodes together.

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

/-- The stored words of the nodes `2560` to `2591`: four words of 64 bits a node, a node a line. -/
def periodBounds80 : List ℕ := [
  0x00000643880ed50c, 0x00000643881b68a4, 0x00000000410aa090, 0x00000000003ee379,
  0x000006569b279fcf, 0x000006569b343367, 0x0000000042142903, 0x00000000003ee385,
  0x00000669e872c54f, 0x00000669e87f58e7, 0x0000000043221807, 0x00000000003ee392,
  0x0000067d7868c6d7, 0x0000067d78755a6f, 0x0000000044348bf7, 0x00000000003ee39f,
  0x00000691526be35f, 0x00000691527876f7, 0x00000000454ba66c, 0x00000000003ee3ab,
  0x000006a57b4d4b6a, 0x000006a57b59df02, 0x00000000466789af, 0x00000000003ee3b7,
  0x000006b9f45ca4d7, 0x000006b9f469386f, 0x0000000047885613, 0x00000000003ee3c5,
  0x000006cebb393487, 0x000006cebb45c81f, 0x0000000048ae27cf, 0x00000000003ee3d2,
  0x000006e3ca729f36, 0x000006e3ca7f32ce, 0x0000000049d915d2, 0x00000000003ee3e1,
  0x000006f91ada0799, 0x000006f91ae69b31, 0x000000004b0931df, 0x00000000003ee3f2,
  0x0000070ea53cf4a2, 0x0000070ea549883a, 0x000000004c3e89e6, 0x00000000003ee403,
  0x00000724642a88f0, 0x0000072464371c88, 0x000000004d792a56, 0x00000000003ee416,
  0x0000073a555f176f, 0x0000073a556bab07, 0x000000004eb920f5, 0x00000000003ee429,
  0x000007507a83bcb8, 0x000007507a905050, 0x000000004ffe7f88, 0x00000000003ee43d,
  0x00000766d9141a04, 0x00000766d920ad9c, 0x0000000051495dd0, 0x00000000003ee450,
  0x0000077d796bdf79, 0x0000077d79787311, 0x000000005299da50, 0x00000000003ee464,
  0x00000794652dea2f, 0x00000794653a7dc7, 0x0000000053f019bd, 0x00000000003ee477,
  0x000007aba55c72b9, 0x000007aba5690651, 0x00000000554c452f, 0x00000000003ee48a,
  0x000007c3408c92ab, 0x000007c340992643, 0x0000000056ae876a, 0x00000000003ee49d,
  0x000007db399aff28, 0x000007db39a792c0, 0x00000000581709ee, 0x00000000003ee4b1,
  0x000007f38f2d17c4, 0x000007f38f39ab5c, 0x000000005985f258, 0x00000000003ee4c6,
  0x0000080c3c1df2ab, 0x0000080c3c2a8643, 0x000000005afb60c4, 0x00000000003ee4dc,
  0x0000082538c3fbe6, 0x0000082538d08f7e, 0x000000005c776f80, 0x00000000003ee4f4,
  0x0000083e7ccbd844, 0x0000083e7cd86bdc, 0x000000005dfa3435, 0x00000000003ee50d,
  0x000008580142eb7a, 0x00000858014f7f12, 0x000000005f83c237, 0x00000000003ee528,
  0x00000871c25f0cf4, 0x00000871c26ba08c, 0x0000000061142d95, 0x00000000003ee545,
  0x0000088bc09d2eda, 0x0000088bc0a9c272, 0x0000000062ab8e2e, 0x00000000003ee562,
  0x000008a600f4143c, 0x000008a60100a7d4, 0x00000000644a022c, 0x00000000003ee580,
  0x000008c08c0b593c, 0x000008c08c17ecd4, 0x0000000065efaf44, 0x00000000003ee59e,
  0x000008db6c9ebf38, 0x000008db6cab52d0, 0x00000000679cc285, 0x00000000003ee5bb,
  0x000008f6ad65585a, 0x000008f6ad71ebf2, 0x0000000069516eaa, 0x00000000003ee5d8,
  0x0000091256f0ffed, 0x0000091256fd9385, 0x000000006b0de959, 0x00000000003ee5f5]

/-- The node `a = 2560` passes its test. -/
theorem periodNodeOk_node2560 : periodNodeOk periodBounds80 2560 = true := by
  cega

/-- The node `a = 2561` passes its test. -/
theorem periodNodeOk_node2561 : periodNodeOk periodBounds80 2561 = true := by
  cega

/-- The node `a = 2562` passes its test. -/
theorem periodNodeOk_node2562 : periodNodeOk periodBounds80 2562 = true := by
  cega

/-- The node `a = 2563` passes its test. -/
theorem periodNodeOk_node2563 : periodNodeOk periodBounds80 2563 = true := by
  cega

/-- The node `a = 2564` passes its test. -/
theorem periodNodeOk_node2564 : periodNodeOk periodBounds80 2564 = true := by
  cega

/-- The node `a = 2565` passes its test. -/
theorem periodNodeOk_node2565 : periodNodeOk periodBounds80 2565 = true := by
  cega

/-- The node `a = 2566` passes its test. -/
theorem periodNodeOk_node2566 : periodNodeOk periodBounds80 2566 = true := by
  cega

/-- The node `a = 2567` passes its test. -/
theorem periodNodeOk_node2567 : periodNodeOk periodBounds80 2567 = true := by
  cega

/-- The node `a = 2568` passes its test. -/
theorem periodNodeOk_node2568 : periodNodeOk periodBounds80 2568 = true := by
  cega

/-- The node `a = 2569` passes its test. -/
theorem periodNodeOk_node2569 : periodNodeOk periodBounds80 2569 = true := by
  cega

/-- The node `a = 2570` passes its test. -/
theorem periodNodeOk_node2570 : periodNodeOk periodBounds80 2570 = true := by
  cega

/-- The node `a = 2571` passes its test. -/
theorem periodNodeOk_node2571 : periodNodeOk periodBounds80 2571 = true := by
  cega

/-- The node `a = 2572` passes its test. -/
theorem periodNodeOk_node2572 : periodNodeOk periodBounds80 2572 = true := by
  cega

/-- The node `a = 2573` passes its test. -/
theorem periodNodeOk_node2573 : periodNodeOk periodBounds80 2573 = true := by
  cega

/-- The node `a = 2574` passes its test. -/
theorem periodNodeOk_node2574 : periodNodeOk periodBounds80 2574 = true := by
  cega

/-- The node `a = 2575` passes its test. -/
theorem periodNodeOk_node2575 : periodNodeOk periodBounds80 2575 = true := by
  cega

/-- The node `a = 2576` passes its test. -/
theorem periodNodeOk_node2576 : periodNodeOk periodBounds80 2576 = true := by
  cega

/-- The node `a = 2577` passes its test. -/
theorem periodNodeOk_node2577 : periodNodeOk periodBounds80 2577 = true := by
  cega

/-- The node `a = 2578` passes its test. -/
theorem periodNodeOk_node2578 : periodNodeOk periodBounds80 2578 = true := by
  cega

/-- The node `a = 2579` passes its test. -/
theorem periodNodeOk_node2579 : periodNodeOk periodBounds80 2579 = true := by
  cega

/-- The node `a = 2580` passes its test. -/
theorem periodNodeOk_node2580 : periodNodeOk periodBounds80 2580 = true := by
  cega

/-- The node `a = 2581` passes its test. -/
theorem periodNodeOk_node2581 : periodNodeOk periodBounds80 2581 = true := by
  cega

/-- The node `a = 2582` passes its test. -/
theorem periodNodeOk_node2582 : periodNodeOk periodBounds80 2582 = true := by
  cega

/-- The node `a = 2583` passes its test. -/
theorem periodNodeOk_node2583 : periodNodeOk periodBounds80 2583 = true := by
  cega

/-- The node `a = 2584` passes its test. -/
theorem periodNodeOk_node2584 : periodNodeOk periodBounds80 2584 = true := by
  cega

/-- The node `a = 2585` passes its test. -/
theorem periodNodeOk_node2585 : periodNodeOk periodBounds80 2585 = true := by
  cega

/-- The node `a = 2586` passes its test. -/
theorem periodNodeOk_node2586 : periodNodeOk periodBounds80 2586 = true := by
  cega

/-- The node `a = 2587` passes its test. -/
theorem periodNodeOk_node2587 : periodNodeOk periodBounds80 2587 = true := by
  cega

/-- The node `a = 2588` passes its test. -/
theorem periodNodeOk_node2588 : periodNodeOk periodBounds80 2588 = true := by
  cega

/-- The node `a = 2589` passes its test. -/
theorem periodNodeOk_node2589 : periodNodeOk periodBounds80 2589 = true := by
  cega

/-- The node `a = 2590` passes its test. -/
theorem periodNodeOk_node2590 : periodNodeOk periodBounds80 2590 = true := by
  cega

/-- The node `a = 2591` passes its test. -/
theorem periodNodeOk_node2591 : periodNodeOk periodBounds80 2591 = true := by
  cega

/-- The nodes `2560 ≤ a ≤ 2591` pass their tests. -/
theorem periodNodeOk_block80 (a : ℕ) (h₁ : 2560 ≤ a) (h₂ : a < 2592) :
    periodNodeOk periodBounds80 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2560, periodNodeOk_node2561, periodNodeOk_node2562, periodNodeOk_node2563,
    periodNodeOk_node2564, periodNodeOk_node2565, periodNodeOk_node2566, periodNodeOk_node2567,
    periodNodeOk_node2568, periodNodeOk_node2569, periodNodeOk_node2570, periodNodeOk_node2571,
    periodNodeOk_node2572, periodNodeOk_node2573, periodNodeOk_node2574, periodNodeOk_node2575,
    periodNodeOk_node2576, periodNodeOk_node2577, periodNodeOk_node2578, periodNodeOk_node2579,
    periodNodeOk_node2580, periodNodeOk_node2581, periodNodeOk_node2582, periodNodeOk_node2583,
    periodNodeOk_node2584, periodNodeOk_node2585, periodNodeOk_node2586, periodNodeOk_node2587,
    periodNodeOk_node2588, periodNodeOk_node2589, periodNodeOk_node2590, periodNodeOk_node2591]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
