/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes72
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2688 to 2719 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2688 ≤ a ≤ 2719`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `72` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds84`: the stored words of the 32 nodes.
* `periodNodeOk_node2688` to `periodNodeOk_node2719`: one node each.
* `periodNodeOk_block84`: the 32 nodes together.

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

/-- The stored words of the nodes `2688` to `2719`: four words of 64 bits a node, a node a line. -/
def periodBounds84 : List ℕ := [
  0x00001db12b94da6a, 0x00001db12ba16e03, 0x000000025893e21f, 0x00000000003f35d7,
  0x00001e1145b4a0b3, 0x00001e1145c1344b, 0x00000002646ff4da, 0x00000000003f388a,
  0x00001e7286952297, 0x00001e7286a1b62f, 0x00000002708ed253, 0x00000000003f3b5e,
  0x00001ed4e21d28ac, 0x00001ed4e229bc44, 0x000000027cf1f6b9, 0x00000000003f3e55,
  0x00001f38563d1144, 0x00001f385649a4dc, 0x00000002899aef44, 0x00000000003f416c,
  0x00001f9cec9bd9d3, 0x00001f9ceca86d6b, 0x00000002968b60f1, 0x00000000003f449f,
  0x00002002b9b88cf0, 0x00002002b9c52088, 0x00000002a3c50c93, 0x00000000003f47ea,
  0x00002069d9a6616e, 0x00002069d9b2f506, 0x00000002b149cf54, 0x00000000003f4b49,
  0x000020d26b12904c, 0x000020d26b1f23e4, 0x00000002bf1b9f9e, 0x00000000003f4eb9,
  0x0000213c89a6916e, 0x0000213c89b32506, 0x00000002cd3c8707, 0x00000000003f5239,
  0x000021a8490184c4, 0x000021a8490e185c, 0x00000002dbae9aaf, 0x00000000003f55cd,
  0x00002215b166d404, 0x00002215b173679c, 0x00000002ea73f3c7, 0x00000000003f5979,
  0x00002284bee45cad, 0x00002284bef0f045, 0x00000002f98eaa03, 0x00000000003f5d43,
  0x000022f5632af64a, 0x000022f5633789e2, 0x000000030900d14f, 0x00000000003f6133,
  0x0000236789bd9099, 0x0000236789ca2431, 0x0000000318cc7b73, 0x00000000003f654f,
  0x000023db1d95b848, 0x000023db1da24be0, 0x0000000328f3bd6d, 0x00000000003f699d,
  0x000024500f0585ac, 0x000024500f121944, 0x000000033978b77f, 0x00000000003f6e1e,
  0x000024c6588b27d8, 0x000024c65897bb70, 0x000000034a5d9e4c, 0x00000000003f72d1,
  0x0000253e017fad70, 0x0000253e018c4108, 0x000000035ba4c31c, 0x00000000003f77b2,
  0x000025b71dff5043, 0x000025b71e0be3db, 0x000000036d509987, 0x00000000003f7cbb,
  0x00002631cc0487e1, 0x00002631cc111b79, 0x000000037f63b951, 0x00000000003f81e8,
  0x000026ae2e4e3995, 0x000026ae2e5acd2d, 0x0000000391e0dc21, 0x00000000003f8734,
  0x0000272c6628c724, 0x0000272c66355abc, 0x00000003a4cad790, 0x00000000003f8c9c,
  0x000027ac8d74c1fa, 0x000027ac8d815592, 0x00000003b82494f1, 0x00000000003f9224,
  0x0000282eb23d6880, 0x0000282eb249fc18, 0x00000003cbf108ba, 0x00000000003f97d0,
  0x000028b2d4de3224, 0x000028b2d4eac5bc, 0x00000003e0332b9c, 0x00000000003f9da8,
  0x00002938e92ae42f, 0x00002938e93777c7, 0x00000003f4edf6e6, 0x00000000003fa3b6,
  0x000029c0da66747d, 0x000029c0da730815, 0x000000040a246549, 0x00000000003faa05,
  0x00002a4a913608de, 0x00002a4a91429c76, 0x000000041fd977f9, 0x00000000003fb09c,
  0x00002ad5fa496418, 0x00002ad5fa55f7b0, 0x0000000436103f49, 0x00000000003fb77f,
  0x00002b630c4394ef, 0x00002b630c502887, 0x000000044ccbe50c, 0x00000000003fbeb0,
  0x00002bf1cb91f013, 0x00002bf1cb9e83ab, 0x00000004640fb698, 0x00000000003fc62b]

/-- The node `a = 2688` passes its test. -/
theorem periodNodeOk_node2688 : periodNodeOk periodBounds84 2688 = true := by
  cega

/-- The node `a = 2689` passes its test. -/
theorem periodNodeOk_node2689 : periodNodeOk periodBounds84 2689 = true := by
  cega

/-- The node `a = 2690` passes its test. -/
theorem periodNodeOk_node2690 : periodNodeOk periodBounds84 2690 = true := by
  cega

/-- The node `a = 2691` passes its test. -/
theorem periodNodeOk_node2691 : periodNodeOk periodBounds84 2691 = true := by
  cega

/-- The node `a = 2692` passes its test. -/
theorem periodNodeOk_node2692 : periodNodeOk periodBounds84 2692 = true := by
  cega

/-- The node `a = 2693` passes its test. -/
theorem periodNodeOk_node2693 : periodNodeOk periodBounds84 2693 = true := by
  cega

/-- The node `a = 2694` passes its test. -/
theorem periodNodeOk_node2694 : periodNodeOk periodBounds84 2694 = true := by
  cega

/-- The node `a = 2695` passes its test. -/
theorem periodNodeOk_node2695 : periodNodeOk periodBounds84 2695 = true := by
  cega

/-- The node `a = 2696` passes its test. -/
theorem periodNodeOk_node2696 : periodNodeOk periodBounds84 2696 = true := by
  cega

/-- The node `a = 2697` passes its test. -/
theorem periodNodeOk_node2697 : periodNodeOk periodBounds84 2697 = true := by
  cega

/-- The node `a = 2698` passes its test. -/
theorem periodNodeOk_node2698 : periodNodeOk periodBounds84 2698 = true := by
  cega

/-- The node `a = 2699` passes its test. -/
theorem periodNodeOk_node2699 : periodNodeOk periodBounds84 2699 = true := by
  cega

/-- The node `a = 2700` passes its test. -/
theorem periodNodeOk_node2700 : periodNodeOk periodBounds84 2700 = true := by
  cega

/-- The node `a = 2701` passes its test. -/
theorem periodNodeOk_node2701 : periodNodeOk periodBounds84 2701 = true := by
  cega

/-- The node `a = 2702` passes its test. -/
theorem periodNodeOk_node2702 : periodNodeOk periodBounds84 2702 = true := by
  cega

/-- The node `a = 2703` passes its test. -/
theorem periodNodeOk_node2703 : periodNodeOk periodBounds84 2703 = true := by
  cega

/-- The node `a = 2704` passes its test. -/
theorem periodNodeOk_node2704 : periodNodeOk periodBounds84 2704 = true := by
  cega

/-- The node `a = 2705` passes its test. -/
theorem periodNodeOk_node2705 : periodNodeOk periodBounds84 2705 = true := by
  cega

/-- The node `a = 2706` passes its test. -/
theorem periodNodeOk_node2706 : periodNodeOk periodBounds84 2706 = true := by
  cega

/-- The node `a = 2707` passes its test. -/
theorem periodNodeOk_node2707 : periodNodeOk periodBounds84 2707 = true := by
  cega

/-- The node `a = 2708` passes its test. -/
theorem periodNodeOk_node2708 : periodNodeOk periodBounds84 2708 = true := by
  cega

/-- The node `a = 2709` passes its test. -/
theorem periodNodeOk_node2709 : periodNodeOk periodBounds84 2709 = true := by
  cega

/-- The node `a = 2710` passes its test. -/
theorem periodNodeOk_node2710 : periodNodeOk periodBounds84 2710 = true := by
  cega

/-- The node `a = 2711` passes its test. -/
theorem periodNodeOk_node2711 : periodNodeOk periodBounds84 2711 = true := by
  cega

/-- The node `a = 2712` passes its test. -/
theorem periodNodeOk_node2712 : periodNodeOk periodBounds84 2712 = true := by
  cega

/-- The node `a = 2713` passes its test. -/
theorem periodNodeOk_node2713 : periodNodeOk periodBounds84 2713 = true := by
  cega

/-- The node `a = 2714` passes its test. -/
theorem periodNodeOk_node2714 : periodNodeOk periodBounds84 2714 = true := by
  cega

/-- The node `a = 2715` passes its test. -/
theorem periodNodeOk_node2715 : periodNodeOk periodBounds84 2715 = true := by
  cega

/-- The node `a = 2716` passes its test. -/
theorem periodNodeOk_node2716 : periodNodeOk periodBounds84 2716 = true := by
  cega

/-- The node `a = 2717` passes its test. -/
theorem periodNodeOk_node2717 : periodNodeOk periodBounds84 2717 = true := by
  cega

/-- The node `a = 2718` passes its test. -/
theorem periodNodeOk_node2718 : periodNodeOk periodBounds84 2718 = true := by
  cega

/-- The node `a = 2719` passes its test. -/
theorem periodNodeOk_node2719 : periodNodeOk periodBounds84 2719 = true := by
  cega

/-- The nodes `2688 ≤ a ≤ 2719` pass their tests. -/
theorem periodNodeOk_block84 (a : ℕ) (h₁ : 2688 ≤ a) (h₂ : a < 2720) :
    periodNodeOk periodBounds84 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2688, periodNodeOk_node2689, periodNodeOk_node2690, periodNodeOk_node2691,
    periodNodeOk_node2692, periodNodeOk_node2693, periodNodeOk_node2694, periodNodeOk_node2695,
    periodNodeOk_node2696, periodNodeOk_node2697, periodNodeOk_node2698, periodNodeOk_node2699,
    periodNodeOk_node2700, periodNodeOk_node2701, periodNodeOk_node2702, periodNodeOk_node2703,
    periodNodeOk_node2704, periodNodeOk_node2705, periodNodeOk_node2706, periodNodeOk_node2707,
    periodNodeOk_node2708, periodNodeOk_node2709, periodNodeOk_node2710, periodNodeOk_node2711,
    periodNodeOk_node2712, periodNodeOk_node2713, periodNodeOk_node2714, periodNodeOk_node2715,
    periodNodeOk_node2716, periodNodeOk_node2717, periodNodeOk_node2718, periodNodeOk_node2719]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
