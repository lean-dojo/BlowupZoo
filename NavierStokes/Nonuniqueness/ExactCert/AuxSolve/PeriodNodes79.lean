/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes67
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2528 to 2559 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2528 ≤ a ≤ 2559`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `67` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds79`: the stored words of the 32 nodes.
* `periodNodeOk_node2528` to `periodNodeOk_node2559`: one node each.
* `periodNodeOk_block79`: the 32 nodes together.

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

/-- The stored words of the nodes `2528` to `2559`: four words of 64 bits a node, a node a line. -/
def periodBounds79 : List ℕ := [
  0x0000044968878874, 0x0000044968941c0c, 0x00000000276f03d9, 0x00000000003ee27d,
  0x000004568621d357, 0x00000456862e66ef, 0x00000000280cce29, 0x00000000003ee282,
  0x00000463c6a4067d, 0x00000463c6b09a15, 0x0000000028ad284b, 0x00000000003ee287,
  0x0000047126384a76, 0x000004712644de0e, 0x000000002950143e, 0x00000000003ee28d,
  0x0000047ea32c64a8, 0x0000047ea338f840, 0x0000000029f59474, 0x00000000003ee293,
  0x0000048c3e791940, 0x0000048c3e85acd8, 0x000000002a9dadd1, 0x00000000003ee298,
  0x00000499fbb5b547, 0x00000499fbc248df, 0x000000002b486942, 0x00000000003ee29e,
  0x000004a7e0779679, 0x000004a7e0842a11, 0x000000002bf5d474, 0x00000000003ee2a3,
  0x000004b5f33e6bff, 0x000004b5f34aff97, 0x000000002ca60199, 0x00000000003ee2a9,
  0x000004c43a2808ed, 0x000004c43a349c85, 0x000000002d590632, 0x00000000003ee2ae,
  0x000004d2b9b40624, 0x000004d2b9c099bc, 0x000000002e0ef92a, 0x00000000003ee2b3,
  0x000004e173dd13a3, 0x000004e173e9a73b, 0x000000002ec7f0a8, 0x00000000003ee2b9,
  0x000004f067bc2f23, 0x000004f067c8c2bb, 0x000000002f84000c, 0x00000000003ee2be,
  0x000004ff91ccb691, 0x000004ff91d94a29, 0x000000003043369c, 0x00000000003ee2c5,
  0x0000050eecc595b9, 0x0000050eecd22951, 0x0000000031059f18, 0x00000000003ee2cc,
  0x0000051e72daeb60, 0x0000051e72e77ef8, 0x0000000031cb4064, 0x00000000003ee2d4,
  0x0000052e1f238d39, 0x0000052e1f3020d1, 0x0000000032941f1f, 0x00000000003ee2dc,
  0x0000053deed44944, 0x0000053deee0dcdc, 0x0000000033603fcb, 0x00000000003ee2e4,
  0x0000054de20a44d8, 0x0000054de216d870, 0x00000000342fa91a, 0x00000000003ee2ed,
  0x0000055dfbf54fdf, 0x0000055dfc01e377, 0x00000000350265d8, 0x00000000003ee2f5,
  0x0000056e42559de8, 0x0000056e42623180, 0x0000000035d88606, 0x00000000003ee2fe,
  0x0000057ebc667bfc, 0x0000057ebc730f94, 0x0000000036b21ee1, 0x00000000003ee306,
  0x0000058f7170ad76, 0x0000058f717d410e, 0x00000000378f49d8, 0x00000000003ee30e,
  0x000005a06753949b, 0x000005a067602833, 0x0000000038702297, 0x00000000003ee316,
  0x000005b1a157897b, 0x000005b1a1641d13, 0x000000003954c4ad, 0x00000000003ee31e,
  0x000005c31f8cfa96, 0x000005c31f998e2e, 0x000000003a3d4936, 0x00000000003ee327,
  0x000005d4dede42e5, 0x000005d4deead67d, 0x000000003b29c520, 0x00000000003ee331,
  0x000005e6d9d3bf8b, 0x000005e6d9e05323, 0x000000003c1a486b, 0x00000000003ee33b,
  0x000005f909e2a945, 0x000005f909ef3cdd, 0x000000003d0ede91, 0x00000000003ee346,
  0x0000060b68ffe20c, 0x0000060b690c75a4, 0x000000003e079006, 0x00000000003ee352,
  0x0000061df31f4a9d, 0x0000061df32bde35, 0x000000003f04647c, 0x00000000003ee35f,
  0x00000630a74a7578, 0x00000630a7570910, 0x0000000040056576, 0x00000000003ee36b]

/-- The node `a = 2528` passes its test. -/
theorem periodNodeOk_node2528 : periodNodeOk periodBounds79 2528 = true := by
  cega

/-- The node `a = 2529` passes its test. -/
theorem periodNodeOk_node2529 : periodNodeOk periodBounds79 2529 = true := by
  cega

/-- The node `a = 2530` passes its test. -/
theorem periodNodeOk_node2530 : periodNodeOk periodBounds79 2530 = true := by
  cega

/-- The node `a = 2531` passes its test. -/
theorem periodNodeOk_node2531 : periodNodeOk periodBounds79 2531 = true := by
  cega

/-- The node `a = 2532` passes its test. -/
theorem periodNodeOk_node2532 : periodNodeOk periodBounds79 2532 = true := by
  cega

/-- The node `a = 2533` passes its test. -/
theorem periodNodeOk_node2533 : periodNodeOk periodBounds79 2533 = true := by
  cega

/-- The node `a = 2534` passes its test. -/
theorem periodNodeOk_node2534 : periodNodeOk periodBounds79 2534 = true := by
  cega

/-- The node `a = 2535` passes its test. -/
theorem periodNodeOk_node2535 : periodNodeOk periodBounds79 2535 = true := by
  cega

/-- The node `a = 2536` passes its test. -/
theorem periodNodeOk_node2536 : periodNodeOk periodBounds79 2536 = true := by
  cega

/-- The node `a = 2537` passes its test. -/
theorem periodNodeOk_node2537 : periodNodeOk periodBounds79 2537 = true := by
  cega

/-- The node `a = 2538` passes its test. -/
theorem periodNodeOk_node2538 : periodNodeOk periodBounds79 2538 = true := by
  cega

/-- The node `a = 2539` passes its test. -/
theorem periodNodeOk_node2539 : periodNodeOk periodBounds79 2539 = true := by
  cega

/-- The node `a = 2540` passes its test. -/
theorem periodNodeOk_node2540 : periodNodeOk periodBounds79 2540 = true := by
  cega

/-- The node `a = 2541` passes its test. -/
theorem periodNodeOk_node2541 : periodNodeOk periodBounds79 2541 = true := by
  cega

/-- The node `a = 2542` passes its test. -/
theorem periodNodeOk_node2542 : periodNodeOk periodBounds79 2542 = true := by
  cega

/-- The node `a = 2543` passes its test. -/
theorem periodNodeOk_node2543 : periodNodeOk periodBounds79 2543 = true := by
  cega

/-- The node `a = 2544` passes its test. -/
theorem periodNodeOk_node2544 : periodNodeOk periodBounds79 2544 = true := by
  cega

/-- The node `a = 2545` passes its test. -/
theorem periodNodeOk_node2545 : periodNodeOk periodBounds79 2545 = true := by
  cega

/-- The node `a = 2546` passes its test. -/
theorem periodNodeOk_node2546 : periodNodeOk periodBounds79 2546 = true := by
  cega

/-- The node `a = 2547` passes its test. -/
theorem periodNodeOk_node2547 : periodNodeOk periodBounds79 2547 = true := by
  cega

/-- The node `a = 2548` passes its test. -/
theorem periodNodeOk_node2548 : periodNodeOk periodBounds79 2548 = true := by
  cega

/-- The node `a = 2549` passes its test. -/
theorem periodNodeOk_node2549 : periodNodeOk periodBounds79 2549 = true := by
  cega

/-- The node `a = 2550` passes its test. -/
theorem periodNodeOk_node2550 : periodNodeOk periodBounds79 2550 = true := by
  cega

/-- The node `a = 2551` passes its test. -/
theorem periodNodeOk_node2551 : periodNodeOk periodBounds79 2551 = true := by
  cega

/-- The node `a = 2552` passes its test. -/
theorem periodNodeOk_node2552 : periodNodeOk periodBounds79 2552 = true := by
  cega

/-- The node `a = 2553` passes its test. -/
theorem periodNodeOk_node2553 : periodNodeOk periodBounds79 2553 = true := by
  cega

/-- The node `a = 2554` passes its test. -/
theorem periodNodeOk_node2554 : periodNodeOk periodBounds79 2554 = true := by
  cega

/-- The node `a = 2555` passes its test. -/
theorem periodNodeOk_node2555 : periodNodeOk periodBounds79 2555 = true := by
  cega

/-- The node `a = 2556` passes its test. -/
theorem periodNodeOk_node2556 : periodNodeOk periodBounds79 2556 = true := by
  cega

/-- The node `a = 2557` passes its test. -/
theorem periodNodeOk_node2557 : periodNodeOk periodBounds79 2557 = true := by
  cega

/-- The node `a = 2558` passes its test. -/
theorem periodNodeOk_node2558 : periodNodeOk periodBounds79 2558 = true := by
  cega

/-- The node `a = 2559` passes its test. -/
theorem periodNodeOk_node2559 : periodNodeOk periodBounds79 2559 = true := by
  cega

/-- The nodes `2528 ≤ a ≤ 2559` pass their tests. -/
theorem periodNodeOk_block79 (a : ℕ) (h₁ : 2528 ≤ a) (h₂ : a < 2560) :
    periodNodeOk periodBounds79 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2528, periodNodeOk_node2529, periodNodeOk_node2530, periodNodeOk_node2531,
    periodNodeOk_node2532, periodNodeOk_node2533, periodNodeOk_node2534, periodNodeOk_node2535,
    periodNodeOk_node2536, periodNodeOk_node2537, periodNodeOk_node2538, periodNodeOk_node2539,
    periodNodeOk_node2540, periodNodeOk_node2541, periodNodeOk_node2542, periodNodeOk_node2543,
    periodNodeOk_node2544, periodNodeOk_node2545, periodNodeOk_node2546, periodNodeOk_node2547,
    periodNodeOk_node2548, periodNodeOk_node2549, periodNodeOk_node2550, periodNodeOk_node2551,
    periodNodeOk_node2552, periodNodeOk_node2553, periodNodeOk_node2554, periodNodeOk_node2555,
    periodNodeOk_node2556, periodNodeOk_node2557, periodNodeOk_node2558, periodNodeOk_node2559]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
