/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes70
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2624 to 2655 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2624 ≤ a ≤ 2655`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `70` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds82`: the stored words of the 32 nodes.
* `periodNodeOk_node2624` to `periodNodeOk_node2655`: one node each.
* `periodNodeOk_block82`: the 32 nodes together.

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

/-- The stored words of the nodes `2624` to `2655`: four words of 64 bits a node, a node a line. -/
def periodBounds82 : List ℕ := [
  0x00000d839b017f1d, 0x00000d839b0e12b5, 0x00000000ba2fde36, 0x00000000003eed26,
  0x00000dadd6308c77, 0x00000dadd63d200f, 0x00000000bd6c4139, 0x00000000003eed86,
  0x00000dd87c448869, 0x00000dd87c511c02, 0x00000000c0b857dc, 0x00000000003eedea,
  0x00000e0395136d31, 0x00000e03952000c9, 0x00000000c41472e2, 0x00000000003eee50,
  0x00000e2f2da860eb, 0x00000e2f2db4f483, 0x00000000c780ee88, 0x00000000003eeeb7,
  0x00000e5b55e04f23, 0x00000e5b55ece2bb, 0x00000000cafe31e1, 0x00000000003eef1f,
  0x00000e881d5de111, 0x00000e881d6a74a9, 0x00000000ce8cac43, 0x00000000003eef87,
  0x00000eb5907e55ad, 0x00000eb5908ae945, 0x00000000d22cd146, 0x00000000003eeff0,
  0x00000ee3b5fb0ae0, 0x00000ee3b6079e78, 0x00000000d5df1445, 0x00000000003ef05b,
  0x00000f128dc03012, 0x00000f128dccc3aa, 0x00000000d9a3e450, 0x00000000003ef0c9,
  0x00000f42113f7e72, 0x00000f42114c120a, 0x00000000dd7ba988, 0x00000000003ef13d,
  0x00000f723533bdaa, 0x00000f7235405142, 0x00000000e166c480, 0x00000000003ef1b7,
  0x00000fa2ec78a97a, 0x00000fa2ec853d12, 0x00000000e5658fca, 0x00000000003ef238,
  0x00000fd42b5c0d9d, 0x00000fd42b68a135, 0x00000000e9786374, 0x00000000003ef2c1,
  0x00001005eaaed6dd, 0x00001005eabb6a75, 0x00000000ed9f99b1, 0x00000000003ef350,
  0x0000103829e71192, 0x0000103829f3a52a, 0x00000000f1db93ac, 0x00000000003ef3e5,
  0x0000106aefd548dd, 0x0000106aefe1dc75, 0x00000000f62cbd7f, 0x00000000003ef47e,
  0x0000109e49be62b6, 0x0000109e49caf64e, 0x00000000fa93906d, 0x00000000003ef51a,
  0x000010d24905c148, 0x000010d2491254e0, 0x00000000ff1092d2, 0x00000000003ef5b7,
  0x00001106ffe5ce51, 0x00001106fff261e9, 0x0000000103a455d8, 0x00000000003ef656,
  0x0000113c7dec7f76, 0x0000113c7df9130e, 0x00000001084f715d, 0x00000000003ef6f6,
  0x00001172cd014e60, 0x00001172cd0de1f8, 0x000000010d127efb, 0x00000000003ef799,
  0x000011a9ef9ed323, 0x000011a9efab66bb, 0x0000000111ee1544, 0x00000000003ef840,
  0x000011e1e0a95485, 0x000011e1e0b5e81d, 0x0000000116e2c454, 0x00000000003ef8ee,
  0x0000121a94f2d816, 0x0000121a94ff6bae, 0x000000011bf1146f, 0x00000000003ef9a5,
  0x00001253fe1f40e5, 0x00001253fe2bd47d, 0x0000000121198723, 0x00000000003efa65,
  0x0000128e0e4c0a5e, 0x0000128e0e589df6, 0x00000001265c9aaa, 0x00000000003efb30,
  0x000012c8bbb0bc52, 0x000012c8bbbd4fea, 0x000000012bbacedf, 0x00000000003efc06,
  0x00001304036a85f1, 0x0000130403771989, 0x000000013134aabc, 0x00000000003efce5,
  0x0000133fead06c2d, 0x0000133feadcffc5, 0x0000000136cac132, 0x00000000003efdcb,
  0x0000137c7efdc142, 0x0000137c7f0a54da, 0x000000013c7db447, 0x00000000003efeb7,
  0x000013b9d2a4e7d9, 0x000013b9d2b17b71, 0x00000001424e35c3, 0x00000000003effa6]

/-- The node `a = 2624` passes its test. -/
theorem periodNodeOk_node2624 : periodNodeOk periodBounds82 2624 = true := by
  cega

/-- The node `a = 2625` passes its test. -/
theorem periodNodeOk_node2625 : periodNodeOk periodBounds82 2625 = true := by
  cega

/-- The node `a = 2626` passes its test. -/
theorem periodNodeOk_node2626 : periodNodeOk periodBounds82 2626 = true := by
  cega

/-- The node `a = 2627` passes its test. -/
theorem periodNodeOk_node2627 : periodNodeOk periodBounds82 2627 = true := by
  cega

/-- The node `a = 2628` passes its test. -/
theorem periodNodeOk_node2628 : periodNodeOk periodBounds82 2628 = true := by
  cega

/-- The node `a = 2629` passes its test. -/
theorem periodNodeOk_node2629 : periodNodeOk periodBounds82 2629 = true := by
  cega

/-- The node `a = 2630` passes its test. -/
theorem periodNodeOk_node2630 : periodNodeOk periodBounds82 2630 = true := by
  cega

/-- The node `a = 2631` passes its test. -/
theorem periodNodeOk_node2631 : periodNodeOk periodBounds82 2631 = true := by
  cega

/-- The node `a = 2632` passes its test. -/
theorem periodNodeOk_node2632 : periodNodeOk periodBounds82 2632 = true := by
  cega

/-- The node `a = 2633` passes its test. -/
theorem periodNodeOk_node2633 : periodNodeOk periodBounds82 2633 = true := by
  cega

/-- The node `a = 2634` passes its test. -/
theorem periodNodeOk_node2634 : periodNodeOk periodBounds82 2634 = true := by
  cega

/-- The node `a = 2635` passes its test. -/
theorem periodNodeOk_node2635 : periodNodeOk periodBounds82 2635 = true := by
  cega

/-- The node `a = 2636` passes its test. -/
theorem periodNodeOk_node2636 : periodNodeOk periodBounds82 2636 = true := by
  cega

/-- The node `a = 2637` passes its test. -/
theorem periodNodeOk_node2637 : periodNodeOk periodBounds82 2637 = true := by
  cega

/-- The node `a = 2638` passes its test. -/
theorem periodNodeOk_node2638 : periodNodeOk periodBounds82 2638 = true := by
  cega

/-- The node `a = 2639` passes its test. -/
theorem periodNodeOk_node2639 : periodNodeOk periodBounds82 2639 = true := by
  cega

/-- The node `a = 2640` passes its test. -/
theorem periodNodeOk_node2640 : periodNodeOk periodBounds82 2640 = true := by
  cega

/-- The node `a = 2641` passes its test. -/
theorem periodNodeOk_node2641 : periodNodeOk periodBounds82 2641 = true := by
  cega

/-- The node `a = 2642` passes its test. -/
theorem periodNodeOk_node2642 : periodNodeOk periodBounds82 2642 = true := by
  cega

/-- The node `a = 2643` passes its test. -/
theorem periodNodeOk_node2643 : periodNodeOk periodBounds82 2643 = true := by
  cega

/-- The node `a = 2644` passes its test. -/
theorem periodNodeOk_node2644 : periodNodeOk periodBounds82 2644 = true := by
  cega

/-- The node `a = 2645` passes its test. -/
theorem periodNodeOk_node2645 : periodNodeOk periodBounds82 2645 = true := by
  cega

/-- The node `a = 2646` passes its test. -/
theorem periodNodeOk_node2646 : periodNodeOk periodBounds82 2646 = true := by
  cega

/-- The node `a = 2647` passes its test. -/
theorem periodNodeOk_node2647 : periodNodeOk periodBounds82 2647 = true := by
  cega

/-- The node `a = 2648` passes its test. -/
theorem periodNodeOk_node2648 : periodNodeOk periodBounds82 2648 = true := by
  cega

/-- The node `a = 2649` passes its test. -/
theorem periodNodeOk_node2649 : periodNodeOk periodBounds82 2649 = true := by
  cega

/-- The node `a = 2650` passes its test. -/
theorem periodNodeOk_node2650 : periodNodeOk periodBounds82 2650 = true := by
  cega

/-- The node `a = 2651` passes its test. -/
theorem periodNodeOk_node2651 : periodNodeOk periodBounds82 2651 = true := by
  cega

/-- The node `a = 2652` passes its test. -/
theorem periodNodeOk_node2652 : periodNodeOk periodBounds82 2652 = true := by
  cega

/-- The node `a = 2653` passes its test. -/
theorem periodNodeOk_node2653 : periodNodeOk periodBounds82 2653 = true := by
  cega

/-- The node `a = 2654` passes its test. -/
theorem periodNodeOk_node2654 : periodNodeOk periodBounds82 2654 = true := by
  cega

/-- The node `a = 2655` passes its test. -/
theorem periodNodeOk_node2655 : periodNodeOk periodBounds82 2655 = true := by
  cega

/-- The nodes `2624 ≤ a ≤ 2655` pass their tests. -/
theorem periodNodeOk_block82 (a : ℕ) (h₁ : 2624 ≤ a) (h₂ : a < 2656) :
    periodNodeOk periodBounds82 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2624, periodNodeOk_node2625, periodNodeOk_node2626, periodNodeOk_node2627,
    periodNodeOk_node2628, periodNodeOk_node2629, periodNodeOk_node2630, periodNodeOk_node2631,
    periodNodeOk_node2632, periodNodeOk_node2633, periodNodeOk_node2634, periodNodeOk_node2635,
    periodNodeOk_node2636, periodNodeOk_node2637, periodNodeOk_node2638, periodNodeOk_node2639,
    periodNodeOk_node2640, periodNodeOk_node2641, periodNodeOk_node2642, periodNodeOk_node2643,
    periodNodeOk_node2644, periodNodeOk_node2645, periodNodeOk_node2646, periodNodeOk_node2647,
    periodNodeOk_node2648, periodNodeOk_node2649, periodNodeOk_node2650, periodNodeOk_node2651,
    periodNodeOk_node2652, periodNodeOk_node2653, periodNodeOk_node2654, periodNodeOk_node2655]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
