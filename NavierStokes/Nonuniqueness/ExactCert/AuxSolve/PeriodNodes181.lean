/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes169
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5792 to 5823 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5792 ≤ a ≤ 5823`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `169` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds181`: the stored words of the 32 nodes.
* `periodNodeOk_node5792` to `periodNodeOk_node5823`: one node each.
* `periodNodeOk_block181`: the 32 nodes together.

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

/-- The stored words of the nodes `5792` to `5823`: four words of 64 bits a node, a node a line. -/
def periodBounds181 : List ℕ := [
  0x0000002b9b0ed915, 0x0000002b9b1b6cad, 0x00000000006e2083, 0x00000000003ee1f4,
  0x0000002b36d4a4d1, 0x0000002b36e13869, 0x00000000006ce205, 0x00000000003ee1f4,
  0x0000002ad2d8f478, 0x0000002ad2e58810, 0x00000000006ba9ad, 0x00000000003ee1f4,
  0x0000002a6eeb93bb, 0x0000002a6ef82753, 0x00000000006a77f0, 0x00000000003ee1f4,
  0x0000002a0af77186, 0x0000002a0b04051e, 0x0000000000694d4e, 0x00000000003ee1f4,
  0x00000029a706b920, 0x00000029a7134cb8, 0x0000000000682a34, 0x00000000003ee1f4,
  0x000000294340149e, 0x00000029434ca836, 0x0000000000670edb, 0x00000000003ee1f4,
  0x00000028dfddcdfb, 0x00000028dfea6193, 0x000000000065fb37, 0x00000000003ee1f4,
  0x000000287d20d547, 0x000000287d2d68df, 0x000000000064eef3, 0x00000000003ee1f4,
  0x000000281b428b11, 0x000000281b4f1ea9, 0x000000000063e983, 0x00000000003ee1f4,
  0x00000027ba686403, 0x00000027ba74f79c, 0x000000000062ea37, 0x00000000003ee1f4,
  0x000000275a9c07ac, 0x000000275aa89b44, 0x000000000061f061, 0x00000000003ee1f4,
  0x00000026fbc98ca3, 0x00000026fbd6203b, 0x000000000060fb71, 0x00000000003ee1f4,
  0x000000269dc41f28, 0x000000269dd0b2c0, 0x0000000000600b0d, 0x00000000003ee1f4,
  0x00000026404ffc98, 0x00000026405c9030, 0x00000000005f1f22, 0x00000000003ee1f4,
  0x00000025e32f8953, 0x00000025e33c1ceb, 0x00000000005e37d8, 0x00000000003ee1f4,
  0x0000002586309f24, 0x00000025863d32bc, 0x00000000005d5589, 0x00000000003ee1f4,
  0x0000002529372e0e, 0x000000252943c1a6, 0x00000000005c78a2, 0x00000000003ee1f4,
  0x00000024cc42e8f2, 0x00000024cc4f7c8a, 0x00000000005ba186, 0x00000000003ee1f4,
  0x000000246f6ed613, 0x000000246f7b69ab, 0x00000000005ad072, 0x00000000003ee1f4,
  0x0000002412eaf64c, 0x0000002412f789e4, 0x00000000005a0570, 0x00000000003ee1f4,
  0x00000023b6f17daf, 0x00000023b6fe1147, 0x000000000059404a, 0x00000000003ee1f4,
  0x000000235bba061a, 0x000000235bc699b2, 0x0000000000588098, 0x00000000003ee1f4,
  0x00000023016d870d, 0x00000023017a1aa5, 0x000000000057c5d0, 0x00000000003ee1f4,
  0x00000022a81da65f, 0x00000022a82a39f7, 0x0000000000570f5f, 0x00000000003ee1f4,
  0x000000224fc132a0, 0x000000224fcdc638, 0x0000000000565cc3, 0x00000000003ee1f4,
  0x00000021f836763a, 0x00000021f84309d2, 0x000000000055ada4, 0x00000000003ee1f4,
  0x00000021a14ace76, 0x00000021a157620e, 0x00000000005501e0, 0x00000000003ee1f4,
  0x000000214ac5d063, 0x000000214ad263fb, 0x000000000054598d, 0x00000000003ee1f4,
  0x00000020f47584d5, 0x00000020f482186d, 0x000000000053b4eb, 0x00000000003ee1f4,
  0x000000209e390f06, 0x000000209e45a29e, 0x0000000000531452, 0x00000000003ee1f4,
  0x00000020480772e1, 0x0000002048140679, 0x0000000000527818, 0x00000000003ee1f4]

/-- The node `a = 5792` passes its test. -/
theorem periodNodeOk_node5792 : periodNodeOk periodBounds181 5792 = true := by
  cega

/-- The node `a = 5793` passes its test. -/
theorem periodNodeOk_node5793 : periodNodeOk periodBounds181 5793 = true := by
  cega

/-- The node `a = 5794` passes its test. -/
theorem periodNodeOk_node5794 : periodNodeOk periodBounds181 5794 = true := by
  cega

/-- The node `a = 5795` passes its test. -/
theorem periodNodeOk_node5795 : periodNodeOk periodBounds181 5795 = true := by
  cega

/-- The node `a = 5796` passes its test. -/
theorem periodNodeOk_node5796 : periodNodeOk periodBounds181 5796 = true := by
  cega

/-- The node `a = 5797` passes its test. -/
theorem periodNodeOk_node5797 : periodNodeOk periodBounds181 5797 = true := by
  cega

/-- The node `a = 5798` passes its test. -/
theorem periodNodeOk_node5798 : periodNodeOk periodBounds181 5798 = true := by
  cega

/-- The node `a = 5799` passes its test. -/
theorem periodNodeOk_node5799 : periodNodeOk periodBounds181 5799 = true := by
  cega

/-- The node `a = 5800` passes its test. -/
theorem periodNodeOk_node5800 : periodNodeOk periodBounds181 5800 = true := by
  cega

/-- The node `a = 5801` passes its test. -/
theorem periodNodeOk_node5801 : periodNodeOk periodBounds181 5801 = true := by
  cega

/-- The node `a = 5802` passes its test. -/
theorem periodNodeOk_node5802 : periodNodeOk periodBounds181 5802 = true := by
  cega

/-- The node `a = 5803` passes its test. -/
theorem periodNodeOk_node5803 : periodNodeOk periodBounds181 5803 = true := by
  cega

/-- The node `a = 5804` passes its test. -/
theorem periodNodeOk_node5804 : periodNodeOk periodBounds181 5804 = true := by
  cega

/-- The node `a = 5805` passes its test. -/
theorem periodNodeOk_node5805 : periodNodeOk periodBounds181 5805 = true := by
  cega

/-- The node `a = 5806` passes its test. -/
theorem periodNodeOk_node5806 : periodNodeOk periodBounds181 5806 = true := by
  cega

/-- The node `a = 5807` passes its test. -/
theorem periodNodeOk_node5807 : periodNodeOk periodBounds181 5807 = true := by
  cega

/-- The node `a = 5808` passes its test. -/
theorem periodNodeOk_node5808 : periodNodeOk periodBounds181 5808 = true := by
  cega

/-- The node `a = 5809` passes its test. -/
theorem periodNodeOk_node5809 : periodNodeOk periodBounds181 5809 = true := by
  cega

/-- The node `a = 5810` passes its test. -/
theorem periodNodeOk_node5810 : periodNodeOk periodBounds181 5810 = true := by
  cega

/-- The node `a = 5811` passes its test. -/
theorem periodNodeOk_node5811 : periodNodeOk periodBounds181 5811 = true := by
  cega

/-- The node `a = 5812` passes its test. -/
theorem periodNodeOk_node5812 : periodNodeOk periodBounds181 5812 = true := by
  cega

/-- The node `a = 5813` passes its test. -/
theorem periodNodeOk_node5813 : periodNodeOk periodBounds181 5813 = true := by
  cega

/-- The node `a = 5814` passes its test. -/
theorem periodNodeOk_node5814 : periodNodeOk periodBounds181 5814 = true := by
  cega

/-- The node `a = 5815` passes its test. -/
theorem periodNodeOk_node5815 : periodNodeOk periodBounds181 5815 = true := by
  cega

/-- The node `a = 5816` passes its test. -/
theorem periodNodeOk_node5816 : periodNodeOk periodBounds181 5816 = true := by
  cega

/-- The node `a = 5817` passes its test. -/
theorem periodNodeOk_node5817 : periodNodeOk periodBounds181 5817 = true := by
  cega

/-- The node `a = 5818` passes its test. -/
theorem periodNodeOk_node5818 : periodNodeOk periodBounds181 5818 = true := by
  cega

/-- The node `a = 5819` passes its test. -/
theorem periodNodeOk_node5819 : periodNodeOk periodBounds181 5819 = true := by
  cega

/-- The node `a = 5820` passes its test. -/
theorem periodNodeOk_node5820 : periodNodeOk periodBounds181 5820 = true := by
  cega

/-- The node `a = 5821` passes its test. -/
theorem periodNodeOk_node5821 : periodNodeOk periodBounds181 5821 = true := by
  cega

/-- The node `a = 5822` passes its test. -/
theorem periodNodeOk_node5822 : periodNodeOk periodBounds181 5822 = true := by
  cega

/-- The node `a = 5823` passes its test. -/
theorem periodNodeOk_node5823 : periodNodeOk periodBounds181 5823 = true := by
  cega

/-- The nodes `5792 ≤ a ≤ 5823` pass their tests. -/
theorem periodNodeOk_block181 (a : ℕ) (h₁ : 5792 ≤ a) (h₂ : a < 5824) :
    periodNodeOk periodBounds181 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5792, periodNodeOk_node5793, periodNodeOk_node5794, periodNodeOk_node5795,
    periodNodeOk_node5796, periodNodeOk_node5797, periodNodeOk_node5798, periodNodeOk_node5799,
    periodNodeOk_node5800, periodNodeOk_node5801, periodNodeOk_node5802, periodNodeOk_node5803,
    periodNodeOk_node5804, periodNodeOk_node5805, periodNodeOk_node5806, periodNodeOk_node5807,
    periodNodeOk_node5808, periodNodeOk_node5809, periodNodeOk_node5810, periodNodeOk_node5811,
    periodNodeOk_node5812, periodNodeOk_node5813, periodNodeOk_node5814, periodNodeOk_node5815,
    periodNodeOk_node5816, periodNodeOk_node5817, periodNodeOk_node5818, periodNodeOk_node5819,
    periodNodeOk_node5820, periodNodeOk_node5821, periodNodeOk_node5822, periodNodeOk_node5823]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
