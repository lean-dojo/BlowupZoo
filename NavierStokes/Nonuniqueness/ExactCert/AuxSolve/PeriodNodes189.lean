/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes177
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6048 to 6079 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6048 ≤ a ≤ 6079`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `177` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds189`: the stored words of the 32 nodes.
* `periodNodeOk_node6048` to `periodNodeOk_node6079`: one node each.
* `periodNodeOk_block189`: the 32 nodes together.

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

/-- The stored words of the nodes `6048` to `6079`: four words of 64 bits a node, a node a line. -/
def periodBounds189 : List ℕ := [
  0x0000000000000000, 0x000000000007af64, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007abed, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007a27f, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007bfb4, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000081189, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000087edc, 0x00000000003ee226, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000008ddc6, 0x00000000003ee227, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000091552, 0x00000000003ee22a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000009309a, 0x00000000003ee22c, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000095681, 0x00000000003ee22d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000009aeac, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000a4902, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000b18c5, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000c0418, 0x00000000003ee230, 0x00000000003ee1f4,
  0x00000000000065f4, 0x00000000000cf98c, 0x00000000003ee233, 0x00000000003ee1f4,
  0x0000000000016719, 0x00000000000dfab1, 0x00000000003ee238, 0x00000000003ee1f4,
  0x00000000000281b0, 0x00000000000f1548, 0x00000000003ee23f, 0x00000000003ee1f4,
  0x000000000003bf59, 0x00000000001052f1, 0x00000000003ee247, 0x00000000003ee1f4,
  0x0000000000051aba, 0x000000000011ae52, 0x00000000003ee253, 0x00000000003ee1f4,
  0x0000000000068394, 0x000000000013172c, 0x00000000003ee261, 0x00000000003ee1f4,
  0x000000000007eeab, 0x0000000000148243, 0x00000000003ee271, 0x00000000003ee1f4,
  0x00000000000964df, 0x000000000015f877, 0x00000000003ee283, 0x00000000003ee1f4,
  0x00000000000b056e, 0x0000000000179906, 0x00000000003ee295, 0x00000000003ee1f4,
  0x00000000000cf938, 0x0000000000198cd0, 0x00000000003ee2a6, 0x00000000003ee1f4,
  0x00000000000f5ff5, 0x00000000001bf38d, 0x00000000003ee2b6, 0x00000000003ee1f4,
  0x00000000001243eb, 0x00000000001ed783, 0x00000000003ee2c6, 0x00000000003ee1f4,
  0x0000000000159b23, 0x0000000000222ebb, 0x00000000003ee2d9, 0x00000000003ee1f4,
  0x00000000001952d2, 0x000000000025e66a, 0x00000000003ee2f0, 0x00000000003ee1f4,
  0x00000000001d5b3c, 0x000000000029eed4, 0x00000000003ee30c, 0x00000000003ee1f4,
  0x000000000021ac09, 0x00000000002e3fa1, 0x00000000003ee32f, 0x00000000003ee1f4,
  0x0000000000264092, 0x000000000032d42a, 0x00000000003ee359, 0x00000000003ee1f4,
  0x00000000002b12fd, 0x000000000037a695, 0x00000000003ee38a, 0x00000000003ee1f4]

/-- The node `a = 6048` passes its test. -/
theorem periodNodeOk_node6048 : periodNodeOk periodBounds189 6048 = true := by
  cega

/-- The node `a = 6049` passes its test. -/
theorem periodNodeOk_node6049 : periodNodeOk periodBounds189 6049 = true := by
  cega

/-- The node `a = 6050` passes its test. -/
theorem periodNodeOk_node6050 : periodNodeOk periodBounds189 6050 = true := by
  cega

/-- The node `a = 6051` passes its test. -/
theorem periodNodeOk_node6051 : periodNodeOk periodBounds189 6051 = true := by
  cega

/-- The node `a = 6052` passes its test. -/
theorem periodNodeOk_node6052 : periodNodeOk periodBounds189 6052 = true := by
  cega

/-- The node `a = 6053` passes its test. -/
theorem periodNodeOk_node6053 : periodNodeOk periodBounds189 6053 = true := by
  cega

/-- The node `a = 6054` passes its test. -/
theorem periodNodeOk_node6054 : periodNodeOk periodBounds189 6054 = true := by
  cega

/-- The node `a = 6055` passes its test. -/
theorem periodNodeOk_node6055 : periodNodeOk periodBounds189 6055 = true := by
  cega

/-- The node `a = 6056` passes its test. -/
theorem periodNodeOk_node6056 : periodNodeOk periodBounds189 6056 = true := by
  cega

/-- The node `a = 6057` passes its test. -/
theorem periodNodeOk_node6057 : periodNodeOk periodBounds189 6057 = true := by
  cega

/-- The node `a = 6058` passes its test. -/
theorem periodNodeOk_node6058 : periodNodeOk periodBounds189 6058 = true := by
  cega

/-- The node `a = 6059` passes its test. -/
theorem periodNodeOk_node6059 : periodNodeOk periodBounds189 6059 = true := by
  cega

/-- The node `a = 6060` passes its test. -/
theorem periodNodeOk_node6060 : periodNodeOk periodBounds189 6060 = true := by
  cega

/-- The node `a = 6061` passes its test. -/
theorem periodNodeOk_node6061 : periodNodeOk periodBounds189 6061 = true := by
  cega

/-- The node `a = 6062` passes its test. -/
theorem periodNodeOk_node6062 : periodNodeOk periodBounds189 6062 = true := by
  cega

/-- The node `a = 6063` passes its test. -/
theorem periodNodeOk_node6063 : periodNodeOk periodBounds189 6063 = true := by
  cega

/-- The node `a = 6064` passes its test. -/
theorem periodNodeOk_node6064 : periodNodeOk periodBounds189 6064 = true := by
  cega

/-- The node `a = 6065` passes its test. -/
theorem periodNodeOk_node6065 : periodNodeOk periodBounds189 6065 = true := by
  cega

/-- The node `a = 6066` passes its test. -/
theorem periodNodeOk_node6066 : periodNodeOk periodBounds189 6066 = true := by
  cega

/-- The node `a = 6067` passes its test. -/
theorem periodNodeOk_node6067 : periodNodeOk periodBounds189 6067 = true := by
  cega

/-- The node `a = 6068` passes its test. -/
theorem periodNodeOk_node6068 : periodNodeOk periodBounds189 6068 = true := by
  cega

/-- The node `a = 6069` passes its test. -/
theorem periodNodeOk_node6069 : periodNodeOk periodBounds189 6069 = true := by
  cega

/-- The node `a = 6070` passes its test. -/
theorem periodNodeOk_node6070 : periodNodeOk periodBounds189 6070 = true := by
  cega

/-- The node `a = 6071` passes its test. -/
theorem periodNodeOk_node6071 : periodNodeOk periodBounds189 6071 = true := by
  cega

/-- The node `a = 6072` passes its test. -/
theorem periodNodeOk_node6072 : periodNodeOk periodBounds189 6072 = true := by
  cega

/-- The node `a = 6073` passes its test. -/
theorem periodNodeOk_node6073 : periodNodeOk periodBounds189 6073 = true := by
  cega

/-- The node `a = 6074` passes its test. -/
theorem periodNodeOk_node6074 : periodNodeOk periodBounds189 6074 = true := by
  cega

/-- The node `a = 6075` passes its test. -/
theorem periodNodeOk_node6075 : periodNodeOk periodBounds189 6075 = true := by
  cega

/-- The node `a = 6076` passes its test. -/
theorem periodNodeOk_node6076 : periodNodeOk periodBounds189 6076 = true := by
  cega

/-- The node `a = 6077` passes its test. -/
theorem periodNodeOk_node6077 : periodNodeOk periodBounds189 6077 = true := by
  cega

/-- The node `a = 6078` passes its test. -/
theorem periodNodeOk_node6078 : periodNodeOk periodBounds189 6078 = true := by
  cega

/-- The node `a = 6079` passes its test. -/
theorem periodNodeOk_node6079 : periodNodeOk periodBounds189 6079 = true := by
  cega

/-- The nodes `6048 ≤ a ≤ 6079` pass their tests. -/
theorem periodNodeOk_block189 (a : ℕ) (h₁ : 6048 ≤ a) (h₂ : a < 6080) :
    periodNodeOk periodBounds189 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6048, periodNodeOk_node6049, periodNodeOk_node6050, periodNodeOk_node6051,
    periodNodeOk_node6052, periodNodeOk_node6053, periodNodeOk_node6054, periodNodeOk_node6055,
    periodNodeOk_node6056, periodNodeOk_node6057, periodNodeOk_node6058, periodNodeOk_node6059,
    periodNodeOk_node6060, periodNodeOk_node6061, periodNodeOk_node6062, periodNodeOk_node6063,
    periodNodeOk_node6064, periodNodeOk_node6065, periodNodeOk_node6066, periodNodeOk_node6067,
    periodNodeOk_node6068, periodNodeOk_node6069, periodNodeOk_node6070, periodNodeOk_node6071,
    periodNodeOk_node6072, periodNodeOk_node6073, periodNodeOk_node6074, periodNodeOk_node6075,
    periodNodeOk_node6076, periodNodeOk_node6077, periodNodeOk_node6078, periodNodeOk_node6079]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
