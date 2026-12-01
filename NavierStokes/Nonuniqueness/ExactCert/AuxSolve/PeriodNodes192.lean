/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes180
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6144 to 6175 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6144 ≤ a ≤ 6175`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `180` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds192`: the stored words of the 32 nodes.
* `periodNodeOk_node6144` to `periodNodeOk_node6175`: one node each.
* `periodNodeOk_block192`: the 32 nodes together.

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

/-- The stored words of the nodes `6144` to `6175`: four words of 64 bits a node, a node a line. -/
def periodBounds192 : List ℕ := [
  0x0000000012c46770, 0x0000000012d0fb08, 0x00000000003fb7ae, 0x00000000003ee1f4,
  0x0000000013be8499, 0x0000000013cb1831, 0x00000000003fc30a, 0x00000000003ee1f4,
  0x0000000014c0a9af, 0x0000000014cd3d47, 0x00000000003fcf0c, 0x00000000003ee1f4,
  0x0000000015caab42, 0x0000000015d73eda, 0x00000000003fdba8, 0x00000000003ee1f4,
  0x0000000016dd0022, 0x0000000016e993ba, 0x00000000003fe8ca, 0x00000000003ee1f4,
  0x0000000017f8c6c3, 0x0000000018055a5b, 0x00000000003ff660, 0x00000000003ee1f4,
  0x00000000191fa4f9, 0x00000000192c3891, 0x0000000000400457, 0x00000000003ee1f4,
  0x000000001a538757, 0x000000001a601aef, 0x00000000004012a8, 0x00000000003ee1f4,
  0x000000001b964e13, 0x000000001ba2e1ab, 0x0000000000402157, 0x00000000003ee1f4,
  0x000000001ce97a01, 0x000000001cf60d99, 0x0000000000403076, 0x00000000003ee1f4,
  0x000000001e4debfe, 0x000000001e5a7f96, 0x0000000000404020, 0x00000000003ee1f4,
  0x000000001fc3c488, 0x000000001fd05820, 0x0000000000405078, 0x00000000003ee1f4,
  0x00000000214a6ae0, 0x000000002156fe78, 0x000000000040619e, 0x00000000003ee1f4,
  0x0000000022e0bbcc, 0x0000000022ed4f64, 0x00000000004073ac, 0x00000000003ee1f4,
  0x000000002485590c, 0x000000002491eca4, 0x00000000004086b2, 0x00000000003ee1f4,
  0x0000000026370bc2, 0x0000000026439f5a, 0x0000000000409ab1, 0x00000000003ee1f4,
  0x0000000027f5263d, 0x000000002801b9d5, 0x000000000040af9c, 0x00000000003ee1f4,
  0x0000000029bfcf30, 0x0000000029cc62c8, 0x000000000040c55b, 0x00000000003ee1f4,
  0x000000002b9822cb, 0x000000002ba4b663, 0x000000000040dbd5, 0x00000000003ee1f4,
  0x000000002d801ee9, 0x000000002d8cb281, 0x000000000040f2ef, 0x00000000003ee1f4,
  0x000000002f7a5bd8, 0x000000002f86ef70, 0x0000000000410a9b, 0x00000000003ee1f4,
  0x000000003189a02c, 0x00000000319633c4, 0x00000000004122d9, 0x00000000003ee1f4,
  0x0000000033b066d4, 0x0000000033bcfa6c, 0x0000000000413bbc, 0x00000000003ee1f4,
  0x0000000035f071c2, 0x0000000035fd055a, 0x0000000000415566, 0x00000000003ee1f4,
  0x00000000384a804f, 0x00000000385713e7, 0x0000000000417002, 0x00000000003ee1f4,
  0x000000003abe39ac, 0x000000003acacd44, 0x0000000000418bc0, 0x00000000003ee1f4,
  0x000000003d4a51f9, 0x000000003d56e591, 0x000000000041a8c4, 0x00000000003ee1f4,
  0x000000003fece615, 0x000000003ff979ae, 0x000000000041c729, 0x00000000003ee1f4,
  0x0000000042a3fef2, 0x0000000042b0928a, 0x000000000041e6f5, 0x00000000003ee1f4,
  0x00000000456e2329, 0x00000000457ab6c1, 0x000000000042081d, 0x00000000003ee1f4,
  0x00000000484ad761, 0x0000000048576af9, 0x0000000000422a85, 0x00000000003ee1f4,
  0x000000004b3aeea9, 0x000000004b478241, 0x0000000000424e0a, 0x00000000003ee1f4]

/-- The node `a = 6144` passes its test. -/
theorem periodNodeOk_node6144 : periodNodeOk periodBounds192 6144 = true := by
  cega

/-- The node `a = 6145` passes its test. -/
theorem periodNodeOk_node6145 : periodNodeOk periodBounds192 6145 = true := by
  cega

/-- The node `a = 6146` passes its test. -/
theorem periodNodeOk_node6146 : periodNodeOk periodBounds192 6146 = true := by
  cega

/-- The node `a = 6147` passes its test. -/
theorem periodNodeOk_node6147 : periodNodeOk periodBounds192 6147 = true := by
  cega

/-- The node `a = 6148` passes its test. -/
theorem periodNodeOk_node6148 : periodNodeOk periodBounds192 6148 = true := by
  cega

/-- The node `a = 6149` passes its test. -/
theorem periodNodeOk_node6149 : periodNodeOk periodBounds192 6149 = true := by
  cega

/-- The node `a = 6150` passes its test. -/
theorem periodNodeOk_node6150 : periodNodeOk periodBounds192 6150 = true := by
  cega

/-- The node `a = 6151` passes its test. -/
theorem periodNodeOk_node6151 : periodNodeOk periodBounds192 6151 = true := by
  cega

/-- The node `a = 6152` passes its test. -/
theorem periodNodeOk_node6152 : periodNodeOk periodBounds192 6152 = true := by
  cega

/-- The node `a = 6153` passes its test. -/
theorem periodNodeOk_node6153 : periodNodeOk periodBounds192 6153 = true := by
  cega

/-- The node `a = 6154` passes its test. -/
theorem periodNodeOk_node6154 : periodNodeOk periodBounds192 6154 = true := by
  cega

/-- The node `a = 6155` passes its test. -/
theorem periodNodeOk_node6155 : periodNodeOk periodBounds192 6155 = true := by
  cega

/-- The node `a = 6156` passes its test. -/
theorem periodNodeOk_node6156 : periodNodeOk periodBounds192 6156 = true := by
  cega

/-- The node `a = 6157` passes its test. -/
theorem periodNodeOk_node6157 : periodNodeOk periodBounds192 6157 = true := by
  cega

/-- The node `a = 6158` passes its test. -/
theorem periodNodeOk_node6158 : periodNodeOk periodBounds192 6158 = true := by
  cega

/-- The node `a = 6159` passes its test. -/
theorem periodNodeOk_node6159 : periodNodeOk periodBounds192 6159 = true := by
  cega

/-- The node `a = 6160` passes its test. -/
theorem periodNodeOk_node6160 : periodNodeOk periodBounds192 6160 = true := by
  cega

/-- The node `a = 6161` passes its test. -/
theorem periodNodeOk_node6161 : periodNodeOk periodBounds192 6161 = true := by
  cega

/-- The node `a = 6162` passes its test. -/
theorem periodNodeOk_node6162 : periodNodeOk periodBounds192 6162 = true := by
  cega

/-- The node `a = 6163` passes its test. -/
theorem periodNodeOk_node6163 : periodNodeOk periodBounds192 6163 = true := by
  cega

/-- The node `a = 6164` passes its test. -/
theorem periodNodeOk_node6164 : periodNodeOk periodBounds192 6164 = true := by
  cega

/-- The node `a = 6165` passes its test. -/
theorem periodNodeOk_node6165 : periodNodeOk periodBounds192 6165 = true := by
  cega

/-- The node `a = 6166` passes its test. -/
theorem periodNodeOk_node6166 : periodNodeOk periodBounds192 6166 = true := by
  cega

/-- The node `a = 6167` passes its test. -/
theorem periodNodeOk_node6167 : periodNodeOk periodBounds192 6167 = true := by
  cega

/-- The node `a = 6168` passes its test. -/
theorem periodNodeOk_node6168 : periodNodeOk periodBounds192 6168 = true := by
  cega

/-- The node `a = 6169` passes its test. -/
theorem periodNodeOk_node6169 : periodNodeOk periodBounds192 6169 = true := by
  cega

/-- The node `a = 6170` passes its test. -/
theorem periodNodeOk_node6170 : periodNodeOk periodBounds192 6170 = true := by
  cega

/-- The node `a = 6171` passes its test. -/
theorem periodNodeOk_node6171 : periodNodeOk periodBounds192 6171 = true := by
  cega

/-- The node `a = 6172` passes its test. -/
theorem periodNodeOk_node6172 : periodNodeOk periodBounds192 6172 = true := by
  cega

/-- The node `a = 6173` passes its test. -/
theorem periodNodeOk_node6173 : periodNodeOk periodBounds192 6173 = true := by
  cega

/-- The node `a = 6174` passes its test. -/
theorem periodNodeOk_node6174 : periodNodeOk periodBounds192 6174 = true := by
  cega

/-- The node `a = 6175` passes its test. -/
theorem periodNodeOk_node6175 : periodNodeOk periodBounds192 6175 = true := by
  cega

/-- The nodes `6144 ≤ a ≤ 6175` pass their tests. -/
theorem periodNodeOk_block192 (a : ℕ) (h₁ : 6144 ≤ a) (h₂ : a < 6176) :
    periodNodeOk periodBounds192 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6144, periodNodeOk_node6145, periodNodeOk_node6146, periodNodeOk_node6147,
    periodNodeOk_node6148, periodNodeOk_node6149, periodNodeOk_node6150, periodNodeOk_node6151,
    periodNodeOk_node6152, periodNodeOk_node6153, periodNodeOk_node6154, periodNodeOk_node6155,
    periodNodeOk_node6156, periodNodeOk_node6157, periodNodeOk_node6158, periodNodeOk_node6159,
    periodNodeOk_node6160, periodNodeOk_node6161, periodNodeOk_node6162, periodNodeOk_node6163,
    periodNodeOk_node6164, periodNodeOk_node6165, periodNodeOk_node6166, periodNodeOk_node6167,
    periodNodeOk_node6168, periodNodeOk_node6169, periodNodeOk_node6170, periodNodeOk_node6171,
    periodNodeOk_node6172, periodNodeOk_node6173, periodNodeOk_node6174, periodNodeOk_node6175]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
