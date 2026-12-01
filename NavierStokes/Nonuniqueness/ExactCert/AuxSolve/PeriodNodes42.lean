/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes30
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1344 to 1375 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1344 ≤ a ≤ 1375`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `30` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds42`: the stored words of the 32 nodes.
* `periodNodeOk_node1344` to `periodNodeOk_node1375`: one node each.
* `periodNodeOk_block42`: the 32 nodes together.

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

/-- The stored words of the nodes `1344` to `1375`: four words of 64 bits a node, a node a line. -/
def periodBounds42 : List ℕ := [
  0x0000000000000000, 0x00000000000b92ae, 0x00000001b9bffdc5, 0x00000000003f148c,
  0x0000000000000000, 0x00000000000c22d7, 0x00000001b1804667, 0x00000000003f1308,
  0x0000000000000000, 0x00000000000add4a, 0x00000001a96c796e, 0x00000000003f118c,
  0x0000000000000000, 0x000000000008c049, 0x00000001a1837f16, 0x00000000003f1015,
  0x0000000000000000, 0x00000000000773c5, 0x0000000199c44155, 0x00000000003f0ea4,
  0x0000000000000000, 0x000000000007eea8, 0x00000001922db214, 0x00000000003f0d39,
  0x0000000000000000, 0x000000000009b226, 0x000000018abed0f4, 0x00000000003f0bd5,
  0x0000000000000000, 0x00000000000b3a35, 0x000000018376af38, 0x00000000003f0a7b,
  0x0000000000000000, 0x00000000000b421d, 0x000000017c54711d, 0x00000000003f092d,
  0x0000000000000000, 0x000000000009ceb7, 0x0000000175574c38, 0x00000000003f07ed,
  0x0000000000000000, 0x00000000000823f3, 0x000000016e7e8351, 0x00000000003f06bd,
  0x0000000000000000, 0x000000000007b237, 0x0000000167c96096, 0x00000000003f059d,
  0x0000000000000000, 0x000000000008e1f0, 0x0000000161372f7a, 0x00000000003f048a,
  0x0000000000000000, 0x00000000000abcd4, 0x000000015ac73775, 0x00000000003f0383,
  0x0000000000000000, 0x00000000000bba69, 0x000000015478b8de, 0x00000000003f0285,
  0x0000000000000000, 0x00000000000b0454, 0x000000014e4aec68, 0x00000000003f018c,
  0x0000000000000000, 0x00000000000925eb, 0x00000001483d0552, 0x00000000003f0098,
  0x0000000000000000, 0x0000000000079803, 0x00000001424e35c3, 0x00000000003effa6,
  0x0000000000000000, 0x0000000000078b89, 0x000000013c7db447, 0x00000000003efeb7,
  0x0000000000000000, 0x000000000008f34d, 0x0000000136cac132, 0x00000000003efdcb,
  0x0000000000000000, 0x00000000000a961e, 0x000000013134aabc, 0x00000000003efce5,
  0x0000000000000000, 0x00000000000b1644, 0x000000012bbacedf, 0x00000000003efc06,
  0x0000000000000000, 0x00000000000a11f6, 0x00000001265c9aaa, 0x00000000003efb30,
  0x0000000000000000, 0x0000000000086eec, 0x0000000121198723, 0x00000000003efa65,
  0x0000000000000000, 0x00000000000795ea, 0x000000011bf1146f, 0x00000000003ef9a5,
  0x0000000000000000, 0x000000000008442c, 0x0000000116e2c454, 0x00000000003ef8ee,
  0x0000000000000000, 0x000000000009ee1e, 0x0000000111ee1544, 0x00000000003ef840,
  0x0000000000000000, 0x00000000000b33d1, 0x000000010d127efb, 0x00000000003ef799,
  0x0000000000000000, 0x00000000000b0476, 0x00000001084f715d, 0x00000000003ef6f6,
  0x0000000000000000, 0x0000000000097ec3, 0x0000000103a455d8, 0x00000000003ef656,
  0x0000000000000000, 0x000000000007d626, 0x00000000ff1092d2, 0x00000000003ef5b7,
  0x0000000000000000, 0x0000000000075573, 0x00000000fa93906d, 0x00000000003ef51a]

/-- The node `a = 1344` passes its test. -/
theorem periodNodeOk_node1344 : periodNodeOk periodBounds42 1344 = true := by
  cega

/-- The node `a = 1345` passes its test. -/
theorem periodNodeOk_node1345 : periodNodeOk periodBounds42 1345 = true := by
  cega

/-- The node `a = 1346` passes its test. -/
theorem periodNodeOk_node1346 : periodNodeOk periodBounds42 1346 = true := by
  cega

/-- The node `a = 1347` passes its test. -/
theorem periodNodeOk_node1347 : periodNodeOk periodBounds42 1347 = true := by
  cega

/-- The node `a = 1348` passes its test. -/
theorem periodNodeOk_node1348 : periodNodeOk periodBounds42 1348 = true := by
  cega

/-- The node `a = 1349` passes its test. -/
theorem periodNodeOk_node1349 : periodNodeOk periodBounds42 1349 = true := by
  cega

/-- The node `a = 1350` passes its test. -/
theorem periodNodeOk_node1350 : periodNodeOk periodBounds42 1350 = true := by
  cega

/-- The node `a = 1351` passes its test. -/
theorem periodNodeOk_node1351 : periodNodeOk periodBounds42 1351 = true := by
  cega

/-- The node `a = 1352` passes its test. -/
theorem periodNodeOk_node1352 : periodNodeOk periodBounds42 1352 = true := by
  cega

/-- The node `a = 1353` passes its test. -/
theorem periodNodeOk_node1353 : periodNodeOk periodBounds42 1353 = true := by
  cega

/-- The node `a = 1354` passes its test. -/
theorem periodNodeOk_node1354 : periodNodeOk periodBounds42 1354 = true := by
  cega

/-- The node `a = 1355` passes its test. -/
theorem periodNodeOk_node1355 : periodNodeOk periodBounds42 1355 = true := by
  cega

/-- The node `a = 1356` passes its test. -/
theorem periodNodeOk_node1356 : periodNodeOk periodBounds42 1356 = true := by
  cega

/-- The node `a = 1357` passes its test. -/
theorem periodNodeOk_node1357 : periodNodeOk periodBounds42 1357 = true := by
  cega

/-- The node `a = 1358` passes its test. -/
theorem periodNodeOk_node1358 : periodNodeOk periodBounds42 1358 = true := by
  cega

/-- The node `a = 1359` passes its test. -/
theorem periodNodeOk_node1359 : periodNodeOk periodBounds42 1359 = true := by
  cega

/-- The node `a = 1360` passes its test. -/
theorem periodNodeOk_node1360 : periodNodeOk periodBounds42 1360 = true := by
  cega

/-- The node `a = 1361` passes its test. -/
theorem periodNodeOk_node1361 : periodNodeOk periodBounds42 1361 = true := by
  cega

/-- The node `a = 1362` passes its test. -/
theorem periodNodeOk_node1362 : periodNodeOk periodBounds42 1362 = true := by
  cega

/-- The node `a = 1363` passes its test. -/
theorem periodNodeOk_node1363 : periodNodeOk periodBounds42 1363 = true := by
  cega

/-- The node `a = 1364` passes its test. -/
theorem periodNodeOk_node1364 : periodNodeOk periodBounds42 1364 = true := by
  cega

/-- The node `a = 1365` passes its test. -/
theorem periodNodeOk_node1365 : periodNodeOk periodBounds42 1365 = true := by
  cega

/-- The node `a = 1366` passes its test. -/
theorem periodNodeOk_node1366 : periodNodeOk periodBounds42 1366 = true := by
  cega

/-- The node `a = 1367` passes its test. -/
theorem periodNodeOk_node1367 : periodNodeOk periodBounds42 1367 = true := by
  cega

/-- The node `a = 1368` passes its test. -/
theorem periodNodeOk_node1368 : periodNodeOk periodBounds42 1368 = true := by
  cega

/-- The node `a = 1369` passes its test. -/
theorem periodNodeOk_node1369 : periodNodeOk periodBounds42 1369 = true := by
  cega

/-- The node `a = 1370` passes its test. -/
theorem periodNodeOk_node1370 : periodNodeOk periodBounds42 1370 = true := by
  cega

/-- The node `a = 1371` passes its test. -/
theorem periodNodeOk_node1371 : periodNodeOk periodBounds42 1371 = true := by
  cega

/-- The node `a = 1372` passes its test. -/
theorem periodNodeOk_node1372 : periodNodeOk periodBounds42 1372 = true := by
  cega

/-- The node `a = 1373` passes its test. -/
theorem periodNodeOk_node1373 : periodNodeOk periodBounds42 1373 = true := by
  cega

/-- The node `a = 1374` passes its test. -/
theorem periodNodeOk_node1374 : periodNodeOk periodBounds42 1374 = true := by
  cega

/-- The node `a = 1375` passes its test. -/
theorem periodNodeOk_node1375 : periodNodeOk periodBounds42 1375 = true := by
  cega

/-- The nodes `1344 ≤ a ≤ 1375` pass their tests. -/
theorem periodNodeOk_block42 (a : ℕ) (h₁ : 1344 ≤ a) (h₂ : a < 1376) :
    periodNodeOk periodBounds42 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1344, periodNodeOk_node1345, periodNodeOk_node1346, periodNodeOk_node1347,
    periodNodeOk_node1348, periodNodeOk_node1349, periodNodeOk_node1350, periodNodeOk_node1351,
    periodNodeOk_node1352, periodNodeOk_node1353, periodNodeOk_node1354, periodNodeOk_node1355,
    periodNodeOk_node1356, periodNodeOk_node1357, periodNodeOk_node1358, periodNodeOk_node1359,
    periodNodeOk_node1360, periodNodeOk_node1361, periodNodeOk_node1362, periodNodeOk_node1363,
    periodNodeOk_node1364, periodNodeOk_node1365, periodNodeOk_node1366, periodNodeOk_node1367,
    periodNodeOk_node1368, periodNodeOk_node1369, periodNodeOk_node1370, periodNodeOk_node1371,
    periodNodeOk_node1372, periodNodeOk_node1373, periodNodeOk_node1374, periodNodeOk_node1375]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
