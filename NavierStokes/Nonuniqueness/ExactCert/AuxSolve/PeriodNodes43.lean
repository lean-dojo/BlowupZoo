/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes31
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1376 to 1407 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1376 ≤ a ≤ 1407`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `31` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds43`: the stored words of the 32 nodes.
* `periodNodeOk_node1376` to `periodNodeOk_node1407`: one node each.
* `periodNodeOk_block43`: the 32 nodes together.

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

/-- The stored words of the nodes `1376` to `1407`: four words of 64 bits a node, a node a line. -/
def periodBounds43 : List ℕ := [
  0x0000000000000000, 0x00000000000851c3, 0x00000000f62cbd7f, 0x00000000003ef47e,
  0x0000000000000000, 0x000000000009ea82, 0x00000000f1db93ac, 0x00000000003ef3e5,
  0x0000000000000000, 0x00000000000ac821, 0x00000000ed9f99b1, 0x00000000003ef350,
  0x0000000000000000, 0x00000000000a38b8, 0x00000000e9786374, 0x00000000003ef2c1,
  0x0000000000000000, 0x000000000008bf15, 0x00000000e5658fca, 0x00000000003ef238,
  0x0000000000000000, 0x000000000007a07f, 0x00000000e166c480, 0x00000000003ef1b7,
  0x0000000000000000, 0x000000000007d326, 0x00000000dd7ba988, 0x00000000003ef13d,
  0x0000000000000000, 0x000000000009313f, 0x00000000d9a3e450, 0x00000000003ef0c9,
  0x0000000000000000, 0x00000000000a9955, 0x00000000d5df1445, 0x00000000003ef05b,
  0x0000000000000000, 0x00000000000adeab, 0x00000000d22cd146, 0x00000000003eeff0,
  0x0000000000000000, 0x000000000009c165, 0x00000000ce8cac43, 0x00000000003eef87,
  0x0000000000000000, 0x00000000000821da, 0x00000000cafe31e1, 0x00000000003eef1f,
  0x0000000000000000, 0x00000000000746fc, 0x00000000c780ee88, 0x00000000003eeeb7,
  0x0000000000000000, 0x000000000007d2f8, 0x00000000c41472e2, 0x00000000003eee50,
  0x0000000000000000, 0x0000000000094298, 0x00000000c0b857dc, 0x00000000003eedea,
  0x0000000000000000, 0x00000000000a5ecd, 0x00000000bd6c4139, 0x00000000003eed86,
  0x0000000000000000, 0x00000000000a3f85, 0x00000000ba2fde36, 0x00000000003eed26,
  0x0000000000000000, 0x00000000000908b7, 0x00000000b702e813, 0x00000000003eecca,
  0x0000000000000000, 0x000000000007c72c, 0x00000000b3e51eee, 0x00000000003eec72,
  0x0000000000000000, 0x0000000000078d79, 0x00000000b0d6458d, 0x00000000003eec20,
  0x0000000000000000, 0x0000000000088f15, 0x00000000add61d11, 0x00000000003eebd3,
  0x0000000000000000, 0x000000000009f6aa, 0x00000000aae46181, 0x00000000003eeb8a,
  0x0000000000000000, 0x00000000000a97fc, 0x00000000a800c7df, 0x00000000003eeb43,
  0x0000000000000000, 0x000000000009e84a, 0x00000000a52afe30, 0x00000000003eeafe,
  0x0000000000000000, 0x0000000000086fd3, 0x00000000a262ad69, 0x00000000003eeaba,
  0x0000000000000000, 0x000000000007586c, 0x000000009fa77ccf, 0x00000000003eea76,
  0x0000000000000000, 0x00000000000778ef, 0x000000009cf915fa, 0x00000000003eea32,
  0x0000000000000000, 0x000000000008a7fc, 0x000000009a5728aa, 0x00000000003ee9ee,
  0x0000000000000000, 0x000000000009e305, 0x0000000097c16d7e, 0x00000000003ee9ac,
  0x0000000000000000, 0x00000000000a267e, 0x000000009537a70c, 0x00000000003ee96b,
  0x0000000000000000, 0x00000000000942c3, 0x0000000092b9a117, 0x00000000003ee92c,
  0x0000000000000000, 0x000000000007fec3, 0x0000000090472e19, 0x00000000003ee8f1]

/-- The node `a = 1376` passes its test. -/
theorem periodNodeOk_node1376 : periodNodeOk periodBounds43 1376 = true := by
  cega

/-- The node `a = 1377` passes its test. -/
theorem periodNodeOk_node1377 : periodNodeOk periodBounds43 1377 = true := by
  cega

/-- The node `a = 1378` passes its test. -/
theorem periodNodeOk_node1378 : periodNodeOk periodBounds43 1378 = true := by
  cega

/-- The node `a = 1379` passes its test. -/
theorem periodNodeOk_node1379 : periodNodeOk periodBounds43 1379 = true := by
  cega

/-- The node `a = 1380` passes its test. -/
theorem periodNodeOk_node1380 : periodNodeOk periodBounds43 1380 = true := by
  cega

/-- The node `a = 1381` passes its test. -/
theorem periodNodeOk_node1381 : periodNodeOk periodBounds43 1381 = true := by
  cega

/-- The node `a = 1382` passes its test. -/
theorem periodNodeOk_node1382 : periodNodeOk periodBounds43 1382 = true := by
  cega

/-- The node `a = 1383` passes its test. -/
theorem periodNodeOk_node1383 : periodNodeOk periodBounds43 1383 = true := by
  cega

/-- The node `a = 1384` passes its test. -/
theorem periodNodeOk_node1384 : periodNodeOk periodBounds43 1384 = true := by
  cega

/-- The node `a = 1385` passes its test. -/
theorem periodNodeOk_node1385 : periodNodeOk periodBounds43 1385 = true := by
  cega

/-- The node `a = 1386` passes its test. -/
theorem periodNodeOk_node1386 : periodNodeOk periodBounds43 1386 = true := by
  cega

/-- The node `a = 1387` passes its test. -/
theorem periodNodeOk_node1387 : periodNodeOk periodBounds43 1387 = true := by
  cega

/-- The node `a = 1388` passes its test. -/
theorem periodNodeOk_node1388 : periodNodeOk periodBounds43 1388 = true := by
  cega

/-- The node `a = 1389` passes its test. -/
theorem periodNodeOk_node1389 : periodNodeOk periodBounds43 1389 = true := by
  cega

/-- The node `a = 1390` passes its test. -/
theorem periodNodeOk_node1390 : periodNodeOk periodBounds43 1390 = true := by
  cega

/-- The node `a = 1391` passes its test. -/
theorem periodNodeOk_node1391 : periodNodeOk periodBounds43 1391 = true := by
  cega

/-- The node `a = 1392` passes its test. -/
theorem periodNodeOk_node1392 : periodNodeOk periodBounds43 1392 = true := by
  cega

/-- The node `a = 1393` passes its test. -/
theorem periodNodeOk_node1393 : periodNodeOk periodBounds43 1393 = true := by
  cega

/-- The node `a = 1394` passes its test. -/
theorem periodNodeOk_node1394 : periodNodeOk periodBounds43 1394 = true := by
  cega

/-- The node `a = 1395` passes its test. -/
theorem periodNodeOk_node1395 : periodNodeOk periodBounds43 1395 = true := by
  cega

/-- The node `a = 1396` passes its test. -/
theorem periodNodeOk_node1396 : periodNodeOk periodBounds43 1396 = true := by
  cega

/-- The node `a = 1397` passes its test. -/
theorem periodNodeOk_node1397 : periodNodeOk periodBounds43 1397 = true := by
  cega

/-- The node `a = 1398` passes its test. -/
theorem periodNodeOk_node1398 : periodNodeOk periodBounds43 1398 = true := by
  cega

/-- The node `a = 1399` passes its test. -/
theorem periodNodeOk_node1399 : periodNodeOk periodBounds43 1399 = true := by
  cega

/-- The node `a = 1400` passes its test. -/
theorem periodNodeOk_node1400 : periodNodeOk periodBounds43 1400 = true := by
  cega

/-- The node `a = 1401` passes its test. -/
theorem periodNodeOk_node1401 : periodNodeOk periodBounds43 1401 = true := by
  cega

/-- The node `a = 1402` passes its test. -/
theorem periodNodeOk_node1402 : periodNodeOk periodBounds43 1402 = true := by
  cega

/-- The node `a = 1403` passes its test. -/
theorem periodNodeOk_node1403 : periodNodeOk periodBounds43 1403 = true := by
  cega

/-- The node `a = 1404` passes its test. -/
theorem periodNodeOk_node1404 : periodNodeOk periodBounds43 1404 = true := by
  cega

/-- The node `a = 1405` passes its test. -/
theorem periodNodeOk_node1405 : periodNodeOk periodBounds43 1405 = true := by
  cega

/-- The node `a = 1406` passes its test. -/
theorem periodNodeOk_node1406 : periodNodeOk periodBounds43 1406 = true := by
  cega

/-- The node `a = 1407` passes its test. -/
theorem periodNodeOk_node1407 : periodNodeOk periodBounds43 1407 = true := by
  cega

/-- The nodes `1376 ≤ a ≤ 1407` pass their tests. -/
theorem periodNodeOk_block43 (a : ℕ) (h₁ : 1376 ≤ a) (h₂ : a < 1408) :
    periodNodeOk periodBounds43 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1376, periodNodeOk_node1377, periodNodeOk_node1378, periodNodeOk_node1379,
    periodNodeOk_node1380, periodNodeOk_node1381, periodNodeOk_node1382, periodNodeOk_node1383,
    periodNodeOk_node1384, periodNodeOk_node1385, periodNodeOk_node1386, periodNodeOk_node1387,
    periodNodeOk_node1388, periodNodeOk_node1389, periodNodeOk_node1390, periodNodeOk_node1391,
    periodNodeOk_node1392, periodNodeOk_node1393, periodNodeOk_node1394, periodNodeOk_node1395,
    periodNodeOk_node1396, periodNodeOk_node1397, periodNodeOk_node1398, periodNodeOk_node1399,
    periodNodeOk_node1400, periodNodeOk_node1401, periodNodeOk_node1402, periodNodeOk_node1403,
    periodNodeOk_node1404, periodNodeOk_node1405, periodNodeOk_node1406, periodNodeOk_node1407]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
