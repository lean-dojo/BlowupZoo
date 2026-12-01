/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes28
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1280 to 1311 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1280 ≤ a ≤ 1311`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `28` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds40`: the stored words of the 32 nodes.
* `periodNodeOk_node1280` to `periodNodeOk_node1311`: one node each.
* `periodNodeOk_block40`: the 32 nodes together.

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

/-- The stored words of the nodes `1280` to `1311`: four words of 64 bits a node, a node a line. -/
def periodBounds40 : List ℕ := [
  0x0000000000000000, 0x00000000000b9b52, 0x00000006500fe7b9, 0x00000000004071a7,
  0x0000000000000000, 0x000000000008b4fe, 0x000000062d48ff8c, 0x0000000000406492,
  0x0000000000000000, 0x000000000007e830, 0x000000060b55cc7f, 0x00000000004057d6,
  0x0000000000000000, 0x000000000009aa84, 0x00000005ea30a1a7, 0x0000000000404b77,
  0x0000000000000000, 0x00000000000c5eef, 0x00000005c9d40b29, 0x0000000000403f7d,
  0x000000000001223b, 0x00000000000db5d3, 0x00000005aa3ad2e8, 0x00000000004033f3,
  0x000000000000052c, 0x00000000000c98c4, 0x000000058b60000b, 0x00000000004028de,
  0x0000000000000000, 0x00000000000a0aad, 0x000000056d3ed136, 0x0000000000401e40,
  0x0000000000000000, 0x0000000000084708, 0x000000054fd2b2a5, 0x0000000000401415,
  0x0000000000000000, 0x000000000008dfa0, 0x0000000533173227, 0x0000000000400a54,
  0x0000000000000000, 0x00000000000b6aee, 0x000000051707f35d, 0x00000000004000f2,
  0x0000000000014607, 0x00000000000dd99f, 0x00000004fba0a6a5, 0x00000000003ff7df,
  0x00000000000195f4, 0x00000000000e298c, 0x00000004e0dd0454, 0x00000000003fef0f,
  0x0000000000000000, 0x00000000000c0ca3, 0x00000004c6b8cd10, 0x00000000003fe679,
  0x0000000000000000, 0x0000000000092758, 0x00000004ad2fcee0, 0x00000000003fde15,
  0x0000000000000000, 0x000000000007b683, 0x00000004943ded92, 0x00000000003fd5e4,
  0x0000000000000000, 0x000000000008bd26, 0x000000047bdf2c62, 0x00000000003fcde9,
  0x0000000000000000, 0x00000000000b3a1d, 0x00000004640fb698, 0x00000000003fc62b,
  0x000000000000743c, 0x00000000000d07d4, 0x000000044ccbe50c, 0x00000000003fbeb0,
  0x00000000000013f0, 0x00000000000ca788, 0x0000000436103f49, 0x00000000003fb77f,
  0x0000000000000000, 0x00000000000a7a48, 0x000000041fd977f9, 0x00000000003fb09c,
  0x0000000000000000, 0x0000000000086787, 0x000000040a246549, 0x00000000003faa05,
  0x0000000000000000, 0x0000000000084079, 0x00000003f4edf6e6, 0x00000000003fa3b6,
  0x0000000000000000, 0x00000000000a397c, 0x00000003e0332b9c, 0x00000000003f9da8,
  0x000000000000294c, 0x00000000000cbce4, 0x00000003cbf108ba, 0x00000000003f97d0,
  0x0000000000012659, 0x00000000000db9f1, 0x00000003b82494f1, 0x00000000003f9224,
  0x0000000000000000, 0x00000000000c587c, 0x00000003a4cad790, 0x00000000003f8c9c,
  0x0000000000000000, 0x000000000009a951, 0x0000000391e0dc21, 0x00000000003f8734,
  0x0000000000000000, 0x000000000007c46c, 0x000000037f63b951, 0x00000000003f81e8,
  0x0000000000000000, 0x00000000000812b2, 0x000000036d509987, 0x00000000003f7cbb,
  0x0000000000000000, 0x00000000000a2d5e, 0x000000035ba4c31c, 0x00000000003f77b2,
  0x0000000000000000, 0x00000000000c3dd7, 0x000000034a5d9e4c, 0x00000000003f72d1]

/-- The node `a = 1280` passes its test. -/
theorem periodNodeOk_node1280 : periodNodeOk periodBounds40 1280 = true := by
  cega

/-- The node `a = 1281` passes its test. -/
theorem periodNodeOk_node1281 : periodNodeOk periodBounds40 1281 = true := by
  cega

/-- The node `a = 1282` passes its test. -/
theorem periodNodeOk_node1282 : periodNodeOk periodBounds40 1282 = true := by
  cega

/-- The node `a = 1283` passes its test. -/
theorem periodNodeOk_node1283 : periodNodeOk periodBounds40 1283 = true := by
  cega

/-- The node `a = 1284` passes its test. -/
theorem periodNodeOk_node1284 : periodNodeOk periodBounds40 1284 = true := by
  cega

/-- The node `a = 1285` passes its test. -/
theorem periodNodeOk_node1285 : periodNodeOk periodBounds40 1285 = true := by
  cega

/-- The node `a = 1286` passes its test. -/
theorem periodNodeOk_node1286 : periodNodeOk periodBounds40 1286 = true := by
  cega

/-- The node `a = 1287` passes its test. -/
theorem periodNodeOk_node1287 : periodNodeOk periodBounds40 1287 = true := by
  cega

/-- The node `a = 1288` passes its test. -/
theorem periodNodeOk_node1288 : periodNodeOk periodBounds40 1288 = true := by
  cega

/-- The node `a = 1289` passes its test. -/
theorem periodNodeOk_node1289 : periodNodeOk periodBounds40 1289 = true := by
  cega

/-- The node `a = 1290` passes its test. -/
theorem periodNodeOk_node1290 : periodNodeOk periodBounds40 1290 = true := by
  cega

/-- The node `a = 1291` passes its test. -/
theorem periodNodeOk_node1291 : periodNodeOk periodBounds40 1291 = true := by
  cega

/-- The node `a = 1292` passes its test. -/
theorem periodNodeOk_node1292 : periodNodeOk periodBounds40 1292 = true := by
  cega

/-- The node `a = 1293` passes its test. -/
theorem periodNodeOk_node1293 : periodNodeOk periodBounds40 1293 = true := by
  cega

/-- The node `a = 1294` passes its test. -/
theorem periodNodeOk_node1294 : periodNodeOk periodBounds40 1294 = true := by
  cega

/-- The node `a = 1295` passes its test. -/
theorem periodNodeOk_node1295 : periodNodeOk periodBounds40 1295 = true := by
  cega

/-- The node `a = 1296` passes its test. -/
theorem periodNodeOk_node1296 : periodNodeOk periodBounds40 1296 = true := by
  cega

/-- The node `a = 1297` passes its test. -/
theorem periodNodeOk_node1297 : periodNodeOk periodBounds40 1297 = true := by
  cega

/-- The node `a = 1298` passes its test. -/
theorem periodNodeOk_node1298 : periodNodeOk periodBounds40 1298 = true := by
  cega

/-- The node `a = 1299` passes its test. -/
theorem periodNodeOk_node1299 : periodNodeOk periodBounds40 1299 = true := by
  cega

/-- The node `a = 1300` passes its test. -/
theorem periodNodeOk_node1300 : periodNodeOk periodBounds40 1300 = true := by
  cega

/-- The node `a = 1301` passes its test. -/
theorem periodNodeOk_node1301 : periodNodeOk periodBounds40 1301 = true := by
  cega

/-- The node `a = 1302` passes its test. -/
theorem periodNodeOk_node1302 : periodNodeOk periodBounds40 1302 = true := by
  cega

/-- The node `a = 1303` passes its test. -/
theorem periodNodeOk_node1303 : periodNodeOk periodBounds40 1303 = true := by
  cega

/-- The node `a = 1304` passes its test. -/
theorem periodNodeOk_node1304 : periodNodeOk periodBounds40 1304 = true := by
  cega

/-- The node `a = 1305` passes its test. -/
theorem periodNodeOk_node1305 : periodNodeOk periodBounds40 1305 = true := by
  cega

/-- The node `a = 1306` passes its test. -/
theorem periodNodeOk_node1306 : periodNodeOk periodBounds40 1306 = true := by
  cega

/-- The node `a = 1307` passes its test. -/
theorem periodNodeOk_node1307 : periodNodeOk periodBounds40 1307 = true := by
  cega

/-- The node `a = 1308` passes its test. -/
theorem periodNodeOk_node1308 : periodNodeOk periodBounds40 1308 = true := by
  cega

/-- The node `a = 1309` passes its test. -/
theorem periodNodeOk_node1309 : periodNodeOk periodBounds40 1309 = true := by
  cega

/-- The node `a = 1310` passes its test. -/
theorem periodNodeOk_node1310 : periodNodeOk periodBounds40 1310 = true := by
  cega

/-- The node `a = 1311` passes its test. -/
theorem periodNodeOk_node1311 : periodNodeOk periodBounds40 1311 = true := by
  cega

/-- The nodes `1280 ≤ a ≤ 1311` pass their tests. -/
theorem periodNodeOk_block40 (a : ℕ) (h₁ : 1280 ≤ a) (h₂ : a < 1312) :
    periodNodeOk periodBounds40 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1280, periodNodeOk_node1281, periodNodeOk_node1282, periodNodeOk_node1283,
    periodNodeOk_node1284, periodNodeOk_node1285, periodNodeOk_node1286, periodNodeOk_node1287,
    periodNodeOk_node1288, periodNodeOk_node1289, periodNodeOk_node1290, periodNodeOk_node1291,
    periodNodeOk_node1292, periodNodeOk_node1293, periodNodeOk_node1294, periodNodeOk_node1295,
    periodNodeOk_node1296, periodNodeOk_node1297, periodNodeOk_node1298, periodNodeOk_node1299,
    periodNodeOk_node1300, periodNodeOk_node1301, periodNodeOk_node1302, periodNodeOk_node1303,
    periodNodeOk_node1304, periodNodeOk_node1305, periodNodeOk_node1306, periodNodeOk_node1307,
    periodNodeOk_node1308, periodNodeOk_node1309, periodNodeOk_node1310, periodNodeOk_node1311]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
