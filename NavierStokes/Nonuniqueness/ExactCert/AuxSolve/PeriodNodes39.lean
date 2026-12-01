/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes27
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1248 to 1279 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1248 ≤ a ≤ 1279`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `27` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds39`: the stored words of the 32 nodes.
* `periodNodeOk_node1248` to `periodNodeOk_node1279`: one node each.
* `periodNodeOk_block39`: the 32 nodes together.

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

/-- The stored words of the nodes `1248` to `1279`: four words of 64 bits a node, a node a line. -/
def periodBounds39 : List ℕ := [
  0x0000000000000000, 0x000000000009c81e, 0x0000000d0634e9da, 0x00000000004379c3,
  0x0000000000000000, 0x00000000000a61c0, 0x0000000cb8ce18d5, 0x0000000000435253,
  0x000000000000d87b, 0x00000000000d6c13, 0x0000000c6d622ef3, 0x0000000000432c59,
  0x000000000003df6c, 0x0000000000107304, 0x0000000c23e33bde, 0x00000000004307b0,
  0x0000000000045c73, 0x000000000010f00b, 0x0000000bdc439925, 0x000000000042e432,
  0x000000000001c62f, 0x00000000000e59c7, 0x0000000b9675e760, 0x000000000042c1c5,
  0x0000000000000000, 0x00000000000a96e2, 0x0000000b526d12be, 0x000000000042a058,
  0x0000000000000000, 0x00000000000875ae, 0x0000000b101c5d03, 0x0000000000427fe8,
  0x0000000000000000, 0x0000000000096a16, 0x0000000acf776a17, 0x0000000000426079,
  0x0000000000000000, 0x00000000000c6ad7, 0x0000000a90724b9c, 0x0000000000424218,
  0x0000000000024522, 0x00000000000ed8ba, 0x0000000a5301885e, 0x00000000004224d1,
  0x0000000000021923, 0x00000000000eacbb, 0x0000000a171a1d89, 0x00000000004208ac,
  0x0000000000000000, 0x00000000000c1f65, 0x00000009dcb178c9, 0x000000000041edaa,
  0x0000000000000000, 0x0000000000096eda, 0x00000009a3bd6c3f, 0x000000000041d3c4,
  0x0000000000000000, 0x000000000008f87b, 0x000000096c341e72, 0x000000000041bae8,
  0x0000000000000000, 0x00000000000b3c00, 0x00000009360bf937, 0x000000000041a2ff,
  0x000000000001d988, 0x00000000000e6d20, 0x00000009013b9adb, 0x0000000000418beb,
  0x0000000000035977, 0x00000000000fed0f, 0x00000008cdb9cc1e, 0x0000000000417594,
  0x000000000001de5c, 0x00000000000e71f4, 0x000000089b7d7ca7, 0x0000000000415fe2,
  0x0000000000000000, 0x00000000000b153d, 0x000000086a7dc614, 0x0000000000414aca,
  0x0000000000000000, 0x0000000000086c54, 0x000000083ab1f45c, 0x0000000000413645,
  0x0000000000000000, 0x0000000000086da8, 0x000000080c119126, 0x0000000000412256,
  0x0000000000000000, 0x00000000000adecc, 0x00000007de946f1e, 0x0000000000410f07,
  0x000000000000ff80, 0x00000000000d9318, 0x00000007b232b260, 0x000000000040fc62,
  0x000000000001ad19, 0x00000000000e40b1, 0x0000000786e4d3cd, 0x000000000040ea70,
  0x0000000000000000, 0x00000000000c644b, 0x000000075ca39e4c, 0x000000000040d938,
  0x0000000000000000, 0x000000000009a4ef, 0x000000073368263f, 0x000000000040c8b6,
  0x0000000000000000, 0x0000000000086a59, 0x000000070b2bbcd9, 0x000000000040b8e3,
  0x0000000000000000, 0x000000000009d66b, 0x00000006e3e7e1c7, 0x000000000040a9af,
  0x0000000000003d00, 0x00000000000cd098, 0x00000006bd9635fa, 0x0000000000409b07,
  0x0000000000025856, 0x00000000000eebee, 0x0000000698307217, 0x0000000000408cd8,
  0x000000000001d30a, 0x00000000000e66a2, 0x0000000673b06241, 0x0000000000407f11]

/-- The node `a = 1248` passes its test. -/
theorem periodNodeOk_node1248 : periodNodeOk periodBounds39 1248 = true := by
  cega

/-- The node `a = 1249` passes its test. -/
theorem periodNodeOk_node1249 : periodNodeOk periodBounds39 1249 = true := by
  cega

/-- The node `a = 1250` passes its test. -/
theorem periodNodeOk_node1250 : periodNodeOk periodBounds39 1250 = true := by
  cega

/-- The node `a = 1251` passes its test. -/
theorem periodNodeOk_node1251 : periodNodeOk periodBounds39 1251 = true := by
  cega

/-- The node `a = 1252` passes its test. -/
theorem periodNodeOk_node1252 : periodNodeOk periodBounds39 1252 = true := by
  cega

/-- The node `a = 1253` passes its test. -/
theorem periodNodeOk_node1253 : periodNodeOk periodBounds39 1253 = true := by
  cega

/-- The node `a = 1254` passes its test. -/
theorem periodNodeOk_node1254 : periodNodeOk periodBounds39 1254 = true := by
  cega

/-- The node `a = 1255` passes its test. -/
theorem periodNodeOk_node1255 : periodNodeOk periodBounds39 1255 = true := by
  cega

/-- The node `a = 1256` passes its test. -/
theorem periodNodeOk_node1256 : periodNodeOk periodBounds39 1256 = true := by
  cega

/-- The node `a = 1257` passes its test. -/
theorem periodNodeOk_node1257 : periodNodeOk periodBounds39 1257 = true := by
  cega

/-- The node `a = 1258` passes its test. -/
theorem periodNodeOk_node1258 : periodNodeOk periodBounds39 1258 = true := by
  cega

/-- The node `a = 1259` passes its test. -/
theorem periodNodeOk_node1259 : periodNodeOk periodBounds39 1259 = true := by
  cega

/-- The node `a = 1260` passes its test. -/
theorem periodNodeOk_node1260 : periodNodeOk periodBounds39 1260 = true := by
  cega

/-- The node `a = 1261` passes its test. -/
theorem periodNodeOk_node1261 : periodNodeOk periodBounds39 1261 = true := by
  cega

/-- The node `a = 1262` passes its test. -/
theorem periodNodeOk_node1262 : periodNodeOk periodBounds39 1262 = true := by
  cega

/-- The node `a = 1263` passes its test. -/
theorem periodNodeOk_node1263 : periodNodeOk periodBounds39 1263 = true := by
  cega

/-- The node `a = 1264` passes its test. -/
theorem periodNodeOk_node1264 : periodNodeOk periodBounds39 1264 = true := by
  cega

/-- The node `a = 1265` passes its test. -/
theorem periodNodeOk_node1265 : periodNodeOk periodBounds39 1265 = true := by
  cega

/-- The node `a = 1266` passes its test. -/
theorem periodNodeOk_node1266 : periodNodeOk periodBounds39 1266 = true := by
  cega

/-- The node `a = 1267` passes its test. -/
theorem periodNodeOk_node1267 : periodNodeOk periodBounds39 1267 = true := by
  cega

/-- The node `a = 1268` passes its test. -/
theorem periodNodeOk_node1268 : periodNodeOk periodBounds39 1268 = true := by
  cega

/-- The node `a = 1269` passes its test. -/
theorem periodNodeOk_node1269 : periodNodeOk periodBounds39 1269 = true := by
  cega

/-- The node `a = 1270` passes its test. -/
theorem periodNodeOk_node1270 : periodNodeOk periodBounds39 1270 = true := by
  cega

/-- The node `a = 1271` passes its test. -/
theorem periodNodeOk_node1271 : periodNodeOk periodBounds39 1271 = true := by
  cega

/-- The node `a = 1272` passes its test. -/
theorem periodNodeOk_node1272 : periodNodeOk periodBounds39 1272 = true := by
  cega

/-- The node `a = 1273` passes its test. -/
theorem periodNodeOk_node1273 : periodNodeOk periodBounds39 1273 = true := by
  cega

/-- The node `a = 1274` passes its test. -/
theorem periodNodeOk_node1274 : periodNodeOk periodBounds39 1274 = true := by
  cega

/-- The node `a = 1275` passes its test. -/
theorem periodNodeOk_node1275 : periodNodeOk periodBounds39 1275 = true := by
  cega

/-- The node `a = 1276` passes its test. -/
theorem periodNodeOk_node1276 : periodNodeOk periodBounds39 1276 = true := by
  cega

/-- The node `a = 1277` passes its test. -/
theorem periodNodeOk_node1277 : periodNodeOk periodBounds39 1277 = true := by
  cega

/-- The node `a = 1278` passes its test. -/
theorem periodNodeOk_node1278 : periodNodeOk periodBounds39 1278 = true := by
  cega

/-- The node `a = 1279` passes its test. -/
theorem periodNodeOk_node1279 : periodNodeOk periodBounds39 1279 = true := by
  cega

/-- The nodes `1248 ≤ a ≤ 1279` pass their tests. -/
theorem periodNodeOk_block39 (a : ℕ) (h₁ : 1248 ≤ a) (h₂ : a < 1280) :
    periodNodeOk periodBounds39 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1248, periodNodeOk_node1249, periodNodeOk_node1250, periodNodeOk_node1251,
    periodNodeOk_node1252, periodNodeOk_node1253, periodNodeOk_node1254, periodNodeOk_node1255,
    periodNodeOk_node1256, periodNodeOk_node1257, periodNodeOk_node1258, periodNodeOk_node1259,
    periodNodeOk_node1260, periodNodeOk_node1261, periodNodeOk_node1262, periodNodeOk_node1263,
    periodNodeOk_node1264, periodNodeOk_node1265, periodNodeOk_node1266, periodNodeOk_node1267,
    periodNodeOk_node1268, periodNodeOk_node1269, periodNodeOk_node1270, periodNodeOk_node1271,
    periodNodeOk_node1272, periodNodeOk_node1273, periodNodeOk_node1274, periodNodeOk_node1275,
    periodNodeOk_node1276, periodNodeOk_node1277, periodNodeOk_node1278, periodNodeOk_node1279]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
