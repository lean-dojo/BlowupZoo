/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes26
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1216 to 1247 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1216 ≤ a ≤ 1247`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `26` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds38`: the stored words of the 32 nodes.
* `periodNodeOk_node1216` to `periodNodeOk_node1247`: one node each.
* `periodNodeOk_block38`: the 32 nodes together.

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

/-- The stored words of the nodes `1216` to `1247`: four words of 64 bits a node, a node a line. -/
def periodBounds38 : List ℕ := [
  0x0000000040e01620, 0x0000000040eca9b8, 0x0000001c7fef76d4, 0x00000000004d2141,
  0x000000002ec064ec, 0x000000002eccf884, 0x0000001bc8b1d882, 0x00000000004c9e50,
  0x00000000224a1c5a, 0x000000002256aff2, 0x0000001b1680d873, 0x00000000004c206c,
  0x0000000019f08d9a, 0x0000000019fd2132, 0x0000001a6935bdde, 0x00000000004ba78a,
  0x00000000146ffcc2, 0x00000000147c905a, 0x00000019c0ab4019, 0x00000000004b338f,
  0x0000000010d0135e, 0x0000000010dca6f6, 0x000000191cbd6e27, 0x00000000004ac44c,
  0x000000000e5c260a, 0x000000000e68b9a2, 0x000000187d498fad, 0x00000000004a597a,
  0x000000000c95b83a, 0x000000000ca24bd2, 0x00000017e22e03d1, 0x000000000049f2c7,
  0x000000000b26fd24, 0x000000000b3390bc, 0x000000174b4a2310, 0x0000000000498fdd,
  0x0000000009d91fcb, 0x0000000009e5b363, 0x00000016b87e2845, 0x000000000049306a,
  0x00000000088e7f78, 0x00000000089b1310, 0x0000001629ab23b0, 0x000000000048d42c,
  0x00000000073e5c50, 0x00000000074aefe8, 0x000000159eb2f87c, 0x0000000000487af5,
  0x0000000005ef4d28, 0x0000000005fbe0c0, 0x000000151778633a, 0x00000000004824ac,
  0x0000000004afe418, 0x0000000004bc77b0, 0x0000001493df05bb, 0x000000000047d14d,
  0x00000000038f39dd, 0x00000000039bcd75, 0x0000001413cb73df, 0x00000000004780de,
  0x000000000297d5ba, 0x0000000002a46952, 0x0000001397233cba, 0x000000000047336a,
  0x0000000001ce2721, 0x0000000001dabab9, 0x000000131dccec8c, 0x000000000046e8f7,
  0x000000000131b871, 0x00000000013e4c09, 0x00000012a7b0059e, 0x000000000046a180,
  0x0000000000bf1512, 0x0000000000cba8aa, 0x0000001234b4f044, 0x0000000000465cf0,
  0x000000000070d9c2, 0x00000000007d6d5a, 0x00000011c4c4e425, 0x0000000000461b20,
  0x00000000003fe4c7, 0x00000000004c785f, 0x0000001157c9ce7a, 0x000000000045dbdd,
  0x000000000023b443, 0x00000000003047db, 0x00000010edae397b, 0x0000000000459eee,
  0x000000000013c94d, 0x0000000000205ce5, 0x00000010865d3903, 0x0000000000456419,
  0x000000000009b2a4, 0x000000000016463c, 0x0000001021c25f2a, 0x0000000000452b2f,
  0x0000000000026786, 0x00000000000efb1e, 0x0000000fbfc9b9ee, 0x000000000044f40d,
  0x0000000000000000, 0x00000000000a697a, 0x0000000f605fd903, 0x000000000044bea0,
  0x0000000000000000, 0x0000000000096c5b, 0x0000000f0371d92a, 0x0000000000448ae4,
  0x0000000000000000, 0x00000000000ba92b, 0x0000000ea8ed716a, 0x00000000004458e0,
  0x0000000000025cb4, 0x00000000000ef04c, 0x0000000e50c0fe11, 0x00000000004428a1,
  0x000000000003f267, 0x00000000001085ff, 0x0000000dfadb863b, 0x000000000043fa33,
  0x0000000000029400, 0x00000000000f2798, 0x0000000da72cb9b0, 0x000000000043cd9a,
  0x0000000000000000, 0x00000000000c053d, 0x0000000d55a4e6ca, 0x000000000043a2d1]

/-- The node `a = 1216` passes its test. -/
theorem periodNodeOk_node1216 : periodNodeOk periodBounds38 1216 = true := by
  cega

/-- The node `a = 1217` passes its test. -/
theorem periodNodeOk_node1217 : periodNodeOk periodBounds38 1217 = true := by
  cega

/-- The node `a = 1218` passes its test. -/
theorem periodNodeOk_node1218 : periodNodeOk periodBounds38 1218 = true := by
  cega

/-- The node `a = 1219` passes its test. -/
theorem periodNodeOk_node1219 : periodNodeOk periodBounds38 1219 = true := by
  cega

/-- The node `a = 1220` passes its test. -/
theorem periodNodeOk_node1220 : periodNodeOk periodBounds38 1220 = true := by
  cega

/-- The node `a = 1221` passes its test. -/
theorem periodNodeOk_node1221 : periodNodeOk periodBounds38 1221 = true := by
  cega

/-- The node `a = 1222` passes its test. -/
theorem periodNodeOk_node1222 : periodNodeOk periodBounds38 1222 = true := by
  cega

/-- The node `a = 1223` passes its test. -/
theorem periodNodeOk_node1223 : periodNodeOk periodBounds38 1223 = true := by
  cega

/-- The node `a = 1224` passes its test. -/
theorem periodNodeOk_node1224 : periodNodeOk periodBounds38 1224 = true := by
  cega

/-- The node `a = 1225` passes its test. -/
theorem periodNodeOk_node1225 : periodNodeOk periodBounds38 1225 = true := by
  cega

/-- The node `a = 1226` passes its test. -/
theorem periodNodeOk_node1226 : periodNodeOk periodBounds38 1226 = true := by
  cega

/-- The node `a = 1227` passes its test. -/
theorem periodNodeOk_node1227 : periodNodeOk periodBounds38 1227 = true := by
  cega

/-- The node `a = 1228` passes its test. -/
theorem periodNodeOk_node1228 : periodNodeOk periodBounds38 1228 = true := by
  cega

/-- The node `a = 1229` passes its test. -/
theorem periodNodeOk_node1229 : periodNodeOk periodBounds38 1229 = true := by
  cega

/-- The node `a = 1230` passes its test. -/
theorem periodNodeOk_node1230 : periodNodeOk periodBounds38 1230 = true := by
  cega

/-- The node `a = 1231` passes its test. -/
theorem periodNodeOk_node1231 : periodNodeOk periodBounds38 1231 = true := by
  cega

/-- The node `a = 1232` passes its test. -/
theorem periodNodeOk_node1232 : periodNodeOk periodBounds38 1232 = true := by
  cega

/-- The node `a = 1233` passes its test. -/
theorem periodNodeOk_node1233 : periodNodeOk periodBounds38 1233 = true := by
  cega

/-- The node `a = 1234` passes its test. -/
theorem periodNodeOk_node1234 : periodNodeOk periodBounds38 1234 = true := by
  cega

/-- The node `a = 1235` passes its test. -/
theorem periodNodeOk_node1235 : periodNodeOk periodBounds38 1235 = true := by
  cega

/-- The node `a = 1236` passes its test. -/
theorem periodNodeOk_node1236 : periodNodeOk periodBounds38 1236 = true := by
  cega

/-- The node `a = 1237` passes its test. -/
theorem periodNodeOk_node1237 : periodNodeOk periodBounds38 1237 = true := by
  cega

/-- The node `a = 1238` passes its test. -/
theorem periodNodeOk_node1238 : periodNodeOk periodBounds38 1238 = true := by
  cega

/-- The node `a = 1239` passes its test. -/
theorem periodNodeOk_node1239 : periodNodeOk periodBounds38 1239 = true := by
  cega

/-- The node `a = 1240` passes its test. -/
theorem periodNodeOk_node1240 : periodNodeOk periodBounds38 1240 = true := by
  cega

/-- The node `a = 1241` passes its test. -/
theorem periodNodeOk_node1241 : periodNodeOk periodBounds38 1241 = true := by
  cega

/-- The node `a = 1242` passes its test. -/
theorem periodNodeOk_node1242 : periodNodeOk periodBounds38 1242 = true := by
  cega

/-- The node `a = 1243` passes its test. -/
theorem periodNodeOk_node1243 : periodNodeOk periodBounds38 1243 = true := by
  cega

/-- The node `a = 1244` passes its test. -/
theorem periodNodeOk_node1244 : periodNodeOk periodBounds38 1244 = true := by
  cega

/-- The node `a = 1245` passes its test. -/
theorem periodNodeOk_node1245 : periodNodeOk periodBounds38 1245 = true := by
  cega

/-- The node `a = 1246` passes its test. -/
theorem periodNodeOk_node1246 : periodNodeOk periodBounds38 1246 = true := by
  cega

/-- The node `a = 1247` passes its test. -/
theorem periodNodeOk_node1247 : periodNodeOk periodBounds38 1247 = true := by
  cega

/-- The nodes `1216 ≤ a ≤ 1247` pass their tests. -/
theorem periodNodeOk_block38 (a : ℕ) (h₁ : 1216 ≤ a) (h₂ : a < 1248) :
    periodNodeOk periodBounds38 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1216, periodNodeOk_node1217, periodNodeOk_node1218, periodNodeOk_node1219,
    periodNodeOk_node1220, periodNodeOk_node1221, periodNodeOk_node1222, periodNodeOk_node1223,
    periodNodeOk_node1224, periodNodeOk_node1225, periodNodeOk_node1226, periodNodeOk_node1227,
    periodNodeOk_node1228, periodNodeOk_node1229, periodNodeOk_node1230, periodNodeOk_node1231,
    periodNodeOk_node1232, periodNodeOk_node1233, periodNodeOk_node1234, periodNodeOk_node1235,
    periodNodeOk_node1236, periodNodeOk_node1237, periodNodeOk_node1238, periodNodeOk_node1239,
    periodNodeOk_node1240, periodNodeOk_node1241, periodNodeOk_node1242, periodNodeOk_node1243,
    periodNodeOk_node1244, periodNodeOk_node1245, periodNodeOk_node1246, periodNodeOk_node1247]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
