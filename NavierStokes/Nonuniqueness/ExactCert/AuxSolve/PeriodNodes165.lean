/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes153
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5280 to 5311 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5280 ≤ a ≤ 5311`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `153` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds165`: the stored words of the 32 nodes.
* `periodNodeOk_node5280` to `periodNodeOk_node5311`: one node each.
* `periodNodeOk_block165`: the 32 nodes together.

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

/-- The stored words of the nodes `5280` to `5311`: four words of 64 bits a node, a node a line. -/
def periodBounds165 : List ℕ := [
  0x00000353c0aefbc2, 0x00000353c0bb8f5a, 0x0000000900de0462, 0x0000000000418beb,
  0x0000034f32038200, 0x0000034f32101598, 0x00000008cd53c627, 0x0000000000417594,
  0x0000034aaf284b99, 0x0000034aaf34df31, 0x000000089b0f6ef6, 0x0000000000415fe2,
  0x000003463982c7f4, 0x00000346398f5b8d, 0x000000086a0816ce, 0x0000000000414aca,
  0x00000341d14fb2da, 0x00000341d15c4672, 0x000000083a350a3c, 0x0000000000413645,
  0x0000033d7593a8a3, 0x0000033d75a03c3b, 0x000000080b8dd487, 0x0000000000412256,
  0x000003392450a6f6, 0x00000339245d3a8e, 0x00000007de0a49b4, 0x0000000000410f07,
  0x00000334daf4abcb, 0x00000334db013f63, 0x00000007b1a28dc6, 0x000000000040fc62,
  0x0000033096e84ec6, 0x0000033096f4e25e, 0x00000007864f1744, 0x000000000040ea70,
  0x0000032c561ca4f5, 0x0000032c5629388d, 0x000000075c08ac39, 0x000000000040d938,
  0x0000032817785573, 0x000003281784e90b, 0x0000000732c859fb, 0x000000000040c8b6,
  0x00000323db0c4664, 0x00000323db18d9fc, 0x000000070a87694b, 0x000000000040b8e3,
  0x0000031fa205fe94, 0x0000031fa212922c, 0x00000006e33f511d, 0x000000000040a9af,
  0x0000031b6e64cd64, 0x0000031b6e7160fc, 0x00000006bce9aa85, 0x0000000000409b07,
  0x0000031742836e33, 0x00000317429001cb, 0x0000000697802826, 0x0000000000408cd8,
  0x000003132090014b, 0x00000313209c94e3, 0x0000000672fc928b, 0x0000000000407f11,
  0x0000030f0a0f11ac, 0x0000030f0a1ba544, 0x000000064f58c9d4, 0x00000000004071a7,
  0x0000030aff83f27a, 0x0000030aff908612, 0x000000062c8ecbfd, 0x0000000000406492,
  0x0000030700515667, 0x00000307005de9ff, 0x000000060a98bde7, 0x00000000004057d6,
  0x000003030ad96ba5, 0x000003030ae5ff3d, 0x00000005e970f4f1, 0x0000000000404b77,
  0x000002ff1cd6d5ca, 0x000002ff1ce36962, 0x00000005c911fea4, 0x0000000000403f7d,
  0x000002fb33daa6a0, 0x000002fb33e73a38, 0x00000005a976a4a3, 0x00000000004033f3,
  0x000002f74dd29338, 0x000002f74ddf26d0, 0x000000058a99ebc6, 0x00000000004028de,
  0x000002f36978d1b9, 0x000002f369856551, 0x000000056c770e66, 0x0000000000401e40,
  0x000002ef8694e2fe, 0x000002ef86a17696, 0x000000054f097301, 0x0000000000401415,
  0x000002eba600258f, 0x000002eba60cb927, 0x00000005324ca101, 0x0000000000400a54,
  0x000002e7c96ef40d, 0x000002e7c97b87a5, 0x00000005163c35f8, 0x00000000004000f2,
  0x000002e3f30bb276, 0x000002e3f318460e, 0x00000004fad3dd62, 0x00000000003ff7df,
  0x000002e024fa1981, 0x000002e02506ad19, 0x00000004e00f4c83, 0x00000000003fef0f,
  0x000002dc60dd325d, 0x000002dc60e9c5f5, 0x00000004c5ea42f7, 0x00000000003fe679,
  0x000002d8a779a408, 0x000002d8a78637a0, 0x00000004ac608f8e, 0x00000000003fde15,
  0x000002d4f8885f6f, 0x000002d4f894f307, 0x00000004936e181f, 0x00000000003fd5e4]

/-- The node `a = 5280` passes its test. -/
theorem periodNodeOk_node5280 : periodNodeOk periodBounds165 5280 = true := by
  cega

/-- The node `a = 5281` passes its test. -/
theorem periodNodeOk_node5281 : periodNodeOk periodBounds165 5281 = true := by
  cega

/-- The node `a = 5282` passes its test. -/
theorem periodNodeOk_node5282 : periodNodeOk periodBounds165 5282 = true := by
  cega

/-- The node `a = 5283` passes its test. -/
theorem periodNodeOk_node5283 : periodNodeOk periodBounds165 5283 = true := by
  cega

/-- The node `a = 5284` passes its test. -/
theorem periodNodeOk_node5284 : periodNodeOk periodBounds165 5284 = true := by
  cega

/-- The node `a = 5285` passes its test. -/
theorem periodNodeOk_node5285 : periodNodeOk periodBounds165 5285 = true := by
  cega

/-- The node `a = 5286` passes its test. -/
theorem periodNodeOk_node5286 : periodNodeOk periodBounds165 5286 = true := by
  cega

/-- The node `a = 5287` passes its test. -/
theorem periodNodeOk_node5287 : periodNodeOk periodBounds165 5287 = true := by
  cega

/-- The node `a = 5288` passes its test. -/
theorem periodNodeOk_node5288 : periodNodeOk periodBounds165 5288 = true := by
  cega

/-- The node `a = 5289` passes its test. -/
theorem periodNodeOk_node5289 : periodNodeOk periodBounds165 5289 = true := by
  cega

/-- The node `a = 5290` passes its test. -/
theorem periodNodeOk_node5290 : periodNodeOk periodBounds165 5290 = true := by
  cega

/-- The node `a = 5291` passes its test. -/
theorem periodNodeOk_node5291 : periodNodeOk periodBounds165 5291 = true := by
  cega

/-- The node `a = 5292` passes its test. -/
theorem periodNodeOk_node5292 : periodNodeOk periodBounds165 5292 = true := by
  cega

/-- The node `a = 5293` passes its test. -/
theorem periodNodeOk_node5293 : periodNodeOk periodBounds165 5293 = true := by
  cega

/-- The node `a = 5294` passes its test. -/
theorem periodNodeOk_node5294 : periodNodeOk periodBounds165 5294 = true := by
  cega

/-- The node `a = 5295` passes its test. -/
theorem periodNodeOk_node5295 : periodNodeOk periodBounds165 5295 = true := by
  cega

/-- The node `a = 5296` passes its test. -/
theorem periodNodeOk_node5296 : periodNodeOk periodBounds165 5296 = true := by
  cega

/-- The node `a = 5297` passes its test. -/
theorem periodNodeOk_node5297 : periodNodeOk periodBounds165 5297 = true := by
  cega

/-- The node `a = 5298` passes its test. -/
theorem periodNodeOk_node5298 : periodNodeOk periodBounds165 5298 = true := by
  cega

/-- The node `a = 5299` passes its test. -/
theorem periodNodeOk_node5299 : periodNodeOk periodBounds165 5299 = true := by
  cega

/-- The node `a = 5300` passes its test. -/
theorem periodNodeOk_node5300 : periodNodeOk periodBounds165 5300 = true := by
  cega

/-- The node `a = 5301` passes its test. -/
theorem periodNodeOk_node5301 : periodNodeOk periodBounds165 5301 = true := by
  cega

/-- The node `a = 5302` passes its test. -/
theorem periodNodeOk_node5302 : periodNodeOk periodBounds165 5302 = true := by
  cega

/-- The node `a = 5303` passes its test. -/
theorem periodNodeOk_node5303 : periodNodeOk periodBounds165 5303 = true := by
  cega

/-- The node `a = 5304` passes its test. -/
theorem periodNodeOk_node5304 : periodNodeOk periodBounds165 5304 = true := by
  cega

/-- The node `a = 5305` passes its test. -/
theorem periodNodeOk_node5305 : periodNodeOk periodBounds165 5305 = true := by
  cega

/-- The node `a = 5306` passes its test. -/
theorem periodNodeOk_node5306 : periodNodeOk periodBounds165 5306 = true := by
  cega

/-- The node `a = 5307` passes its test. -/
theorem periodNodeOk_node5307 : periodNodeOk periodBounds165 5307 = true := by
  cega

/-- The node `a = 5308` passes its test. -/
theorem periodNodeOk_node5308 : periodNodeOk periodBounds165 5308 = true := by
  cega

/-- The node `a = 5309` passes its test. -/
theorem periodNodeOk_node5309 : periodNodeOk periodBounds165 5309 = true := by
  cega

/-- The node `a = 5310` passes its test. -/
theorem periodNodeOk_node5310 : periodNodeOk periodBounds165 5310 = true := by
  cega

/-- The node `a = 5311` passes its test. -/
theorem periodNodeOk_node5311 : periodNodeOk periodBounds165 5311 = true := by
  cega

/-- The nodes `5280 ≤ a ≤ 5311` pass their tests. -/
theorem periodNodeOk_block165 (a : ℕ) (h₁ : 5280 ≤ a) (h₂ : a < 5312) :
    periodNodeOk periodBounds165 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5280, periodNodeOk_node5281, periodNodeOk_node5282, periodNodeOk_node5283,
    periodNodeOk_node5284, periodNodeOk_node5285, periodNodeOk_node5286, periodNodeOk_node5287,
    periodNodeOk_node5288, periodNodeOk_node5289, periodNodeOk_node5290, periodNodeOk_node5291,
    periodNodeOk_node5292, periodNodeOk_node5293, periodNodeOk_node5294, periodNodeOk_node5295,
    periodNodeOk_node5296, periodNodeOk_node5297, periodNodeOk_node5298, periodNodeOk_node5299,
    periodNodeOk_node5300, periodNodeOk_node5301, periodNodeOk_node5302, periodNodeOk_node5303,
    periodNodeOk_node5304, periodNodeOk_node5305, periodNodeOk_node5306, periodNodeOk_node5307,
    periodNodeOk_node5308, periodNodeOk_node5309, periodNodeOk_node5310, periodNodeOk_node5311]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
