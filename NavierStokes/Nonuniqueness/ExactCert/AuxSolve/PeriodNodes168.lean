/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes156
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5376 to 5407 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5376 ≤ a ≤ 5407`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `156` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds168`: the stored words of the 32 nodes.
* `periodNodeOk_node5376` to `periodNodeOk_node5407`: one node each.
* `periodNodeOk_block168`: the 32 nodes together.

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

/-- The stored words of the nodes `5376` to `5407`: four words of 64 bits a node, a node a line. -/
def periodBounds168 : List ℕ := [
  0x0000020cd3371600, 0x0000020cd343a998, 0x0000000147bc7270, 0x00000000003f0098,
  0x0000020a45ef6a25, 0x0000020a45fbfdbd, 0x0000000141cf30ce, 0x00000000003effa6,
  0x00000207bf176305, 0x00000207bf23f69d, 0x000000013c003a06, 0x00000000003efeb7,
  0x000002053d65a981, 0x000002053d723d19, 0x00000001364ecfde, 0x00000000003efdcb,
  0x00000202bf2c0baf, 0x00000202bf389f47, 0x0000000130ba41d3, 0x00000000003efce5,
  0x0000020042b58278, 0x0000020042c21610, 0x000000012b41eeb6, 0x00000000003efc06,
  0x000001fdc6a51b82, 0x000001fdc6b1af1a, 0x0000000125e543ce, 0x00000000003efb30,
  0x000001fb4a40617a, 0x000001fb4a4cf512, 0x0000000120a3b9af, 0x00000000003efa65,
  0x000001f8cd9500db, 0x000001f8cda19473, 0x000000011b7ccf7b, 0x00000000003ef9a5,
  0x000001f6517230bb, 0x000001f6517ec453, 0x000000011670059d, 0x00000000003ef8ee,
  0x000001f3d7385b33, 0x000001f3d744eecb, 0x00000001117cd91b, 0x00000000003ef840,
  0x000001f1608a3eba, 0x000001f16096d252, 0x000000010ca2c07e, 0x00000000003ef799,
  0x000001eeeef0aefb, 0x000001eeeefd4293, 0x0000000107e12af3, 0x00000000003ef6f6,
  0x000001ec83847ccc, 0x000001ec83911064, 0x00000001033781c5, 0x00000000003ef656,
  0x000001ea1eb0ba3e, 0x000001ea1ebd4dd6, 0x00000000fea52bd4, 0x00000000003ef5b7,
  0x000001e7c01ab62e, 0x000001e7c02749c6, 0x00000000fa299234, 0x00000000003ef51a,
  0x000001e566b5403e, 0x000001e566c1d3d6, 0x00000000f5c424ee, 0x00000000003ef47e,
  0x000001e310fb52df, 0x000001e31107e677, 0x00000000f1745ed3, 0x00000000003ef3e5,
  0x000001e0bd4532c2, 0x000001e0bd51c65a, 0x00000000ed39c78a, 0x00000000003ef350,
  0x000001de6a24cb20, 0x000001de6a315eb8, 0x00000000e913f36a, 0x00000000003ef2c1,
  0x000001dc16b4666f, 0x000001dc16c0fa07, 0x00000000e502812c, 0x00000000003ef238,
  0x000001d9c2c65af7, 0x000001d9c2d2ee8f, 0x00000000e10515fe, 0x00000000003ef1b7,
  0x000001d76eebc5cc, 0x000001d76ef85964, 0x00000000dd1b58d1, 0x00000000003ef13d,
  0x000001d51c51cfc8, 0x000001d51c5e6360, 0x00000000d944ede8, 0x00000000003ef0c9,
  0x000001d2cc7dd966, 0x000001d2cc8a6cfe, 0x00000000d581739f, 0x00000000003ef05b,
  0x000001d080f7825f, 0x000001d0810415f8, 0x00000000d1d08113, 0x00000000003eeff0,
  0x000001ce3af2dd00, 0x000001ce3aff7098, 0x00000000ce31a6e7, 0x00000000003eef87,
  0x000001cbfb0ced91, 0x000001cbfb198129, 0x00000000caa471f6, 0x00000000003eef1f,
  0x000001c9c128eeff, 0x000001c9c1358297, 0x00000000c7286f51, 0x00000000003eeeb7,
  0x000001c78c762479, 0x000001c78c82b811, 0x00000000c3bd3098, 0x00000000003eee50,
  0x000001c55b9d4995, 0x000001c55ba9dd2d, 0x00000000c0624fc0, 0x00000000003eedea,
  0x000001c32d0bbab7, 0x000001c32d184e4f, 0x00000000bd177174, 0x00000000003eed86]

/-- The node `a = 5376` passes its test. -/
theorem periodNodeOk_node5376 : periodNodeOk periodBounds168 5376 = true := by
  cega

/-- The node `a = 5377` passes its test. -/
theorem periodNodeOk_node5377 : periodNodeOk periodBounds168 5377 = true := by
  cega

/-- The node `a = 5378` passes its test. -/
theorem periodNodeOk_node5378 : periodNodeOk periodBounds168 5378 = true := by
  cega

/-- The node `a = 5379` passes its test. -/
theorem periodNodeOk_node5379 : periodNodeOk periodBounds168 5379 = true := by
  cega

/-- The node `a = 5380` passes its test. -/
theorem periodNodeOk_node5380 : periodNodeOk periodBounds168 5380 = true := by
  cega

/-- The node `a = 5381` passes its test. -/
theorem periodNodeOk_node5381 : periodNodeOk periodBounds168 5381 = true := by
  cega

/-- The node `a = 5382` passes its test. -/
theorem periodNodeOk_node5382 : periodNodeOk periodBounds168 5382 = true := by
  cega

/-- The node `a = 5383` passes its test. -/
theorem periodNodeOk_node5383 : periodNodeOk periodBounds168 5383 = true := by
  cega

/-- The node `a = 5384` passes its test. -/
theorem periodNodeOk_node5384 : periodNodeOk periodBounds168 5384 = true := by
  cega

/-- The node `a = 5385` passes its test. -/
theorem periodNodeOk_node5385 : periodNodeOk periodBounds168 5385 = true := by
  cega

/-- The node `a = 5386` passes its test. -/
theorem periodNodeOk_node5386 : periodNodeOk periodBounds168 5386 = true := by
  cega

/-- The node `a = 5387` passes its test. -/
theorem periodNodeOk_node5387 : periodNodeOk periodBounds168 5387 = true := by
  cega

/-- The node `a = 5388` passes its test. -/
theorem periodNodeOk_node5388 : periodNodeOk periodBounds168 5388 = true := by
  cega

/-- The node `a = 5389` passes its test. -/
theorem periodNodeOk_node5389 : periodNodeOk periodBounds168 5389 = true := by
  cega

/-- The node `a = 5390` passes its test. -/
theorem periodNodeOk_node5390 : periodNodeOk periodBounds168 5390 = true := by
  cega

/-- The node `a = 5391` passes its test. -/
theorem periodNodeOk_node5391 : periodNodeOk periodBounds168 5391 = true := by
  cega

/-- The node `a = 5392` passes its test. -/
theorem periodNodeOk_node5392 : periodNodeOk periodBounds168 5392 = true := by
  cega

/-- The node `a = 5393` passes its test. -/
theorem periodNodeOk_node5393 : periodNodeOk periodBounds168 5393 = true := by
  cega

/-- The node `a = 5394` passes its test. -/
theorem periodNodeOk_node5394 : periodNodeOk periodBounds168 5394 = true := by
  cega

/-- The node `a = 5395` passes its test. -/
theorem periodNodeOk_node5395 : periodNodeOk periodBounds168 5395 = true := by
  cega

/-- The node `a = 5396` passes its test. -/
theorem periodNodeOk_node5396 : periodNodeOk periodBounds168 5396 = true := by
  cega

/-- The node `a = 5397` passes its test. -/
theorem periodNodeOk_node5397 : periodNodeOk periodBounds168 5397 = true := by
  cega

/-- The node `a = 5398` passes its test. -/
theorem periodNodeOk_node5398 : periodNodeOk periodBounds168 5398 = true := by
  cega

/-- The node `a = 5399` passes its test. -/
theorem periodNodeOk_node5399 : periodNodeOk periodBounds168 5399 = true := by
  cega

/-- The node `a = 5400` passes its test. -/
theorem periodNodeOk_node5400 : periodNodeOk periodBounds168 5400 = true := by
  cega

/-- The node `a = 5401` passes its test. -/
theorem periodNodeOk_node5401 : periodNodeOk periodBounds168 5401 = true := by
  cega

/-- The node `a = 5402` passes its test. -/
theorem periodNodeOk_node5402 : periodNodeOk periodBounds168 5402 = true := by
  cega

/-- The node `a = 5403` passes its test. -/
theorem periodNodeOk_node5403 : periodNodeOk periodBounds168 5403 = true := by
  cega

/-- The node `a = 5404` passes its test. -/
theorem periodNodeOk_node5404 : periodNodeOk periodBounds168 5404 = true := by
  cega

/-- The node `a = 5405` passes its test. -/
theorem periodNodeOk_node5405 : periodNodeOk periodBounds168 5405 = true := by
  cega

/-- The node `a = 5406` passes its test. -/
theorem periodNodeOk_node5406 : periodNodeOk periodBounds168 5406 = true := by
  cega

/-- The node `a = 5407` passes its test. -/
theorem periodNodeOk_node5407 : periodNodeOk periodBounds168 5407 = true := by
  cega

/-- The nodes `5376 ≤ a ≤ 5407` pass their tests. -/
theorem periodNodeOk_block168 (a : ℕ) (h₁ : 5376 ≤ a) (h₂ : a < 5408) :
    periodNodeOk periodBounds168 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5376, periodNodeOk_node5377, periodNodeOk_node5378, periodNodeOk_node5379,
    periodNodeOk_node5380, periodNodeOk_node5381, periodNodeOk_node5382, periodNodeOk_node5383,
    periodNodeOk_node5384, periodNodeOk_node5385, periodNodeOk_node5386, periodNodeOk_node5387,
    periodNodeOk_node5388, periodNodeOk_node5389, periodNodeOk_node5390, periodNodeOk_node5391,
    periodNodeOk_node5392, periodNodeOk_node5393, periodNodeOk_node5394, periodNodeOk_node5395,
    periodNodeOk_node5396, periodNodeOk_node5397, periodNodeOk_node5398, periodNodeOk_node5399,
    periodNodeOk_node5400, periodNodeOk_node5401, periodNodeOk_node5402, periodNodeOk_node5403,
    periodNodeOk_node5404, periodNodeOk_node5405, periodNodeOk_node5406, periodNodeOk_node5407]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
