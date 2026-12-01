/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes94
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3392 to 3423 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3392 ≤ a ≤ 3423`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `94` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds106`: the stored words of the 32 nodes.
* `periodNodeOk_node3392` to `periodNodeOk_node3423`: one node each.
* `periodNodeOk_block106`: the 32 nodes together.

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

/-- The stored words of the nodes `3392` to `3423`: four words of 64 bits a node, a node a line. -/
def periodBounds106 : List ℕ := [
  0x000d50ad0a1ee0d8, 0x000d50ad0a2b7470, 0x000005c00f39b3e9, 0x0000003ec10b1516,
  0x000d53f24a73dabb, 0x000d53f24a806e53, 0x000005a33fa793e8, 0x0000003d2d952195,
  0x000d5770e335ff96, 0x000d5770e342932e, 0x00000587071cc4a0, 0x0000003ba46f5ca2,
  0x000d5b29cb230384, 0x000d5b29cb2f971c, 0x0000056b628b1042, 0x0000003a2553450d,
  0x000d5f1ddad05e5a, 0x000d5f1ddadcf1f2, 0x000005504ef172fa, 0x00000038affc2e28,
  0x000d634dc72090a6, 0x000d634dc72d243e, 0x00000535c95bb23c, 0x0000003744272f95,
  0x000d67ba1f5d410b, 0x000d67ba1f69d4a3, 0x0000051bcee2619c, 0x00000035e1931c9b,
  0x000d6c634f7a9cc1, 0x000d6c634f873059, 0x000005025cab459c, 0x00000034880081f7,
  0x000d7149a63b4ed8, 0x000d7149a647e270, 0x000004e96fe9f080, 0x000000333731a79b,
  0x000d766d5e0f3fcb, 0x000d766d5e1bd363, 0x000004d105e068d2, 0x00000031eeea9344,
  0x000d7bcea6ce5481, 0x000d7bcea6dae819, 0x000004b91bdfa739, 0x00000030aef10897,
  0x000d816dae1a7223, 0x000d816dae2705bb, 0x000004a1af47c271, 0x0000002f770c844a,
  0x000d874aa46b0178, 0x000d874aa4779510, 0x0000048abd87b265, 0x0000002e47063100,
  0x000d8d65bd82acd0, 0x000d8d65bd8f4068, 0x00000474441caa8f, 0x0000002d1ea8d604,
  0x000d93bf2c1fb8bb, 0x000d93bf2c2c4c53, 0x0000045e40912309, 0x0000002bfdc0c17a,
  0x000d9a5719ca61cc, 0x000d9a5719d6f564, 0x00000448b07bb9cc, 0x0000002ae41bb08c,
  0x000da12d9c785d0d, 0x000da12d9c84f0a5, 0x00000433917e1e92, 0x00000029d188b8a0,
  0x000da842ac2e87ba, 0x000da842ac3b1b52, 0x0000041ee14439db, 0x00000028c5d83452,
  0x000daf961ad48b4e, 0x000daf961ae11ee7, 0x0000040a9d83b2fc, 0x00000027c0dbb61b,
  0x000db72790177d3d, 0x000db727902410d5, 0x000003f6c3fbe457, 0x00000026c2660146,
  0x000dbef68a8529a5, 0x000dbef68a91bd3d, 0x000003e352763532, 0x00000025ca4b0899,
  0x000dc7026603dada, 0x000dc70266106e72, 0x000003d046c6ba43, 0x00000024d85ff0b8,
  0x000dcf4a66940f9c, 0x000dcf4a66a0a334, 0x000003bd9ecceed9, 0x00000023ec7b13c8,
  0x000dd7cdc5270547, 0x000dd7cdc53398df, 0x000003ab5874532f, 0x0000002306740378,
  0x000de08bbb9ed15a, 0x000de08bbbab64f2, 0x0000039971b4c28c, 0x0000002226238746,
  0x000de9838d0af886, 0x000de9838d178c1e, 0x00000387e89263ad, 0x000000214b63958a,
  0x000df2b487f8f68d, 0x000df2b488058a25, 0x00000376bb1d2c6f, 0x00000020760f474b,
  0x000dfc1e0209bcb5, 0x000dfc1e0216504d, 0x00000365e77009a7, 0x0000001fa602c7dd,
  0x000e05bf4d8be799, 0x000e05bf4d987b31, 0x000003556bafd05a, 0x0000001edb1b425e,
  0x000e0f97ab3850c8, 0x000e0f97ab44e460, 0x00000345460a29cb, 0x0000001e1536cf89,
  0x000e19a63b123a6b, 0x000e19a63b1ece03, 0x0000033574b4ad03, 0x0000001d5434664e,
  0x000e23e9efb3605f, 0x000e23e9efbff3f7, 0x00000325f5ec4ecc, 0x0000001c97f3d0e2]

/-- The node `a = 3392` passes its test. -/
theorem periodNodeOk_node3392 : periodNodeOk periodBounds106 3392 = true := by
  cega

/-- The node `a = 3393` passes its test. -/
theorem periodNodeOk_node3393 : periodNodeOk periodBounds106 3393 = true := by
  cega

/-- The node `a = 3394` passes its test. -/
theorem periodNodeOk_node3394 : periodNodeOk periodBounds106 3394 = true := by
  cega

/-- The node `a = 3395` passes its test. -/
theorem periodNodeOk_node3395 : periodNodeOk periodBounds106 3395 = true := by
  cega

/-- The node `a = 3396` passes its test. -/
theorem periodNodeOk_node3396 : periodNodeOk periodBounds106 3396 = true := by
  cega

/-- The node `a = 3397` passes its test. -/
theorem periodNodeOk_node3397 : periodNodeOk periodBounds106 3397 = true := by
  cega

/-- The node `a = 3398` passes its test. -/
theorem periodNodeOk_node3398 : periodNodeOk periodBounds106 3398 = true := by
  cega

/-- The node `a = 3399` passes its test. -/
theorem periodNodeOk_node3399 : periodNodeOk periodBounds106 3399 = true := by
  cega

/-- The node `a = 3400` passes its test. -/
theorem periodNodeOk_node3400 : periodNodeOk periodBounds106 3400 = true := by
  cega

/-- The node `a = 3401` passes its test. -/
theorem periodNodeOk_node3401 : periodNodeOk periodBounds106 3401 = true := by
  cega

/-- The node `a = 3402` passes its test. -/
theorem periodNodeOk_node3402 : periodNodeOk periodBounds106 3402 = true := by
  cega

/-- The node `a = 3403` passes its test. -/
theorem periodNodeOk_node3403 : periodNodeOk periodBounds106 3403 = true := by
  cega

/-- The node `a = 3404` passes its test. -/
theorem periodNodeOk_node3404 : periodNodeOk periodBounds106 3404 = true := by
  cega

/-- The node `a = 3405` passes its test. -/
theorem periodNodeOk_node3405 : periodNodeOk periodBounds106 3405 = true := by
  cega

/-- The node `a = 3406` passes its test. -/
theorem periodNodeOk_node3406 : periodNodeOk periodBounds106 3406 = true := by
  cega

/-- The node `a = 3407` passes its test. -/
theorem periodNodeOk_node3407 : periodNodeOk periodBounds106 3407 = true := by
  cega

/-- The node `a = 3408` passes its test. -/
theorem periodNodeOk_node3408 : periodNodeOk periodBounds106 3408 = true := by
  cega

/-- The node `a = 3409` passes its test. -/
theorem periodNodeOk_node3409 : periodNodeOk periodBounds106 3409 = true := by
  cega

/-- The node `a = 3410` passes its test. -/
theorem periodNodeOk_node3410 : periodNodeOk periodBounds106 3410 = true := by
  cega

/-- The node `a = 3411` passes its test. -/
theorem periodNodeOk_node3411 : periodNodeOk periodBounds106 3411 = true := by
  cega

/-- The node `a = 3412` passes its test. -/
theorem periodNodeOk_node3412 : periodNodeOk periodBounds106 3412 = true := by
  cega

/-- The node `a = 3413` passes its test. -/
theorem periodNodeOk_node3413 : periodNodeOk periodBounds106 3413 = true := by
  cega

/-- The node `a = 3414` passes its test. -/
theorem periodNodeOk_node3414 : periodNodeOk periodBounds106 3414 = true := by
  cega

/-- The node `a = 3415` passes its test. -/
theorem periodNodeOk_node3415 : periodNodeOk periodBounds106 3415 = true := by
  cega

/-- The node `a = 3416` passes its test. -/
theorem periodNodeOk_node3416 : periodNodeOk periodBounds106 3416 = true := by
  cega

/-- The node `a = 3417` passes its test. -/
theorem periodNodeOk_node3417 : periodNodeOk periodBounds106 3417 = true := by
  cega

/-- The node `a = 3418` passes its test. -/
theorem periodNodeOk_node3418 : periodNodeOk periodBounds106 3418 = true := by
  cega

/-- The node `a = 3419` passes its test. -/
theorem periodNodeOk_node3419 : periodNodeOk periodBounds106 3419 = true := by
  cega

/-- The node `a = 3420` passes its test. -/
theorem periodNodeOk_node3420 : periodNodeOk periodBounds106 3420 = true := by
  cega

/-- The node `a = 3421` passes its test. -/
theorem periodNodeOk_node3421 : periodNodeOk periodBounds106 3421 = true := by
  cega

/-- The node `a = 3422` passes its test. -/
theorem periodNodeOk_node3422 : periodNodeOk periodBounds106 3422 = true := by
  cega

/-- The node `a = 3423` passes its test. -/
theorem periodNodeOk_node3423 : periodNodeOk periodBounds106 3423 = true := by
  cega

/-- The nodes `3392 ≤ a ≤ 3423` pass their tests. -/
theorem periodNodeOk_block106 (a : ℕ) (h₁ : 3392 ≤ a) (h₂ : a < 3424) :
    periodNodeOk periodBounds106 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3392, periodNodeOk_node3393, periodNodeOk_node3394, periodNodeOk_node3395,
    periodNodeOk_node3396, periodNodeOk_node3397, periodNodeOk_node3398, periodNodeOk_node3399,
    periodNodeOk_node3400, periodNodeOk_node3401, periodNodeOk_node3402, periodNodeOk_node3403,
    periodNodeOk_node3404, periodNodeOk_node3405, periodNodeOk_node3406, periodNodeOk_node3407,
    periodNodeOk_node3408, periodNodeOk_node3409, periodNodeOk_node3410, periodNodeOk_node3411,
    periodNodeOk_node3412, periodNodeOk_node3413, periodNodeOk_node3414, periodNodeOk_node3415,
    periodNodeOk_node3416, periodNodeOk_node3417, periodNodeOk_node3418, periodNodeOk_node3419,
    periodNodeOk_node3420, periodNodeOk_node3421, periodNodeOk_node3422, periodNodeOk_node3423]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
