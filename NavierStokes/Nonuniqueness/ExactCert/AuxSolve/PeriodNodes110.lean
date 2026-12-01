/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes98
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3520 to 3551 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3520 ≤ a ≤ 3551`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `98` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds110`: the stored words of the 32 nodes.
* `periodNodeOk_node3520` to `periodNodeOk_node3551`: one node each.
* `periodNodeOk_block110`: the 32 nodes together.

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

/-- The stored words of the nodes `3520` to `3551`: four words of 64 bits a node, a node a line. -/
def periodBounds110 : List ℕ := [
  0x0011d838268dbc6d, 0x0011d838269a5005, 0x000000962b44a93a, 0x00000001e2494614,
  0x0011de46e47d430f, 0x0011de46e489d6a7, 0x00000093ddeb0f10, 0x00000001d27d934c,
  0x0011e469dc4b911f, 0x0011e469dc5824b7, 0x000000919b0b8cdc, 0x00000001c3228aed,
  0x0011eaa3150f2327, 0x0011eaa3151bb6bf, 0x0000008f62723840, 0x00000001b4359dec,
  0x0011f0f486672810, 0x0011f0f48673bba8, 0x0000008d33edf366, 0x00000001a5b453e4,
  0x0011f7600a04b4bb, 0x0011f7600a114853, 0x0000008b0f4fda49, 0x00000001979c46a7,
  0x0011fde752158f88, 0x0011fde752222320, 0x00000088f46a6fcc, 0x0000000189eb1cf1,
  0x0012048be71dc35b, 0x0012048be72a56f3, 0x00000086e310b7c1, 0x000000017c9e856a,
  0x00120b4f2db021bf, 0x00120b4f2dbcb557, 0x00000084db156f1a, 0x000000016fb432e3,
  0x00121232723c45e1, 0x001212327248d979, 0x00000082dc4a8cd2, 0x000000016329daa3,
  0x00121936f78b07e1, 0x00121936f7979b79, 0x00000080e681260b, 0x0000000156fd34fd,
  0x0012205e03f315a1, 0x0012205e03ffa939, 0x0000007ef989ba0a, 0x000000014b2c0006,
  0x001227a8e9d5d1bf, 0x001227a8e9e26557, 0x0000007d1534d406, 0x000000013fb403bb,
  0x00122f190942826c, 0x00122f19094f1604, 0x0000007b3953ddd5, 0x000000013493169c,
  0x001236afca47b9bb, 0x001236afca544d53, 0x0000007965b9f3f8, 0x0000000129c721b1,
  0x00123e6e91261fcf, 0x00123e6e9132b367, 0x000000779a3c8b50, 0x000000011f4e22fa,
  0x00124656af039b31, 0x00124656af102ec9, 0x00000075d6b3c31a, 0x0000000115262dbf,
  0x00124e6952afcc09, 0x00124e6952bc5fa1, 0x000000741afa504a, 0x000000010b4d689b,
  0x001256a77d418636, 0x001256a77d4e19ce, 0x0000007266ed0607, 0x0000000101c209a8,
  0x00125f11fd9b5108, 0x00125f11fda7e4a0, 0x00000070ba6a14b2, 0x00000000f882519b,
  0x001267a9743f41b4, 0x001267a9744bd54c, 0x0000006f1550291d, 0x00000000ef8c86d1,
  0x0012706e5ea75bb1, 0x0012706e5eb3ef49, 0x0000006d777d9c5b, 0x00000000e6def15e,
  0x001279612740765c, 0x00127961274d09f4, 0x0000006be0cfe0f0, 0x00000000de77d8e2,
  0x0012828235dbb7b4, 0x0012828235e84b4c, 0x0000006a51234c8c, 0x00000000d655849f,
  0x00128bd1fc55ae24, 0x00128bd1fc6241bc, 0x00000068c853491e, 0x00000000ce763da6,
  0x00129550fc4459f7, 0x00129550fc50ed8f, 0x00000067463ae147, 0x00000000c6d852ab,
  0x00129effc447ca24, 0x00129effc4545dbc, 0x00000065cab58852, 0x00000000bf7a1c8d,
  0x0012a8dee58c1ee8, 0x0012a8dee598b280, 0x00000064559ff0bb, 0x00000000b85a0291,
  0x0012b2eee3b7d04f, 0x0012b2eee3c463e7, 0x00000062e6d8c144, 0x00000000b1767d56,
  0x0012bd3022aad6b3, 0x0012bd3022b76a4b, 0x000000617e410029, 0x00000000aace17c8,
  0x0012c7a2d5ff16ea, 0x0012c7a2d60baa82, 0x000000601bbc1c37, 0x00000000a45f6de2,
  0x0012d246f60df345, 0x0012d246f61a86dd, 0x0000005ebf2f9146, 0x000000009e29296e]

/-- The node `a = 3520` passes its test. -/
theorem periodNodeOk_node3520 : periodNodeOk periodBounds110 3520 = true := by
  cega

/-- The node `a = 3521` passes its test. -/
theorem periodNodeOk_node3521 : periodNodeOk periodBounds110 3521 = true := by
  cega

/-- The node `a = 3522` passes its test. -/
theorem periodNodeOk_node3522 : periodNodeOk periodBounds110 3522 = true := by
  cega

/-- The node `a = 3523` passes its test. -/
theorem periodNodeOk_node3523 : periodNodeOk periodBounds110 3523 = true := by
  cega

/-- The node `a = 3524` passes its test. -/
theorem periodNodeOk_node3524 : periodNodeOk periodBounds110 3524 = true := by
  cega

/-- The node `a = 3525` passes its test. -/
theorem periodNodeOk_node3525 : periodNodeOk periodBounds110 3525 = true := by
  cega

/-- The node `a = 3526` passes its test. -/
theorem periodNodeOk_node3526 : periodNodeOk periodBounds110 3526 = true := by
  cega

/-- The node `a = 3527` passes its test. -/
theorem periodNodeOk_node3527 : periodNodeOk periodBounds110 3527 = true := by
  cega

/-- The node `a = 3528` passes its test. -/
theorem periodNodeOk_node3528 : periodNodeOk periodBounds110 3528 = true := by
  cega

/-- The node `a = 3529` passes its test. -/
theorem periodNodeOk_node3529 : periodNodeOk periodBounds110 3529 = true := by
  cega

/-- The node `a = 3530` passes its test. -/
theorem periodNodeOk_node3530 : periodNodeOk periodBounds110 3530 = true := by
  cega

/-- The node `a = 3531` passes its test. -/
theorem periodNodeOk_node3531 : periodNodeOk periodBounds110 3531 = true := by
  cega

/-- The node `a = 3532` passes its test. -/
theorem periodNodeOk_node3532 : periodNodeOk periodBounds110 3532 = true := by
  cega

/-- The node `a = 3533` passes its test. -/
theorem periodNodeOk_node3533 : periodNodeOk periodBounds110 3533 = true := by
  cega

/-- The node `a = 3534` passes its test. -/
theorem periodNodeOk_node3534 : periodNodeOk periodBounds110 3534 = true := by
  cega

/-- The node `a = 3535` passes its test. -/
theorem periodNodeOk_node3535 : periodNodeOk periodBounds110 3535 = true := by
  cega

/-- The node `a = 3536` passes its test. -/
theorem periodNodeOk_node3536 : periodNodeOk periodBounds110 3536 = true := by
  cega

/-- The node `a = 3537` passes its test. -/
theorem periodNodeOk_node3537 : periodNodeOk periodBounds110 3537 = true := by
  cega

/-- The node `a = 3538` passes its test. -/
theorem periodNodeOk_node3538 : periodNodeOk periodBounds110 3538 = true := by
  cega

/-- The node `a = 3539` passes its test. -/
theorem periodNodeOk_node3539 : periodNodeOk periodBounds110 3539 = true := by
  cega

/-- The node `a = 3540` passes its test. -/
theorem periodNodeOk_node3540 : periodNodeOk periodBounds110 3540 = true := by
  cega

/-- The node `a = 3541` passes its test. -/
theorem periodNodeOk_node3541 : periodNodeOk periodBounds110 3541 = true := by
  cega

/-- The node `a = 3542` passes its test. -/
theorem periodNodeOk_node3542 : periodNodeOk periodBounds110 3542 = true := by
  cega

/-- The node `a = 3543` passes its test. -/
theorem periodNodeOk_node3543 : periodNodeOk periodBounds110 3543 = true := by
  cega

/-- The node `a = 3544` passes its test. -/
theorem periodNodeOk_node3544 : periodNodeOk periodBounds110 3544 = true := by
  cega

/-- The node `a = 3545` passes its test. -/
theorem periodNodeOk_node3545 : periodNodeOk periodBounds110 3545 = true := by
  cega

/-- The node `a = 3546` passes its test. -/
theorem periodNodeOk_node3546 : periodNodeOk periodBounds110 3546 = true := by
  cega

/-- The node `a = 3547` passes its test. -/
theorem periodNodeOk_node3547 : periodNodeOk periodBounds110 3547 = true := by
  cega

/-- The node `a = 3548` passes its test. -/
theorem periodNodeOk_node3548 : periodNodeOk periodBounds110 3548 = true := by
  cega

/-- The node `a = 3549` passes its test. -/
theorem periodNodeOk_node3549 : periodNodeOk periodBounds110 3549 = true := by
  cega

/-- The node `a = 3550` passes its test. -/
theorem periodNodeOk_node3550 : periodNodeOk periodBounds110 3550 = true := by
  cega

/-- The node `a = 3551` passes its test. -/
theorem periodNodeOk_node3551 : periodNodeOk periodBounds110 3551 = true := by
  cega

/-- The nodes `3520 ≤ a ≤ 3551` pass their tests. -/
theorem periodNodeOk_block110 (a : ℕ) (h₁ : 3520 ≤ a) (h₂ : a < 3552) :
    periodNodeOk periodBounds110 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3520, periodNodeOk_node3521, periodNodeOk_node3522, periodNodeOk_node3523,
    periodNodeOk_node3524, periodNodeOk_node3525, periodNodeOk_node3526, periodNodeOk_node3527,
    periodNodeOk_node3528, periodNodeOk_node3529, periodNodeOk_node3530, periodNodeOk_node3531,
    periodNodeOk_node3532, periodNodeOk_node3533, periodNodeOk_node3534, periodNodeOk_node3535,
    periodNodeOk_node3536, periodNodeOk_node3537, periodNodeOk_node3538, periodNodeOk_node3539,
    periodNodeOk_node3540, periodNodeOk_node3541, periodNodeOk_node3542, periodNodeOk_node3543,
    periodNodeOk_node3544, periodNodeOk_node3545, periodNodeOk_node3546, periodNodeOk_node3547,
    periodNodeOk_node3548, periodNodeOk_node3549, periodNodeOk_node3550, periodNodeOk_node3551]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
