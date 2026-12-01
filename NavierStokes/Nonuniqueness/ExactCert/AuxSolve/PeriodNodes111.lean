/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes99
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3552 to 3583 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3552 ≤ a ≤ 3583`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `99` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds111`: the stored words of the 32 nodes.
* `periodNodeOk_node3552` to `periodNodeOk_node3583`: one node each.
* `periodNodeOk_block111`: the 32 nodes together.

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

/-- The stored words of the nodes `3552` to `3583`: four words of 64 bits a node, a node a line. -/
def periodBounds111 : List ℕ := [
  0x0012dd1c3d400823, 0x0012dd1c3d4c9bbb, 0x0000005d68823bbf, 0x000000009829fd7c,
  0x0012e8222ea3ab75, 0x0012e8222eb03f0e, 0x0000005c179b8079, 0x000000009260a186,
  0x0012f3582486f296, 0x0012f3582493862e, 0x0000005acc6277e3, 0x000000008ccbcd48,
  0x0012febd63b695cc, 0x0012febd63c32964, 0x0000005986bd4a71, 0x00000000876a3625,
  0x00130a512ebad211, 0x00130a512ec765a9, 0x000000584690e17e, 0x00000000823a8eac,
  0x00131612d4666534, 0x00131612d472f8cc, 0x000000570bc0fd0b, 0x000000007d3b8843,
  0x00132201b6440cae, 0x00132201b650a046, 0x00000055d630a8b1, 0x00000000786bd697,
  0x00132e1d45712f50, 0x00132e1d457dc2e8, 0x00000054a5c2f536, 0x0000000073ca3402,
  0x00133a64f6a095b4, 0x00133a64f6ad294c, 0x000000537a5bcd2b, 0x000000006f5565fa,
  0x001346d82fd42126, 0x001346d82fe0b4be, 0x0000005253e0b536, 0x000000006b0c406a,
  0x001353763396ae2c, 0x0013537633a341c4, 0x0000005132394d38, 0x0000000066eda74e,
  0x0013603e0e0d16bd, 0x0013603e0e19aa55, 0x00000050154f758d, 0x0000000062f88e16,
  0x00136d2e880afa2f, 0x00136d2e88178dc7, 0x0000004efd0f0fe0, 0x000000005f2bf506,
  0x00137a4623604613, 0x00137a46236cd9ab, 0x0000004de9656934, 0x000000005b86e504,
  0x0013878321cb6633, 0x0013878321d7f9cb, 0x0000004cda406dc1, 0x0000000058086ad7,
  0x001394e3959d4375, 0x001394e395a9d70d, 0x0000004bcf8dd329, 0x0000000054af92c6,
  0x0013a26578b65865, 0x0013a26578c2ebfd, 0x0000004ac93a6774, 0x00000000517b6596,
  0x0013b006c4d0caa1, 0x0013b006c4dd5e39, 0x00000049c731ab1c, 0x000000004e6ae77a,
  0x0013bdc5879d87b8, 0x0013bdc587aa1b50, 0x00000048c95dcbd5, 0x000000004b7d192e,
  0x0013cb9fee352a66, 0x0013cb9fee41bdfe, 0x00000047cfa80076, 0x0000000048b0faff,
  0x0013d9944567878f, 0x0013d99445741b27, 0x00000046d9f9310b, 0x0000000046059106,
  0x0013e7a0eeed261c, 0x0013e7a0eef9b9b4, 0x00000045e83ac57d, 0x000000004379e7ad,
  0x0013f5c44dcb2280, 0x0013f5c44dd7b618, 0x00000044fa576cdd, 0x00000000410d1771,
  0x001403fcadfccf35, 0x001403fcae0962cd, 0x00000044103bb10d, 0x000000003ebe4715,
  0x001412482c8402ae, 0x001412482c909646, 0x0000004329d6362b, 0x000000003c8cabb0,
  0x001420a4a53c6050, 0x001420a4a548f3e8, 0x0000004247179784, 0x000000003a77869c,
  0x00142f0fab0f3d35, 0x00142f0fab1bd0cd, 0x0000004167f1e9c1, 0x00000000387e21b3,
  0x00143d868d5107ef, 0x00143d868d5d9b87, 0x000000408c57fdbe, 0x00000000369fcaa5,
  0x00144c066a4d08d7, 0x00144c066a599c70, 0x0000003fb43c8d78, 0x0000000034dbce6e,
  0x00145a8c4bdf4b49, 0x00145a8c4bebdee1, 0x0000003edf918113, 0x00000000333175e7,
  0x001469154853d861, 0x0014691548606bf9, 0x0000003e0e47749b, 0x0000000031a0041e,
  0x0014779ea06ce120, 0x0014779ea07974b8, 0x0000003d404d98c5, 0x000000003026b6e7]

/-- The node `a = 3552` passes its test. -/
theorem periodNodeOk_node3552 : periodNodeOk periodBounds111 3552 = true := by
  cega

/-- The node `a = 3553` passes its test. -/
theorem periodNodeOk_node3553 : periodNodeOk periodBounds111 3553 = true := by
  cega

/-- The node `a = 3554` passes its test. -/
theorem periodNodeOk_node3554 : periodNodeOk periodBounds111 3554 = true := by
  cega

/-- The node `a = 3555` passes its test. -/
theorem periodNodeOk_node3555 : periodNodeOk periodBounds111 3555 = true := by
  cega

/-- The node `a = 3556` passes its test. -/
theorem periodNodeOk_node3556 : periodNodeOk periodBounds111 3556 = true := by
  cega

/-- The node `a = 3557` passes its test. -/
theorem periodNodeOk_node3557 : periodNodeOk periodBounds111 3557 = true := by
  cega

/-- The node `a = 3558` passes its test. -/
theorem periodNodeOk_node3558 : periodNodeOk periodBounds111 3558 = true := by
  cega

/-- The node `a = 3559` passes its test. -/
theorem periodNodeOk_node3559 : periodNodeOk periodBounds111 3559 = true := by
  cega

/-- The node `a = 3560` passes its test. -/
theorem periodNodeOk_node3560 : periodNodeOk periodBounds111 3560 = true := by
  cega

/-- The node `a = 3561` passes its test. -/
theorem periodNodeOk_node3561 : periodNodeOk periodBounds111 3561 = true := by
  cega

/-- The node `a = 3562` passes its test. -/
theorem periodNodeOk_node3562 : periodNodeOk periodBounds111 3562 = true := by
  cega

/-- The node `a = 3563` passes its test. -/
theorem periodNodeOk_node3563 : periodNodeOk periodBounds111 3563 = true := by
  cega

/-- The node `a = 3564` passes its test. -/
theorem periodNodeOk_node3564 : periodNodeOk periodBounds111 3564 = true := by
  cega

/-- The node `a = 3565` passes its test. -/
theorem periodNodeOk_node3565 : periodNodeOk periodBounds111 3565 = true := by
  cega

/-- The node `a = 3566` passes its test. -/
theorem periodNodeOk_node3566 : periodNodeOk periodBounds111 3566 = true := by
  cega

/-- The node `a = 3567` passes its test. -/
theorem periodNodeOk_node3567 : periodNodeOk periodBounds111 3567 = true := by
  cega

/-- The node `a = 3568` passes its test. -/
theorem periodNodeOk_node3568 : periodNodeOk periodBounds111 3568 = true := by
  cega

/-- The node `a = 3569` passes its test. -/
theorem periodNodeOk_node3569 : periodNodeOk periodBounds111 3569 = true := by
  cega

/-- The node `a = 3570` passes its test. -/
theorem periodNodeOk_node3570 : periodNodeOk periodBounds111 3570 = true := by
  cega

/-- The node `a = 3571` passes its test. -/
theorem periodNodeOk_node3571 : periodNodeOk periodBounds111 3571 = true := by
  cega

/-- The node `a = 3572` passes its test. -/
theorem periodNodeOk_node3572 : periodNodeOk periodBounds111 3572 = true := by
  cega

/-- The node `a = 3573` passes its test. -/
theorem periodNodeOk_node3573 : periodNodeOk periodBounds111 3573 = true := by
  cega

/-- The node `a = 3574` passes its test. -/
theorem periodNodeOk_node3574 : periodNodeOk periodBounds111 3574 = true := by
  cega

/-- The node `a = 3575` passes its test. -/
theorem periodNodeOk_node3575 : periodNodeOk periodBounds111 3575 = true := by
  cega

/-- The node `a = 3576` passes its test. -/
theorem periodNodeOk_node3576 : periodNodeOk periodBounds111 3576 = true := by
  cega

/-- The node `a = 3577` passes its test. -/
theorem periodNodeOk_node3577 : periodNodeOk periodBounds111 3577 = true := by
  cega

/-- The node `a = 3578` passes its test. -/
theorem periodNodeOk_node3578 : periodNodeOk periodBounds111 3578 = true := by
  cega

/-- The node `a = 3579` passes its test. -/
theorem periodNodeOk_node3579 : periodNodeOk periodBounds111 3579 = true := by
  cega

/-- The node `a = 3580` passes its test. -/
theorem periodNodeOk_node3580 : periodNodeOk periodBounds111 3580 = true := by
  cega

/-- The node `a = 3581` passes its test. -/
theorem periodNodeOk_node3581 : periodNodeOk periodBounds111 3581 = true := by
  cega

/-- The node `a = 3582` passes its test. -/
theorem periodNodeOk_node3582 : periodNodeOk periodBounds111 3582 = true := by
  cega

/-- The node `a = 3583` passes its test. -/
theorem periodNodeOk_node3583 : periodNodeOk periodBounds111 3583 = true := by
  cega

/-- The nodes `3552 ≤ a ≤ 3583` pass their tests. -/
theorem periodNodeOk_block111 (a : ℕ) (h₁ : 3552 ≤ a) (h₂ : a < 3584) :
    periodNodeOk periodBounds111 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3552, periodNodeOk_node3553, periodNodeOk_node3554, periodNodeOk_node3555,
    periodNodeOk_node3556, periodNodeOk_node3557, periodNodeOk_node3558, periodNodeOk_node3559,
    periodNodeOk_node3560, periodNodeOk_node3561, periodNodeOk_node3562, periodNodeOk_node3563,
    periodNodeOk_node3564, periodNodeOk_node3565, periodNodeOk_node3566, periodNodeOk_node3567,
    periodNodeOk_node3568, periodNodeOk_node3569, periodNodeOk_node3570, periodNodeOk_node3571,
    periodNodeOk_node3572, periodNodeOk_node3573, periodNodeOk_node3574, periodNodeOk_node3575,
    periodNodeOk_node3576, periodNodeOk_node3577, periodNodeOk_node3578, periodNodeOk_node3579,
    periodNodeOk_node3580, periodNodeOk_node3581, periodNodeOk_node3582, periodNodeOk_node3583]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
