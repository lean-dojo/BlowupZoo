/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes130
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4544 to 4575 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4544 ≤ a ≤ 4575`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `130` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds142`: the stored words of the 32 nodes.
* `periodNodeOk_node4544` to `periodNodeOk_node4575`: one node each.
* `periodNodeOk_block142`: the 32 nodes together.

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

/-- The stored words of the nodes `4544` to `4575`: four words of 64 bits a node, a node a line. -/
def periodBounds142 : List ℕ := [
  0x0011123a00d9e98c, 0x0011123a00e67d24, 0x000000cdc7cfb005, 0x000000050f46e71b,
  0x0011021054b521d4, 0x0011021054c1b56c, 0x000000d2bc7d8bcc, 0x0000000535285b88,
  0x0010f1eac876e391, 0x0010f1eac8837729, 0x000000d7d069c414, 0x000000055c01d626,
  0x0010e1cc1b550884, 0x0010e1cc1b619c1c, 0x000000dd04585f0f, 0x0000000583d91ffb,
  0x0010d1b7aba6e4eb, 0x0010d1b7abb37883, 0x000000e2591207ec, 0x00000005acb41c98,
  0x0010c1b0d040b606, 0x0010c1b0d04d499e, 0x000000e7cf639f44, 0x00000005d698cfaa,
  0x0010b1ba34f80029, 0x0010b1ba350493c1, 0x000000ed681dfc9e, 0x00000006018d63d9,
  0x0010a1d55de98933, 0x0010a1d55df61ccb, 0x000000f32415f817, 0x000000062d9831a3,
  0x001092026bfe71b5, 0x001092026c0b054d, 0x000000f90424c40d, 0x000000065abfc4f7,
  0x001082402e9c111f, 0x001082402ea8a4b7, 0x000000ff09288d74, 0x00000006890ae07f,
  0x0010728c7d9ee370, 0x0010728c7dab7708, 0x0000010534054a0f, 0x00000006b8807e15,
  0x001062e4c74ac350, 0x001062e4c75756e8, 0x0000010b85a5919b, 0x00000006e927cc8a,
  0x00105346b2ece5c5, 0x00105346b2f9795d, 0x00000111fefb5c2b, 0x000000071b082b72,
  0x001043b0b4c96b40, 0x001043b0b4d5fed8, 0x00000118a10085a5, 0x000000074e292626,
  0x0010342273778fe5, 0x001034227384237d, 0x0000011f6cb702e0, 0x0000000782926f67,
  0x0010249ce9457bed, 0x0010249ce9520f85, 0x000001266328c658, 0x00000007b84bded9,
  0x001015223b539ce3, 0x001015223b60307b, 0x0000012d85676434, 0x00000007ef5d7146,
  0x001005b5506d144f, 0x001005b55079a7e7, 0x00000134d48b9476, 0x0000000827cf4bf3,
  0x000ff6593f88b82d, 0x000ff6593f954bc5, 0x0000013c51b4ba8b, 0x0000000861a9c29d,
  0x000fe710b64222a0, 0x000fe710b64eb638, 0x00000143fe08994b, 0x000000089cf55f2d,
  0x000fd7dd78c28947, 0x000fd7dd78cf1cdf, 0x0000014bdab351f5, 0x00000008d9bae9d5,
  0x000fc8c01673f049, 0x000fc8c0168083e1, 0x00000153e8e7bd0e, 0x000000091803700f,
  0x000fb9b7e300cceb, 0x000fb9b7e30d6083, 0x0000015c29e0190f, 0x0000000957d8494e,
  0x000faac334384365, 0x000faac33444d6fd, 0x000001649edef843, 0x00000009994318b6,
  0x000f9bdfd6a13991, 0x000f9bdfd6adcd29, 0x0000016d4930496d, 0x00000009dc4dcbb5,
  0x000f8d0b9ee6e6a1, 0x000f8d0b9ef37a39, 0x000001762a2a50b5, 0x0000000a2102963e,
  0x000f7e44f842138d, 0x000f7e44f84ea725, 0x0000017f432e699b, 0x0000000a676bedd3,
  0x000f6f8b50dddcbb, 0x000f6f8b50ea7053, 0x0000018895a9767f, 0x0000000aaf9484e2,
  0x000f60df4cd220ec, 0x000f60df4cdeb484, 0x000001922313f489, 0x0000000af98747f0,
  0x000f5242b50845f0, 0x000f5242b514d988, 0x0000019becf1bf5e, 0x0000000b454f5db0,
  0x000f43b826653ba5, 0x000f43b82671cf3d, 0x000001a5f4d1a273, 0x0000000b92f82a7f,
  0x000f35429382831c, 0x000f3542938f16b4, 0x000001b03c4ce236, 0x0000000be28d570d]

/-- The node `a = 4544` passes its test. -/
theorem periodNodeOk_node4544 : periodNodeOk periodBounds142 4544 = true := by
  cega

/-- The node `a = 4545` passes its test. -/
theorem periodNodeOk_node4545 : periodNodeOk periodBounds142 4545 = true := by
  cega

/-- The node `a = 4546` passes its test. -/
theorem periodNodeOk_node4546 : periodNodeOk periodBounds142 4546 = true := by
  cega

/-- The node `a = 4547` passes its test. -/
theorem periodNodeOk_node4547 : periodNodeOk periodBounds142 4547 = true := by
  cega

/-- The node `a = 4548` passes its test. -/
theorem periodNodeOk_node4548 : periodNodeOk periodBounds142 4548 = true := by
  cega

/-- The node `a = 4549` passes its test. -/
theorem periodNodeOk_node4549 : periodNodeOk periodBounds142 4549 = true := by
  cega

/-- The node `a = 4550` passes its test. -/
theorem periodNodeOk_node4550 : periodNodeOk periodBounds142 4550 = true := by
  cega

/-- The node `a = 4551` passes its test. -/
theorem periodNodeOk_node4551 : periodNodeOk periodBounds142 4551 = true := by
  cega

/-- The node `a = 4552` passes its test. -/
theorem periodNodeOk_node4552 : periodNodeOk periodBounds142 4552 = true := by
  cega

/-- The node `a = 4553` passes its test. -/
theorem periodNodeOk_node4553 : periodNodeOk periodBounds142 4553 = true := by
  cega

/-- The node `a = 4554` passes its test. -/
theorem periodNodeOk_node4554 : periodNodeOk periodBounds142 4554 = true := by
  cega

/-- The node `a = 4555` passes its test. -/
theorem periodNodeOk_node4555 : periodNodeOk periodBounds142 4555 = true := by
  cega

/-- The node `a = 4556` passes its test. -/
theorem periodNodeOk_node4556 : periodNodeOk periodBounds142 4556 = true := by
  cega

/-- The node `a = 4557` passes its test. -/
theorem periodNodeOk_node4557 : periodNodeOk periodBounds142 4557 = true := by
  cega

/-- The node `a = 4558` passes its test. -/
theorem periodNodeOk_node4558 : periodNodeOk periodBounds142 4558 = true := by
  cega

/-- The node `a = 4559` passes its test. -/
theorem periodNodeOk_node4559 : periodNodeOk periodBounds142 4559 = true := by
  cega

/-- The node `a = 4560` passes its test. -/
theorem periodNodeOk_node4560 : periodNodeOk periodBounds142 4560 = true := by
  cega

/-- The node `a = 4561` passes its test. -/
theorem periodNodeOk_node4561 : periodNodeOk periodBounds142 4561 = true := by
  cega

/-- The node `a = 4562` passes its test. -/
theorem periodNodeOk_node4562 : periodNodeOk periodBounds142 4562 = true := by
  cega

/-- The node `a = 4563` passes its test. -/
theorem periodNodeOk_node4563 : periodNodeOk periodBounds142 4563 = true := by
  cega

/-- The node `a = 4564` passes its test. -/
theorem periodNodeOk_node4564 : periodNodeOk periodBounds142 4564 = true := by
  cega

/-- The node `a = 4565` passes its test. -/
theorem periodNodeOk_node4565 : periodNodeOk periodBounds142 4565 = true := by
  cega

/-- The node `a = 4566` passes its test. -/
theorem periodNodeOk_node4566 : periodNodeOk periodBounds142 4566 = true := by
  cega

/-- The node `a = 4567` passes its test. -/
theorem periodNodeOk_node4567 : periodNodeOk periodBounds142 4567 = true := by
  cega

/-- The node `a = 4568` passes its test. -/
theorem periodNodeOk_node4568 : periodNodeOk periodBounds142 4568 = true := by
  cega

/-- The node `a = 4569` passes its test. -/
theorem periodNodeOk_node4569 : periodNodeOk periodBounds142 4569 = true := by
  cega

/-- The node `a = 4570` passes its test. -/
theorem periodNodeOk_node4570 : periodNodeOk periodBounds142 4570 = true := by
  cega

/-- The node `a = 4571` passes its test. -/
theorem periodNodeOk_node4571 : periodNodeOk periodBounds142 4571 = true := by
  cega

/-- The node `a = 4572` passes its test. -/
theorem periodNodeOk_node4572 : periodNodeOk periodBounds142 4572 = true := by
  cega

/-- The node `a = 4573` passes its test. -/
theorem periodNodeOk_node4573 : periodNodeOk periodBounds142 4573 = true := by
  cega

/-- The node `a = 4574` passes its test. -/
theorem periodNodeOk_node4574 : periodNodeOk periodBounds142 4574 = true := by
  cega

/-- The node `a = 4575` passes its test. -/
theorem periodNodeOk_node4575 : periodNodeOk periodBounds142 4575 = true := by
  cega

/-- The nodes `4544 ≤ a ≤ 4575` pass their tests. -/
theorem periodNodeOk_block142 (a : ℕ) (h₁ : 4544 ≤ a) (h₂ : a < 4576) :
    periodNodeOk periodBounds142 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4544, periodNodeOk_node4545, periodNodeOk_node4546, periodNodeOk_node4547,
    periodNodeOk_node4548, periodNodeOk_node4549, periodNodeOk_node4550, periodNodeOk_node4551,
    periodNodeOk_node4552, periodNodeOk_node4553, periodNodeOk_node4554, periodNodeOk_node4555,
    periodNodeOk_node4556, periodNodeOk_node4557, periodNodeOk_node4558, periodNodeOk_node4559,
    periodNodeOk_node4560, periodNodeOk_node4561, periodNodeOk_node4562, periodNodeOk_node4563,
    periodNodeOk_node4564, periodNodeOk_node4565, periodNodeOk_node4566, periodNodeOk_node4567,
    periodNodeOk_node4568, periodNodeOk_node4569, periodNodeOk_node4570, periodNodeOk_node4571,
    periodNodeOk_node4572, periodNodeOk_node4573, periodNodeOk_node4574, periodNodeOk_node4575]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
