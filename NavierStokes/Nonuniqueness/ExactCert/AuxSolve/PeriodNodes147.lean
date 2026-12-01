/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes135
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4704 to 4735 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4704 ≤ a ≤ 4735`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `135` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds147`: the stored words of the 32 nodes.
* `periodNodeOk_node4704` to `periodNodeOk_node4735`: one node each.
* `periodNodeOk_block147`: the 32 nodes together.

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

/-- The stored words of the nodes `4704` to `4735`: four words of 64 bits a node, a node a line. -/
def periodBounds147 : List ℕ := [
  0x00099946a582207f, 0x00099946a58eb417, 0x000031a44c2d7aec, 0x0000014961178125,
  0x000991aeb906083a, 0x000991aeb9129bd2, 0x0000331c579f2e7e, 0x000001521592e9b6,
  0x00098a2aebd74ddd, 0x00098a2aebe3e175, 0x0000349fcb86bb2f, 0x0000015b035261e9,
  0x000982bc36ec4bfa, 0x000982bc36f8df92, 0x0000362efbbde293, 0x000001642b955848,
  0x00097b63afcf0037, 0x00097b63afdb93cf, 0x000037ca3dfa7932, 0x0000016d8f9db819,
  0x000974224b485de7, 0x000974224b54f17f, 0x00003971e9cb13ce, 0x0000017730afc133,
  0x00096cf8a86ef7d9, 0x00096cf8a87b8b71, 0x00003b26589439f7, 0x000001811011d413,
  0x000965e6ef753511, 0x000965e6ef81c8a9, 0x00003ce7e58eb219, 0x0000018b2f0c29dd,
  0x00095eeccb22a449, 0x00095eeccb2f37e1, 0x00003eb6edc70e80, 0x000001958ee872ee,
  0x000958097e117991, 0x000958097e1e0d29, 0x00004093d01e2695, 0x000001a030f15a94,
  0x0009513c0ed14a8a, 0x0009513c0eddde22, 0x0000427eed49b625, 0x000001ab1671f2f4,
  0x00094a83812e04c2, 0x00094a83813a985a, 0x00004478a7d41025, 0x000001b640b50fe4,
  0x000943df1011136f, 0x000943df101da708, 0x000046816419bcbc, 0x000001c1b10499d2,
  0x00093d4e5b5dd522, 0x00093d4e5b6a68ba, 0x0000489988440189, 0x000001cd68a8e1f7,
  0x000936d17fd77e44, 0x000936d17fe411dc, 0x00004ac17c3fb015, 0x000001d968e7ff50,
  0x0009306913fef05d, 0x00093069140b83f5, 0x00004cf9a9b015b3, 0x000001e5b305380d,
  0x00092a160ad64e8d, 0x00092a160ae2e225, 0x00004f427bde6f0d, 0x000001f2484076b2,
  0x000923d98339148e, 0x000923d98345a826, 0x0000519c5fa6b1ca, 0x000001ff29d5c58f,
  0x00091db48eabb7d8, 0x00091db48eb84b70, 0x00005407c362bf0a, 0x0000020c58fcc7d8,
  0x000917a7fc420e4d, 0x000917a7fc4ea1e5, 0x0000568516d510fb, 0x00000219d6e82623,
  0x000911b4332d58cc, 0x000911b43339ec64, 0x00005914cb13b30f, 0x00000227a4c4e4f7,
  0x00090bd924f8dbd2, 0x00090bd925056f6a, 0x00005bb75273dc0a, 0x00000235c3b99f03,
  0x000906165a482aab, 0x000906165a54be43, 0x00005e6d2075ecb9, 0x0000024434e5a118,
  0x0009006b172c4e0a, 0x0009006b1738e1a2, 0x00006136a9b10613, 0x00000252f95feb2d,
  0x0008fad68f101430, 0x0008fad68f1ca7c8, 0x0000641463bcfdb1, 0x0000026212361e21,
  0x0008f5581ce05204, 0x0008f5581cece59c, 0x00006706c51948f0, 0x00000271806b60f0,
  0x0008efef732dbfd8, 0x0008efef733a5370, 0x00006a0e450f9192, 0x0000028144f748a3,
  0x0008ea9cb9cf7580, 0x0008ea9cb9dc0918, 0x00006d2b5b910730, 0x0000029160c4cc87,
  0x0008e56092ac7923, 0x0008e56092b90cbb, 0x0000705e810e141c, 0x000002a1d4b14c55,
  0x0008e03c04e0973f, 0x0008e03c04ed2ad7, 0x000073a82e48c382, 0x000002b2a18ba902,
  0x0008db305328ad44, 0x0008db30533540dc, 0x00007708dc22bc78, 0x000002c3c8136bb9,
  0x0008d63ec714137b, 0x0008d63ec720a713, 0x00007a810368191d, 0x000002d548f7f2ce]

/-- The node `a = 4704` passes its test. -/
theorem periodNodeOk_node4704 : periodNodeOk periodBounds147 4704 = true := by
  cega

/-- The node `a = 4705` passes its test. -/
theorem periodNodeOk_node4705 : periodNodeOk periodBounds147 4705 = true := by
  cega

/-- The node `a = 4706` passes its test. -/
theorem periodNodeOk_node4706 : periodNodeOk periodBounds147 4706 = true := by
  cega

/-- The node `a = 4707` passes its test. -/
theorem periodNodeOk_node4707 : periodNodeOk periodBounds147 4707 = true := by
  cega

/-- The node `a = 4708` passes its test. -/
theorem periodNodeOk_node4708 : periodNodeOk periodBounds147 4708 = true := by
  cega

/-- The node `a = 4709` passes its test. -/
theorem periodNodeOk_node4709 : periodNodeOk periodBounds147 4709 = true := by
  cega

/-- The node `a = 4710` passes its test. -/
theorem periodNodeOk_node4710 : periodNodeOk periodBounds147 4710 = true := by
  cega

/-- The node `a = 4711` passes its test. -/
theorem periodNodeOk_node4711 : periodNodeOk periodBounds147 4711 = true := by
  cega

/-- The node `a = 4712` passes its test. -/
theorem periodNodeOk_node4712 : periodNodeOk periodBounds147 4712 = true := by
  cega

/-- The node `a = 4713` passes its test. -/
theorem periodNodeOk_node4713 : periodNodeOk periodBounds147 4713 = true := by
  cega

/-- The node `a = 4714` passes its test. -/
theorem periodNodeOk_node4714 : periodNodeOk periodBounds147 4714 = true := by
  cega

/-- The node `a = 4715` passes its test. -/
theorem periodNodeOk_node4715 : periodNodeOk periodBounds147 4715 = true := by
  cega

/-- The node `a = 4716` passes its test. -/
theorem periodNodeOk_node4716 : periodNodeOk periodBounds147 4716 = true := by
  cega

/-- The node `a = 4717` passes its test. -/
theorem periodNodeOk_node4717 : periodNodeOk periodBounds147 4717 = true := by
  cega

/-- The node `a = 4718` passes its test. -/
theorem periodNodeOk_node4718 : periodNodeOk periodBounds147 4718 = true := by
  cega

/-- The node `a = 4719` passes its test. -/
theorem periodNodeOk_node4719 : periodNodeOk periodBounds147 4719 = true := by
  cega

/-- The node `a = 4720` passes its test. -/
theorem periodNodeOk_node4720 : periodNodeOk periodBounds147 4720 = true := by
  cega

/-- The node `a = 4721` passes its test. -/
theorem periodNodeOk_node4721 : periodNodeOk periodBounds147 4721 = true := by
  cega

/-- The node `a = 4722` passes its test. -/
theorem periodNodeOk_node4722 : periodNodeOk periodBounds147 4722 = true := by
  cega

/-- The node `a = 4723` passes its test. -/
theorem periodNodeOk_node4723 : periodNodeOk periodBounds147 4723 = true := by
  cega

/-- The node `a = 4724` passes its test. -/
theorem periodNodeOk_node4724 : periodNodeOk periodBounds147 4724 = true := by
  cega

/-- The node `a = 4725` passes its test. -/
theorem periodNodeOk_node4725 : periodNodeOk periodBounds147 4725 = true := by
  cega

/-- The node `a = 4726` passes its test. -/
theorem periodNodeOk_node4726 : periodNodeOk periodBounds147 4726 = true := by
  cega

/-- The node `a = 4727` passes its test. -/
theorem periodNodeOk_node4727 : periodNodeOk periodBounds147 4727 = true := by
  cega

/-- The node `a = 4728` passes its test. -/
theorem periodNodeOk_node4728 : periodNodeOk periodBounds147 4728 = true := by
  cega

/-- The node `a = 4729` passes its test. -/
theorem periodNodeOk_node4729 : periodNodeOk periodBounds147 4729 = true := by
  cega

/-- The node `a = 4730` passes its test. -/
theorem periodNodeOk_node4730 : periodNodeOk periodBounds147 4730 = true := by
  cega

/-- The node `a = 4731` passes its test. -/
theorem periodNodeOk_node4731 : periodNodeOk periodBounds147 4731 = true := by
  cega

/-- The node `a = 4732` passes its test. -/
theorem periodNodeOk_node4732 : periodNodeOk periodBounds147 4732 = true := by
  cega

/-- The node `a = 4733` passes its test. -/
theorem periodNodeOk_node4733 : periodNodeOk periodBounds147 4733 = true := by
  cega

/-- The node `a = 4734` passes its test. -/
theorem periodNodeOk_node4734 : periodNodeOk periodBounds147 4734 = true := by
  cega

/-- The node `a = 4735` passes its test. -/
theorem periodNodeOk_node4735 : periodNodeOk periodBounds147 4735 = true := by
  cega

/-- The nodes `4704 ≤ a ≤ 4735` pass their tests. -/
theorem periodNodeOk_block147 (a : ℕ) (h₁ : 4704 ≤ a) (h₂ : a < 4736) :
    periodNodeOk periodBounds147 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4704, periodNodeOk_node4705, periodNodeOk_node4706, periodNodeOk_node4707,
    periodNodeOk_node4708, periodNodeOk_node4709, periodNodeOk_node4710, periodNodeOk_node4711,
    periodNodeOk_node4712, periodNodeOk_node4713, periodNodeOk_node4714, periodNodeOk_node4715,
    periodNodeOk_node4716, periodNodeOk_node4717, periodNodeOk_node4718, periodNodeOk_node4719,
    periodNodeOk_node4720, periodNodeOk_node4721, periodNodeOk_node4722, periodNodeOk_node4723,
    periodNodeOk_node4724, periodNodeOk_node4725, periodNodeOk_node4726, periodNodeOk_node4727,
    periodNodeOk_node4728, periodNodeOk_node4729, periodNodeOk_node4730, periodNodeOk_node4731,
    periodNodeOk_node4732, periodNodeOk_node4733, periodNodeOk_node4734, periodNodeOk_node4735]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
