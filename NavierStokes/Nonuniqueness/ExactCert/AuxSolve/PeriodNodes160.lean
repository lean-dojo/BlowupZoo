/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes148
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5120 to 5151 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5120 ≤ a ≤ 5151`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `148` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds160`: the stored words of the 32 nodes.
* `periodNodeOk_node5120` to `periodNodeOk_node5151`: one node each.
* `periodNodeOk_block160`: the 32 nodes together.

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

/-- The stored words of the nodes `5120` to `5151`: four words of 64 bits a node, a node a line. -/
def periodBounds160 : List ℕ := [
  0x000020342abbc4d5, 0x000020342ac8586d, 0x00000341621fb8bd, 0x00000000067e9133,
  0x00001f6e7b40b9cc, 0x00001f6e7b4d4d64, 0x00000323ab3c6021, 0x00000000062f2941,
  0x00001eae26dfcec2, 0x00001eae26ec625a, 0x00000307230d3a62, 0x0000000005e405f1,
  0x00001df304e05dc4, 0x00001df304ecf15c, 0x000002ebbc1ee78f, 0x00000000059ce6e5,
  0x00001d3cef00a474, 0x00001d3cef0d380c, 0x000002d169a878a3, 0x000000000559910f,
  0x00001c8bc05520e4, 0x00001c8bc061b47c, 0x000002b81f823cf9, 0x000000000519ce0b,
  0x00001bdf544f0075, 0x00001bdf545b940d, 0x0000029fd21d33aa, 0x0000000004dd6b5f,
  0x00001b37861e62a2, 0x00001b37862af63a, 0x00000288767b01f1, 0x0000000004a439ae,
  0x00001a94308cba99, 0x00001a9430994e31, 0x00000272022652f1, 0x00000000046e0c01,
  0x000019f52e4c8bb7, 0x000019f52e591f4f, 0x0000025c6b2b8c22, 0x00000000043ab746,
  0x0000195a5a9f8dc3, 0x0000195a5aac215b, 0x00000247a811cace, 0x00000000040a1208,
  0x000018c392228e38, 0x000018c3922f21d0, 0x00000233afd42897, 0x0000000003dbf464,
  0x00001830b38a2ffd, 0x00001830b396c395, 0x0000022079db4cd6, 0x0000000003b0383a,
  0x000017a1a0237b26, 0x000017a1a0300ebe, 0x0000020dfdf755c7, 0x000000000386b975,
  0x000017163bfb2090, 0x000017163c07b429, 0x000001fc345a2547, 0x00000000035f565e,
  0x0000168e6da27a7e, 0x0000168e6daf0e16, 0x000001eb15921a1d, 0x000000000339efd4,
  0x0000160a1d9e8bf6, 0x0000160a1dab1f8e, 0x000001da9a8538a0, 0x0000000003166968,
  0x0000158935a083c0, 0x0000158935ad1758, 0x000001cabc6cbdf1, 0x0000000002f4a93c,
  0x0000150b9fb4bd3f, 0x0000150b9fc150d7, 0x000001bb74d111a4, 0x0000000002d497bd,
  0x000014914598ad80, 0x0000149145a54118, 0x000001acbd86043a, 0x0000000002b61f36,
  0x0000141a105f1749, 0x0000141a106baae1, 0x0000019e90a7465e, 0x0000000002992b54,
  0x000013a5e875a251, 0x000013a5e88235e9, 0x00000190e8950603, 0x00000000027da8af,
  0x00001334b60543f7, 0x00001334b611d78f, 0x00000183bff0a2d2, 0x0000000002638471,
  0x000012c6618fd9b7, 0x000012c6619c6d4f, 0x00000177119971e2, 0x00000000024aac1e,
  0x0000125ad49fc365, 0x0000125ad4ac56fd, 0x0000016ad8a99043, 0x0000000002330d8c,
  0x000011f1fa5d09ec, 0x000011f1fa699d84, 0x0000015f1072ca97, 0x00000000021c9707,
  0x0000118bbfe50e3a, 0x0000118bbff1a1d2, 0x00000153b47ba471, 0x000000000207378b,
  0x0000112814519f65, 0x00001128145e32fd, 0x00000148c07c8bcd, 0x0000000001f2df0c,
  0x000010c6e86e6168, 0x000010c6e87af500, 0x0000013e305d4316, 0x0000000001df7eb6,
  0x000010682e2c9b64, 0x000010682e392efc, 0x00000134003287d8, 0x0000000001cd0914,
  0x0000100bd7f3b92c, 0x0000100bd8004cc4, 0x0000012a2c3bf610, 0x0000000001bb7213,
  0x00000fb1d7f5b63b, 0x00000fb1d80249d3, 0x00000120b0e221e1, 0x0000000001aaaee8]

/-- The node `a = 5120` passes its test. -/
theorem periodNodeOk_node5120 : periodNodeOk periodBounds160 5120 = true := by
  cega

/-- The node `a = 5121` passes its test. -/
theorem periodNodeOk_node5121 : periodNodeOk periodBounds160 5121 = true := by
  cega

/-- The node `a = 5122` passes its test. -/
theorem periodNodeOk_node5122 : periodNodeOk periodBounds160 5122 = true := by
  cega

/-- The node `a = 5123` passes its test. -/
theorem periodNodeOk_node5123 : periodNodeOk periodBounds160 5123 = true := by
  cega

/-- The node `a = 5124` passes its test. -/
theorem periodNodeOk_node5124 : periodNodeOk periodBounds160 5124 = true := by
  cega

/-- The node `a = 5125` passes its test. -/
theorem periodNodeOk_node5125 : periodNodeOk periodBounds160 5125 = true := by
  cega

/-- The node `a = 5126` passes its test. -/
theorem periodNodeOk_node5126 : periodNodeOk periodBounds160 5126 = true := by
  cega

/-- The node `a = 5127` passes its test. -/
theorem periodNodeOk_node5127 : periodNodeOk periodBounds160 5127 = true := by
  cega

/-- The node `a = 5128` passes its test. -/
theorem periodNodeOk_node5128 : periodNodeOk periodBounds160 5128 = true := by
  cega

/-- The node `a = 5129` passes its test. -/
theorem periodNodeOk_node5129 : periodNodeOk periodBounds160 5129 = true := by
  cega

/-- The node `a = 5130` passes its test. -/
theorem periodNodeOk_node5130 : periodNodeOk periodBounds160 5130 = true := by
  cega

/-- The node `a = 5131` passes its test. -/
theorem periodNodeOk_node5131 : periodNodeOk periodBounds160 5131 = true := by
  cega

/-- The node `a = 5132` passes its test. -/
theorem periodNodeOk_node5132 : periodNodeOk periodBounds160 5132 = true := by
  cega

/-- The node `a = 5133` passes its test. -/
theorem periodNodeOk_node5133 : periodNodeOk periodBounds160 5133 = true := by
  cega

/-- The node `a = 5134` passes its test. -/
theorem periodNodeOk_node5134 : periodNodeOk periodBounds160 5134 = true := by
  cega

/-- The node `a = 5135` passes its test. -/
theorem periodNodeOk_node5135 : periodNodeOk periodBounds160 5135 = true := by
  cega

/-- The node `a = 5136` passes its test. -/
theorem periodNodeOk_node5136 : periodNodeOk periodBounds160 5136 = true := by
  cega

/-- The node `a = 5137` passes its test. -/
theorem periodNodeOk_node5137 : periodNodeOk periodBounds160 5137 = true := by
  cega

/-- The node `a = 5138` passes its test. -/
theorem periodNodeOk_node5138 : periodNodeOk periodBounds160 5138 = true := by
  cega

/-- The node `a = 5139` passes its test. -/
theorem periodNodeOk_node5139 : periodNodeOk periodBounds160 5139 = true := by
  cega

/-- The node `a = 5140` passes its test. -/
theorem periodNodeOk_node5140 : periodNodeOk periodBounds160 5140 = true := by
  cega

/-- The node `a = 5141` passes its test. -/
theorem periodNodeOk_node5141 : periodNodeOk periodBounds160 5141 = true := by
  cega

/-- The node `a = 5142` passes its test. -/
theorem periodNodeOk_node5142 : periodNodeOk periodBounds160 5142 = true := by
  cega

/-- The node `a = 5143` passes its test. -/
theorem periodNodeOk_node5143 : periodNodeOk periodBounds160 5143 = true := by
  cega

/-- The node `a = 5144` passes its test. -/
theorem periodNodeOk_node5144 : periodNodeOk periodBounds160 5144 = true := by
  cega

/-- The node `a = 5145` passes its test. -/
theorem periodNodeOk_node5145 : periodNodeOk periodBounds160 5145 = true := by
  cega

/-- The node `a = 5146` passes its test. -/
theorem periodNodeOk_node5146 : periodNodeOk periodBounds160 5146 = true := by
  cega

/-- The node `a = 5147` passes its test. -/
theorem periodNodeOk_node5147 : periodNodeOk periodBounds160 5147 = true := by
  cega

/-- The node `a = 5148` passes its test. -/
theorem periodNodeOk_node5148 : periodNodeOk periodBounds160 5148 = true := by
  cega

/-- The node `a = 5149` passes its test. -/
theorem periodNodeOk_node5149 : periodNodeOk periodBounds160 5149 = true := by
  cega

/-- The node `a = 5150` passes its test. -/
theorem periodNodeOk_node5150 : periodNodeOk periodBounds160 5150 = true := by
  cega

/-- The node `a = 5151` passes its test. -/
theorem periodNodeOk_node5151 : periodNodeOk periodBounds160 5151 = true := by
  cega

/-- The nodes `5120 ≤ a ≤ 5151` pass their tests. -/
theorem periodNodeOk_block160 (a : ℕ) (h₁ : 5120 ≤ a) (h₂ : a < 5152) :
    periodNodeOk periodBounds160 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5120, periodNodeOk_node5121, periodNodeOk_node5122, periodNodeOk_node5123,
    periodNodeOk_node5124, periodNodeOk_node5125, periodNodeOk_node5126, periodNodeOk_node5127,
    periodNodeOk_node5128, periodNodeOk_node5129, periodNodeOk_node5130, periodNodeOk_node5131,
    periodNodeOk_node5132, periodNodeOk_node5133, periodNodeOk_node5134, periodNodeOk_node5135,
    periodNodeOk_node5136, periodNodeOk_node5137, periodNodeOk_node5138, periodNodeOk_node5139,
    periodNodeOk_node5140, periodNodeOk_node5141, periodNodeOk_node5142, periodNodeOk_node5143,
    periodNodeOk_node5144, periodNodeOk_node5145, periodNodeOk_node5146, periodNodeOk_node5147,
    periodNodeOk_node5148, periodNodeOk_node5149, periodNodeOk_node5150, periodNodeOk_node5151]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
