/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes22
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1088 to 1119 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1088 ≤ a ≤ 1119`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `22` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds34`: the stored words of the 32 nodes.
* `periodNodeOk_node1088` to `periodNodeOk_node1119`: one node each.
* `periodNodeOk_block34`: the 32 nodes together.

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

/-- The stored words of the nodes `1088` to `1119`: four words of 64 bits a node, a node a line. -/
def periodBounds34 : List ℕ := [
  0x0000128d51985ebc, 0x0000128d51a4f254, 0x000005ecf7228da2, 0x000000000ee0401a,
  0x000012014b5f5c09, 0x000012014b6befa1, 0x000005b2b943a768, 0x000000000e16b9aa,
  0x000011790ee911fd, 0x000011790ef5a595, 0x0000057b015f0060, 0x000000000d591603,
  0x000010f479a867da, 0x000010f479b4fb72, 0x00000545afcd31d4, 0x000000000ca68cdf,
  0x000010736c143929, 0x000010736c20ccc1, 0x00000512a6a7d654, 0x000000000bfe6505,
  0x00000ff5cacba470, 0x00000ff5cad83808, 0x000004e1c9ad1fed, 0x000000000b5ff3bf,
  0x00000f7b7ee89234, 0x00000f7b7ef525cc, 0x000004b2fe25b611, 0x000000000aca9bf1,
  0x00000f047575a7d9, 0x00000f0475823b71, 0x000004862acca89b, 0x000000000a3dccf4,
  0x00000e909e2f4ad1, 0x00000e909e3bde69, 0x0000045b37b93b9f, 0x0000000009b90121,
  0x00000e1fe9dee5e2, 0x00000e1fe9eb797a, 0x000004320e4a4b64, 0x00000000093bbc54,
  0x00000db248b247f0, 0x00000db248bedb88, 0x0000040a99130a23, 0x0000000008c58a75,
  0x00000d47a8eb6cd8, 0x00000d47a8f80070, 0x000003e4c3c8e201, 0x000000000855fe41,
  0x00000cdff62b4ee5, 0x00000cdff637e27d, 0x000003c07b3253e8, 0x0000000007ecb061,
  0x00000c7b1975211c, 0x00000c7b1981b4b4, 0x0000039dad16bbfd, 0x0000000007893eea,
  0x00000c18f9dfdf20, 0x00000c18f9ec72b8, 0x0000037c482ef407, 0x00000000072b4d2e,
  0x00000bb97dc9ccc7, 0x00000bb97dd6605f, 0x0000035c3c16d7b6, 0x0000000006d283dc,
  0x00000b5c8c493088, 0x00000b5c8c55c420, 0x0000033d793fb4ce, 0x00000000067e9133,
  0x00000b020e8aa574, 0x00000b020e97390c, 0x0000031ff0e3b0fa, 0x00000000062f2941,
  0x00000aa9f0d22d6a, 0x00000aa9f0dec102, 0x0000030394fa28f6, 0x0000000005e405f1,
  0x00000a5422e90fc1, 0x00000a5422f5a359, 0x000002e8582d02f4, 0x00000000059ce6e5,
  0x00000a0097e431f1, 0x00000a0097f0c589, 0x000002ce2dcee277, 0x000000000559910f,
  0x000009af45554328, 0x000009af4561d6c1, 0x000002b509d221e0, 0x000000000519ce0b,
  0x00000960221a883f, 0x0000096022271bd7, 0x0000029ce0c06f64, 0x0000000004dd6b5f,
  0x0000091325144b2b, 0x000009132520dec3, 0x00000285a7b2e9ec, 0x0000000004a439ae,
  0x000008c84407b776, 0x000008c844144b0e, 0x0000026f544a9e93, 0x00000000046e0c01,
  0x0000087f72e730b5, 0x0000087f72f3c44d, 0x00000259dca9503d, 0x00000000043ab746,
  0x00000838a39e3e7d, 0x00000838a3aad215, 0x00000245376a7dd2, 0x00000000040a1208,
  0x000007f3c6625943, 0x000007f3c66eecdb, 0x000002315b9ca75a, 0x0000000003dbf464,
  0x000007b0ca6fe59b, 0x000007b0ca7c7933, 0x0000021e40badb75, 0x0000000003b0383a,
  0x0000076f9f06edc6, 0x0000076f9f13815e, 0x0000020bdea69c4b, 0x000000000386b975,
  0x00000730346fe354, 0x00000730347c76ec, 0x000001fa2da22bca, 0x00000000035f565e,
  0x000006f27ccfe0ab, 0x000006f27cdc7443, 0x000001e9264b4aea, 0x000000000339efd4]

/-- The node `a = 1088` passes its test. -/
theorem periodNodeOk_node1088 : periodNodeOk periodBounds34 1088 = true := by
  cega

/-- The node `a = 1089` passes its test. -/
theorem periodNodeOk_node1089 : periodNodeOk periodBounds34 1089 = true := by
  cega

/-- The node `a = 1090` passes its test. -/
theorem periodNodeOk_node1090 : periodNodeOk periodBounds34 1090 = true := by
  cega

/-- The node `a = 1091` passes its test. -/
theorem periodNodeOk_node1091 : periodNodeOk periodBounds34 1091 = true := by
  cega

/-- The node `a = 1092` passes its test. -/
theorem periodNodeOk_node1092 : periodNodeOk periodBounds34 1092 = true := by
  cega

/-- The node `a = 1093` passes its test. -/
theorem periodNodeOk_node1093 : periodNodeOk periodBounds34 1093 = true := by
  cega

/-- The node `a = 1094` passes its test. -/
theorem periodNodeOk_node1094 : periodNodeOk periodBounds34 1094 = true := by
  cega

/-- The node `a = 1095` passes its test. -/
theorem periodNodeOk_node1095 : periodNodeOk periodBounds34 1095 = true := by
  cega

/-- The node `a = 1096` passes its test. -/
theorem periodNodeOk_node1096 : periodNodeOk periodBounds34 1096 = true := by
  cega

/-- The node `a = 1097` passes its test. -/
theorem periodNodeOk_node1097 : periodNodeOk periodBounds34 1097 = true := by
  cega

/-- The node `a = 1098` passes its test. -/
theorem periodNodeOk_node1098 : periodNodeOk periodBounds34 1098 = true := by
  cega

/-- The node `a = 1099` passes its test. -/
theorem periodNodeOk_node1099 : periodNodeOk periodBounds34 1099 = true := by
  cega

/-- The node `a = 1100` passes its test. -/
theorem periodNodeOk_node1100 : periodNodeOk periodBounds34 1100 = true := by
  cega

/-- The node `a = 1101` passes its test. -/
theorem periodNodeOk_node1101 : periodNodeOk periodBounds34 1101 = true := by
  cega

/-- The node `a = 1102` passes its test. -/
theorem periodNodeOk_node1102 : periodNodeOk periodBounds34 1102 = true := by
  cega

/-- The node `a = 1103` passes its test. -/
theorem periodNodeOk_node1103 : periodNodeOk periodBounds34 1103 = true := by
  cega

/-- The node `a = 1104` passes its test. -/
theorem periodNodeOk_node1104 : periodNodeOk periodBounds34 1104 = true := by
  cega

/-- The node `a = 1105` passes its test. -/
theorem periodNodeOk_node1105 : periodNodeOk periodBounds34 1105 = true := by
  cega

/-- The node `a = 1106` passes its test. -/
theorem periodNodeOk_node1106 : periodNodeOk periodBounds34 1106 = true := by
  cega

/-- The node `a = 1107` passes its test. -/
theorem periodNodeOk_node1107 : periodNodeOk periodBounds34 1107 = true := by
  cega

/-- The node `a = 1108` passes its test. -/
theorem periodNodeOk_node1108 : periodNodeOk periodBounds34 1108 = true := by
  cega

/-- The node `a = 1109` passes its test. -/
theorem periodNodeOk_node1109 : periodNodeOk periodBounds34 1109 = true := by
  cega

/-- The node `a = 1110` passes its test. -/
theorem periodNodeOk_node1110 : periodNodeOk periodBounds34 1110 = true := by
  cega

/-- The node `a = 1111` passes its test. -/
theorem periodNodeOk_node1111 : periodNodeOk periodBounds34 1111 = true := by
  cega

/-- The node `a = 1112` passes its test. -/
theorem periodNodeOk_node1112 : periodNodeOk periodBounds34 1112 = true := by
  cega

/-- The node `a = 1113` passes its test. -/
theorem periodNodeOk_node1113 : periodNodeOk periodBounds34 1113 = true := by
  cega

/-- The node `a = 1114` passes its test. -/
theorem periodNodeOk_node1114 : periodNodeOk periodBounds34 1114 = true := by
  cega

/-- The node `a = 1115` passes its test. -/
theorem periodNodeOk_node1115 : periodNodeOk periodBounds34 1115 = true := by
  cega

/-- The node `a = 1116` passes its test. -/
theorem periodNodeOk_node1116 : periodNodeOk periodBounds34 1116 = true := by
  cega

/-- The node `a = 1117` passes its test. -/
theorem periodNodeOk_node1117 : periodNodeOk periodBounds34 1117 = true := by
  cega

/-- The node `a = 1118` passes its test. -/
theorem periodNodeOk_node1118 : periodNodeOk periodBounds34 1118 = true := by
  cega

/-- The node `a = 1119` passes its test. -/
theorem periodNodeOk_node1119 : periodNodeOk periodBounds34 1119 = true := by
  cega

/-- The nodes `1088 ≤ a ≤ 1119` pass their tests. -/
theorem periodNodeOk_block34 (a : ℕ) (h₁ : 1088 ≤ a) (h₂ : a < 1120) :
    periodNodeOk periodBounds34 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1088, periodNodeOk_node1089, periodNodeOk_node1090, periodNodeOk_node1091,
    periodNodeOk_node1092, periodNodeOk_node1093, periodNodeOk_node1094, periodNodeOk_node1095,
    periodNodeOk_node1096, periodNodeOk_node1097, periodNodeOk_node1098, periodNodeOk_node1099,
    periodNodeOk_node1100, periodNodeOk_node1101, periodNodeOk_node1102, periodNodeOk_node1103,
    periodNodeOk_node1104, periodNodeOk_node1105, periodNodeOk_node1106, periodNodeOk_node1107,
    periodNodeOk_node1108, periodNodeOk_node1109, periodNodeOk_node1110, periodNodeOk_node1111,
    periodNodeOk_node1112, periodNodeOk_node1113, periodNodeOk_node1114, periodNodeOk_node1115,
    periodNodeOk_node1116, periodNodeOk_node1117, periodNodeOk_node1118, periodNodeOk_node1119]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
