/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes23
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1120 to 1151 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1120 ≤ a ≤ 1151`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `23` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds35`: the stored words of the 32 nodes.
* `periodNodeOk_node1120` to `periodNodeOk_node1151`: one node each.
* `periodNodeOk_block35`: the 32 nodes together.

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

/-- The stored words of the nodes `1120` to `1151`: four words of 64 bits a node, a node a line. -/
def periodBounds35 : List ℕ := [
  0x000006b66c9edcae, 0x000006b66cab7046, 0x000001d8c1966fec, 0x0000000003166968,
  0x0000067bfaa80e81, 0x0000067bfab4a219, 0x000001c8f8ca6e3a, 0x0000000002f4a93c,
  0x000006431f98c395, 0x000006431fa5572d, 0x000001b9c57c814d, 0x0000000002d497bd,
  0x0000060bd53c9660, 0x0000060bd54929f8, 0x000001ab218ca5ca, 0x0000000002b61f36,
  0x000005d615979081, 0x000005d615a42419, 0x0000019d07222912, 0x0000000002992b54,
  0x000005a1da12cd5b, 0x000005a1da1f60f3, 0x0000018f70a85956, 0x00000000027da8af,
  0x0000056f1ae724a3, 0x0000056f1af3b83b, 0x0000018258cb459c, 0x0000000002638471,
  0x0000053dcedfcb15, 0x0000053dceec5ead, 0x00000175ba74855a, 0x00000000024aac1e,
  0x0000050deb7a8814, 0x0000050deb871bac, 0x0000016990c8084d, 0x0000000002330d8c,
  0x000004df65589507, 0x000004df6565289f, 0x0000015dd720f72d, 0x00000000021c9707,
  0x000004b230e4c116, 0x000004b230f154ae, 0x00000152890eb32d, 0x000000000207378b,
  0x00000486430a1d31, 0x000004864316b0c9, 0x00000147a25203ad, 0x0000000001f2df0c,
  0x0000045b91d3780d, 0x0000045b91e00ba5, 0x0000013d1eda7f12, 0x0000000001df7eb6,
  0x0000043214d0d259, 0x0000043214dd65f1, 0x00000132fac4363d, 0x0000000001cd0914,
  0x00000409c52d24a2, 0x00000409c539b83a, 0x000001293255a27e, 0x0000000001bb7213,
  0x000003e29d7210f7, 0x000003e29d7ea48f, 0x0000011fc1fdce73, 0x0000000001aaaee8,
  0x000003bc990b3bb2, 0x000003bc9917cf4a, 0x00000116a652abf2, 0x00000000019ab5d0,
  0x00000397b3a9c6ea, 0x00000397b3b65a82, 0x0000010ddc0f8602, 0x00000000018b7dc2,
  0x00000373e8ad6afd, 0x00000373e8b9fe95, 0x0000010560137db5, 0x00000000017cfe1d,
  0x0000035132b371f1, 0x0000035132c00589, 0x000000fd2f600472, 0x00000000016f2e66,
  0x0000032f8b5fb8ba, 0x0000032f8b6c4c52, 0x000000f547174c06, 0x0000000001620617,
  0x0000030eeb6588f2, 0x0000030eeb721c8a, 0x000000eda47aac2c, 0x0000000001557c94,
  0x000002ef4ac951bf, 0x000002ef4ad5e557, 0x000000e644e903da, 0x000000000149893e,
  0x000002d0a14a86ce, 0x000002d0a1571a66, 0x000000df25dd21ab, 0x00000000013e239b,
  0x000002b2e6de5dab, 0x000002b2e6eaf143, 0x000000d844ec40a2, 0x000000000133438d,
  0x00000296142112d3, 0x00000296142da66b, 0x000000d19fc4a5a8, 0x000000000128e18c,
  0x0000027a22a4fa04, 0x0000027a22b18d9c, 0x000000cb342c6617, 0x00000000011ef6cb,
  0x0000025f0d0e0084, 0x0000025f0d1a941c, 0x000000c5000059fe, 0x0000000001157d4c,
  0x00000244cef4d5ae, 0x00000244cf016946, 0x000000bf0133365e, 0x00000000010c6fd7,
  0x0000022b649b6d3d, 0x0000022b64a800d5, 0x000000b935ccc616, 0x000000000103c9da,
  0x00000212ca882cf9, 0x00000212ca94c091, 0x000000b39be934a6, 0x0000000000fb8739,
  0x000001fafd21d610, 0x000001fafd2e69a8, 0x000000ae31b85d21, 0x0000000000f3a412]

/-- The node `a = 1120` passes its test. -/
theorem periodNodeOk_node1120 : periodNodeOk periodBounds35 1120 = true := by
  cega

/-- The node `a = 1121` passes its test. -/
theorem periodNodeOk_node1121 : periodNodeOk periodBounds35 1121 = true := by
  cega

/-- The node `a = 1122` passes its test. -/
theorem periodNodeOk_node1122 : periodNodeOk periodBounds35 1122 = true := by
  cega

/-- The node `a = 1123` passes its test. -/
theorem periodNodeOk_node1123 : periodNodeOk periodBounds35 1123 = true := by
  cega

/-- The node `a = 1124` passes its test. -/
theorem periodNodeOk_node1124 : periodNodeOk periodBounds35 1124 = true := by
  cega

/-- The node `a = 1125` passes its test. -/
theorem periodNodeOk_node1125 : periodNodeOk periodBounds35 1125 = true := by
  cega

/-- The node `a = 1126` passes its test. -/
theorem periodNodeOk_node1126 : periodNodeOk periodBounds35 1126 = true := by
  cega

/-- The node `a = 1127` passes its test. -/
theorem periodNodeOk_node1127 : periodNodeOk periodBounds35 1127 = true := by
  cega

/-- The node `a = 1128` passes its test. -/
theorem periodNodeOk_node1128 : periodNodeOk periodBounds35 1128 = true := by
  cega

/-- The node `a = 1129` passes its test. -/
theorem periodNodeOk_node1129 : periodNodeOk periodBounds35 1129 = true := by
  cega

/-- The node `a = 1130` passes its test. -/
theorem periodNodeOk_node1130 : periodNodeOk periodBounds35 1130 = true := by
  cega

/-- The node `a = 1131` passes its test. -/
theorem periodNodeOk_node1131 : periodNodeOk periodBounds35 1131 = true := by
  cega

/-- The node `a = 1132` passes its test. -/
theorem periodNodeOk_node1132 : periodNodeOk periodBounds35 1132 = true := by
  cega

/-- The node `a = 1133` passes its test. -/
theorem periodNodeOk_node1133 : periodNodeOk periodBounds35 1133 = true := by
  cega

/-- The node `a = 1134` passes its test. -/
theorem periodNodeOk_node1134 : periodNodeOk periodBounds35 1134 = true := by
  cega

/-- The node `a = 1135` passes its test. -/
theorem periodNodeOk_node1135 : periodNodeOk periodBounds35 1135 = true := by
  cega

/-- The node `a = 1136` passes its test. -/
theorem periodNodeOk_node1136 : periodNodeOk periodBounds35 1136 = true := by
  cega

/-- The node `a = 1137` passes its test. -/
theorem periodNodeOk_node1137 : periodNodeOk periodBounds35 1137 = true := by
  cega

/-- The node `a = 1138` passes its test. -/
theorem periodNodeOk_node1138 : periodNodeOk periodBounds35 1138 = true := by
  cega

/-- The node `a = 1139` passes its test. -/
theorem periodNodeOk_node1139 : periodNodeOk periodBounds35 1139 = true := by
  cega

/-- The node `a = 1140` passes its test. -/
theorem periodNodeOk_node1140 : periodNodeOk periodBounds35 1140 = true := by
  cega

/-- The node `a = 1141` passes its test. -/
theorem periodNodeOk_node1141 : periodNodeOk periodBounds35 1141 = true := by
  cega

/-- The node `a = 1142` passes its test. -/
theorem periodNodeOk_node1142 : periodNodeOk periodBounds35 1142 = true := by
  cega

/-- The node `a = 1143` passes its test. -/
theorem periodNodeOk_node1143 : periodNodeOk periodBounds35 1143 = true := by
  cega

/-- The node `a = 1144` passes its test. -/
theorem periodNodeOk_node1144 : periodNodeOk periodBounds35 1144 = true := by
  cega

/-- The node `a = 1145` passes its test. -/
theorem periodNodeOk_node1145 : periodNodeOk periodBounds35 1145 = true := by
  cega

/-- The node `a = 1146` passes its test. -/
theorem periodNodeOk_node1146 : periodNodeOk periodBounds35 1146 = true := by
  cega

/-- The node `a = 1147` passes its test. -/
theorem periodNodeOk_node1147 : periodNodeOk periodBounds35 1147 = true := by
  cega

/-- The node `a = 1148` passes its test. -/
theorem periodNodeOk_node1148 : periodNodeOk periodBounds35 1148 = true := by
  cega

/-- The node `a = 1149` passes its test. -/
theorem periodNodeOk_node1149 : periodNodeOk periodBounds35 1149 = true := by
  cega

/-- The node `a = 1150` passes its test. -/
theorem periodNodeOk_node1150 : periodNodeOk periodBounds35 1150 = true := by
  cega

/-- The node `a = 1151` passes its test. -/
theorem periodNodeOk_node1151 : periodNodeOk periodBounds35 1151 = true := by
  cega

/-- The nodes `1120 ≤ a ≤ 1151` pass their tests. -/
theorem periodNodeOk_block35 (a : ℕ) (h₁ : 1120 ≤ a) (h₂ : a < 1152) :
    periodNodeOk periodBounds35 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1120, periodNodeOk_node1121, periodNodeOk_node1122, periodNodeOk_node1123,
    periodNodeOk_node1124, periodNodeOk_node1125, periodNodeOk_node1126, periodNodeOk_node1127,
    periodNodeOk_node1128, periodNodeOk_node1129, periodNodeOk_node1130, periodNodeOk_node1131,
    periodNodeOk_node1132, periodNodeOk_node1133, periodNodeOk_node1134, periodNodeOk_node1135,
    periodNodeOk_node1136, periodNodeOk_node1137, periodNodeOk_node1138, periodNodeOk_node1139,
    periodNodeOk_node1140, periodNodeOk_node1141, periodNodeOk_node1142, periodNodeOk_node1143,
    periodNodeOk_node1144, periodNodeOk_node1145, periodNodeOk_node1146, periodNodeOk_node1147,
    periodNodeOk_node1148, periodNodeOk_node1149, periodNodeOk_node1150, periodNodeOk_node1151]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
