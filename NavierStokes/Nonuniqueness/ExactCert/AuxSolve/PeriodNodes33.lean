/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes21
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1056 to 1087 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1056 ≤ a ≤ 1087`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `21` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds33`: the stored words of the 32 nodes.
* `periodNodeOk_node1056` to `periodNodeOk_node1087`: one node each.
* `periodNodeOk_block33`: the 32 nodes together.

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

/-- The stored words of the nodes `1056` to `1087`: four words of 64 bits a node, a node a line. -/
def periodBounds33 : List ℕ := [
  0x00002ec976b47bc5, 0x00002ec976c10f5d, 0x000017d17c45e4a0, 0x00000000657a4d33,
  0x00002d7e7d6da577, 0x00002d7e7d7a390f, 0x000016afd13a0228, 0x000000005f6e7aa3,
  0x00002c3c21db1e0a, 0x00002c3c21e7b1a2, 0x0000159e45e5bfa5, 0x0000000059ae944d,
  0x00002b0237c38d3c, 0x00002b0237d020d4, 0x0000149bcd179959, 0x00000000543c525e,
  0x000029d08ccc77c6, 0x000029d08cd90b5e, 0x000013a76e1581cb, 0x000000004f17c238,
  0x000028a6e84ffdaf, 0x000028a6e85c9147, 0x000012c042cf02b4, 0x000000004a3fb0af,
  0x000027850cd4d185, 0x000027850ce1651d, 0x000011e5763e0e8d, 0x0000000045b20144,
  0x0000266abac752c0, 0x0000266abad3e658, 0x0000111642f12314, 0x00000000416bf4d1,
  0x00002557b3d3480a, 0x00002557b3dfdba2, 0x00001051f1ba2ad3, 0x000000003d6a61d8,
  0x0000244bbe20b373, 0x0000244bbe2d470b, 0x00000f97d87e2d13, 0x0000000039a9e086,
  0x00002346a6c0d3a0, 0x00002346a6cd6738, 0x00000ee75922571a, 0x000000003626ec24,
  0x0000224842c915ca, 0x0000224842d5a962, 0x00000e3fe09346f8, 0x0000000032ddfbc5,
  0x000021506ee6ea5b, 0x000021506ef37df3, 0x00000da0e5e3c90a, 0x000000002fcb93a9,
  0x0000205f0d8fc9ed, 0x0000205f0d9c5d85, 0x00000d09e9807703, 0x000000002cec50e8,
  0x00001f74043ee94c, 0x00001f74044b7ce4, 0x00000c7a7475e147, 0x000000002a3cf0c4,
  0x00001e8f386310fa, 0x00001e8f386fa492, 0x00000bf217c727d4, 0x0000000027ba54e5,
  0x00001db08ca831ba, 0x00001db08cb4c552, 0x00000b706bd327c6, 0x000000002561858f,
  0x00001cd7df2a78e6, 0x00001cd7df370c7e, 0x00000af50fc6a58c, 0x00000000232fb2aa,
  0x00001c0508e670ca, 0x00001c0508f30462, 0x00000a7fa91a1e19, 0x0000000021223431,
  0x00001b37de72ad2c, 0x00001b37de7f40c4, 0x00000a0fe31a2706, 0x000000001f368a56,
  0x00001a7031cb0ba3, 0x00001a7031d79f3b, 0x000009a56e7979b0, 0x000000001d6a5d80,
  0x000019add4bffc26, 0x000019add4cc8fbe, 0x0000094000ebed65, 0x000000001bbb7e0e,
  0x000018f09b7e3a00, 0x000018f09b8acd98, 0x000008df54c9be08, 0x000000001a27e3c2,
  0x000018385ea1f663, 0x000018385eae89fb, 0x0000088328ba88ad, 0x0000000018adacac,
  0x00001784fc64a275, 0x00001784fc71360d, 0x0000082b3f676926, 0x00000000174b1b7c,
  0x000016d658a9778e, 0x000016d658b60b26, 0x000007d75f339eb2, 0x0000000015fe953b,
  0x0000162c5bef37fa, 0x0000162c5bfbcb92, 0x0000078751fb18cc, 0x0000000014c69e8b,
  0x00001586f16d5ddc, 0x00001586f179f175, 0x0000073ae4d64b4a, 0x0000000013a1d89a,
  0x000014e604cff1ee, 0x000014e604dc8586, 0x000006f1e7e2ae5d, 0x00000000128efe04,
  0x000014498014f992, 0x0000144980218d2a, 0x000006ac2e0f5c0e, 0x00000000118cdffb,
  0x000013b149ff284a, 0x000013b14a0bbbe2, 0x000006698ced5170, 0x00000000109a63ce,
  0x0000131d456a1807, 0x0000131d4576ab9f, 0x00000629dc82f2ec, 0x000000000fb68105]

/-- The node `a = 1056` passes its test. -/
theorem periodNodeOk_node1056 : periodNodeOk periodBounds33 1056 = true := by
  cega

/-- The node `a = 1057` passes its test. -/
theorem periodNodeOk_node1057 : periodNodeOk periodBounds33 1057 = true := by
  cega

/-- The node `a = 1058` passes its test. -/
theorem periodNodeOk_node1058 : periodNodeOk periodBounds33 1058 = true := by
  cega

/-- The node `a = 1059` passes its test. -/
theorem periodNodeOk_node1059 : periodNodeOk periodBounds33 1059 = true := by
  cega

/-- The node `a = 1060` passes its test. -/
theorem periodNodeOk_node1060 : periodNodeOk periodBounds33 1060 = true := by
  cega

/-- The node `a = 1061` passes its test. -/
theorem periodNodeOk_node1061 : periodNodeOk periodBounds33 1061 = true := by
  cega

/-- The node `a = 1062` passes its test. -/
theorem periodNodeOk_node1062 : periodNodeOk periodBounds33 1062 = true := by
  cega

/-- The node `a = 1063` passes its test. -/
theorem periodNodeOk_node1063 : periodNodeOk periodBounds33 1063 = true := by
  cega

/-- The node `a = 1064` passes its test. -/
theorem periodNodeOk_node1064 : periodNodeOk periodBounds33 1064 = true := by
  cega

/-- The node `a = 1065` passes its test. -/
theorem periodNodeOk_node1065 : periodNodeOk periodBounds33 1065 = true := by
  cega

/-- The node `a = 1066` passes its test. -/
theorem periodNodeOk_node1066 : periodNodeOk periodBounds33 1066 = true := by
  cega

/-- The node `a = 1067` passes its test. -/
theorem periodNodeOk_node1067 : periodNodeOk periodBounds33 1067 = true := by
  cega

/-- The node `a = 1068` passes its test. -/
theorem periodNodeOk_node1068 : periodNodeOk periodBounds33 1068 = true := by
  cega

/-- The node `a = 1069` passes its test. -/
theorem periodNodeOk_node1069 : periodNodeOk periodBounds33 1069 = true := by
  cega

/-- The node `a = 1070` passes its test. -/
theorem periodNodeOk_node1070 : periodNodeOk periodBounds33 1070 = true := by
  cega

/-- The node `a = 1071` passes its test. -/
theorem periodNodeOk_node1071 : periodNodeOk periodBounds33 1071 = true := by
  cega

/-- The node `a = 1072` passes its test. -/
theorem periodNodeOk_node1072 : periodNodeOk periodBounds33 1072 = true := by
  cega

/-- The node `a = 1073` passes its test. -/
theorem periodNodeOk_node1073 : periodNodeOk periodBounds33 1073 = true := by
  cega

/-- The node `a = 1074` passes its test. -/
theorem periodNodeOk_node1074 : periodNodeOk periodBounds33 1074 = true := by
  cega

/-- The node `a = 1075` passes its test. -/
theorem periodNodeOk_node1075 : periodNodeOk periodBounds33 1075 = true := by
  cega

/-- The node `a = 1076` passes its test. -/
theorem periodNodeOk_node1076 : periodNodeOk periodBounds33 1076 = true := by
  cega

/-- The node `a = 1077` passes its test. -/
theorem periodNodeOk_node1077 : periodNodeOk periodBounds33 1077 = true := by
  cega

/-- The node `a = 1078` passes its test. -/
theorem periodNodeOk_node1078 : periodNodeOk periodBounds33 1078 = true := by
  cega

/-- The node `a = 1079` passes its test. -/
theorem periodNodeOk_node1079 : periodNodeOk periodBounds33 1079 = true := by
  cega

/-- The node `a = 1080` passes its test. -/
theorem periodNodeOk_node1080 : periodNodeOk periodBounds33 1080 = true := by
  cega

/-- The node `a = 1081` passes its test. -/
theorem periodNodeOk_node1081 : periodNodeOk periodBounds33 1081 = true := by
  cega

/-- The node `a = 1082` passes its test. -/
theorem periodNodeOk_node1082 : periodNodeOk periodBounds33 1082 = true := by
  cega

/-- The node `a = 1083` passes its test. -/
theorem periodNodeOk_node1083 : periodNodeOk periodBounds33 1083 = true := by
  cega

/-- The node `a = 1084` passes its test. -/
theorem periodNodeOk_node1084 : periodNodeOk periodBounds33 1084 = true := by
  cega

/-- The node `a = 1085` passes its test. -/
theorem periodNodeOk_node1085 : periodNodeOk periodBounds33 1085 = true := by
  cega

/-- The node `a = 1086` passes its test. -/
theorem periodNodeOk_node1086 : periodNodeOk periodBounds33 1086 = true := by
  cega

/-- The node `a = 1087` passes its test. -/
theorem periodNodeOk_node1087 : periodNodeOk periodBounds33 1087 = true := by
  cega

/-- The nodes `1056 ≤ a ≤ 1087` pass their tests. -/
theorem periodNodeOk_block33 (a : ℕ) (h₁ : 1056 ≤ a) (h₂ : a < 1088) :
    periodNodeOk periodBounds33 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1056, periodNodeOk_node1057, periodNodeOk_node1058, periodNodeOk_node1059,
    periodNodeOk_node1060, periodNodeOk_node1061, periodNodeOk_node1062, periodNodeOk_node1063,
    periodNodeOk_node1064, periodNodeOk_node1065, periodNodeOk_node1066, periodNodeOk_node1067,
    periodNodeOk_node1068, periodNodeOk_node1069, periodNodeOk_node1070, periodNodeOk_node1071,
    periodNodeOk_node1072, periodNodeOk_node1073, periodNodeOk_node1074, periodNodeOk_node1075,
    periodNodeOk_node1076, periodNodeOk_node1077, periodNodeOk_node1078, periodNodeOk_node1079,
    periodNodeOk_node1080, periodNodeOk_node1081, periodNodeOk_node1082, periodNodeOk_node1083,
    periodNodeOk_node1084, periodNodeOk_node1085, periodNodeOk_node1086, periodNodeOk_node1087]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
