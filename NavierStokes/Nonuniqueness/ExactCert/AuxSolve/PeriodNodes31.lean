/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes19
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 992 to 1023 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `992 ≤ a ≤ 1023`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `19` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds31`: the stored words of the 32 nodes.
* `periodNodeOk_node992` to `periodNodeOk_node1023`: one node each.
* `periodNodeOk_block31`: the 32 nodes together.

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

/-- The stored words of the nodes `992` to `1023`: four words of 64 bits a node, a node a line. -/
def periodBounds31 : List ℕ := [
  0x00009f4e722bbe38, 0x00009f4e723851d0, 0x000e3673ba40316f, 0x0000ac68c442c282,
  0x0000a1a8f12fac6d, 0x0000a1a8f13c4005, 0x000d1161ab4791b6, 0x00009846419019ad,
  0x0000a396416f5266, 0x0000a396417be5fe, 0x000bf96b2cacbb06, 0x000085a98f0079d3,
  0x0000a51874be1623, 0x0000a51874caa9bb, 0x000aefedc9a15541, 0x0000749971c3be75,
  0x0000a6326d7f5313, 0x0000a6326d8be6ab, 0x0009f5e397f37d76, 0x0000651561d1b6a7,
  0x0000a6e7c8e1c1db, 0x0000a6e7c8ee5573, 0x00090be9fc7cdb12, 0x0000571655edbf15,
  0x0000a73cca4f73e9, 0x0000a73cca5c0781, 0x0008324a49b445ef, 0x00004a8fae9fe2c2,
  0x0000a736467d549f, 0x0000a7364689e837, 0x000769039e6387fe, 0x00003f70325c08ea,
  0x0000a6d98c903f30, 0x0000a6d98c9cd2c8, 0x0006afd575f41d08, 0x000035a30e3efca9,
  0x0000a62c4c5c8d95, 0x0000a62c4c69212d, 0x0006064a6c3ed18d, 0x00002d10d078fc93,
  0x0000a53479b09be7, 0x0000a53479bd2f7f, 0x00056bc2ca7b2c29, 0x000025a0537ea40f,
  0x0000a3f82da39ff5, 0x0000a3f82db0338d, 0x0004df7e88284b6d, 0x00001f37933ea724,
  0x0000a27d87c112b7, 0x0000a27d87cda64f, 0x000460a6801ec6f2, 0x000019bc67bdba4e,
  0x0000a0ca916278f7, 0x0000a0ca916f0c8f, 0x0003ee54ae3f0681, 0x00001515227a2999,
  0x00009ee5257e857b, 0x00009ee5258b1913, 0x0003879b5c83239f, 0x000011290dbe6a5f,
  0x00009cd2dea92610, 0x00009cd2deb5b9a8, 0x00032b8b360c11fb, 0x00000de0ce860c42,
  0x00009a990c169314, 0x00009a990c2326ac, 0x0002d93843c1c761, 0x00000b26aac3555e,
  0x0000983cad616f5d, 0x0000983cad6e02f5, 0x00028fbde03aa576, 0x000008e6b6acbe14,
  0x000095c273d3e891, 0x000095c273e07c29, 0x00024e41b7f3b093, 0x0000070eec44fa1c,
  0x0000932ec73914a0, 0x0000932ec745a838, 0x000213f5efafc4bc, 0x0000058f3096b851,
  0x00009085cbea6c1a, 0x00009085cbf6ffb2, 0x0001e01a8d6d0efb, 0x000004594a29a50d,
  0x00008dcb67f3d72b, 0x00008dcb68006ac3, 0x0001b1fe41266cab, 0x00000360cc148e95,
  0x00008b0345bd63e4, 0x00008b0345c9f77c, 0x000188fea9edafe0, 0x0000029af8cceca6,
  0x00008830d38a6c50, 0x00008830d396ffe8, 0x000164883233ee3a, 0x000001fe9f79d6a0,
  0x000085574016b91f, 0x0000855740234cb7, 0x000144159ba4e0ec, 0x00000183f629add2,
  0x00008279757117a4, 0x00008279757dab3c, 0x0001272f501d1aa2, 0x0000012472dec897,
  0x00007f9a13b72cca, 0x00007f9a13c3c062, 0x00010d6a8a364cc6, 0x000000daa4fed140,
  0x00007cbb6d6d8b15, 0x00007cbb6d7a1ead, 0x0000f66864d96721, 0x000000a2104f20d6,
  0x000079df86dad449, 0x000079df86e767e1, 0x0000e1d4de5fb5a0, 0x000000770a51523e,
  0x0000770819279c15, 0x0000770819342fad, 0x0000cf65d9228faf, 0x000000569a8869e7,
  0x000074369938e302, 0x000074369945769a, 0x0000beda20fb5b4b, 0x0000003e5df0dea9,
  0x0000716c41763c3b, 0x0000716c4182cfd3, 0x0000aff87b2a6fce, 0x0000002c6dc457ea]

/-- The node `a = 992` passes its test. -/
theorem periodNodeOk_node992 : periodNodeOk periodBounds31 992 = true := by
  cega

/-- The node `a = 993` passes its test. -/
theorem periodNodeOk_node993 : periodNodeOk periodBounds31 993 = true := by
  cega

/-- The node `a = 994` passes its test. -/
theorem periodNodeOk_node994 : periodNodeOk periodBounds31 994 = true := by
  cega

/-- The node `a = 995` passes its test. -/
theorem periodNodeOk_node995 : periodNodeOk periodBounds31 995 = true := by
  cega

/-- The node `a = 996` passes its test. -/
theorem periodNodeOk_node996 : periodNodeOk periodBounds31 996 = true := by
  cega

/-- The node `a = 997` passes its test. -/
theorem periodNodeOk_node997 : periodNodeOk periodBounds31 997 = true := by
  cega

/-- The node `a = 998` passes its test. -/
theorem periodNodeOk_node998 : periodNodeOk periodBounds31 998 = true := by
  cega

/-- The node `a = 999` passes its test. -/
theorem periodNodeOk_node999 : periodNodeOk periodBounds31 999 = true := by
  cega

/-- The node `a = 1000` passes its test. -/
theorem periodNodeOk_node1000 : periodNodeOk periodBounds31 1000 = true := by
  cega

/-- The node `a = 1001` passes its test. -/
theorem periodNodeOk_node1001 : periodNodeOk periodBounds31 1001 = true := by
  cega

/-- The node `a = 1002` passes its test. -/
theorem periodNodeOk_node1002 : periodNodeOk periodBounds31 1002 = true := by
  cega

/-- The node `a = 1003` passes its test. -/
theorem periodNodeOk_node1003 : periodNodeOk periodBounds31 1003 = true := by
  cega

/-- The node `a = 1004` passes its test. -/
theorem periodNodeOk_node1004 : periodNodeOk periodBounds31 1004 = true := by
  cega

/-- The node `a = 1005` passes its test. -/
theorem periodNodeOk_node1005 : periodNodeOk periodBounds31 1005 = true := by
  cega

/-- The node `a = 1006` passes its test. -/
theorem periodNodeOk_node1006 : periodNodeOk periodBounds31 1006 = true := by
  cega

/-- The node `a = 1007` passes its test. -/
theorem periodNodeOk_node1007 : periodNodeOk periodBounds31 1007 = true := by
  cega

/-- The node `a = 1008` passes its test. -/
theorem periodNodeOk_node1008 : periodNodeOk periodBounds31 1008 = true := by
  cega

/-- The node `a = 1009` passes its test. -/
theorem periodNodeOk_node1009 : periodNodeOk periodBounds31 1009 = true := by
  cega

/-- The node `a = 1010` passes its test. -/
theorem periodNodeOk_node1010 : periodNodeOk periodBounds31 1010 = true := by
  cega

/-- The node `a = 1011` passes its test. -/
theorem periodNodeOk_node1011 : periodNodeOk periodBounds31 1011 = true := by
  cega

/-- The node `a = 1012` passes its test. -/
theorem periodNodeOk_node1012 : periodNodeOk periodBounds31 1012 = true := by
  cega

/-- The node `a = 1013` passes its test. -/
theorem periodNodeOk_node1013 : periodNodeOk periodBounds31 1013 = true := by
  cega

/-- The node `a = 1014` passes its test. -/
theorem periodNodeOk_node1014 : periodNodeOk periodBounds31 1014 = true := by
  cega

/-- The node `a = 1015` passes its test. -/
theorem periodNodeOk_node1015 : periodNodeOk periodBounds31 1015 = true := by
  cega

/-- The node `a = 1016` passes its test. -/
theorem periodNodeOk_node1016 : periodNodeOk periodBounds31 1016 = true := by
  cega

/-- The node `a = 1017` passes its test. -/
theorem periodNodeOk_node1017 : periodNodeOk periodBounds31 1017 = true := by
  cega

/-- The node `a = 1018` passes its test. -/
theorem periodNodeOk_node1018 : periodNodeOk periodBounds31 1018 = true := by
  cega

/-- The node `a = 1019` passes its test. -/
theorem periodNodeOk_node1019 : periodNodeOk periodBounds31 1019 = true := by
  cega

/-- The node `a = 1020` passes its test. -/
theorem periodNodeOk_node1020 : periodNodeOk periodBounds31 1020 = true := by
  cega

/-- The node `a = 1021` passes its test. -/
theorem periodNodeOk_node1021 : periodNodeOk periodBounds31 1021 = true := by
  cega

/-- The node `a = 1022` passes its test. -/
theorem periodNodeOk_node1022 : periodNodeOk periodBounds31 1022 = true := by
  cega

/-- The node `a = 1023` passes its test. -/
theorem periodNodeOk_node1023 : periodNodeOk periodBounds31 1023 = true := by
  cega

/-- The nodes `992 ≤ a ≤ 1023` pass their tests. -/
theorem periodNodeOk_block31 (a : ℕ) (h₁ : 992 ≤ a) (h₂ : a < 1024) :
    periodNodeOk periodBounds31 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node992, periodNodeOk_node993, periodNodeOk_node994, periodNodeOk_node995,
    periodNodeOk_node996, periodNodeOk_node997, periodNodeOk_node998, periodNodeOk_node999,
    periodNodeOk_node1000, periodNodeOk_node1001, periodNodeOk_node1002, periodNodeOk_node1003,
    periodNodeOk_node1004, periodNodeOk_node1005, periodNodeOk_node1006, periodNodeOk_node1007,
    periodNodeOk_node1008, periodNodeOk_node1009, periodNodeOk_node1010, periodNodeOk_node1011,
    periodNodeOk_node1012, periodNodeOk_node1013, periodNodeOk_node1014, periodNodeOk_node1015,
    periodNodeOk_node1016, periodNodeOk_node1017, periodNodeOk_node1018, periodNodeOk_node1019,
    periodNodeOk_node1020, periodNodeOk_node1021, periodNodeOk_node1022, periodNodeOk_node1023]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
