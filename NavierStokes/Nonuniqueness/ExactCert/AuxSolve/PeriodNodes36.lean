/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes24
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1152 to 1183 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1152 ≤ a ≤ 1183`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `24` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds36`: the stored words of the 32 nodes.
* `periodNodeOk_node1152` to `periodNodeOk_node1183`: one node each.
* `periodNodeOk_block36`: the 32 nodes together.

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

/-- The stored words of the nodes `1152` to `1183`: four words of 64 bits a node, a node a line. -/
def periodBounds36 : List ℕ := [
  0x000001e3f86316f6, 0x000001e3f86faa8e, 0x000000a8f57d11c8, 0x0000000000ec1c87,
  0x000001cdb7b3fe49, 0x000001cdb7c091e1, 0x000000a3e58c54f8, 0x0000000000e4ec9d,
  0x000001b835ed38b4, 0x000001b835f9cc4c, 0x0000009f004c81f5, 0x0000000000de1025,
  0x000001a36d80540f, 0x000001a36d8ce7a7, 0x0000009a4434698a, 0x0000000000d782c9,
  0x0000018f58ba5029, 0x0000018f58c6e3c1, 0x00000095afca6b3e, 0x0000000000d1401d,
  0x0000017bf2121215, 0x0000017bf21ea5ad, 0x0000009141a3961f, 0x0000000000cb43d1,
  0x0000016934724f24, 0x00000169347ee2bc, 0x0000008cf862dc25, 0x0000000000c589d5,
  0x000001571b6ec606, 0x000001571b7b599e, 0x00000088d2b86095, 0x0000000000c00e7e,
  0x00000145a358615b, 0x00000145a364f4f4, 0x00000084cf60e54d, 0x0000000000bacea1,
  0x00000134c92b9535, 0x00000134c93828cd, 0x00000080ed2555ba, 0x0000000000b5c792,
  0x000001248a5e4313, 0x000001248a6ad6ab, 0x0000007d2ada693c, 0x0000000000b0f718,
  0x00000114e49b2e85, 0x00000114e4a7c21d, 0x000000798760534e, 0x0000000000ac5b48,
  0x00000105d57d14d7, 0x00000105d589a86f, 0x0000007601a2766f, 0x0000000000a7f266,
  0x000000f75a5974cd, 0x000000f75a660865, 0x0000007298970fc8, 0x0000000000a3bab5,
  0x000000e97024902e, 0x000000e9703123c6, 0x0000006f4b3ed48a, 0x00000000009fb25d,
  0x000000dc13708566, 0x000000dc137d18fe, 0x0000006c18a47e7d, 0x00000000009bd753,
  0x000000cf40837913, 0x000000cf40900cab, 0x00000068ffdc4a0c, 0x000000000098275c,
  0x000000c2f37d9f74, 0x000000c2f38a330c, 0x0000006600036c1e, 0x000000000094a01b,
  0x000000b72886afad, 0x000000b728934345, 0x00000063183f88ca, 0x0000000000913f28,
  0x000000abdbf9adc1, 0x000000abdc064159, 0x0000006047be346a, 0x00000000008e0235,
  0x000000a10a85dd77, 0x000000a10a92710f, 0x0000005d8db486e9, 0x00000000008ae72b,
  0x00000096b13d26c0, 0x00000096b149ba58, 0x0000005ae95ec5e0, 0x000000000087ec3e,
  0x0000008ccd8c4154, 0x0000008ccd98d4ec, 0x000000585a0025e2, 0x0000000000850ff8,
  0x000000835d1f2992, 0x000000835d2bbd2a, 0x00000055dee29efa, 0x0000000000825135,
  0x0000007a5dba630d, 0x0000007a5dc6f6a5, 0x000000537756cd31, 0x00000000007faf0c,
  0x00000071cd1490b0, 0x00000071cd212448, 0x0000005122b3d41d, 0x00000000007d28bb,
  0x00000069a8ba75df, 0x00000069a8c70977, 0x0000004ee0573cd2, 0x00000000007abd83,
  0x00000061ee027f4a, 0x00000061ee0f12e2, 0x0000004cafa4c788, 0x0000000000786c92,
  0x0000005a9a0f3f76, 0x0000005a9a1bd30e, 0x0000004a90062dd2, 0x00000000007634ee,
  0x00000053a9dc8735, 0x00000053a9e91acd, 0x0000004880ead63e, 0x0000000000741572,
  0x0000004d1a51dad9, 0x0000004d1a5e6e71, 0x0000004681c77dec, 0x0000000000720cd4,
  0x00000046e855f14f, 0x00000046e86284e7, 0x000000449215df3b, 0x00000000007019b2]

/-- The node `a = 1152` passes its test. -/
theorem periodNodeOk_node1152 : periodNodeOk periodBounds36 1152 = true := by
  cega

/-- The node `a = 1153` passes its test. -/
theorem periodNodeOk_node1153 : periodNodeOk periodBounds36 1153 = true := by
  cega

/-- The node `a = 1154` passes its test. -/
theorem periodNodeOk_node1154 : periodNodeOk periodBounds36 1154 = true := by
  cega

/-- The node `a = 1155` passes its test. -/
theorem periodNodeOk_node1155 : periodNodeOk periodBounds36 1155 = true := by
  cega

/-- The node `a = 1156` passes its test. -/
theorem periodNodeOk_node1156 : periodNodeOk periodBounds36 1156 = true := by
  cega

/-- The node `a = 1157` passes its test. -/
theorem periodNodeOk_node1157 : periodNodeOk periodBounds36 1157 = true := by
  cega

/-- The node `a = 1158` passes its test. -/
theorem periodNodeOk_node1158 : periodNodeOk periodBounds36 1158 = true := by
  cega

/-- The node `a = 1159` passes its test. -/
theorem periodNodeOk_node1159 : periodNodeOk periodBounds36 1159 = true := by
  cega

/-- The node `a = 1160` passes its test. -/
theorem periodNodeOk_node1160 : periodNodeOk periodBounds36 1160 = true := by
  cega

/-- The node `a = 1161` passes its test. -/
theorem periodNodeOk_node1161 : periodNodeOk periodBounds36 1161 = true := by
  cega

/-- The node `a = 1162` passes its test. -/
theorem periodNodeOk_node1162 : periodNodeOk periodBounds36 1162 = true := by
  cega

/-- The node `a = 1163` passes its test. -/
theorem periodNodeOk_node1163 : periodNodeOk periodBounds36 1163 = true := by
  cega

/-- The node `a = 1164` passes its test. -/
theorem periodNodeOk_node1164 : periodNodeOk periodBounds36 1164 = true := by
  cega

/-- The node `a = 1165` passes its test. -/
theorem periodNodeOk_node1165 : periodNodeOk periodBounds36 1165 = true := by
  cega

/-- The node `a = 1166` passes its test. -/
theorem periodNodeOk_node1166 : periodNodeOk periodBounds36 1166 = true := by
  cega

/-- The node `a = 1167` passes its test. -/
theorem periodNodeOk_node1167 : periodNodeOk periodBounds36 1167 = true := by
  cega

/-- The node `a = 1168` passes its test. -/
theorem periodNodeOk_node1168 : periodNodeOk periodBounds36 1168 = true := by
  cega

/-- The node `a = 1169` passes its test. -/
theorem periodNodeOk_node1169 : periodNodeOk periodBounds36 1169 = true := by
  cega

/-- The node `a = 1170` passes its test. -/
theorem periodNodeOk_node1170 : periodNodeOk periodBounds36 1170 = true := by
  cega

/-- The node `a = 1171` passes its test. -/
theorem periodNodeOk_node1171 : periodNodeOk periodBounds36 1171 = true := by
  cega

/-- The node `a = 1172` passes its test. -/
theorem periodNodeOk_node1172 : periodNodeOk periodBounds36 1172 = true := by
  cega

/-- The node `a = 1173` passes its test. -/
theorem periodNodeOk_node1173 : periodNodeOk periodBounds36 1173 = true := by
  cega

/-- The node `a = 1174` passes its test. -/
theorem periodNodeOk_node1174 : periodNodeOk periodBounds36 1174 = true := by
  cega

/-- The node `a = 1175` passes its test. -/
theorem periodNodeOk_node1175 : periodNodeOk periodBounds36 1175 = true := by
  cega

/-- The node `a = 1176` passes its test. -/
theorem periodNodeOk_node1176 : periodNodeOk periodBounds36 1176 = true := by
  cega

/-- The node `a = 1177` passes its test. -/
theorem periodNodeOk_node1177 : periodNodeOk periodBounds36 1177 = true := by
  cega

/-- The node `a = 1178` passes its test. -/
theorem periodNodeOk_node1178 : periodNodeOk periodBounds36 1178 = true := by
  cega

/-- The node `a = 1179` passes its test. -/
theorem periodNodeOk_node1179 : periodNodeOk periodBounds36 1179 = true := by
  cega

/-- The node `a = 1180` passes its test. -/
theorem periodNodeOk_node1180 : periodNodeOk periodBounds36 1180 = true := by
  cega

/-- The node `a = 1181` passes its test. -/
theorem periodNodeOk_node1181 : periodNodeOk periodBounds36 1181 = true := by
  cega

/-- The node `a = 1182` passes its test. -/
theorem periodNodeOk_node1182 : periodNodeOk periodBounds36 1182 = true := by
  cega

/-- The node `a = 1183` passes its test. -/
theorem periodNodeOk_node1183 : periodNodeOk periodBounds36 1183 = true := by
  cega

/-- The nodes `1152 ≤ a ≤ 1183` pass their tests. -/
theorem periodNodeOk_block36 (a : ℕ) (h₁ : 1152 ≤ a) (h₂ : a < 1184) :
    periodNodeOk periodBounds36 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1152, periodNodeOk_node1153, periodNodeOk_node1154, periodNodeOk_node1155,
    periodNodeOk_node1156, periodNodeOk_node1157, periodNodeOk_node1158, periodNodeOk_node1159,
    periodNodeOk_node1160, periodNodeOk_node1161, periodNodeOk_node1162, periodNodeOk_node1163,
    periodNodeOk_node1164, periodNodeOk_node1165, periodNodeOk_node1166, periodNodeOk_node1167,
    periodNodeOk_node1168, periodNodeOk_node1169, periodNodeOk_node1170, periodNodeOk_node1171,
    periodNodeOk_node1172, periodNodeOk_node1173, periodNodeOk_node1174, periodNodeOk_node1175,
    periodNodeOk_node1176, periodNodeOk_node1177, periodNodeOk_node1178, periodNodeOk_node1179,
    periodNodeOk_node1180, periodNodeOk_node1181, periodNodeOk_node1182, periodNodeOk_node1183]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
