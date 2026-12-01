/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes25
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1184 to 1215 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1184 ≤ a ≤ 1215`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `25` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds37`: the stored words of the 32 nodes.
* `periodNodeOk_node1184` to `periodNodeOk_node1215`: one node each.
* `periodNodeOk_block37`: the 32 nodes together.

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

/-- The stored words of the nodes `1184` to `1215`: four words of 64 bits a node, a node a line. -/
def periodBounds37 : List ℕ := [
  0x0000004110dfed56, 0x0000004110ec80ee, 0x00000042b1545d99, 0x00000000006e3ab0,
  0x0000003b91034594, 0x0000003b910fd92c, 0x00000040df05bdb5, 0x00000000006c6e8a,
  0x0000003665f37c4b, 0x0000003666000fe3, 0x0000003f1ab0eee0, 0x00000000006ab42c,
  0x000000318cfe2335, 0x000000318d0ab6cd, 0x0000003d63e0e70d, 0x0000000000690ab9,
  0x0000002d037ca100, 0x0000002d03893498, 0x0000003bba248f2c, 0x0000000000677191,
  0x00000028c6c2943f, 0x00000028c6cf27d7, 0x0000003a1d0eba89, 0x000000000065e841,
  0x00000024d40f6894, 0x00000024d41bfc2c, 0x000000388c3621fd, 0x0000000000646e78,
  0x00000021288858a1, 0x000000212894ec39, 0x0000003707355b6d, 0x00000000006303ed,
  0x0000001dc13c3105, 0x0000001dc148c49d, 0x000000358daac76d, 0x000000000061a84a,
  0x0000001a9b2df13d, 0x0000001a9b3a84d5, 0x000000341f387187, 0x0000000000605b22,
  0x00000017b3613f25, 0x00000017b36dd2bd, 0x00000032bb83e2ee, 0x00000000005f1be1,
  0x0000001506e4662d, 0x0000001506f0f9c5, 0x000000316235eaa3, 0x00000000005de9d1,
  0x0000001292d62b1b, 0x0000001292e2beb3, 0x0000003012fa6090, 0x00000000005cc427,
  0x0000001054680311, 0x00000010547496a9, 0x0000002ecd7fea65, 0x00000000005baa0c,
  0x0000000e48dddc0e, 0x0000000e48ea6fa6, 0x0000002d9177c8ab, 0x00000000005a9ab5,
  0x0000000c6d8bea96, 0x0000000c6d987e2e, 0x0000002c5e95b0e3, 0x0000000000599572,
  0x0000000abfd24fc9, 0x0000000abfdee361, 0x0000002b348fb6c2, 0x00000000005899b7,
  0x000000093d170c9a, 0x000000093d23a032, 0x0000002a131e438b, 0x000000000057a724,
  0x00000007e2c05667, 0x00000007e2cce9ff, 0x00000028f9fc17b6, 0x000000000056bd7c,
  0x00000006ae327d27, 0x00000006ae3f10bf, 0x00000027e8e6511c, 0x000000000055dc9f,
  0x000000059cd3bea0, 0x000000059ce05238, 0x00000026df9c6f43, 0x0000000000550479,
  0x00000004ac159c4c, 0x00000004ac222fe4, 0x00000025dde0503d, 0x00000000005434f0,
  0x00000003d9803070, 0x00000003d98cc408, 0x00000024e3762247, 0x0000000000536dda,
  0x0000000322baa5a8, 0x0000000322c73940, 0x00000023f024494a, 0x000000000052aef2,
  0x00000002858d4ce4, 0x000000028599e07c, 0x0000002303b33a05, 0x000000000051f7d8,
  0x00000001ffdceda7, 0x00000001ffe9813f, 0x000000221ded4f0a, 0x0000000000514814,
  0x000000018fa1c730, 0x000000018fae5ac8, 0x000000213e9e9d41, 0x0000000000509f21,
  0x0000000132ddb452, 0x0000000132ea47ea, 0x000000206594cd96, 0x00000000004ffc7c,
  0x00000000e793fad4, 0x00000000e7a08e6d, 0x0000001f929f006f, 0x00000000004f5fae,
  0x00000000abc3e137, 0x00000000abd074cf, 0x0000001ec58dbd7f, 0x00000000004ec85a,
  0x000000007d669f75, 0x000000007d73330d, 0x0000001dfe32efbf, 0x00000000004e363f,
  0x000000005a71d26f, 0x000000005a7e6607, 0x0000001d3c61eb0b, 0x00000000004da93b]

/-- The node `a = 1184` passes its test. -/
theorem periodNodeOk_node1184 : periodNodeOk periodBounds37 1184 = true := by
  cega

/-- The node `a = 1185` passes its test. -/
theorem periodNodeOk_node1185 : periodNodeOk periodBounds37 1185 = true := by
  cega

/-- The node `a = 1186` passes its test. -/
theorem periodNodeOk_node1186 : periodNodeOk periodBounds37 1186 = true := by
  cega

/-- The node `a = 1187` passes its test. -/
theorem periodNodeOk_node1187 : periodNodeOk periodBounds37 1187 = true := by
  cega

/-- The node `a = 1188` passes its test. -/
theorem periodNodeOk_node1188 : periodNodeOk periodBounds37 1188 = true := by
  cega

/-- The node `a = 1189` passes its test. -/
theorem periodNodeOk_node1189 : periodNodeOk periodBounds37 1189 = true := by
  cega

/-- The node `a = 1190` passes its test. -/
theorem periodNodeOk_node1190 : periodNodeOk periodBounds37 1190 = true := by
  cega

/-- The node `a = 1191` passes its test. -/
theorem periodNodeOk_node1191 : periodNodeOk periodBounds37 1191 = true := by
  cega

/-- The node `a = 1192` passes its test. -/
theorem periodNodeOk_node1192 : periodNodeOk periodBounds37 1192 = true := by
  cega

/-- The node `a = 1193` passes its test. -/
theorem periodNodeOk_node1193 : periodNodeOk periodBounds37 1193 = true := by
  cega

/-- The node `a = 1194` passes its test. -/
theorem periodNodeOk_node1194 : periodNodeOk periodBounds37 1194 = true := by
  cega

/-- The node `a = 1195` passes its test. -/
theorem periodNodeOk_node1195 : periodNodeOk periodBounds37 1195 = true := by
  cega

/-- The node `a = 1196` passes its test. -/
theorem periodNodeOk_node1196 : periodNodeOk periodBounds37 1196 = true := by
  cega

/-- The node `a = 1197` passes its test. -/
theorem periodNodeOk_node1197 : periodNodeOk periodBounds37 1197 = true := by
  cega

/-- The node `a = 1198` passes its test. -/
theorem periodNodeOk_node1198 : periodNodeOk periodBounds37 1198 = true := by
  cega

/-- The node `a = 1199` passes its test. -/
theorem periodNodeOk_node1199 : periodNodeOk periodBounds37 1199 = true := by
  cega

/-- The node `a = 1200` passes its test. -/
theorem periodNodeOk_node1200 : periodNodeOk periodBounds37 1200 = true := by
  cega

/-- The node `a = 1201` passes its test. -/
theorem periodNodeOk_node1201 : periodNodeOk periodBounds37 1201 = true := by
  cega

/-- The node `a = 1202` passes its test. -/
theorem periodNodeOk_node1202 : periodNodeOk periodBounds37 1202 = true := by
  cega

/-- The node `a = 1203` passes its test. -/
theorem periodNodeOk_node1203 : periodNodeOk periodBounds37 1203 = true := by
  cega

/-- The node `a = 1204` passes its test. -/
theorem periodNodeOk_node1204 : periodNodeOk periodBounds37 1204 = true := by
  cega

/-- The node `a = 1205` passes its test. -/
theorem periodNodeOk_node1205 : periodNodeOk periodBounds37 1205 = true := by
  cega

/-- The node `a = 1206` passes its test. -/
theorem periodNodeOk_node1206 : periodNodeOk periodBounds37 1206 = true := by
  cega

/-- The node `a = 1207` passes its test. -/
theorem periodNodeOk_node1207 : periodNodeOk periodBounds37 1207 = true := by
  cega

/-- The node `a = 1208` passes its test. -/
theorem periodNodeOk_node1208 : periodNodeOk periodBounds37 1208 = true := by
  cega

/-- The node `a = 1209` passes its test. -/
theorem periodNodeOk_node1209 : periodNodeOk periodBounds37 1209 = true := by
  cega

/-- The node `a = 1210` passes its test. -/
theorem periodNodeOk_node1210 : periodNodeOk periodBounds37 1210 = true := by
  cega

/-- The node `a = 1211` passes its test. -/
theorem periodNodeOk_node1211 : periodNodeOk periodBounds37 1211 = true := by
  cega

/-- The node `a = 1212` passes its test. -/
theorem periodNodeOk_node1212 : periodNodeOk periodBounds37 1212 = true := by
  cega

/-- The node `a = 1213` passes its test. -/
theorem periodNodeOk_node1213 : periodNodeOk periodBounds37 1213 = true := by
  cega

/-- The node `a = 1214` passes its test. -/
theorem periodNodeOk_node1214 : periodNodeOk periodBounds37 1214 = true := by
  cega

/-- The node `a = 1215` passes its test. -/
theorem periodNodeOk_node1215 : periodNodeOk periodBounds37 1215 = true := by
  cega

/-- The nodes `1184 ≤ a ≤ 1215` pass their tests. -/
theorem periodNodeOk_block37 (a : ℕ) (h₁ : 1184 ≤ a) (h₂ : a < 1216) :
    periodNodeOk periodBounds37 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1184, periodNodeOk_node1185, periodNodeOk_node1186, periodNodeOk_node1187,
    periodNodeOk_node1188, periodNodeOk_node1189, periodNodeOk_node1190, periodNodeOk_node1191,
    periodNodeOk_node1192, periodNodeOk_node1193, periodNodeOk_node1194, periodNodeOk_node1195,
    periodNodeOk_node1196, periodNodeOk_node1197, periodNodeOk_node1198, periodNodeOk_node1199,
    periodNodeOk_node1200, periodNodeOk_node1201, periodNodeOk_node1202, periodNodeOk_node1203,
    periodNodeOk_node1204, periodNodeOk_node1205, periodNodeOk_node1206, periodNodeOk_node1207,
    periodNodeOk_node1208, periodNodeOk_node1209, periodNodeOk_node1210, periodNodeOk_node1211,
    periodNodeOk_node1212, periodNodeOk_node1213, periodNodeOk_node1214, periodNodeOk_node1215]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
