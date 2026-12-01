/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes181
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6176 to 6207 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6176 ≤ a ≤ 6207`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `181` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds193`: the stored words of the 32 nodes.
* `periodNodeOk_node6176` to `periodNodeOk_node6207`: one node each.
* `periodNodeOk_block193`: the 32 nodes together.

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

/-- The stored words of the nodes `6176` to `6207`: four words of 64 bits a node, a node a line. -/
def periodBounds193 : List ℕ := [
  0x000000004e4094f0, 0x000000004e4d2888, 0x0000000000427289, 0x00000000003ee1f4,
  0x00000000515f0d80, 0x00000000516ba118, 0x00000000004297ea, 0x00000000003ee1f4,
  0x00000000549a315d, 0x0000000054a6c4f5, 0x000000000042be27, 0x00000000003ee1f4,
  0x0000000057f5c887, 0x0000000058025c1f, 0x000000000042e552, 0x00000000003ee1f4,
  0x000000005b74e171, 0x000000005b817509, 0x0000000000430d92, 0x00000000003ee1f4,
  0x000000005f194a3c, 0x000000005f25ddd4, 0x000000000043371e, 0x00000000003ee1f4,
  0x0000000062e348ca, 0x0000000062efdc62, 0x0000000000436232, 0x00000000003ee1f4,
  0x0000000066d1a35e, 0x0000000066de36f6, 0x0000000000438f04, 0x00000000003ee1f4,
  0x000000006ae1fcb6, 0x000000006aee904e, 0x000000000043bdbc, 0x00000000003ee1f4,
  0x000000006f1175f2, 0x000000006f1e098b, 0x000000000043ee6b, 0x00000000003ee1f4,
  0x00000000735d7857, 0x00000000736a0bef, 0x0000000000442107, 0x00000000003ee1f4,
  0x0000000077c47cf2, 0x0000000077d1108a, 0x0000000000445572, 0x00000000003ee1f4,
  0x000000007c46a47c, 0x000000007c533814, 0x0000000000448b82, 0x00000000003ee1f4,
  0x0000000080e5f982, 0x0000000080f28d1a, 0x000000000044c307, 0x00000000003ee1f4,
  0x0000000085a6494b, 0x0000000085b2dce3, 0x000000000044fbdc, 0x00000000003ee1f4,
  0x000000008a8c9804, 0x000000008a992b9c, 0x00000000004535f4, 0x00000000003ee1f4,
  0x000000008f9e4c21, 0x000000008faadfb9, 0x000000000045715c, 0x00000000003ee1f4,
  0x0000000094e03d41, 0x0000000094ecd0d9, 0x000000000045ae3f, 0x00000000003ee1f4,
  0x000000009a55d92b, 0x000000009a626cc3, 0x000000000045ecde, 0x00000000003ee1f4,
  0x00000000a0008d92, 0x00000000a00d212a, 0x0000000000462d87, 0x00000000003ee1f4,
  0x00000000a5df98f5, 0x00000000a5ec2c8e, 0x0000000000467081, 0x00000000003ee1f4,
  0x00000000abf0522c, 0x00000000abfce5c4, 0x000000000046b608, 0x00000000003ee1f4,
  0x00000000b22edef5, 0x00000000b23b728d, 0x000000000046fe38, 0x00000000003ee1f4,
  0x00000000b89739bc, 0x00000000b8a3cd54, 0x0000000000474911, 0x00000000003ee1f4,
  0x00000000bf2651e6, 0x00000000bf32e57e, 0x0000000000479674, 0x00000000003ee1f4,
  0x00000000c5db0758, 0x00000000c5e79af0, 0x000000000047e62d, 0x00000000003ee1f4,
  0x00000000ccb6c57d, 0x00000000ccc35915, 0x0000000000483801, 0x00000000003ee1f4,
  0x00000000d3bd9583, 0x00000000d3ca291b, 0x0000000000488bbc, 0x00000000003ee1f4,
  0x00000000daf59de8, 0x00000000db023180, 0x000000000048e143, 0x00000000003ee1f4,
  0x00000000e2662701, 0x00000000e272ba99, 0x000000000049389c, 0x00000000003ee1f4,
  0x00000000ea1657d3, 0x00000000ea22eb6b, 0x00000000004991f4, 0x00000000003ee1f4,
  0x00000000f20beeb0, 0x00000000f2188248, 0x000000000049ed95, 0x00000000003ee1f4]

/-- The node `a = 6176` passes its test. -/
theorem periodNodeOk_node6176 : periodNodeOk periodBounds193 6176 = true := by
  cega

/-- The node `a = 6177` passes its test. -/
theorem periodNodeOk_node6177 : periodNodeOk periodBounds193 6177 = true := by
  cega

/-- The node `a = 6178` passes its test. -/
theorem periodNodeOk_node6178 : periodNodeOk periodBounds193 6178 = true := by
  cega

/-- The node `a = 6179` passes its test. -/
theorem periodNodeOk_node6179 : periodNodeOk periodBounds193 6179 = true := by
  cega

/-- The node `a = 6180` passes its test. -/
theorem periodNodeOk_node6180 : periodNodeOk periodBounds193 6180 = true := by
  cega

/-- The node `a = 6181` passes its test. -/
theorem periodNodeOk_node6181 : periodNodeOk periodBounds193 6181 = true := by
  cega

/-- The node `a = 6182` passes its test. -/
theorem periodNodeOk_node6182 : periodNodeOk periodBounds193 6182 = true := by
  cega

/-- The node `a = 6183` passes its test. -/
theorem periodNodeOk_node6183 : periodNodeOk periodBounds193 6183 = true := by
  cega

/-- The node `a = 6184` passes its test. -/
theorem periodNodeOk_node6184 : periodNodeOk periodBounds193 6184 = true := by
  cega

/-- The node `a = 6185` passes its test. -/
theorem periodNodeOk_node6185 : periodNodeOk periodBounds193 6185 = true := by
  cega

/-- The node `a = 6186` passes its test. -/
theorem periodNodeOk_node6186 : periodNodeOk periodBounds193 6186 = true := by
  cega

/-- The node `a = 6187` passes its test. -/
theorem periodNodeOk_node6187 : periodNodeOk periodBounds193 6187 = true := by
  cega

/-- The node `a = 6188` passes its test. -/
theorem periodNodeOk_node6188 : periodNodeOk periodBounds193 6188 = true := by
  cega

/-- The node `a = 6189` passes its test. -/
theorem periodNodeOk_node6189 : periodNodeOk periodBounds193 6189 = true := by
  cega

/-- The node `a = 6190` passes its test. -/
theorem periodNodeOk_node6190 : periodNodeOk periodBounds193 6190 = true := by
  cega

/-- The node `a = 6191` passes its test. -/
theorem periodNodeOk_node6191 : periodNodeOk periodBounds193 6191 = true := by
  cega

/-- The node `a = 6192` passes its test. -/
theorem periodNodeOk_node6192 : periodNodeOk periodBounds193 6192 = true := by
  cega

/-- The node `a = 6193` passes its test. -/
theorem periodNodeOk_node6193 : periodNodeOk periodBounds193 6193 = true := by
  cega

/-- The node `a = 6194` passes its test. -/
theorem periodNodeOk_node6194 : periodNodeOk periodBounds193 6194 = true := by
  cega

/-- The node `a = 6195` passes its test. -/
theorem periodNodeOk_node6195 : periodNodeOk periodBounds193 6195 = true := by
  cega

/-- The node `a = 6196` passes its test. -/
theorem periodNodeOk_node6196 : periodNodeOk periodBounds193 6196 = true := by
  cega

/-- The node `a = 6197` passes its test. -/
theorem periodNodeOk_node6197 : periodNodeOk periodBounds193 6197 = true := by
  cega

/-- The node `a = 6198` passes its test. -/
theorem periodNodeOk_node6198 : periodNodeOk periodBounds193 6198 = true := by
  cega

/-- The node `a = 6199` passes its test. -/
theorem periodNodeOk_node6199 : periodNodeOk periodBounds193 6199 = true := by
  cega

/-- The node `a = 6200` passes its test. -/
theorem periodNodeOk_node6200 : periodNodeOk periodBounds193 6200 = true := by
  cega

/-- The node `a = 6201` passes its test. -/
theorem periodNodeOk_node6201 : periodNodeOk periodBounds193 6201 = true := by
  cega

/-- The node `a = 6202` passes its test. -/
theorem periodNodeOk_node6202 : periodNodeOk periodBounds193 6202 = true := by
  cega

/-- The node `a = 6203` passes its test. -/
theorem periodNodeOk_node6203 : periodNodeOk periodBounds193 6203 = true := by
  cega

/-- The node `a = 6204` passes its test. -/
theorem periodNodeOk_node6204 : periodNodeOk periodBounds193 6204 = true := by
  cega

/-- The node `a = 6205` passes its test. -/
theorem periodNodeOk_node6205 : periodNodeOk periodBounds193 6205 = true := by
  cega

/-- The node `a = 6206` passes its test. -/
theorem periodNodeOk_node6206 : periodNodeOk periodBounds193 6206 = true := by
  cega

/-- The node `a = 6207` passes its test. -/
theorem periodNodeOk_node6207 : periodNodeOk periodBounds193 6207 = true := by
  cega

/-- The nodes `6176 ≤ a ≤ 6207` pass their tests. -/
theorem periodNodeOk_block193 (a : ℕ) (h₁ : 6176 ≤ a) (h₂ : a < 6208) :
    periodNodeOk periodBounds193 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6176, periodNodeOk_node6177, periodNodeOk_node6178, periodNodeOk_node6179,
    periodNodeOk_node6180, periodNodeOk_node6181, periodNodeOk_node6182, periodNodeOk_node6183,
    periodNodeOk_node6184, periodNodeOk_node6185, periodNodeOk_node6186, periodNodeOk_node6187,
    periodNodeOk_node6188, periodNodeOk_node6189, periodNodeOk_node6190, periodNodeOk_node6191,
    periodNodeOk_node6192, periodNodeOk_node6193, periodNodeOk_node6194, periodNodeOk_node6195,
    periodNodeOk_node6196, periodNodeOk_node6197, periodNodeOk_node6198, periodNodeOk_node6199,
    periodNodeOk_node6200, periodNodeOk_node6201, periodNodeOk_node6202, periodNodeOk_node6203,
    periodNodeOk_node6204, periodNodeOk_node6205, periodNodeOk_node6206, periodNodeOk_node6207]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
