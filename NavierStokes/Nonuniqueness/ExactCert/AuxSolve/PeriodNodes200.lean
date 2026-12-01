/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes188
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6400 to 6431 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6400 ≤ a ≤ 6431`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `188` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds200`: the stored words of the 32 nodes.
* `periodNodeOk_node6400` to `periodNodeOk_node6431`: one node each.
* `periodNodeOk_block200`: the 32 nodes together.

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

/-- The stored words of the nodes `6400` to `6431`: four words of 64 bits a node, a node a line. -/
def periodBounds200 : List ℕ := [
  0x00000057f9704e67, 0x00000057f97ce200, 0x00000000041a4d4e, 0x00000000003ee1f5,
  0x0000005988498ac4, 0x0000005988561e5c, 0x00000000042bbed9, 0x00000000003ee1f5,
  0x0000005b1b7ad6b1, 0x0000005b1b876a49, 0x00000000043d72e2, 0x00000000003ee1f5,
  0x0000005cb3393980, 0x0000005cb345cd18, 0x00000000044f6858, 0x00000000003ee1f5,
  0x0000005e501bb215, 0x0000005e502845ad, 0x0000000004619f62, 0x00000000003ee1f5,
  0x0000005ff30142cb, 0x0000005ff30dd663, 0x000000000474199d, 0x00000000003ee1f5,
  0x000000619ce666dd, 0x000000619cf2fa75, 0x000000000486d9fd, 0x00000000003ee1f5,
  0x000000634eb2f769, 0x000000634ebf8b01, 0x000000000499e46c, 0x00000000003ee1f5,
  0x00000065090b5fd9, 0x000000650917f371, 0x0000000004ad3d2c, 0x00000000003ee1f5,
  0x00000066cc2f82c5, 0x00000066cc3c165d, 0x0000000004c0e824, 0x00000000003ee1f5,
  0x0000006897eef2ae, 0x0000006897fb8646, 0x0000000004d4e842, 0x00000000003ee1f5,
  0x0000006a6bb5b07d, 0x0000006a6bc24415, 0x0000000004e93f10, 0x00000000003ee1f5,
  0x0000006c46af5d99, 0x0000006c46bbf131, 0x0000000004fdec97, 0x00000000003ee1f5,
  0x0000006e27f9ccb2, 0x0000006e2806604a, 0x000000000512ef9b, 0x00000000003ee1f5,
  0x000000700edc33d6, 0x000000700ee8c76e, 0x000000000528461b, 0x00000000003ee1f5,
  0x00000071faf6d8ac, 0x00000071fb036c44, 0x00000000053dee05, 0x00000000003ee1f5,
  0x00000073ec6057b7, 0x00000073ec6ceb4f, 0x000000000553e5ed, 0x00000000003ee1f5,
  0x00000075e3a976b9, 0x00000075e3b60a51, 0x00000000056a2da9, 0x00000000003ee1f5,
  0x00000077e1c5fbdf, 0x00000077e1d28f77, 0x000000000580c6a8, 0x00000000003ee1f5,
  0x00000079e7df06da, 0x00000079e7eb9a72, 0x000000000597b3ea, 0x00000000003ee1f5,
  0x0000007bf7188420, 0x0000007bf72517b8, 0x0000000005aef9ad, 0x00000000003ee1f6,
  0x0000007e10565da1, 0x0000007e1062f139, 0x0000000005c69cc8, 0x00000000003ee1f6,
  0x00000080340e5c1e, 0x00000080341aefb6, 0x0000000005dea1e5, 0x00000000003ee1f6,
  0x0000008262312f51, 0x00000082623dc2e9, 0x0000000005f70cc7, 0x00000000003ee1f6,
  0x000000849a304926, 0x000000849a3cdcbe, 0x00000000060fdfbe, 0x00000000003ee1f6,
  0x00000086db20150d, 0x00000086db2ca8a5, 0x0000000006291b6b, 0x00000000003ee1f6,
  0x0000008923efd625, 0x0000008923fc69bd, 0x000000000642bee8, 0x00000000003ee1f6,
  0x0000008b73ab7346, 0x0000008b73b806de, 0x00000000065cc843, 0x00000000003ee1f6,
  0x0000008dc9b8dac8, 0x0000008dc9c56e60, 0x000000000677353b, 0x00000000003ee1f6,
  0x0000009026032a95, 0x00000090260fbe2d, 0x000000000692040f, 0x00000000003ee1f6,
  0x00000092890975bb, 0x0000009289160953, 0x0000000006ad343d, 0x00000000003ee1f7,
  0x00000094f3cd1c20, 0x00000094f3d9afb8, 0x0000000006c8c6f7, 0x00000000003ee1f7]

/-- The node `a = 6400` passes its test. -/
theorem periodNodeOk_node6400 : periodNodeOk periodBounds200 6400 = true := by
  cega

/-- The node `a = 6401` passes its test. -/
theorem periodNodeOk_node6401 : periodNodeOk periodBounds200 6401 = true := by
  cega

/-- The node `a = 6402` passes its test. -/
theorem periodNodeOk_node6402 : periodNodeOk periodBounds200 6402 = true := by
  cega

/-- The node `a = 6403` passes its test. -/
theorem periodNodeOk_node6403 : periodNodeOk periodBounds200 6403 = true := by
  cega

/-- The node `a = 6404` passes its test. -/
theorem periodNodeOk_node6404 : periodNodeOk periodBounds200 6404 = true := by
  cega

/-- The node `a = 6405` passes its test. -/
theorem periodNodeOk_node6405 : periodNodeOk periodBounds200 6405 = true := by
  cega

/-- The node `a = 6406` passes its test. -/
theorem periodNodeOk_node6406 : periodNodeOk periodBounds200 6406 = true := by
  cega

/-- The node `a = 6407` passes its test. -/
theorem periodNodeOk_node6407 : periodNodeOk periodBounds200 6407 = true := by
  cega

/-- The node `a = 6408` passes its test. -/
theorem periodNodeOk_node6408 : periodNodeOk periodBounds200 6408 = true := by
  cega

/-- The node `a = 6409` passes its test. -/
theorem periodNodeOk_node6409 : periodNodeOk periodBounds200 6409 = true := by
  cega

/-- The node `a = 6410` passes its test. -/
theorem periodNodeOk_node6410 : periodNodeOk periodBounds200 6410 = true := by
  cega

/-- The node `a = 6411` passes its test. -/
theorem periodNodeOk_node6411 : periodNodeOk periodBounds200 6411 = true := by
  cega

/-- The node `a = 6412` passes its test. -/
theorem periodNodeOk_node6412 : periodNodeOk periodBounds200 6412 = true := by
  cega

/-- The node `a = 6413` passes its test. -/
theorem periodNodeOk_node6413 : periodNodeOk periodBounds200 6413 = true := by
  cega

/-- The node `a = 6414` passes its test. -/
theorem periodNodeOk_node6414 : periodNodeOk periodBounds200 6414 = true := by
  cega

/-- The node `a = 6415` passes its test. -/
theorem periodNodeOk_node6415 : periodNodeOk periodBounds200 6415 = true := by
  cega

/-- The node `a = 6416` passes its test. -/
theorem periodNodeOk_node6416 : periodNodeOk periodBounds200 6416 = true := by
  cega

/-- The node `a = 6417` passes its test. -/
theorem periodNodeOk_node6417 : periodNodeOk periodBounds200 6417 = true := by
  cega

/-- The node `a = 6418` passes its test. -/
theorem periodNodeOk_node6418 : periodNodeOk periodBounds200 6418 = true := by
  cega

/-- The node `a = 6419` passes its test. -/
theorem periodNodeOk_node6419 : periodNodeOk periodBounds200 6419 = true := by
  cega

/-- The node `a = 6420` passes its test. -/
theorem periodNodeOk_node6420 : periodNodeOk periodBounds200 6420 = true := by
  cega

/-- The node `a = 6421` passes its test. -/
theorem periodNodeOk_node6421 : periodNodeOk periodBounds200 6421 = true := by
  cega

/-- The node `a = 6422` passes its test. -/
theorem periodNodeOk_node6422 : periodNodeOk periodBounds200 6422 = true := by
  cega

/-- The node `a = 6423` passes its test. -/
theorem periodNodeOk_node6423 : periodNodeOk periodBounds200 6423 = true := by
  cega

/-- The node `a = 6424` passes its test. -/
theorem periodNodeOk_node6424 : periodNodeOk periodBounds200 6424 = true := by
  cega

/-- The node `a = 6425` passes its test. -/
theorem periodNodeOk_node6425 : periodNodeOk periodBounds200 6425 = true := by
  cega

/-- The node `a = 6426` passes its test. -/
theorem periodNodeOk_node6426 : periodNodeOk periodBounds200 6426 = true := by
  cega

/-- The node `a = 6427` passes its test. -/
theorem periodNodeOk_node6427 : periodNodeOk periodBounds200 6427 = true := by
  cega

/-- The node `a = 6428` passes its test. -/
theorem periodNodeOk_node6428 : periodNodeOk periodBounds200 6428 = true := by
  cega

/-- The node `a = 6429` passes its test. -/
theorem periodNodeOk_node6429 : periodNodeOk periodBounds200 6429 = true := by
  cega

/-- The node `a = 6430` passes its test. -/
theorem periodNodeOk_node6430 : periodNodeOk periodBounds200 6430 = true := by
  cega

/-- The node `a = 6431` passes its test. -/
theorem periodNodeOk_node6431 : periodNodeOk periodBounds200 6431 = true := by
  cega

/-- The nodes `6400 ≤ a ≤ 6431` pass their tests. -/
theorem periodNodeOk_block200 (a : ℕ) (h₁ : 6400 ≤ a) (h₂ : a < 6432) :
    periodNodeOk periodBounds200 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6400, periodNodeOk_node6401, periodNodeOk_node6402, periodNodeOk_node6403,
    periodNodeOk_node6404, periodNodeOk_node6405, periodNodeOk_node6406, periodNodeOk_node6407,
    periodNodeOk_node6408, periodNodeOk_node6409, periodNodeOk_node6410, periodNodeOk_node6411,
    periodNodeOk_node6412, periodNodeOk_node6413, periodNodeOk_node6414, periodNodeOk_node6415,
    periodNodeOk_node6416, periodNodeOk_node6417, periodNodeOk_node6418, periodNodeOk_node6419,
    periodNodeOk_node6420, periodNodeOk_node6421, periodNodeOk_node6422, periodNodeOk_node6423,
    periodNodeOk_node6424, periodNodeOk_node6425, periodNodeOk_node6426, periodNodeOk_node6427,
    periodNodeOk_node6428, periodNodeOk_node6429, periodNodeOk_node6430, periodNodeOk_node6431]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
