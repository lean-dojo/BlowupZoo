/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes215
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7264 to 7295 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7264 ≤ a ≤ 7295`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `215` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds227`: the stored words of the 32 nodes.
* `periodNodeOk_node7264` to `periodNodeOk_node7295`: one node each.
* `periodNodeOk_block227`: the 32 nodes together.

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

/-- The stored words of the nodes `7264` to `7295`: four words of 64 bits a node, a node a line. -/
def periodBounds227 : List ℕ := [
  0x00082fbe6acdbaba, 0x00082fbe6ada4e52, 0x0001aee6bfe8147c, 0x000007be8644a5f1,
  0x00080f685825d01e, 0x00080f68583263b6, 0x0001a5dc7af37221, 0x0000079e943de482,
  0x0007efc7b9df473b, 0x0007efc7b9ebdad3, 0x00019ce9d3a70039, 0x0000077ee4ba20b4,
  0x0007d0d75359bb3b, 0x0007d0d753664ed3, 0x0001940f7df708b7, 0x0000075f73dce5ae,
  0x0007b292b0e5274b, 0x0007b292b0f1bae3, 0x00018b4e2bddd48e, 0x000007403e8aef4f,
  0x000794f5fd84a8dc, 0x000794f5fd913c74, 0x000182a68bdca2d2, 0x0000072142586ccb,
  0x000777fdc9a13df1, 0x000777fdc9add189, 0x00017a1947a588d8, 0x000007027d7844f7,
  0x00075ba6ce24f95f, 0x00075ba6ce318cf7, 0x000171a702ecde3e, 0x000006e3eeac58d6,
  0x00073fedb83eb418, 0x00073fedb84b47b0, 0x000169505a619d09, 0x000006c59536bb1a,
  0x000724cf081465af, 0x000724cf0820f947, 0x00016115e2cc5bda, 0x000006a770cbcea2,
  0x00070a47086da091, 0x00070a47087a3429, 0x000158f828543a7a, 0x0000068981853bd4,
  0x0006f051dfd84bc6, 0x0006f051dfe4df5e, 0x000150f7ade85a30, 0x0000066bc7d5ad61,
  0x0006d6ebb62ff32b, 0x0006d6ebb63c86c3, 0x00014914eccb7d2d, 0x0000064e447d482a,
  0x0006be10e4fccae2, 0x0006be10e5095e7a, 0x00014150543e69ac, 0x00000630f87ed6dd,
  0x0006a5be26ce22c8, 0x0006a5be26dab660, 0x000139aa4944e9fd, 0x00000613e515a704,
  0x00068df0ba0caca6, 0x00068df0ba19403e, 0x000132232680eaf3, 0x000005f70bac1964,
  0x000676a66eb4d154, 0x000676a66ec164ec, 0x00012abb3c1f65f0, 0x000005da6dd2e95d,
  0x00065fdd9b4da462, 0x00065fdd9b5a37fa, 0x00012372cfd36eab, 0x000005be0d392e43,
  0x00064994fb21d048, 0x00064994fb2e63e0, 0x00011c4a1cdcc464, 0x000005a1eba5164f,
  0x000633cb7ce6b438, 0x000633cb7cf347d0, 0x0001154154187510, 0x000005860aed55a0,
  0x00061e800c69e95b, 0x00061e800c767cf3, 0x00010e589c1b38c8, 0x0000056a6cf33e53,
  0x000609b162cfb066, 0x000609b162dc43fe, 0x000107901155f62b, 0x0000054f139d71da,
  0x0005f55de7424c15, 0x0005f55de74edfad, 0x000100e7c6453997, 0x0000053400d31949,
  0x0005e183a6211dff, 0x0005e183a62db197, 0x0000fa5fc3ac4615, 0x0000051936779239,
  0x0005ce205faf1bbb, 0x0005ce205fbbaf53, 0x0000f3f808dbd6e8, 0x000004feb66680e4,
  0x0005bb31aa1491b1, 0x0005bb31aa212549, 0x0000edb08c03d227, 0x000004e482703ce3,
  0x0005a8b51e5e6a45, 0x0005a8b51e6afddd, 0x0000e7893a8e43ec, 0x000004ca9c5693e2,
  0x000596a885e17990, 0x000596a885ee0d28, 0x0000e181f98136ff, 0x000004b105c9e2f9,
  0x00058509fd87ae73, 0x00058509fd94420b, 0x0000db9aa5e4928c, 0x00000497c0668b10,
  0x000573d807078aee, 0x000573d807141e86, 0x0000d5d315292642, 0x0000047ecdb2c5d1,
  0x000563118449793b, 0x0005631184560cd3, 0x0000d02b158e80e8, 0x000004662f1cdeea,
  0x000552b59e499b7f, 0x000552b59e562f17, 0x0000caa26e85f77a, 0x0000044de5f9d17f]

/-- The node `a = 7264` passes its test. -/
theorem periodNodeOk_node7264 : periodNodeOk periodBounds227 7264 = true := by
  cega

/-- The node `a = 7265` passes its test. -/
theorem periodNodeOk_node7265 : periodNodeOk periodBounds227 7265 = true := by
  cega

/-- The node `a = 7266` passes its test. -/
theorem periodNodeOk_node7266 : periodNodeOk periodBounds227 7266 = true := by
  cega

/-- The node `a = 7267` passes its test. -/
theorem periodNodeOk_node7267 : periodNodeOk periodBounds227 7267 = true := by
  cega

/-- The node `a = 7268` passes its test. -/
theorem periodNodeOk_node7268 : periodNodeOk periodBounds227 7268 = true := by
  cega

/-- The node `a = 7269` passes its test. -/
theorem periodNodeOk_node7269 : periodNodeOk periodBounds227 7269 = true := by
  cega

/-- The node `a = 7270` passes its test. -/
theorem periodNodeOk_node7270 : periodNodeOk periodBounds227 7270 = true := by
  cega

/-- The node `a = 7271` passes its test. -/
theorem periodNodeOk_node7271 : periodNodeOk periodBounds227 7271 = true := by
  cega

/-- The node `a = 7272` passes its test. -/
theorem periodNodeOk_node7272 : periodNodeOk periodBounds227 7272 = true := by
  cega

/-- The node `a = 7273` passes its test. -/
theorem periodNodeOk_node7273 : periodNodeOk periodBounds227 7273 = true := by
  cega

/-- The node `a = 7274` passes its test. -/
theorem periodNodeOk_node7274 : periodNodeOk periodBounds227 7274 = true := by
  cega

/-- The node `a = 7275` passes its test. -/
theorem periodNodeOk_node7275 : periodNodeOk periodBounds227 7275 = true := by
  cega

/-- The node `a = 7276` passes its test. -/
theorem periodNodeOk_node7276 : periodNodeOk periodBounds227 7276 = true := by
  cega

/-- The node `a = 7277` passes its test. -/
theorem periodNodeOk_node7277 : periodNodeOk periodBounds227 7277 = true := by
  cega

/-- The node `a = 7278` passes its test. -/
theorem periodNodeOk_node7278 : periodNodeOk periodBounds227 7278 = true := by
  cega

/-- The node `a = 7279` passes its test. -/
theorem periodNodeOk_node7279 : periodNodeOk periodBounds227 7279 = true := by
  cega

/-- The node `a = 7280` passes its test. -/
theorem periodNodeOk_node7280 : periodNodeOk periodBounds227 7280 = true := by
  cega

/-- The node `a = 7281` passes its test. -/
theorem periodNodeOk_node7281 : periodNodeOk periodBounds227 7281 = true := by
  cega

/-- The node `a = 7282` passes its test. -/
theorem periodNodeOk_node7282 : periodNodeOk periodBounds227 7282 = true := by
  cega

/-- The node `a = 7283` passes its test. -/
theorem periodNodeOk_node7283 : periodNodeOk periodBounds227 7283 = true := by
  cega

/-- The node `a = 7284` passes its test. -/
theorem periodNodeOk_node7284 : periodNodeOk periodBounds227 7284 = true := by
  cega

/-- The node `a = 7285` passes its test. -/
theorem periodNodeOk_node7285 : periodNodeOk periodBounds227 7285 = true := by
  cega

/-- The node `a = 7286` passes its test. -/
theorem periodNodeOk_node7286 : periodNodeOk periodBounds227 7286 = true := by
  cega

/-- The node `a = 7287` passes its test. -/
theorem periodNodeOk_node7287 : periodNodeOk periodBounds227 7287 = true := by
  cega

/-- The node `a = 7288` passes its test. -/
theorem periodNodeOk_node7288 : periodNodeOk periodBounds227 7288 = true := by
  cega

/-- The node `a = 7289` passes its test. -/
theorem periodNodeOk_node7289 : periodNodeOk periodBounds227 7289 = true := by
  cega

/-- The node `a = 7290` passes its test. -/
theorem periodNodeOk_node7290 : periodNodeOk periodBounds227 7290 = true := by
  cega

/-- The node `a = 7291` passes its test. -/
theorem periodNodeOk_node7291 : periodNodeOk periodBounds227 7291 = true := by
  cega

/-- The node `a = 7292` passes its test. -/
theorem periodNodeOk_node7292 : periodNodeOk periodBounds227 7292 = true := by
  cega

/-- The node `a = 7293` passes its test. -/
theorem periodNodeOk_node7293 : periodNodeOk periodBounds227 7293 = true := by
  cega

/-- The node `a = 7294` passes its test. -/
theorem periodNodeOk_node7294 : periodNodeOk periodBounds227 7294 = true := by
  cega

/-- The node `a = 7295` passes its test. -/
theorem periodNodeOk_node7295 : periodNodeOk periodBounds227 7295 = true := by
  cega

/-- The nodes `7264 ≤ a ≤ 7295` pass their tests. -/
theorem periodNodeOk_block227 (a : ℕ) (h₁ : 7264 ≤ a) (h₂ : a < 7296) :
    periodNodeOk periodBounds227 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7264, periodNodeOk_node7265, periodNodeOk_node7266, periodNodeOk_node7267,
    periodNodeOk_node7268, periodNodeOk_node7269, periodNodeOk_node7270, periodNodeOk_node7271,
    periodNodeOk_node7272, periodNodeOk_node7273, periodNodeOk_node7274, periodNodeOk_node7275,
    periodNodeOk_node7276, periodNodeOk_node7277, periodNodeOk_node7278, periodNodeOk_node7279,
    periodNodeOk_node7280, periodNodeOk_node7281, periodNodeOk_node7282, periodNodeOk_node7283,
    periodNodeOk_node7284, periodNodeOk_node7285, periodNodeOk_node7286, periodNodeOk_node7287,
    periodNodeOk_node7288, periodNodeOk_node7289, periodNodeOk_node7290, periodNodeOk_node7291,
    periodNodeOk_node7292, periodNodeOk_node7293, periodNodeOk_node7294, periodNodeOk_node7295]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
