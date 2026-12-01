/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes179
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6112 to 6143 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6112 ≤ a ≤ 6143`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `179` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds191`: the stored words of the 32 nodes.
* `periodNodeOk_node6112` to `periodNodeOk_node6143`: one node each.
* `periodNodeOk_block191`: the 32 nodes together.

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

/-- The stored words of the nodes `6112` to `6143`: four words of 64 bits a node, a node a line. -/
def periodBounds191 : List ℕ := [
  0x0000000002e3eb6e, 0x0000000002f07f06, 0x00000000003f01b7, 0x00000000003ee1f4,
  0x00000000031868b2, 0x000000000324fc4a, 0x00000000003f03e1, 0x00000000003ee1f4,
  0x000000000350f066, 0x00000000035d83fe, 0x00000000003f0627, 0x00000000003ee1f4,
  0x00000000038d6a49, 0x000000000399fde1, 0x00000000003f0894, 0x00000000003ee1f4,
  0x0000000003cd9108, 0x0000000003da24a0, 0x00000000003f0b33, 0x00000000003ee1f4,
  0x000000000411068a, 0x00000000041d9a22, 0x00000000003f0e0d, 0x00000000003ee1f4,
  0x0000000004576cf3, 0x000000000464008b, 0x00000000003f1126, 0x00000000003ee1f4,
  0x0000000004a08143, 0x0000000004ad14db, 0x00000000003f1481, 0x00000000003ee1f4,
  0x0000000004ec3424, 0x0000000004f8c7bc, 0x00000000003f181a, 0x00000000003ee1f4,
  0x00000000053abbdf, 0x0000000005474f77, 0x00000000003f1be8, 0x00000000003ee1f4,
  0x00000000058c996f, 0x0000000005992d07, 0x00000000003f1fe4, 0x00000000003ee1f4,
  0x0000000005e28c65, 0x0000000005ef1ffe, 0x00000000003f2403, 0x00000000003ee1f4,
  0x00000000063d75f6, 0x00000000064a098e, 0x00000000003f283e, 0x00000000003ee1f4,
  0x00000000069e316a, 0x0000000006aac502, 0x00000000003f2c95, 0x00000000003ee1f4,
  0x0000000007056c3d, 0x000000000711ffd5, 0x00000000003f310f, 0x00000000003ee1f4,
  0x0000000007738845, 0x0000000007801bdd, 0x00000000003f35b7, 0x00000000003ee1f4,
  0x0000000007e88edc, 0x0000000007f52274, 0x00000000003f3a9e, 0x00000000003ee1f4,
  0x0000000008643728, 0x000000000870cac0, 0x00000000003f3fd4, 0x00000000003ee1f4,
  0x0000000008e5fd6e, 0x0000000008f29106, 0x00000000003f4568, 0x00000000003ee1f4,
  0x00000000096d472c, 0x000000000979dac4, 0x00000000003f4b63, 0x00000000003ee1f4,
  0x0000000009f98e3d, 0x000000000a0621d5, 0x00000000003f51cb, 0x00000000003ee1f4,
  0x000000000a8a8bfc, 0x000000000a971f94, 0x00000000003f589b, 0x00000000003ee1f4,
  0x000000000b205b95, 0x000000000b2cef2d, 0x00000000003f5fc9, 0x00000000003ee1f4,
  0x000000000bbb8a7f, 0x000000000bc81e17, 0x00000000003f6749, 0x00000000003ee1f4,
  0x000000000c5d106b, 0x000000000c69a403, 0x00000000003f6f0a, 0x00000000003ee1f4,
  0x000000000d062dd5, 0x000000000d12c16d, 0x00000000003f7704, 0x00000000003ee1f4,
  0x000000000db8377e, 0x000000000dc4cb16, 0x00000000003f7f31, 0x00000000003ee1f4,
  0x000000000e745afc, 0x000000000e80ee94, 0x00000000003f8799, 0x00000000003ee1f4,
  0x000000000f3b6a75, 0x000000000f47fe0d, 0x00000000003f904a, 0x00000000003ee1f4,
  0x00000000100dbb6e, 0x00000000101a4f06, 0x00000000003f995a, 0x00000000003ee1f4,
  0x0000000010eb1f98, 0x0000000010f7b330, 0x00000000003fa2e2, 0x00000000003ee1f4,
  0x0000000011d2f928, 0x0000000011df8cc0, 0x00000000003facf8, 0x00000000003ee1f4]

/-- The node `a = 6112` passes its test. -/
theorem periodNodeOk_node6112 : periodNodeOk periodBounds191 6112 = true := by
  cega

/-- The node `a = 6113` passes its test. -/
theorem periodNodeOk_node6113 : periodNodeOk periodBounds191 6113 = true := by
  cega

/-- The node `a = 6114` passes its test. -/
theorem periodNodeOk_node6114 : periodNodeOk periodBounds191 6114 = true := by
  cega

/-- The node `a = 6115` passes its test. -/
theorem periodNodeOk_node6115 : periodNodeOk periodBounds191 6115 = true := by
  cega

/-- The node `a = 6116` passes its test. -/
theorem periodNodeOk_node6116 : periodNodeOk periodBounds191 6116 = true := by
  cega

/-- The node `a = 6117` passes its test. -/
theorem periodNodeOk_node6117 : periodNodeOk periodBounds191 6117 = true := by
  cega

/-- The node `a = 6118` passes its test. -/
theorem periodNodeOk_node6118 : periodNodeOk periodBounds191 6118 = true := by
  cega

/-- The node `a = 6119` passes its test. -/
theorem periodNodeOk_node6119 : periodNodeOk periodBounds191 6119 = true := by
  cega

/-- The node `a = 6120` passes its test. -/
theorem periodNodeOk_node6120 : periodNodeOk periodBounds191 6120 = true := by
  cega

/-- The node `a = 6121` passes its test. -/
theorem periodNodeOk_node6121 : periodNodeOk periodBounds191 6121 = true := by
  cega

/-- The node `a = 6122` passes its test. -/
theorem periodNodeOk_node6122 : periodNodeOk periodBounds191 6122 = true := by
  cega

/-- The node `a = 6123` passes its test. -/
theorem periodNodeOk_node6123 : periodNodeOk periodBounds191 6123 = true := by
  cega

/-- The node `a = 6124` passes its test. -/
theorem periodNodeOk_node6124 : periodNodeOk periodBounds191 6124 = true := by
  cega

/-- The node `a = 6125` passes its test. -/
theorem periodNodeOk_node6125 : periodNodeOk periodBounds191 6125 = true := by
  cega

/-- The node `a = 6126` passes its test. -/
theorem periodNodeOk_node6126 : periodNodeOk periodBounds191 6126 = true := by
  cega

/-- The node `a = 6127` passes its test. -/
theorem periodNodeOk_node6127 : periodNodeOk periodBounds191 6127 = true := by
  cega

/-- The node `a = 6128` passes its test. -/
theorem periodNodeOk_node6128 : periodNodeOk periodBounds191 6128 = true := by
  cega

/-- The node `a = 6129` passes its test. -/
theorem periodNodeOk_node6129 : periodNodeOk periodBounds191 6129 = true := by
  cega

/-- The node `a = 6130` passes its test. -/
theorem periodNodeOk_node6130 : periodNodeOk periodBounds191 6130 = true := by
  cega

/-- The node `a = 6131` passes its test. -/
theorem periodNodeOk_node6131 : periodNodeOk periodBounds191 6131 = true := by
  cega

/-- The node `a = 6132` passes its test. -/
theorem periodNodeOk_node6132 : periodNodeOk periodBounds191 6132 = true := by
  cega

/-- The node `a = 6133` passes its test. -/
theorem periodNodeOk_node6133 : periodNodeOk periodBounds191 6133 = true := by
  cega

/-- The node `a = 6134` passes its test. -/
theorem periodNodeOk_node6134 : periodNodeOk periodBounds191 6134 = true := by
  cega

/-- The node `a = 6135` passes its test. -/
theorem periodNodeOk_node6135 : periodNodeOk periodBounds191 6135 = true := by
  cega

/-- The node `a = 6136` passes its test. -/
theorem periodNodeOk_node6136 : periodNodeOk periodBounds191 6136 = true := by
  cega

/-- The node `a = 6137` passes its test. -/
theorem periodNodeOk_node6137 : periodNodeOk periodBounds191 6137 = true := by
  cega

/-- The node `a = 6138` passes its test. -/
theorem periodNodeOk_node6138 : periodNodeOk periodBounds191 6138 = true := by
  cega

/-- The node `a = 6139` passes its test. -/
theorem periodNodeOk_node6139 : periodNodeOk periodBounds191 6139 = true := by
  cega

/-- The node `a = 6140` passes its test. -/
theorem periodNodeOk_node6140 : periodNodeOk periodBounds191 6140 = true := by
  cega

/-- The node `a = 6141` passes its test. -/
theorem periodNodeOk_node6141 : periodNodeOk periodBounds191 6141 = true := by
  cega

/-- The node `a = 6142` passes its test. -/
theorem periodNodeOk_node6142 : periodNodeOk periodBounds191 6142 = true := by
  cega

/-- The node `a = 6143` passes its test. -/
theorem periodNodeOk_node6143 : periodNodeOk periodBounds191 6143 = true := by
  cega

/-- The nodes `6112 ≤ a ≤ 6143` pass their tests. -/
theorem periodNodeOk_block191 (a : ℕ) (h₁ : 6112 ≤ a) (h₂ : a < 6144) :
    periodNodeOk periodBounds191 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6112, periodNodeOk_node6113, periodNodeOk_node6114, periodNodeOk_node6115,
    periodNodeOk_node6116, periodNodeOk_node6117, periodNodeOk_node6118, periodNodeOk_node6119,
    periodNodeOk_node6120, periodNodeOk_node6121, periodNodeOk_node6122, periodNodeOk_node6123,
    periodNodeOk_node6124, periodNodeOk_node6125, periodNodeOk_node6126, periodNodeOk_node6127,
    periodNodeOk_node6128, periodNodeOk_node6129, periodNodeOk_node6130, periodNodeOk_node6131,
    periodNodeOk_node6132, periodNodeOk_node6133, periodNodeOk_node6134, periodNodeOk_node6135,
    periodNodeOk_node6136, periodNodeOk_node6137, periodNodeOk_node6138, periodNodeOk_node6139,
    periodNodeOk_node6140, periodNodeOk_node6141, periodNodeOk_node6142, periodNodeOk_node6143]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
