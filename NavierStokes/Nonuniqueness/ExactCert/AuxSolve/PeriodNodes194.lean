/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes182
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6208 to 6239 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6208 ≤ a ≤ 6239`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `182` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds194`: the stored words of the 32 nodes.
* `periodNodeOk_node6208` to `periodNodeOk_node6239`: one node each.
* `periodNodeOk_block194`: the 32 nodes together.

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

/-- The stored words of the nodes `6208` to `6239`: four words of 64 bits a node, a node a line. -/
def periodBounds194 : List ℕ := [
  0x00000000fa4a3abf, 0x00000000fa56ce57, 0x00000000004a4bde, 0x00000000003ee1f4,
  0x0000000102d19075, 0x0000000102de240d, 0x00000000004aad2e, 0x00000000003ee1f4,
  0x000000010b9f5c9c, 0x000000010babf034, 0x00000000004b11d6, 0x00000000003ee1f4,
  0x0000000114aedb35, 0x0000000114bb6ecd, 0x00000000004b7a06, 0x00000000003ee1f4,
  0x000000011dfa550b, 0x000000011e06e8a3, 0x00000000004be5c8, 0x00000000003ee1f4,
  0x00000001277ca6a1, 0x0000000127893a39, 0x00000000004c5502, 0x00000000003ee1f4,
  0x000000013132bd49, 0x00000001313f50e1, 0x00000000004cc777, 0x00000000003ee1f4,
  0x000000013b1cb35c, 0x000000013b2946f4, 0x00000000004d3ce0, 0x00000000003ee1f4,
  0x00000001453e45fd, 0x00000001454ad995, 0x00000000004db4f7, 0x00000000003ee1f4,
  0x000000014f9e828d, 0x000000014fab1625, 0x00000000004e2f90, 0x00000000003ee1f4,
  0x000000015a46b70f, 0x000000015a534aa7, 0x00000000004eaca7, 0x00000000003ee1f4,
  0x000000016540db50, 0x00000001654d6ee9, 0x00000000004f2c65, 0x00000000003ee1f4,
  0x000000017095c6ea, 0x0000000170a25a82, 0x00000000004faf1d, 0x00000000003ee1f4,
  0x000000017c4b947a, 0x000000017c582812, 0x000000000050353e, 0x00000000003ee1f4,
  0x0000000188648b7c, 0x0000000188711f14, 0x000000000050bf42, 0x00000000003ee1f4,
  0x0000000194ded229, 0x0000000194eb65c1, 0x0000000000514d94, 0x00000000003ee1f4,
  0x00000001a1b502bb, 0x00000001a1c19653, 0x000000000051e07d, 0x00000000003ee1f4,
  0x00000001aedf913c, 0x00000001aeec24d4, 0x0000000000527818, 0x00000000003ee1f4,
  0x00000001bc56bfd0, 0x00000001bc635368, 0x0000000000531452, 0x00000000003ee1f4,
  0x00000001ca14ba51, 0x00000001ca214de9, 0x000000000053b4eb, 0x00000000003ee1f4,
  0x00000001d81761aa, 0x00000001d823f542, 0x000000000054598d, 0x00000000003ee1f4,
  0x00000001e6615acb, 0x00000001e66dee63, 0x00000000005501e0, 0x00000000003ee1f4,
  0x00000001f4fa1b94, 0x00000001f506af2c, 0x000000000055ada4, 0x00000000003ee1f4,
  0x0000000203ece929, 0x0000000203f97cc1, 0x0000000000565cc3, 0x00000000003ee1f4,
  0x000000021346f7b4, 0x0000000213538b4c, 0x0000000000570f5f, 0x00000000003ee1f4,
  0x0000000223150d9b, 0x000000022321a133, 0x000000000057c5d0, 0x00000000003ee1f4,
  0x00000002336128b6, 0x00000002336dbc4e, 0x0000000000588098, 0x00000000003ee1f4,
  0x000000024430a6b2, 0x00000002443d3a4a, 0x000000000059404a, 0x00000000003ee1f4,
  0x0000000255835b16, 0x00000002558feeae, 0x00000000005a0570, 0x00000000003ee1f4,
  0x000000026753d0a3, 0x000000026760643b, 0x00000000005ad072, 0x00000000003ee1f4,
  0x000000027998b839, 0x0000000279a54bd1, 0x00000000005ba186, 0x00000000003ee1f4,
  0x000000028c4745c4, 0x000000028c53d95c, 0x00000000005c78a2, 0x00000000003ee1f4]

/-- The node `a = 6208` passes its test. -/
theorem periodNodeOk_node6208 : periodNodeOk periodBounds194 6208 = true := by
  cega

/-- The node `a = 6209` passes its test. -/
theorem periodNodeOk_node6209 : periodNodeOk periodBounds194 6209 = true := by
  cega

/-- The node `a = 6210` passes its test. -/
theorem periodNodeOk_node6210 : periodNodeOk periodBounds194 6210 = true := by
  cega

/-- The node `a = 6211` passes its test. -/
theorem periodNodeOk_node6211 : periodNodeOk periodBounds194 6211 = true := by
  cega

/-- The node `a = 6212` passes its test. -/
theorem periodNodeOk_node6212 : periodNodeOk periodBounds194 6212 = true := by
  cega

/-- The node `a = 6213` passes its test. -/
theorem periodNodeOk_node6213 : periodNodeOk periodBounds194 6213 = true := by
  cega

/-- The node `a = 6214` passes its test. -/
theorem periodNodeOk_node6214 : periodNodeOk periodBounds194 6214 = true := by
  cega

/-- The node `a = 6215` passes its test. -/
theorem periodNodeOk_node6215 : periodNodeOk periodBounds194 6215 = true := by
  cega

/-- The node `a = 6216` passes its test. -/
theorem periodNodeOk_node6216 : periodNodeOk periodBounds194 6216 = true := by
  cega

/-- The node `a = 6217` passes its test. -/
theorem periodNodeOk_node6217 : periodNodeOk periodBounds194 6217 = true := by
  cega

/-- The node `a = 6218` passes its test. -/
theorem periodNodeOk_node6218 : periodNodeOk periodBounds194 6218 = true := by
  cega

/-- The node `a = 6219` passes its test. -/
theorem periodNodeOk_node6219 : periodNodeOk periodBounds194 6219 = true := by
  cega

/-- The node `a = 6220` passes its test. -/
theorem periodNodeOk_node6220 : periodNodeOk periodBounds194 6220 = true := by
  cega

/-- The node `a = 6221` passes its test. -/
theorem periodNodeOk_node6221 : periodNodeOk periodBounds194 6221 = true := by
  cega

/-- The node `a = 6222` passes its test. -/
theorem periodNodeOk_node6222 : periodNodeOk periodBounds194 6222 = true := by
  cega

/-- The node `a = 6223` passes its test. -/
theorem periodNodeOk_node6223 : periodNodeOk periodBounds194 6223 = true := by
  cega

/-- The node `a = 6224` passes its test. -/
theorem periodNodeOk_node6224 : periodNodeOk periodBounds194 6224 = true := by
  cega

/-- The node `a = 6225` passes its test. -/
theorem periodNodeOk_node6225 : periodNodeOk periodBounds194 6225 = true := by
  cega

/-- The node `a = 6226` passes its test. -/
theorem periodNodeOk_node6226 : periodNodeOk periodBounds194 6226 = true := by
  cega

/-- The node `a = 6227` passes its test. -/
theorem periodNodeOk_node6227 : periodNodeOk periodBounds194 6227 = true := by
  cega

/-- The node `a = 6228` passes its test. -/
theorem periodNodeOk_node6228 : periodNodeOk periodBounds194 6228 = true := by
  cega

/-- The node `a = 6229` passes its test. -/
theorem periodNodeOk_node6229 : periodNodeOk periodBounds194 6229 = true := by
  cega

/-- The node `a = 6230` passes its test. -/
theorem periodNodeOk_node6230 : periodNodeOk periodBounds194 6230 = true := by
  cega

/-- The node `a = 6231` passes its test. -/
theorem periodNodeOk_node6231 : periodNodeOk periodBounds194 6231 = true := by
  cega

/-- The node `a = 6232` passes its test. -/
theorem periodNodeOk_node6232 : periodNodeOk periodBounds194 6232 = true := by
  cega

/-- The node `a = 6233` passes its test. -/
theorem periodNodeOk_node6233 : periodNodeOk periodBounds194 6233 = true := by
  cega

/-- The node `a = 6234` passes its test. -/
theorem periodNodeOk_node6234 : periodNodeOk periodBounds194 6234 = true := by
  cega

/-- The node `a = 6235` passes its test. -/
theorem periodNodeOk_node6235 : periodNodeOk periodBounds194 6235 = true := by
  cega

/-- The node `a = 6236` passes its test. -/
theorem periodNodeOk_node6236 : periodNodeOk periodBounds194 6236 = true := by
  cega

/-- The node `a = 6237` passes its test. -/
theorem periodNodeOk_node6237 : periodNodeOk periodBounds194 6237 = true := by
  cega

/-- The node `a = 6238` passes its test. -/
theorem periodNodeOk_node6238 : periodNodeOk periodBounds194 6238 = true := by
  cega

/-- The node `a = 6239` passes its test. -/
theorem periodNodeOk_node6239 : periodNodeOk periodBounds194 6239 = true := by
  cega

/-- The nodes `6208 ≤ a ≤ 6239` pass their tests. -/
theorem periodNodeOk_block194 (a : ℕ) (h₁ : 6208 ≤ a) (h₂ : a < 6240) :
    periodNodeOk periodBounds194 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6208, periodNodeOk_node6209, periodNodeOk_node6210, periodNodeOk_node6211,
    periodNodeOk_node6212, periodNodeOk_node6213, periodNodeOk_node6214, periodNodeOk_node6215,
    periodNodeOk_node6216, periodNodeOk_node6217, periodNodeOk_node6218, periodNodeOk_node6219,
    periodNodeOk_node6220, periodNodeOk_node6221, periodNodeOk_node6222, periodNodeOk_node6223,
    periodNodeOk_node6224, periodNodeOk_node6225, periodNodeOk_node6226, periodNodeOk_node6227,
    periodNodeOk_node6228, periodNodeOk_node6229, periodNodeOk_node6230, periodNodeOk_node6231,
    periodNodeOk_node6232, periodNodeOk_node6233, periodNodeOk_node6234, periodNodeOk_node6235,
    periodNodeOk_node6236, periodNodeOk_node6237, periodNodeOk_node6238, periodNodeOk_node6239]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
