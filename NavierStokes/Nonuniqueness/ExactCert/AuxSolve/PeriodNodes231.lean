/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes219
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7392 to 7423 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7392 ≤ a ≤ 7423`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `219` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds231`: the stored words of the 32 nodes.
* `periodNodeOk_node7392` to `periodNodeOk_node7423`: one node each.
* `periodNodeOk_block231`: the 32 nodes together.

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

/-- The stored words of the nodes `7392` to `7423`: four words of 64 bits a node, a node a line. -/
def periodBounds231 : List ℕ := [
  0x00031c784b7c923c, 0x00031c784b8925d4, 0x00000ce000088a0e, 0x0000005e74ebd494,
  0x00031a2ff49cec47, 0x00031a2ff4a97fe0, 0x00000c88e99017b6, 0x0000005c0fdde79a,
  0x000317f468787f2d, 0x000317f4688512c5, 0x00000c344e4f67c8, 0x00000059bac159cf,
  0x000315c62bc5c7ac, 0x000315c62bd25b44, 0x00000be21ad5dcf5, 0x000000577528bcea,
  0x000313a5c6693120, 0x000313a5c675c4b8, 0x00000b923c4c32eb, 0x000000553ea997cc,
  0x00031193b74fdc14, 0x00031193b75c6fac, 0x00000b44a071789b, 0x0000005316dc4153,
  0x00030f9068d0b7d6, 0x00030f9068dd4b6e, 0x00000af935987b75, 0x00000050fd5bbe32,
  0x00030d9c2811b9ff, 0x00030d9c281e4d97, 0x00000aafeaa530fe, 0x0000004ef1c5a560,
  0x00030bb721508b1e, 0x00030bb7215d1eb6, 0x00000a68af09b61a, 0x0000004cf3ba0d46,
  0x000309e161f83072, 0x000309e16204c40a, 0x00000a2372c29b5e, 0x0000004b02db81d6,
  0x0003081ae045058e, 0x0003081ae0519926, 0x000009e0265264ab, 0x000000491ecf01e2,
  0x000306638708db6f, 0x0003066387156f07, 0x0000099ebabc5530, 0x00000047473c0077,
  0x000304bb4323f713, 0x000304bb43308aab, 0x0000095f217ecd2d, 0x000000457bcc6657,
  0x000303220fc078ef, 0x000303220fcd0c87, 0x000009214c8d9a6d, 0x00000043bc2c8fc4,
  0x00030197fe826794, 0x00030197fe8efb2c, 0x000008e52e4ca2c0, 0x00000042080b43d7,
  0x0003001d39b96a2a, 0x0003001d39c5fdc2, 0x000008aab98b3f60, 0x000000405f19a420,
  0x0002feb200016ac3, 0x0002feb2000dfe5b, 0x00000871e1807d9d, 0x0000003ec10b1516,
  0x0002fd569a46750b, 0x0002fd569a5308a3, 0x0000083a99c84c1d, 0x0000003d2d952195,
  0x0002fc0b4e66bdda, 0x0002fc0b4e735172, 0x00000804d6616e84, 0x0000003ba46f5ca2,
  0x0002fad0516978d3, 0x0002fad051760c6b, 0x000007d08babecda, 0x0000003a2553450d,
  0x0002f9a5bc56dcfb, 0x0002f9a5bc637093, 0x0000079dae67a0c0, 0x00000038affc2e28,
  0x0002f88b863a073d, 0x0002f88b86469ad5, 0x0000076c33b28393, 0x0000003744272f95,
  0x0002f78184d8523c, 0x0002f78184e4e5d4, 0x0000073c110675d6, 0x00000035e1931c9b,
  0x0002f68774596dd7, 0x0002f6877466016f, 0x0000070d3c365bd6, 0x00000034880081f7,
  0x0002f59d04a6f6c0, 0x0002f59d04b38a58, 0x000006dfab6a960f, 0x000000333731a79b,
  0x0002f4c1e9f31794, 0x0002f4c1e9ffab2c, 0x000006b3551d0399, 0x00000031eeea9344,
  0x0002f3f5eceec3c4, 0x0002f3f5ecfb575c, 0x000006883014d9aa, 0x00000030aef10897,
  0x0002f338f70ee9c9, 0x0002f338f71b7d61, 0x0000065e3362a72a, 0x0000002f770c844a,
  0x0002f28b17f8e824, 0x0002f28b18057bbc, 0x00000635565cd3f4, 0x0000002e47063100,
  0x0002f1ec82aaa5dc, 0x0002f1ec82b73974, 0x0000060d909cd337, 0x0000002d1ea8d604,
  0x0002f15d82d315d5, 0x0002f15d82dfa96d, 0x000005e6d9fd1c91, 0x0000002bfdc0c17a,
  0x0002f0de6c97f388, 0x0002f0de6ca48720, 0x000005c12a97d847, 0x0000002ae41bb08c]

/-- The node `a = 7392` passes its test. -/
theorem periodNodeOk_node7392 : periodNodeOk periodBounds231 7392 = true := by
  cega

/-- The node `a = 7393` passes its test. -/
theorem periodNodeOk_node7393 : periodNodeOk periodBounds231 7393 = true := by
  cega

/-- The node `a = 7394` passes its test. -/
theorem periodNodeOk_node7394 : periodNodeOk periodBounds231 7394 = true := by
  cega

/-- The node `a = 7395` passes its test. -/
theorem periodNodeOk_node7395 : periodNodeOk periodBounds231 7395 = true := by
  cega

/-- The node `a = 7396` passes its test. -/
theorem periodNodeOk_node7396 : periodNodeOk periodBounds231 7396 = true := by
  cega

/-- The node `a = 7397` passes its test. -/
theorem periodNodeOk_node7397 : periodNodeOk periodBounds231 7397 = true := by
  cega

/-- The node `a = 7398` passes its test. -/
theorem periodNodeOk_node7398 : periodNodeOk periodBounds231 7398 = true := by
  cega

/-- The node `a = 7399` passes its test. -/
theorem periodNodeOk_node7399 : periodNodeOk periodBounds231 7399 = true := by
  cega

/-- The node `a = 7400` passes its test. -/
theorem periodNodeOk_node7400 : periodNodeOk periodBounds231 7400 = true := by
  cega

/-- The node `a = 7401` passes its test. -/
theorem periodNodeOk_node7401 : periodNodeOk periodBounds231 7401 = true := by
  cega

/-- The node `a = 7402` passes its test. -/
theorem periodNodeOk_node7402 : periodNodeOk periodBounds231 7402 = true := by
  cega

/-- The node `a = 7403` passes its test. -/
theorem periodNodeOk_node7403 : periodNodeOk periodBounds231 7403 = true := by
  cega

/-- The node `a = 7404` passes its test. -/
theorem periodNodeOk_node7404 : periodNodeOk periodBounds231 7404 = true := by
  cega

/-- The node `a = 7405` passes its test. -/
theorem periodNodeOk_node7405 : periodNodeOk periodBounds231 7405 = true := by
  cega

/-- The node `a = 7406` passes its test. -/
theorem periodNodeOk_node7406 : periodNodeOk periodBounds231 7406 = true := by
  cega

/-- The node `a = 7407` passes its test. -/
theorem periodNodeOk_node7407 : periodNodeOk periodBounds231 7407 = true := by
  cega

/-- The node `a = 7408` passes its test. -/
theorem periodNodeOk_node7408 : periodNodeOk periodBounds231 7408 = true := by
  cega

/-- The node `a = 7409` passes its test. -/
theorem periodNodeOk_node7409 : periodNodeOk periodBounds231 7409 = true := by
  cega

/-- The node `a = 7410` passes its test. -/
theorem periodNodeOk_node7410 : periodNodeOk periodBounds231 7410 = true := by
  cega

/-- The node `a = 7411` passes its test. -/
theorem periodNodeOk_node7411 : periodNodeOk periodBounds231 7411 = true := by
  cega

/-- The node `a = 7412` passes its test. -/
theorem periodNodeOk_node7412 : periodNodeOk periodBounds231 7412 = true := by
  cega

/-- The node `a = 7413` passes its test. -/
theorem periodNodeOk_node7413 : periodNodeOk periodBounds231 7413 = true := by
  cega

/-- The node `a = 7414` passes its test. -/
theorem periodNodeOk_node7414 : periodNodeOk periodBounds231 7414 = true := by
  cega

/-- The node `a = 7415` passes its test. -/
theorem periodNodeOk_node7415 : periodNodeOk periodBounds231 7415 = true := by
  cega

/-- The node `a = 7416` passes its test. -/
theorem periodNodeOk_node7416 : periodNodeOk periodBounds231 7416 = true := by
  cega

/-- The node `a = 7417` passes its test. -/
theorem periodNodeOk_node7417 : periodNodeOk periodBounds231 7417 = true := by
  cega

/-- The node `a = 7418` passes its test. -/
theorem periodNodeOk_node7418 : periodNodeOk periodBounds231 7418 = true := by
  cega

/-- The node `a = 7419` passes its test. -/
theorem periodNodeOk_node7419 : periodNodeOk periodBounds231 7419 = true := by
  cega

/-- The node `a = 7420` passes its test. -/
theorem periodNodeOk_node7420 : periodNodeOk periodBounds231 7420 = true := by
  cega

/-- The node `a = 7421` passes its test. -/
theorem periodNodeOk_node7421 : periodNodeOk periodBounds231 7421 = true := by
  cega

/-- The node `a = 7422` passes its test. -/
theorem periodNodeOk_node7422 : periodNodeOk periodBounds231 7422 = true := by
  cega

/-- The node `a = 7423` passes its test. -/
theorem periodNodeOk_node7423 : periodNodeOk periodBounds231 7423 = true := by
  cega

/-- The nodes `7392 ≤ a ≤ 7423` pass their tests. -/
theorem periodNodeOk_block231 (a : ℕ) (h₁ : 7392 ≤ a) (h₂ : a < 7424) :
    periodNodeOk periodBounds231 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7392, periodNodeOk_node7393, periodNodeOk_node7394, periodNodeOk_node7395,
    periodNodeOk_node7396, periodNodeOk_node7397, periodNodeOk_node7398, periodNodeOk_node7399,
    periodNodeOk_node7400, periodNodeOk_node7401, periodNodeOk_node7402, periodNodeOk_node7403,
    periodNodeOk_node7404, periodNodeOk_node7405, periodNodeOk_node7406, periodNodeOk_node7407,
    periodNodeOk_node7408, periodNodeOk_node7409, periodNodeOk_node7410, periodNodeOk_node7411,
    periodNodeOk_node7412, periodNodeOk_node7413, periodNodeOk_node7414, periodNodeOk_node7415,
    periodNodeOk_node7416, periodNodeOk_node7417, periodNodeOk_node7418, periodNodeOk_node7419,
    periodNodeOk_node7420, periodNodeOk_node7421, periodNodeOk_node7422, periodNodeOk_node7423]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
