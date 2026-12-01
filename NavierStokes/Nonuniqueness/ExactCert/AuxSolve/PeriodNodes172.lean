/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes160
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5504 to 5535 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5504 ≤ a ≤ 5535`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `160` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds172`: the stored words of the 32 nodes.
* `periodNodeOk_node5504` to `periodNodeOk_node5535`: one node each.
* `periodNodeOk_block172`: the 32 nodes together.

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

/-- The stored words of the nodes `5504` to `5535`: four words of 64 bits a node, a node a line. -/
def periodBounds172 : List ℕ := [
  0x00000116f0714379, 0x00000116f07dd711, 0x00000000275e5936, 0x00000000003ee27d,
  0x000001158149a320, 0x00000115815636b8, 0x0000000026c36c2a, 0x00000000003ee279,
  0x000001141322c4ca, 0x00000114132f5862, 0x00000000262b0349, 0x00000000003ee275,
  0x00000112a70e286d, 0x00000112a71abc05, 0x0000000025951376, 0x00000000003ee271,
  0x000001113dfe78ad, 0x000001113e0b0c45, 0x0000000025018daf, 0x00000000003ee26e,
  0x0000010fd892ab6d, 0x0000010fd89f3f05, 0x000000002470601b, 0x00000000003ee26b,
  0x0000010e76f3724f, 0x0000010e770005e7, 0x0000000023e177b6, 0x00000000003ee267,
  0x0000010d18ca7b4e, 0x0000010d18d70ee6, 0x000000002354c252, 0x00000000003ee264,
  0x0000010bbd55820c, 0x0000010bbd6215a4, 0x0000000022ca305f, 0x00000000003ee260,
  0x0000010a63910f94, 0x0000010a639da32c, 0x000000002241b62a, 0x00000000003ee25c,
  0x000001090a7165a2, 0x000001090a7df93a, 0x0000000021bb4c49, 0x00000000003ee259,
  0x00000107b11cd313, 0x00000107b12966ab, 0x000000002136ef21, 0x00000000003ee255,
  0x00000106571a72c3, 0x000001065727065b, 0x0000000020b49da0, 0x00000000003ee251,
  0x00000104fc6b2893, 0x00000104fc77bc2b, 0x000000002034577a, 0x00000000003ee24e,
  0x00000103a187c391, 0x00000103a1945729, 0x000000001fb61b4c, 0x00000000003ee24b,
  0x0000010247452aa2, 0x000001024751be3a, 0x000000001f39e50c, 0x00000000003ee248,
  0x00000100eea4fd94, 0x00000100eeb1912c, 0x000000001ebfad17, 0x00000000003ee246,
  0x000000ff989d08fc, 0x000000ff98a99c94, 0x000000001e47681d, 0x00000000003ee244,
  0x000000fe45e1ac51, 0x000000fe45ee3fe9, 0x000000001dd107d9, 0x00000000003ee241,
  0x000000fcf6bea456, 0x000000fcf6cb37ee, 0x000000001d5c7c7c, 0x00000000003ee23f,
  0x000000fbab06add3, 0x000000fbab13416b, 0x000000001ce9b66d, 0x00000000003ee23d,
  0x000000fa621d9faf, 0x000000fa622a3347, 0x000000001c78a801, 0x00000000003ee23b,
  0x000000f91b1ad50e, 0x000000f91b2768a6, 0x000000001c0946c3, 0x00000000003ee238,
  0x000000f7d4fc4834, 0x000000f7d508dbcc, 0x000000001b9b8c15, 0x00000000003ee236,
  0x000000f68edeee88, 0x000000f68eeb8220, 0x000000001b2f74f8, 0x00000000003ee233,
  0x000000f5482fc022, 0x000000f5483c53ba, 0x000000001ac50111, 0x00000000003ee231,
  0x000000f400caa72d, 0x000000f400d73ac5, 0x000000001a5c3130, 0x00000000003ee22f,
  0x000000f2b900d69d, 0x000000f2b90d6a35, 0x0000000019f50595, 0x00000000003ee22d,
  0x000000f17185973e, 0x000000f171922ad6, 0x00000000198f7c70, 0x00000000003ee22b,
  0x000000f02b461e30, 0x000000f02b52b1c8, 0x00000000192b90d3, 0x00000000003ee229,
  0x000000eee735513c, 0x000000eee741e4d4, 0x0000000018c93a68, 0x00000000003ee228,
  0x000000eda616bb93, 0x000000eda6234f2b, 0x0000000018686de7, 0x00000000003ee226]

/-- The node `a = 5504` passes its test. -/
theorem periodNodeOk_node5504 : periodNodeOk periodBounds172 5504 = true := by
  cega

/-- The node `a = 5505` passes its test. -/
theorem periodNodeOk_node5505 : periodNodeOk periodBounds172 5505 = true := by
  cega

/-- The node `a = 5506` passes its test. -/
theorem periodNodeOk_node5506 : periodNodeOk periodBounds172 5506 = true := by
  cega

/-- The node `a = 5507` passes its test. -/
theorem periodNodeOk_node5507 : periodNodeOk periodBounds172 5507 = true := by
  cega

/-- The node `a = 5508` passes its test. -/
theorem periodNodeOk_node5508 : periodNodeOk periodBounds172 5508 = true := by
  cega

/-- The node `a = 5509` passes its test. -/
theorem periodNodeOk_node5509 : periodNodeOk periodBounds172 5509 = true := by
  cega

/-- The node `a = 5510` passes its test. -/
theorem periodNodeOk_node5510 : periodNodeOk periodBounds172 5510 = true := by
  cega

/-- The node `a = 5511` passes its test. -/
theorem periodNodeOk_node5511 : periodNodeOk periodBounds172 5511 = true := by
  cega

/-- The node `a = 5512` passes its test. -/
theorem periodNodeOk_node5512 : periodNodeOk periodBounds172 5512 = true := by
  cega

/-- The node `a = 5513` passes its test. -/
theorem periodNodeOk_node5513 : periodNodeOk periodBounds172 5513 = true := by
  cega

/-- The node `a = 5514` passes its test. -/
theorem periodNodeOk_node5514 : periodNodeOk periodBounds172 5514 = true := by
  cega

/-- The node `a = 5515` passes its test. -/
theorem periodNodeOk_node5515 : periodNodeOk periodBounds172 5515 = true := by
  cega

/-- The node `a = 5516` passes its test. -/
theorem periodNodeOk_node5516 : periodNodeOk periodBounds172 5516 = true := by
  cega

/-- The node `a = 5517` passes its test. -/
theorem periodNodeOk_node5517 : periodNodeOk periodBounds172 5517 = true := by
  cega

/-- The node `a = 5518` passes its test. -/
theorem periodNodeOk_node5518 : periodNodeOk periodBounds172 5518 = true := by
  cega

/-- The node `a = 5519` passes its test. -/
theorem periodNodeOk_node5519 : periodNodeOk periodBounds172 5519 = true := by
  cega

/-- The node `a = 5520` passes its test. -/
theorem periodNodeOk_node5520 : periodNodeOk periodBounds172 5520 = true := by
  cega

/-- The node `a = 5521` passes its test. -/
theorem periodNodeOk_node5521 : periodNodeOk periodBounds172 5521 = true := by
  cega

/-- The node `a = 5522` passes its test. -/
theorem periodNodeOk_node5522 : periodNodeOk periodBounds172 5522 = true := by
  cega

/-- The node `a = 5523` passes its test. -/
theorem periodNodeOk_node5523 : periodNodeOk periodBounds172 5523 = true := by
  cega

/-- The node `a = 5524` passes its test. -/
theorem periodNodeOk_node5524 : periodNodeOk periodBounds172 5524 = true := by
  cega

/-- The node `a = 5525` passes its test. -/
theorem periodNodeOk_node5525 : periodNodeOk periodBounds172 5525 = true := by
  cega

/-- The node `a = 5526` passes its test. -/
theorem periodNodeOk_node5526 : periodNodeOk periodBounds172 5526 = true := by
  cega

/-- The node `a = 5527` passes its test. -/
theorem periodNodeOk_node5527 : periodNodeOk periodBounds172 5527 = true := by
  cega

/-- The node `a = 5528` passes its test. -/
theorem periodNodeOk_node5528 : periodNodeOk periodBounds172 5528 = true := by
  cega

/-- The node `a = 5529` passes its test. -/
theorem periodNodeOk_node5529 : periodNodeOk periodBounds172 5529 = true := by
  cega

/-- The node `a = 5530` passes its test. -/
theorem periodNodeOk_node5530 : periodNodeOk periodBounds172 5530 = true := by
  cega

/-- The node `a = 5531` passes its test. -/
theorem periodNodeOk_node5531 : periodNodeOk periodBounds172 5531 = true := by
  cega

/-- The node `a = 5532` passes its test. -/
theorem periodNodeOk_node5532 : periodNodeOk periodBounds172 5532 = true := by
  cega

/-- The node `a = 5533` passes its test. -/
theorem periodNodeOk_node5533 : periodNodeOk periodBounds172 5533 = true := by
  cega

/-- The node `a = 5534` passes its test. -/
theorem periodNodeOk_node5534 : periodNodeOk periodBounds172 5534 = true := by
  cega

/-- The node `a = 5535` passes its test. -/
theorem periodNodeOk_node5535 : periodNodeOk periodBounds172 5535 = true := by
  cega

/-- The nodes `5504 ≤ a ≤ 5535` pass their tests. -/
theorem periodNodeOk_block172 (a : ℕ) (h₁ : 5504 ≤ a) (h₂ : a < 5536) :
    periodNodeOk periodBounds172 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5504, periodNodeOk_node5505, periodNodeOk_node5506, periodNodeOk_node5507,
    periodNodeOk_node5508, periodNodeOk_node5509, periodNodeOk_node5510, periodNodeOk_node5511,
    periodNodeOk_node5512, periodNodeOk_node5513, periodNodeOk_node5514, periodNodeOk_node5515,
    periodNodeOk_node5516, periodNodeOk_node5517, periodNodeOk_node5518, periodNodeOk_node5519,
    periodNodeOk_node5520, periodNodeOk_node5521, periodNodeOk_node5522, periodNodeOk_node5523,
    periodNodeOk_node5524, periodNodeOk_node5525, periodNodeOk_node5526, periodNodeOk_node5527,
    periodNodeOk_node5528, periodNodeOk_node5529, periodNodeOk_node5530, periodNodeOk_node5531,
    periodNodeOk_node5532, periodNodeOk_node5533, periodNodeOk_node5534, periodNodeOk_node5535]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
