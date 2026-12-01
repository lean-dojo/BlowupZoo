/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes161
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5536 to 5567 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5536 ≤ a ≤ 5567`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `161` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds173`: the stored words of the 32 nodes.
* `periodNodeOk_node5536` to `periodNodeOk_node5567`: one node each.
* `periodNodeOk_block173`: the 32 nodes together.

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

/-- The stored words of the nodes `5536` to `5567`: four words of 64 bits a node, a node a line. -/
def periodBounds173 : List ℕ := [
  0x000000ec685408a5, 0x000000ec68609c3d, 0x0000000018091e35, 0x00000000003ee225,
  0x000000eb2de6259e, 0x000000eb2df2b936, 0x0000000017ab3deb, 0x00000000003ee223,
  0x000000e9f6570762, 0x000000e9f6639afa, 0x00000000174ec0f5, 0x00000000003ee222,
  0x000000e8c0dbbf0b, 0x000000e8c0e852a3, 0x0000000016f39dd9, 0x00000000003ee220,
  0x000000e78c811d57, 0x000000e78c8db0ef, 0x000000001699ce7f, 0x00000000003ee21f,
  0x000000e65860ee08, 0x000000e6586d81a0, 0x000000001641502d, 0x00000000003ee21d,
  0x000000e523d3e58b, 0x000000e523e07923, 0x0000000015ea22dd, 0x00000000003ee21c,
  0x000000e3ee953978, 0x000000e3eea1cd10, 0x00000000159447f6, 0x00000000003ee21a,
  0x000000e2b8d044e3, 0x000000e2b8dcd87b, 0x00000000153fc0cc, 0x00000000003ee219,
  0x000000e183159eab, 0x000000e183223243, 0x0000000014ec8d2a, 0x00000000003ee217,
  0x000000e04e3a6988, 0x000000e04e46fd20, 0x00000000149aaa3b, 0x00000000003ee216,
  0x000000df1b293518, 0x000000df1b35c8b0, 0x00000000144a120f, 0x00000000003ee215,
  0x000000ddeaaeaa9b, 0x000000ddeabb3e33, 0x0000000013fabbdc, 0x00000000003ee214,
  0x000000dcbd4d035e, 0x000000dcbd5996f6, 0x0000000013ac9cd6, 0x00000000003ee213,
  0x000000db931fd2a7, 0x000000db932c663f, 0x00000000135fa97f, 0x00000000003ee213,
  0x000000da6bd63e99, 0x000000da6be2d231, 0x000000001313d723, 0x00000000003ee212,
  0x000000d946c4f3ab, 0x000000d946d18743, 0x0000000012c91d19, 0x00000000003ee211,
  0x000000d8230be2bc, 0x000000d823187654, 0x00000000127f75a3, 0x00000000003ee210,
  0x000000d6ffc762e1, 0x000000d6ffd3f67a, 0x000000001236de1a, 0x00000000003ee20f,
  0x000000d5dc41bc5e, 0x000000d5dc4e4ff6, 0x0000000011ef5683, 0x00000000003ee20d,
  0x000000d4b81a1f9b, 0x000000d4b826b333, 0x0000000011a8e086, 0x00000000003ee20c,
  0x000000d3935895d0, 0x000000d393652968, 0x0000000011637e18, 0x00000000003ee20b,
  0x000000d26e6addc3, 0x000000d26e77715b, 0x00000000111f3025, 0x00000000003ee20b,
  0x000000d14a0b471d, 0x000000d14a17dab5, 0x0000000010dbf56e, 0x00000000003ee20a,
  0x000000d027174cf8, 0x000000d02723e090, 0x000000001099c9f4, 0x00000000003ee209,
  0x000000cf065effde, 0x000000cf066b9376, 0x000000001058a702, 0x00000000003ee209,
  0x000000cde877b0fb, 0x000000cde8844493, 0x00000000101883c6, 0x00000000003ee208,
  0x000000cccd9b923c, 0x000000cccda825d4, 0x000000000fd95674, 0x00000000003ee208,
  0x000000cbb59d4443, 0x000000cbb5a9d7db, 0x000000000f9b158e, 0x00000000003ee207,
  0x000000ca9ff20ae1, 0x000000ca9ffe9e79, 0x000000000f5db926, 0x00000000003ee206,
  0x000000c98bd06daa, 0x000000c98bdd0142, 0x000000000f213bbd, 0x00000000003ee206,
  0x000000c8785c781b, 0x000000c878690bb3, 0x000000000ee59aa7, 0x00000000003ee205]

/-- The node `a = 5536` passes its test. -/
theorem periodNodeOk_node5536 : periodNodeOk periodBounds173 5536 = true := by
  cega

/-- The node `a = 5537` passes its test. -/
theorem periodNodeOk_node5537 : periodNodeOk periodBounds173 5537 = true := by
  cega

/-- The node `a = 5538` passes its test. -/
theorem periodNodeOk_node5538 : periodNodeOk periodBounds173 5538 = true := by
  cega

/-- The node `a = 5539` passes its test. -/
theorem periodNodeOk_node5539 : periodNodeOk periodBounds173 5539 = true := by
  cega

/-- The node `a = 5540` passes its test. -/
theorem periodNodeOk_node5540 : periodNodeOk periodBounds173 5540 = true := by
  cega

/-- The node `a = 5541` passes its test. -/
theorem periodNodeOk_node5541 : periodNodeOk periodBounds173 5541 = true := by
  cega

/-- The node `a = 5542` passes its test. -/
theorem periodNodeOk_node5542 : periodNodeOk periodBounds173 5542 = true := by
  cega

/-- The node `a = 5543` passes its test. -/
theorem periodNodeOk_node5543 : periodNodeOk periodBounds173 5543 = true := by
  cega

/-- The node `a = 5544` passes its test. -/
theorem periodNodeOk_node5544 : periodNodeOk periodBounds173 5544 = true := by
  cega

/-- The node `a = 5545` passes its test. -/
theorem periodNodeOk_node5545 : periodNodeOk periodBounds173 5545 = true := by
  cega

/-- The node `a = 5546` passes its test. -/
theorem periodNodeOk_node5546 : periodNodeOk periodBounds173 5546 = true := by
  cega

/-- The node `a = 5547` passes its test. -/
theorem periodNodeOk_node5547 : periodNodeOk periodBounds173 5547 = true := by
  cega

/-- The node `a = 5548` passes its test. -/
theorem periodNodeOk_node5548 : periodNodeOk periodBounds173 5548 = true := by
  cega

/-- The node `a = 5549` passes its test. -/
theorem periodNodeOk_node5549 : periodNodeOk periodBounds173 5549 = true := by
  cega

/-- The node `a = 5550` passes its test. -/
theorem periodNodeOk_node5550 : periodNodeOk periodBounds173 5550 = true := by
  cega

/-- The node `a = 5551` passes its test. -/
theorem periodNodeOk_node5551 : periodNodeOk periodBounds173 5551 = true := by
  cega

/-- The node `a = 5552` passes its test. -/
theorem periodNodeOk_node5552 : periodNodeOk periodBounds173 5552 = true := by
  cega

/-- The node `a = 5553` passes its test. -/
theorem periodNodeOk_node5553 : periodNodeOk periodBounds173 5553 = true := by
  cega

/-- The node `a = 5554` passes its test. -/
theorem periodNodeOk_node5554 : periodNodeOk periodBounds173 5554 = true := by
  cega

/-- The node `a = 5555` passes its test. -/
theorem periodNodeOk_node5555 : periodNodeOk periodBounds173 5555 = true := by
  cega

/-- The node `a = 5556` passes its test. -/
theorem periodNodeOk_node5556 : periodNodeOk periodBounds173 5556 = true := by
  cega

/-- The node `a = 5557` passes its test. -/
theorem periodNodeOk_node5557 : periodNodeOk periodBounds173 5557 = true := by
  cega

/-- The node `a = 5558` passes its test. -/
theorem periodNodeOk_node5558 : periodNodeOk periodBounds173 5558 = true := by
  cega

/-- The node `a = 5559` passes its test. -/
theorem periodNodeOk_node5559 : periodNodeOk periodBounds173 5559 = true := by
  cega

/-- The node `a = 5560` passes its test. -/
theorem periodNodeOk_node5560 : periodNodeOk periodBounds173 5560 = true := by
  cega

/-- The node `a = 5561` passes its test. -/
theorem periodNodeOk_node5561 : periodNodeOk periodBounds173 5561 = true := by
  cega

/-- The node `a = 5562` passes its test. -/
theorem periodNodeOk_node5562 : periodNodeOk periodBounds173 5562 = true := by
  cega

/-- The node `a = 5563` passes its test. -/
theorem periodNodeOk_node5563 : periodNodeOk periodBounds173 5563 = true := by
  cega

/-- The node `a = 5564` passes its test. -/
theorem periodNodeOk_node5564 : periodNodeOk periodBounds173 5564 = true := by
  cega

/-- The node `a = 5565` passes its test. -/
theorem periodNodeOk_node5565 : periodNodeOk periodBounds173 5565 = true := by
  cega

/-- The node `a = 5566` passes its test. -/
theorem periodNodeOk_node5566 : periodNodeOk periodBounds173 5566 = true := by
  cega

/-- The node `a = 5567` passes its test. -/
theorem periodNodeOk_node5567 : periodNodeOk periodBounds173 5567 = true := by
  cega

/-- The nodes `5536 ≤ a ≤ 5567` pass their tests. -/
theorem periodNodeOk_block173 (a : ℕ) (h₁ : 5536 ≤ a) (h₂ : a < 5568) :
    periodNodeOk periodBounds173 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5536, periodNodeOk_node5537, periodNodeOk_node5538, periodNodeOk_node5539,
    periodNodeOk_node5540, periodNodeOk_node5541, periodNodeOk_node5542, periodNodeOk_node5543,
    periodNodeOk_node5544, periodNodeOk_node5545, periodNodeOk_node5546, periodNodeOk_node5547,
    periodNodeOk_node5548, periodNodeOk_node5549, periodNodeOk_node5550, periodNodeOk_node5551,
    periodNodeOk_node5552, periodNodeOk_node5553, periodNodeOk_node5554, periodNodeOk_node5555,
    periodNodeOk_node5556, periodNodeOk_node5557, periodNodeOk_node5558, periodNodeOk_node5559,
    periodNodeOk_node5560, periodNodeOk_node5561, periodNodeOk_node5562, periodNodeOk_node5563,
    periodNodeOk_node5564, periodNodeOk_node5565, periodNodeOk_node5566, periodNodeOk_node5567]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
