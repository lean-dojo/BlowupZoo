/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes119
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4192 to 4223 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4192 ≤ a ≤ 4223`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `119` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds131`: the stored words of the 32 nodes.
* `periodNodeOk_node4192` to `periodNodeOk_node4223`: one node each.
* `periodNodeOk_block131`: the 32 nodes together.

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

/-- The stored words of the nodes `4192` to `4223`: four words of 64 bits a node, a node a line. -/
def periodBounds131 : List ℕ := [
  0x002806cd1d586093, 0x002806cd1d64f42b, 0x0000000313827029, 0x0000000030d19e2a,
  0x0027e115f38e40b5, 0x0027e115f39ad44d, 0x000000032326aa83, 0x00000000316b9e3a,
  0x0027bc203f04b8d8, 0x0027bc203f114c70, 0x0000000332f642e5, 0x0000000032058459,
  0x002797fa29f51b46, 0x002797fa2a01aede, 0x0000000342f1797d, 0x00000000329f683e,
  0x002774b2b9a68194, 0x002774b2b9b3152c, 0x000000035318dcf1, 0x0000000033397214,
  0x00275257f3d08ebe, 0x00275257f3dd2256, 0x00000003636d2197, 0x0000000033d3d01b,
  0x002730f53962a88b, 0x002730f5396f3c23, 0x0000000373eef02f, 0x00000000346eab24,
  0x002710922d10cc2b, 0x002710922d1d5fc3, 0x00000003849eb6c6, 0x00000000350a1c5f,
  0x0026f13253c6dffe, 0x0026f13253d37396, 0x00000003957c85e9, 0x0000000035a626b1,
  0x0026d2d56ffd8a41, 0x0026d2d5700a1dd9, 0x00000003a6880183, 0x000000003642b4e8,
  0x0026b5787171f0fd, 0x0026b578717e8495, 0x00000003b7c06881, 0x0000000036df9d15,
  0x00269916b8057e17, 0x00269916b81211af, 0x00000003c924b182, 0x00000000377ca85a,
  0x00267dab5de574e1, 0x00267dab5df20879, 0x00000003dab3b633, 0x0000000038199d70,
  0x0026633242ef5fe7, 0x0026633242fbf37f, 0x00000003ec6c63fa, 0x0000000038b64b9e,
  0x002649a8a77f17c0, 0x002649a8a78bab58, 0x00000003fe4de74e, 0x00000000395293bf,
  0x0026310d42c3c42e, 0x0026310d42d057c6, 0x000000041057c85f, 0x0000000039ee6d56,
  0x0026195fe14371af, 0x0026195fe1500547, 0x000000042289f2f9, 0x000000003a89e68e,
  0x002602a0b30b271e, 0x002602a0b317bab6, 0x0000000434e4a81d, 0x000000003b251f4c,
  0x0025eccf7f3ab187, 0x0025eccf7f47451f, 0x0000000447685c96, 0x000000003bc04060,
  0x0025d7eaf13cbf31, 0x0025d7eaf14952c9, 0x000000045a158c0a, 0x000000003c5b70f2,
  0x0025c3f025545ff5, 0x0025c3f02560f38d, 0x000000046cec8a32, 0x000000003cf6cc6f,
  0x0025b0da84826501, 0x0025b0da848ef899, 0x000000047fed5c60, 0x000000003d925b1f,
  0x00259ea3ea7e4d38, 0x00259ea3ea8ae0d0, 0x000000049317a370, 0x000000003e2e0ef6,
  0x00258d450115a2ef, 0x00258d4501223687, 0x00000004a66a9acf, 0x000000003ec9c531,
  0x00257cb5b4eab338, 0x00257cb5b4f746d0, 0x00000004b9e52c9d, 0x000000003f654c63,
  0x00256ceda7a84466, 0x00256ceda7b4d7fe, 0x00000004cd86167c, 0x0000000040006da5,
  0x00255de489786485, 0x00255de48984f81d, 0x00000004e14c1708, 0x00000000409af6e1,
  0x00254f924cee76bc, 0x00254f924cfb0a54, 0x00000004f5361a14, 0x000000004134c3fb,
  0x002541ef33b96f26, 0x002541ef33c602be, 0x0000000509435a25, 0x0000000041cdc4dc,
  0x002534f3bd03d95a, 0x002534f3bd106cf2, 0x000000051d736ffa, 0x000000004265ff01,
  0x00252898858ab7d1, 0x0025289885974b69, 0x0000000531c64cfd, 0x0000000042fd8a4c,
  0x00251cd62ababe7a, 0x00251cd62ac75212, 0x00000005463c2202, 0x00000000439489ca]

/-- The node `a = 4192` passes its test. -/
theorem periodNodeOk_node4192 : periodNodeOk periodBounds131 4192 = true := by
  cega

/-- The node `a = 4193` passes its test. -/
theorem periodNodeOk_node4193 : periodNodeOk periodBounds131 4193 = true := by
  cega

/-- The node `a = 4194` passes its test. -/
theorem periodNodeOk_node4194 : periodNodeOk periodBounds131 4194 = true := by
  cega

/-- The node `a = 4195` passes its test. -/
theorem periodNodeOk_node4195 : periodNodeOk periodBounds131 4195 = true := by
  cega

/-- The node `a = 4196` passes its test. -/
theorem periodNodeOk_node4196 : periodNodeOk periodBounds131 4196 = true := by
  cega

/-- The node `a = 4197` passes its test. -/
theorem periodNodeOk_node4197 : periodNodeOk periodBounds131 4197 = true := by
  cega

/-- The node `a = 4198` passes its test. -/
theorem periodNodeOk_node4198 : periodNodeOk periodBounds131 4198 = true := by
  cega

/-- The node `a = 4199` passes its test. -/
theorem periodNodeOk_node4199 : periodNodeOk periodBounds131 4199 = true := by
  cega

/-- The node `a = 4200` passes its test. -/
theorem periodNodeOk_node4200 : periodNodeOk periodBounds131 4200 = true := by
  cega

/-- The node `a = 4201` passes its test. -/
theorem periodNodeOk_node4201 : periodNodeOk periodBounds131 4201 = true := by
  cega

/-- The node `a = 4202` passes its test. -/
theorem periodNodeOk_node4202 : periodNodeOk periodBounds131 4202 = true := by
  cega

/-- The node `a = 4203` passes its test. -/
theorem periodNodeOk_node4203 : periodNodeOk periodBounds131 4203 = true := by
  cega

/-- The node `a = 4204` passes its test. -/
theorem periodNodeOk_node4204 : periodNodeOk periodBounds131 4204 = true := by
  cega

/-- The node `a = 4205` passes its test. -/
theorem periodNodeOk_node4205 : periodNodeOk periodBounds131 4205 = true := by
  cega

/-- The node `a = 4206` passes its test. -/
theorem periodNodeOk_node4206 : periodNodeOk periodBounds131 4206 = true := by
  cega

/-- The node `a = 4207` passes its test. -/
theorem periodNodeOk_node4207 : periodNodeOk periodBounds131 4207 = true := by
  cega

/-- The node `a = 4208` passes its test. -/
theorem periodNodeOk_node4208 : periodNodeOk periodBounds131 4208 = true := by
  cega

/-- The node `a = 4209` passes its test. -/
theorem periodNodeOk_node4209 : periodNodeOk periodBounds131 4209 = true := by
  cega

/-- The node `a = 4210` passes its test. -/
theorem periodNodeOk_node4210 : periodNodeOk periodBounds131 4210 = true := by
  cega

/-- The node `a = 4211` passes its test. -/
theorem periodNodeOk_node4211 : periodNodeOk periodBounds131 4211 = true := by
  cega

/-- The node `a = 4212` passes its test. -/
theorem periodNodeOk_node4212 : periodNodeOk periodBounds131 4212 = true := by
  cega

/-- The node `a = 4213` passes its test. -/
theorem periodNodeOk_node4213 : periodNodeOk periodBounds131 4213 = true := by
  cega

/-- The node `a = 4214` passes its test. -/
theorem periodNodeOk_node4214 : periodNodeOk periodBounds131 4214 = true := by
  cega

/-- The node `a = 4215` passes its test. -/
theorem periodNodeOk_node4215 : periodNodeOk periodBounds131 4215 = true := by
  cega

/-- The node `a = 4216` passes its test. -/
theorem periodNodeOk_node4216 : periodNodeOk periodBounds131 4216 = true := by
  cega

/-- The node `a = 4217` passes its test. -/
theorem periodNodeOk_node4217 : periodNodeOk periodBounds131 4217 = true := by
  cega

/-- The node `a = 4218` passes its test. -/
theorem periodNodeOk_node4218 : periodNodeOk periodBounds131 4218 = true := by
  cega

/-- The node `a = 4219` passes its test. -/
theorem periodNodeOk_node4219 : periodNodeOk periodBounds131 4219 = true := by
  cega

/-- The node `a = 4220` passes its test. -/
theorem periodNodeOk_node4220 : periodNodeOk periodBounds131 4220 = true := by
  cega

/-- The node `a = 4221` passes its test. -/
theorem periodNodeOk_node4221 : periodNodeOk periodBounds131 4221 = true := by
  cega

/-- The node `a = 4222` passes its test. -/
theorem periodNodeOk_node4222 : periodNodeOk periodBounds131 4222 = true := by
  cega

/-- The node `a = 4223` passes its test. -/
theorem periodNodeOk_node4223 : periodNodeOk periodBounds131 4223 = true := by
  cega

/-- The nodes `4192 ≤ a ≤ 4223` pass their tests. -/
theorem periodNodeOk_block131 (a : ℕ) (h₁ : 4192 ≤ a) (h₂ : a < 4224) :
    periodNodeOk periodBounds131 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4192, periodNodeOk_node4193, periodNodeOk_node4194, periodNodeOk_node4195,
    periodNodeOk_node4196, periodNodeOk_node4197, periodNodeOk_node4198, periodNodeOk_node4199,
    periodNodeOk_node4200, periodNodeOk_node4201, periodNodeOk_node4202, periodNodeOk_node4203,
    periodNodeOk_node4204, periodNodeOk_node4205, periodNodeOk_node4206, periodNodeOk_node4207,
    periodNodeOk_node4208, periodNodeOk_node4209, periodNodeOk_node4210, periodNodeOk_node4211,
    periodNodeOk_node4212, periodNodeOk_node4213, periodNodeOk_node4214, periodNodeOk_node4215,
    periodNodeOk_node4216, periodNodeOk_node4217, periodNodeOk_node4218, periodNodeOk_node4219,
    periodNodeOk_node4220, periodNodeOk_node4221, periodNodeOk_node4222, periodNodeOk_node4223]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
