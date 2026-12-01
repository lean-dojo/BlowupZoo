/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes56
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2176 to 2207 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2176 ≤ a ≤ 2207`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `56` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds68`: the stored words of the 32 nodes.
* `periodNodeOk_node2176` to `periodNodeOk_node2207`: one node each.
* `periodNodeOk_block68`: the 32 nodes together.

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

/-- The stored words of the nodes `2176` to `2207`: four words of 64 bits a node, a node a line. -/
def periodBounds68 : List ℕ := [
  0x00000016d077e37e, 0x00000016d0847716, 0x000000000045719e, 0x00000000003ee1f4,
  0x000000171bb22c9b, 0x000000171bbec033, 0x000000000045ae84, 0x00000000003ee1f4,
  0x0000001767ed67f1, 0x0000001767f9fb89, 0x000000000045ed27, 0x00000000003ee1f4,
  0x00000017b51de16b, 0x00000017b52a7503, 0x0000000000462dd3, 0x00000000003ee1f4,
  0x000000180325647c, 0x000000180331f814, 0x00000000004670d1, 0x00000000003ee1f4,
  0x0000001851d9b4e5, 0x0000001851e6487d, 0x000000000046b65b, 0x00000000003ee1f4,
  0x00000018a10dcf66, 0x00000018a11a62fe, 0x000000000046fe8e, 0x00000000003ee1f4,
  0x00000018f09bfdfe, 0x00000018f0a89196, 0x000000000047496a, 0x00000000003ee1f4,
  0x00000019406e9014, 0x00000019407b23ac, 0x00000000004796d0, 0x00000000003ee1f4,
  0x0000001990854481, 0x000000199091d819, 0x000000000047e68b, 0x00000000003ee1f4,
  0x00000019e0f62075, 0x00000019e102b40e, 0x0000000000483861, 0x00000000003ee1f4,
  0x0000001a31e968f1, 0x0000001a31f5fc8a, 0x0000000000488c1f, 0x00000000003ee1f4,
  0x0000001a8391863f, 0x0000001a839e19d7, 0x000000000048e1a9, 0x00000000003ee1f4,
  0x0000001ad6208465, 0x0000001ad62d17fd, 0x0000000000493906, 0x00000000003ee1f4,
  0x0000001b29bd7263, 0x0000001b29ca05fb, 0x0000000000499263, 0x00000000003ee1f4,
  0x0000001b7e7bf36b, 0x0000001b7e888703, 0x000000000049ee09, 0x00000000003ee1f4,
  0x0000001bd457e45d, 0x0000001bd46477f5, 0x00000000004a4c57, 0x00000000003ee1f4,
  0x0000001c2b361cbd, 0x0000001c2b42b055, 0x00000000004aadad, 0x00000000003ee1f4,
  0x0000001c82ea3b83, 0x0000001c82f6cf1b, 0x00000000004b125a, 0x00000000003ee1f4,
  0x0000001cdb4057a2, 0x0000001cdb4ceb3a, 0x00000000004b7a90, 0x00000000003ee1f4,
  0x0000001d34088d5a, 0x0000001d341520f2, 0x00000000004be657, 0x00000000003ee1f4,
  0x0000001d8d21ed0f, 0x0000001d8d2e80a7, 0x00000000004c5594, 0x00000000003ee1f4,
  0x0000001de68262f4, 0x0000001de68ef68c, 0x00000000004cc80e, 0x00000000003ee1f4,
  0x0000001e4039c99f, 0x0000001e40465d37, 0x00000000004d3d7a, 0x00000000003ee1f4,
  0x0000001e9a6f5f07, 0x0000001e9a7bf29f, 0x00000000004db596, 0x00000000003ee1f4,
  0x0000001ef55a0ca5, 0x0000001ef566a03d, 0x00000000004e3034, 0x00000000003ee1f4,
  0x0000001f51351a75, 0x0000001f5141ae0d, 0x00000000004ead51, 0x00000000003ee1f4,
  0x0000001fae33b654, 0x0000001fae4049ec, 0x00000000004f2d15, 0x00000000003ee1f4,
  0x000000200c760572, 0x000000200c82990a, 0x00000000004fafd5, 0x00000000003ee1f4,
  0x000000206c022a44, 0x000000206c0ebddc, 0x00000000005035ff, 0x00000000003ee1f4,
  0x00000020ccc2d6b6, 0x00000020cccf6a4e, 0x000000000050c00b, 0x00000000003ee1f4,
  0x000000212e8bd50a, 0x000000212e9868a2, 0x0000000000514e65, 0x00000000003ee1f4]

/-- The node `a = 2176` passes its test. -/
theorem periodNodeOk_node2176 : periodNodeOk periodBounds68 2176 = true := by
  cega

/-- The node `a = 2177` passes its test. -/
theorem periodNodeOk_node2177 : periodNodeOk periodBounds68 2177 = true := by
  cega

/-- The node `a = 2178` passes its test. -/
theorem periodNodeOk_node2178 : periodNodeOk periodBounds68 2178 = true := by
  cega

/-- The node `a = 2179` passes its test. -/
theorem periodNodeOk_node2179 : periodNodeOk periodBounds68 2179 = true := by
  cega

/-- The node `a = 2180` passes its test. -/
theorem periodNodeOk_node2180 : periodNodeOk periodBounds68 2180 = true := by
  cega

/-- The node `a = 2181` passes its test. -/
theorem periodNodeOk_node2181 : periodNodeOk periodBounds68 2181 = true := by
  cega

/-- The node `a = 2182` passes its test. -/
theorem periodNodeOk_node2182 : periodNodeOk periodBounds68 2182 = true := by
  cega

/-- The node `a = 2183` passes its test. -/
theorem periodNodeOk_node2183 : periodNodeOk periodBounds68 2183 = true := by
  cega

/-- The node `a = 2184` passes its test. -/
theorem periodNodeOk_node2184 : periodNodeOk periodBounds68 2184 = true := by
  cega

/-- The node `a = 2185` passes its test. -/
theorem periodNodeOk_node2185 : periodNodeOk periodBounds68 2185 = true := by
  cega

/-- The node `a = 2186` passes its test. -/
theorem periodNodeOk_node2186 : periodNodeOk periodBounds68 2186 = true := by
  cega

/-- The node `a = 2187` passes its test. -/
theorem periodNodeOk_node2187 : periodNodeOk periodBounds68 2187 = true := by
  cega

/-- The node `a = 2188` passes its test. -/
theorem periodNodeOk_node2188 : periodNodeOk periodBounds68 2188 = true := by
  cega

/-- The node `a = 2189` passes its test. -/
theorem periodNodeOk_node2189 : periodNodeOk periodBounds68 2189 = true := by
  cega

/-- The node `a = 2190` passes its test. -/
theorem periodNodeOk_node2190 : periodNodeOk periodBounds68 2190 = true := by
  cega

/-- The node `a = 2191` passes its test. -/
theorem periodNodeOk_node2191 : periodNodeOk periodBounds68 2191 = true := by
  cega

/-- The node `a = 2192` passes its test. -/
theorem periodNodeOk_node2192 : periodNodeOk periodBounds68 2192 = true := by
  cega

/-- The node `a = 2193` passes its test. -/
theorem periodNodeOk_node2193 : periodNodeOk periodBounds68 2193 = true := by
  cega

/-- The node `a = 2194` passes its test. -/
theorem periodNodeOk_node2194 : periodNodeOk periodBounds68 2194 = true := by
  cega

/-- The node `a = 2195` passes its test. -/
theorem periodNodeOk_node2195 : periodNodeOk periodBounds68 2195 = true := by
  cega

/-- The node `a = 2196` passes its test. -/
theorem periodNodeOk_node2196 : periodNodeOk periodBounds68 2196 = true := by
  cega

/-- The node `a = 2197` passes its test. -/
theorem periodNodeOk_node2197 : periodNodeOk periodBounds68 2197 = true := by
  cega

/-- The node `a = 2198` passes its test. -/
theorem periodNodeOk_node2198 : periodNodeOk periodBounds68 2198 = true := by
  cega

/-- The node `a = 2199` passes its test. -/
theorem periodNodeOk_node2199 : periodNodeOk periodBounds68 2199 = true := by
  cega

/-- The node `a = 2200` passes its test. -/
theorem periodNodeOk_node2200 : periodNodeOk periodBounds68 2200 = true := by
  cega

/-- The node `a = 2201` passes its test. -/
theorem periodNodeOk_node2201 : periodNodeOk periodBounds68 2201 = true := by
  cega

/-- The node `a = 2202` passes its test. -/
theorem periodNodeOk_node2202 : periodNodeOk periodBounds68 2202 = true := by
  cega

/-- The node `a = 2203` passes its test. -/
theorem periodNodeOk_node2203 : periodNodeOk periodBounds68 2203 = true := by
  cega

/-- The node `a = 2204` passes its test. -/
theorem periodNodeOk_node2204 : periodNodeOk periodBounds68 2204 = true := by
  cega

/-- The node `a = 2205` passes its test. -/
theorem periodNodeOk_node2205 : periodNodeOk periodBounds68 2205 = true := by
  cega

/-- The node `a = 2206` passes its test. -/
theorem periodNodeOk_node2206 : periodNodeOk periodBounds68 2206 = true := by
  cega

/-- The node `a = 2207` passes its test. -/
theorem periodNodeOk_node2207 : periodNodeOk periodBounds68 2207 = true := by
  cega

/-- The nodes `2176 ≤ a ≤ 2207` pass their tests. -/
theorem periodNodeOk_block68 (a : ℕ) (h₁ : 2176 ≤ a) (h₂ : a < 2208) :
    periodNodeOk periodBounds68 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2176, periodNodeOk_node2177, periodNodeOk_node2178, periodNodeOk_node2179,
    periodNodeOk_node2180, periodNodeOk_node2181, periodNodeOk_node2182, periodNodeOk_node2183,
    periodNodeOk_node2184, periodNodeOk_node2185, periodNodeOk_node2186, periodNodeOk_node2187,
    periodNodeOk_node2188, periodNodeOk_node2189, periodNodeOk_node2190, periodNodeOk_node2191,
    periodNodeOk_node2192, periodNodeOk_node2193, periodNodeOk_node2194, periodNodeOk_node2195,
    periodNodeOk_node2196, periodNodeOk_node2197, periodNodeOk_node2198, periodNodeOk_node2199,
    periodNodeOk_node2200, periodNodeOk_node2201, periodNodeOk_node2202, periodNodeOk_node2203,
    periodNodeOk_node2204, periodNodeOk_node2205, periodNodeOk_node2206, periodNodeOk_node2207]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
