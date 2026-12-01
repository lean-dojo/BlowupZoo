/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes57
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2208 to 2239 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2208 ≤ a ≤ 2239`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `57` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds69`: the stored words of the 32 nodes.
* `periodNodeOk_node2208` to `periodNodeOk_node2239`: one node each.
* `periodNodeOk_block69`: the 32 nodes together.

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

/-- The stored words of the nodes `2208` to `2239`: four words of 64 bits a node, a node a line. -/
def periodBounds69 : List ℕ := [
  0x000000219123a901, 0x0000002191303c99, 0x000000000051e156, 0x00000000003ee1f4,
  0x00000021f4504bad, 0x00000021f45cdf45, 0x00000000005278f9, 0x00000000003ee1f4,
  0x0000002257e44bfc, 0x0000002257f0df94, 0x000000000053153a, 0x00000000003ee1f4,
  0x00000022bbc9778c, 0x00000022bbd60b24, 0x000000000053b5da, 0x00000000003ee1f4,
  0x000000232006a7b4, 0x0000002320133b4c, 0x0000000000545a82, 0x00000000003ee1f4,
  0x0000002384bf51d6, 0x0000002384cbe56e, 0x00000000005502dc, 0x00000000003ee1f4,
  0x00000023ea2cd23e, 0x00000023ea3965d6, 0x000000000055aea7, 0x00000000003ee1f4,
  0x000000245092cb40, 0x00000024509f5ed8, 0x0000000000565dce, 0x00000000003ee1f4,
  0x00000024b8310e60, 0x00000024b83da1f8, 0x0000000000571074, 0x00000000003ee1f4,
  0x0000002521361a4a, 0x000000252142ade2, 0x000000000057c6f1, 0x00000000003ee1f4,
  0x000000258bb5239f, 0x000000258bc1b737, 0x00000000005881c5, 0x00000000003ee1f4,
  0x00000025f7a1e470, 0x00000025f7ae7808, 0x0000000000594184, 0x00000000003ee1f4,
  0x0000002664d33611, 0x0000002664dfc9a9, 0x00000000005a06b7, 0x00000000003ee1f4,
  0x00000026d30c0522, 0x00000026d31898ba, 0x00000000005ad1c7, 0x00000000003ee1f4,
  0x000000274208cd5c, 0x00000027421560f4, 0x00000000005ba2e6, 0x00000000003ee1f4,
  0x00000027b18ec573, 0x00000027b19b590b, 0x00000000005c7a0e, 0x00000000003ee1f4,
  0x0000002821797494, 0x000000282186082c, 0x00000000005d56ff, 0x00000000003ee1f4,
  0x0000002891c3b00b, 0x0000002891d043a3, 0x00000000005e3958, 0x00000000003ee1f4,
  0x000000290289ef4c, 0x00000029029682e4, 0x00000000005f20ac, 0x00000000003ee1f4,
  0x000000297405508c, 0x000000297411e424, 0x0000000000600ca3, 0x00000000003ee1f4,
  0x00000029e6804120, 0x00000029e68cd4b8, 0x000000000060fd13, 0x00000000003ee1f4,
  0x0000002a5a4728c2, 0x0000002a5a53bc5a, 0x000000000061f212, 0x00000000003ee1f4,
  0x0000002acf986159, 0x0000002acfa4f4f2, 0x000000000062ebf9, 0x00000000003ee1f4,
  0x0000002b4696f92e, 0x0000002b46a38cc6, 0x000000000063eb57, 0x00000000003ee1f4,
  0x0000002bbf432e5b, 0x0000002bbf4fc1f3, 0x000000000064f0da, 0x00000000003ee1f4,
  0x0000002c397a5f47, 0x0000002c3986f2df, 0x000000000065fd32, 0x00000000003ee1f4,
  0x0000002cb4fe9588, 0x0000002cb50b2920, 0x00000000006710eb, 0x00000000003ee1f4,
  0x0000002d31842c7f, 0x0000002d3190c017, 0x0000000000682c56, 0x00000000003ee1f4,
  0x0000002daec2bac5, 0x0000002daecf4e5d, 0x0000000000694f82, 0x00000000003ee1f4,
  0x0000002e2c85a083, 0x0000002e2c92341b, 0x00000000006a7a35, 0x00000000003ee1f4,
  0x0000002eaab89b28, 0x0000002eaac52ec0, 0x00000000006bac03, 0x00000000003ee1f4,
  0x0000002f296d8840, 0x0000002f297a1bd8, 0x00000000006ce46b, 0x00000000003ee1f4]

/-- The node `a = 2208` passes its test. -/
theorem periodNodeOk_node2208 : periodNodeOk periodBounds69 2208 = true := by
  cega

/-- The node `a = 2209` passes its test. -/
theorem periodNodeOk_node2209 : periodNodeOk periodBounds69 2209 = true := by
  cega

/-- The node `a = 2210` passes its test. -/
theorem periodNodeOk_node2210 : periodNodeOk periodBounds69 2210 = true := by
  cega

/-- The node `a = 2211` passes its test. -/
theorem periodNodeOk_node2211 : periodNodeOk periodBounds69 2211 = true := by
  cega

/-- The node `a = 2212` passes its test. -/
theorem periodNodeOk_node2212 : periodNodeOk periodBounds69 2212 = true := by
  cega

/-- The node `a = 2213` passes its test. -/
theorem periodNodeOk_node2213 : periodNodeOk periodBounds69 2213 = true := by
  cega

/-- The node `a = 2214` passes its test. -/
theorem periodNodeOk_node2214 : periodNodeOk periodBounds69 2214 = true := by
  cega

/-- The node `a = 2215` passes its test. -/
theorem periodNodeOk_node2215 : periodNodeOk periodBounds69 2215 = true := by
  cega

/-- The node `a = 2216` passes its test. -/
theorem periodNodeOk_node2216 : periodNodeOk periodBounds69 2216 = true := by
  cega

/-- The node `a = 2217` passes its test. -/
theorem periodNodeOk_node2217 : periodNodeOk periodBounds69 2217 = true := by
  cega

/-- The node `a = 2218` passes its test. -/
theorem periodNodeOk_node2218 : periodNodeOk periodBounds69 2218 = true := by
  cega

/-- The node `a = 2219` passes its test. -/
theorem periodNodeOk_node2219 : periodNodeOk periodBounds69 2219 = true := by
  cega

/-- The node `a = 2220` passes its test. -/
theorem periodNodeOk_node2220 : periodNodeOk periodBounds69 2220 = true := by
  cega

/-- The node `a = 2221` passes its test. -/
theorem periodNodeOk_node2221 : periodNodeOk periodBounds69 2221 = true := by
  cega

/-- The node `a = 2222` passes its test. -/
theorem periodNodeOk_node2222 : periodNodeOk periodBounds69 2222 = true := by
  cega

/-- The node `a = 2223` passes its test. -/
theorem periodNodeOk_node2223 : periodNodeOk periodBounds69 2223 = true := by
  cega

/-- The node `a = 2224` passes its test. -/
theorem periodNodeOk_node2224 : periodNodeOk periodBounds69 2224 = true := by
  cega

/-- The node `a = 2225` passes its test. -/
theorem periodNodeOk_node2225 : periodNodeOk periodBounds69 2225 = true := by
  cega

/-- The node `a = 2226` passes its test. -/
theorem periodNodeOk_node2226 : periodNodeOk periodBounds69 2226 = true := by
  cega

/-- The node `a = 2227` passes its test. -/
theorem periodNodeOk_node2227 : periodNodeOk periodBounds69 2227 = true := by
  cega

/-- The node `a = 2228` passes its test. -/
theorem periodNodeOk_node2228 : periodNodeOk periodBounds69 2228 = true := by
  cega

/-- The node `a = 2229` passes its test. -/
theorem periodNodeOk_node2229 : periodNodeOk periodBounds69 2229 = true := by
  cega

/-- The node `a = 2230` passes its test. -/
theorem periodNodeOk_node2230 : periodNodeOk periodBounds69 2230 = true := by
  cega

/-- The node `a = 2231` passes its test. -/
theorem periodNodeOk_node2231 : periodNodeOk periodBounds69 2231 = true := by
  cega

/-- The node `a = 2232` passes its test. -/
theorem periodNodeOk_node2232 : periodNodeOk periodBounds69 2232 = true := by
  cega

/-- The node `a = 2233` passes its test. -/
theorem periodNodeOk_node2233 : periodNodeOk periodBounds69 2233 = true := by
  cega

/-- The node `a = 2234` passes its test. -/
theorem periodNodeOk_node2234 : periodNodeOk periodBounds69 2234 = true := by
  cega

/-- The node `a = 2235` passes its test. -/
theorem periodNodeOk_node2235 : periodNodeOk periodBounds69 2235 = true := by
  cega

/-- The node `a = 2236` passes its test. -/
theorem periodNodeOk_node2236 : periodNodeOk periodBounds69 2236 = true := by
  cega

/-- The node `a = 2237` passes its test. -/
theorem periodNodeOk_node2237 : periodNodeOk periodBounds69 2237 = true := by
  cega

/-- The node `a = 2238` passes its test. -/
theorem periodNodeOk_node2238 : periodNodeOk periodBounds69 2238 = true := by
  cega

/-- The node `a = 2239` passes its test. -/
theorem periodNodeOk_node2239 : periodNodeOk periodBounds69 2239 = true := by
  cega

/-- The nodes `2208 ≤ a ≤ 2239` pass their tests. -/
theorem periodNodeOk_block69 (a : ℕ) (h₁ : 2208 ≤ a) (h₂ : a < 2240) :
    periodNodeOk periodBounds69 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2208, periodNodeOk_node2209, periodNodeOk_node2210, periodNodeOk_node2211,
    periodNodeOk_node2212, periodNodeOk_node2213, periodNodeOk_node2214, periodNodeOk_node2215,
    periodNodeOk_node2216, periodNodeOk_node2217, periodNodeOk_node2218, periodNodeOk_node2219,
    periodNodeOk_node2220, periodNodeOk_node2221, periodNodeOk_node2222, periodNodeOk_node2223,
    periodNodeOk_node2224, periodNodeOk_node2225, periodNodeOk_node2226, periodNodeOk_node2227,
    periodNodeOk_node2228, periodNodeOk_node2229, periodNodeOk_node2230, periodNodeOk_node2231,
    periodNodeOk_node2232, periodNodeOk_node2233, periodNodeOk_node2234, periodNodeOk_node2235,
    periodNodeOk_node2236, periodNodeOk_node2237, periodNodeOk_node2238, periodNodeOk_node2239]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
