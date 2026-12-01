/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes59
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2272 to 2303 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2272 ≤ a ≤ 2303`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `59` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds71`: the stored words of the 32 nodes.
* `periodNodeOk_node2272` to `periodNodeOk_node2303`: one node each.
* `periodNodeOk_block71`: the 32 nodes together.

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

/-- The stored words of the nodes `2272` to `2303`: four words of 64 bits a node, a node a line. -/
def periodBounds71 : List ℕ := [
  0x0000004278196aaf, 0x000000427825fe47, 0x0000000000a7b467, 0x00000000003ee1f4,
  0x0000004329431292, 0x00000043294fa62b, 0x0000000000aa2dff, 0x00000000003ee1f4,
  0x00000043dc8cc382, 0x00000043dc99571a, 0x0000000000acb63f, 0x00000000003ee1f4,
  0x00000044918b6912, 0x000000449197fcaa, 0x0000000000af4da6, 0x00000000003ee1f4,
  0x0000004547d400ed, 0x0000004547e09485, 0x0000000000b1f43e, 0x00000000003ee1f4,
  0x00000045ff1421bb, 0x00000045ff20b553, 0x0000000000b4a9a3, 0x00000000003ee1f4,
  0x00000046b725a654, 0x00000046b73239ec, 0x0000000000b76d22, 0x00000000003ee1f4,
  0x0000004770191702, 0x000000477025aa9a, 0x0000000000ba3ded, 0x00000000003ee1f4,
  0x000000482a345878, 0x000000482a40ec10, 0x0000000000bd1b52, 0x00000000003ee1f4,
  0x00000048e5e5ae9e, 0x00000048e5f24236, 0x0000000000c004f4, 0x00000000003ee1f4,
  0x00000049a3adb3d1, 0x00000049a3ba4769, 0x0000000000c2faed, 0x00000000003ee1f4,
  0x0000004a6404ee31, 0x0000004a641181c9, 0x0000000000c5fdd9, 0x00000000003ee1f4,
  0x0000004b2742b559, 0x0000004b274f48f1, 0x0000000000c90ec4, 0x00000000003ee1f4,
  0x0000004bed8ae65c, 0x0000004bed9779f4, 0x0000000000cc2f00, 0x00000000003ee1f4,
  0x0000004cb6c67cba, 0x0000004cb6d31052, 0x0000000000cf5fe8, 0x00000000003ee1f4,
  0x0000004d82a8daf3, 0x0000004d82b56e8b, 0x0000000000d2a2a1, 0x00000000003ee1f4,
  0x0000004e50c0d7d4, 0x0000004e50cd6b6c, 0x0000000000d5f7e7, 0x00000000003ee1f4,
  0x0000004f2092176d, 0x0000004f209eab05, 0x0000000000d95ff2, 0x00000000003ee1f4,
  0x0000004ff1b15972, 0x0000004ff1bded0a, 0x0000000000dcda72, 0x00000000003ee1f4,
  0x00000050c3dda3a3, 0x00000050c3ea373b, 0x0000000000e066af, 0x00000000003ee1f4,
  0x000000519710b94d, 0x00000051971d4ce5, 0x0000000000e403bf, 0x00000000003ee1f4,
  0x000000526b8316d5, 0x000000526b8faa6d, 0x0000000000e7b0c6, 0x00000000003ee1f4,
  0x0000005341a2509c, 0x0000005341aee434, 0x0000000000eb6d38, 0x00000000003ee1f4,
  0x0000005419fbadce, 0x000000541a084166, 0x0000000000ef390a, 0x00000000003ee1f4,
  0x00000054f51f7779, 0x00000054f52c0b11, 0x0000000000f314c9, 0x00000000003ee1f4,
  0x00000055d383216c, 0x00000055d38fb504, 0x0000000000f7018c, 0x00000000003ee1f4,
  0x00000056b568ca0b, 0x00000056b5755da3, 0x0000000000fb00cc, 0x00000000003ee1f4,
  0x000000579ad17c3e, 0x000000579ade0fd6, 0x0000000000ff1421, 0x00000000003ee1f4,
  0x00000058837d5dab, 0x000000588389f143, 0x0000000001033cfa, 0x00000000003ee1f4,
  0x000000596ef9fe8c, 0x000000596f069224, 0x0000000001077c5d, 0x00000000003ee1f4,
  0x0000005a5cbbf530, 0x0000005a5cc888c8, 0x00000000010bd2ba, 0x00000000003ee1f4,
  0x0000005b4c3e708d, 0x0000005b4c4b0425, 0x0000000001103fe6, 0x00000000003ee1f4]

/-- The node `a = 2272` passes its test. -/
theorem periodNodeOk_node2272 : periodNodeOk periodBounds71 2272 = true := by
  cega

/-- The node `a = 2273` passes its test. -/
theorem periodNodeOk_node2273 : periodNodeOk periodBounds71 2273 = true := by
  cega

/-- The node `a = 2274` passes its test. -/
theorem periodNodeOk_node2274 : periodNodeOk periodBounds71 2274 = true := by
  cega

/-- The node `a = 2275` passes its test. -/
theorem periodNodeOk_node2275 : periodNodeOk periodBounds71 2275 = true := by
  cega

/-- The node `a = 2276` passes its test. -/
theorem periodNodeOk_node2276 : periodNodeOk periodBounds71 2276 = true := by
  cega

/-- The node `a = 2277` passes its test. -/
theorem periodNodeOk_node2277 : periodNodeOk periodBounds71 2277 = true := by
  cega

/-- The node `a = 2278` passes its test. -/
theorem periodNodeOk_node2278 : periodNodeOk periodBounds71 2278 = true := by
  cega

/-- The node `a = 2279` passes its test. -/
theorem periodNodeOk_node2279 : periodNodeOk periodBounds71 2279 = true := by
  cega

/-- The node `a = 2280` passes its test. -/
theorem periodNodeOk_node2280 : periodNodeOk periodBounds71 2280 = true := by
  cega

/-- The node `a = 2281` passes its test. -/
theorem periodNodeOk_node2281 : periodNodeOk periodBounds71 2281 = true := by
  cega

/-- The node `a = 2282` passes its test. -/
theorem periodNodeOk_node2282 : periodNodeOk periodBounds71 2282 = true := by
  cega

/-- The node `a = 2283` passes its test. -/
theorem periodNodeOk_node2283 : periodNodeOk periodBounds71 2283 = true := by
  cega

/-- The node `a = 2284` passes its test. -/
theorem periodNodeOk_node2284 : periodNodeOk periodBounds71 2284 = true := by
  cega

/-- The node `a = 2285` passes its test. -/
theorem periodNodeOk_node2285 : periodNodeOk periodBounds71 2285 = true := by
  cega

/-- The node `a = 2286` passes its test. -/
theorem periodNodeOk_node2286 : periodNodeOk periodBounds71 2286 = true := by
  cega

/-- The node `a = 2287` passes its test. -/
theorem periodNodeOk_node2287 : periodNodeOk periodBounds71 2287 = true := by
  cega

/-- The node `a = 2288` passes its test. -/
theorem periodNodeOk_node2288 : periodNodeOk periodBounds71 2288 = true := by
  cega

/-- The node `a = 2289` passes its test. -/
theorem periodNodeOk_node2289 : periodNodeOk periodBounds71 2289 = true := by
  cega

/-- The node `a = 2290` passes its test. -/
theorem periodNodeOk_node2290 : periodNodeOk periodBounds71 2290 = true := by
  cega

/-- The node `a = 2291` passes its test. -/
theorem periodNodeOk_node2291 : periodNodeOk periodBounds71 2291 = true := by
  cega

/-- The node `a = 2292` passes its test. -/
theorem periodNodeOk_node2292 : periodNodeOk periodBounds71 2292 = true := by
  cega

/-- The node `a = 2293` passes its test. -/
theorem periodNodeOk_node2293 : periodNodeOk periodBounds71 2293 = true := by
  cega

/-- The node `a = 2294` passes its test. -/
theorem periodNodeOk_node2294 : periodNodeOk periodBounds71 2294 = true := by
  cega

/-- The node `a = 2295` passes its test. -/
theorem periodNodeOk_node2295 : periodNodeOk periodBounds71 2295 = true := by
  cega

/-- The node `a = 2296` passes its test. -/
theorem periodNodeOk_node2296 : periodNodeOk periodBounds71 2296 = true := by
  cega

/-- The node `a = 2297` passes its test. -/
theorem periodNodeOk_node2297 : periodNodeOk periodBounds71 2297 = true := by
  cega

/-- The node `a = 2298` passes its test. -/
theorem periodNodeOk_node2298 : periodNodeOk periodBounds71 2298 = true := by
  cega

/-- The node `a = 2299` passes its test. -/
theorem periodNodeOk_node2299 : periodNodeOk periodBounds71 2299 = true := by
  cega

/-- The node `a = 2300` passes its test. -/
theorem periodNodeOk_node2300 : periodNodeOk periodBounds71 2300 = true := by
  cega

/-- The node `a = 2301` passes its test. -/
theorem periodNodeOk_node2301 : periodNodeOk periodBounds71 2301 = true := by
  cega

/-- The node `a = 2302` passes its test. -/
theorem periodNodeOk_node2302 : periodNodeOk periodBounds71 2302 = true := by
  cega

/-- The node `a = 2303` passes its test. -/
theorem periodNodeOk_node2303 : periodNodeOk periodBounds71 2303 = true := by
  cega

/-- The nodes `2272 ≤ a ≤ 2303` pass their tests. -/
theorem periodNodeOk_block71 (a : ℕ) (h₁ : 2272 ≤ a) (h₂ : a < 2304) :
    periodNodeOk periodBounds71 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2272, periodNodeOk_node2273, periodNodeOk_node2274, periodNodeOk_node2275,
    periodNodeOk_node2276, periodNodeOk_node2277, periodNodeOk_node2278, periodNodeOk_node2279,
    periodNodeOk_node2280, periodNodeOk_node2281, periodNodeOk_node2282, periodNodeOk_node2283,
    periodNodeOk_node2284, periodNodeOk_node2285, periodNodeOk_node2286, periodNodeOk_node2287,
    periodNodeOk_node2288, periodNodeOk_node2289, periodNodeOk_node2290, periodNodeOk_node2291,
    periodNodeOk_node2292, periodNodeOk_node2293, periodNodeOk_node2294, periodNodeOk_node2295,
    periodNodeOk_node2296, periodNodeOk_node2297, periodNodeOk_node2298, periodNodeOk_node2299,
    periodNodeOk_node2300, periodNodeOk_node2301, periodNodeOk_node2302, periodNodeOk_node2303]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
