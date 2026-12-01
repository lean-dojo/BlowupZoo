/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes61
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2336 to 2367 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2336 ≤ a ≤ 2367`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `61` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds73`: the stored words of the 32 nodes.
* `periodNodeOk_node2336` to `periodNodeOk_node2367`: one node each.
* `periodNodeOk_block73`: the 32 nodes together.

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

/-- The stored words of the nodes `2336` to `2367`: four words of 64 bits a node, a node a line. -/
def periodBounds73 : List ℕ := [
  0x0000008030edbdef, 0x0000008030fa5187, 0x0000000001d7d9c8, 0x00000000003ee1f4,
  0x000000818646a61d, 0x00000081865339b5, 0x0000000001dfd23a, 0x00000000003ee1f4,
  0x00000082e12a3ab7, 0x00000082e136ce4f, 0x0000000001e7ed1c, 0x00000000003ee1f4,
  0x0000008441aed5a4, 0x0000008441bb693c, 0x0000000001f02ce1, 0x00000000003ee1f4,
  0x00000085a7898a85, 0x00000085a7961e1d, 0x0000000001f893b2, 0x00000000003ee1f4,
  0x00000087121f4ac2, 0x00000087122bde5a, 0x000000000201230e, 0x00000000003ee1f4,
  0x0000008880a7daca, 0x0000008880b46e62, 0x000000000209db93, 0x00000000003ee1f4,
  0x00000089f25b6029, 0x00000089f267f3c1, 0x000000000212bcf4, 0x00000000003ee1f4,
  0x0000008b66a0d9b7, 0x0000008b66ad6d4f, 0x00000000021bc625, 0x00000000003ee1f4,
  0x0000008cdd336314, 0x0000008cdd3ff6ac, 0x000000000224f5b4, 0x00000000003ee1f4,
  0x0000008e5635e6f9, 0x0000008e56427a91, 0x00000000022e4a33, 0x00000000003ee1f4,
  0x0000008fd2308b9b, 0x0000008fd23d1f33, 0x000000000237c2b3, 0x00000000003ee1f4,
  0x0000009151f7f1b1, 0x0000009152048549, 0x0000000002415f12, 0x00000000003ee1f4,
  0x00000092d6834400, 0x00000092d68fd798, 0x00000000024b2032, 0x00000000003ee1f4,
  0x0000009460b9f64b, 0x0000009460c689e3, 0x00000000025507e7, 0x00000000003ee1f4,
  0x00000095f1440b50, 0x00000095f1509ee8, 0x00000000025f18b8, 0x00000000003ee1f4,
  0x000000978867563c, 0x000000978873e9d4, 0x0000000002695578, 0x00000000003ee1f4,
  0x0000009925f981a5, 0x000000992606153d, 0x000000000273c0c7, 0x00000000003ee1f4,
  0x0000009ac96a46a8, 0x0000009ac976da40, 0x00000000027e5ca2, 0x00000000003ee1f4,
  0x0000009c71e4151a, 0x0000009c71f0a8b2, 0x0000000002892a12, 0x00000000003ee1f4,
  0x0000009e1e7c8bf8, 0x0000009e1e891f90, 0x0000000002942914, 0x00000000003ee1f4,
  0x0000009fce6a8e64, 0x0000009fce7721fc, 0x00000000029f58b9, 0x00000000003ee1f4,
  0x000000a18136493b, 0x000000a18142dcd3, 0x0000000002aab77d, 0x00000000003ee1f4,
  0x000000a336d88416, 0x000000a336e517ae, 0x0000000002b643be, 0x00000000003ee1f4,
  0x000000a4efc1ff3d, 0x000000a4efce92d5, 0x0000000002c1fc41, 0x00000000003ee1f4,
  0x000000a6acc8bb3a, 0x000000a6acd54ed2, 0x0000000002cde0a2, 0x00000000003ee1f4,
  0x000000a86efebdab, 0x000000a86f0b5143, 0x0000000002d9f194, 0x00000000003ee1f4,
  0x000000aa377af079, 0x000000aa37878411, 0x0000000002e630e8, 0x00000000003ee1f4,
  0x000000ac071fed8c, 0x000000ac072c8124, 0x0000000002f2a157, 0x00000000003ee1f4,
  0x000000adde6d2d34, 0x000000adde79c0cc, 0x0000000002ff4611, 0x00000000003ee1f4,
  0x000000afbd64fa4b, 0x000000afbd718de3, 0x00000000030c2239, 0x00000000003ee1f4,
  0x000000b1a38d3774, 0x000000b1a399cb0c, 0x0000000003193859, 0x00000000003ee1f4]

/-- The node `a = 2336` passes its test. -/
theorem periodNodeOk_node2336 : periodNodeOk periodBounds73 2336 = true := by
  cega

/-- The node `a = 2337` passes its test. -/
theorem periodNodeOk_node2337 : periodNodeOk periodBounds73 2337 = true := by
  cega

/-- The node `a = 2338` passes its test. -/
theorem periodNodeOk_node2338 : periodNodeOk periodBounds73 2338 = true := by
  cega

/-- The node `a = 2339` passes its test. -/
theorem periodNodeOk_node2339 : periodNodeOk periodBounds73 2339 = true := by
  cega

/-- The node `a = 2340` passes its test. -/
theorem periodNodeOk_node2340 : periodNodeOk periodBounds73 2340 = true := by
  cega

/-- The node `a = 2341` passes its test. -/
theorem periodNodeOk_node2341 : periodNodeOk periodBounds73 2341 = true := by
  cega

/-- The node `a = 2342` passes its test. -/
theorem periodNodeOk_node2342 : periodNodeOk periodBounds73 2342 = true := by
  cega

/-- The node `a = 2343` passes its test. -/
theorem periodNodeOk_node2343 : periodNodeOk periodBounds73 2343 = true := by
  cega

/-- The node `a = 2344` passes its test. -/
theorem periodNodeOk_node2344 : periodNodeOk periodBounds73 2344 = true := by
  cega

/-- The node `a = 2345` passes its test. -/
theorem periodNodeOk_node2345 : periodNodeOk periodBounds73 2345 = true := by
  cega

/-- The node `a = 2346` passes its test. -/
theorem periodNodeOk_node2346 : periodNodeOk periodBounds73 2346 = true := by
  cega

/-- The node `a = 2347` passes its test. -/
theorem periodNodeOk_node2347 : periodNodeOk periodBounds73 2347 = true := by
  cega

/-- The node `a = 2348` passes its test. -/
theorem periodNodeOk_node2348 : periodNodeOk periodBounds73 2348 = true := by
  cega

/-- The node `a = 2349` passes its test. -/
theorem periodNodeOk_node2349 : periodNodeOk periodBounds73 2349 = true := by
  cega

/-- The node `a = 2350` passes its test. -/
theorem periodNodeOk_node2350 : periodNodeOk periodBounds73 2350 = true := by
  cega

/-- The node `a = 2351` passes its test. -/
theorem periodNodeOk_node2351 : periodNodeOk periodBounds73 2351 = true := by
  cega

/-- The node `a = 2352` passes its test. -/
theorem periodNodeOk_node2352 : periodNodeOk periodBounds73 2352 = true := by
  cega

/-- The node `a = 2353` passes its test. -/
theorem periodNodeOk_node2353 : periodNodeOk periodBounds73 2353 = true := by
  cega

/-- The node `a = 2354` passes its test. -/
theorem periodNodeOk_node2354 : periodNodeOk periodBounds73 2354 = true := by
  cega

/-- The node `a = 2355` passes its test. -/
theorem periodNodeOk_node2355 : periodNodeOk periodBounds73 2355 = true := by
  cega

/-- The node `a = 2356` passes its test. -/
theorem periodNodeOk_node2356 : periodNodeOk periodBounds73 2356 = true := by
  cega

/-- The node `a = 2357` passes its test. -/
theorem periodNodeOk_node2357 : periodNodeOk periodBounds73 2357 = true := by
  cega

/-- The node `a = 2358` passes its test. -/
theorem periodNodeOk_node2358 : periodNodeOk periodBounds73 2358 = true := by
  cega

/-- The node `a = 2359` passes its test. -/
theorem periodNodeOk_node2359 : periodNodeOk periodBounds73 2359 = true := by
  cega

/-- The node `a = 2360` passes its test. -/
theorem periodNodeOk_node2360 : periodNodeOk periodBounds73 2360 = true := by
  cega

/-- The node `a = 2361` passes its test. -/
theorem periodNodeOk_node2361 : periodNodeOk periodBounds73 2361 = true := by
  cega

/-- The node `a = 2362` passes its test. -/
theorem periodNodeOk_node2362 : periodNodeOk periodBounds73 2362 = true := by
  cega

/-- The node `a = 2363` passes its test. -/
theorem periodNodeOk_node2363 : periodNodeOk periodBounds73 2363 = true := by
  cega

/-- The node `a = 2364` passes its test. -/
theorem periodNodeOk_node2364 : periodNodeOk periodBounds73 2364 = true := by
  cega

/-- The node `a = 2365` passes its test. -/
theorem periodNodeOk_node2365 : periodNodeOk periodBounds73 2365 = true := by
  cega

/-- The node `a = 2366` passes its test. -/
theorem periodNodeOk_node2366 : periodNodeOk periodBounds73 2366 = true := by
  cega

/-- The node `a = 2367` passes its test. -/
theorem periodNodeOk_node2367 : periodNodeOk periodBounds73 2367 = true := by
  cega

/-- The nodes `2336 ≤ a ≤ 2367` pass their tests. -/
theorem periodNodeOk_block73 (a : ℕ) (h₁ : 2336 ≤ a) (h₂ : a < 2368) :
    periodNodeOk periodBounds73 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2336, periodNodeOk_node2337, periodNodeOk_node2338, periodNodeOk_node2339,
    periodNodeOk_node2340, periodNodeOk_node2341, periodNodeOk_node2342, periodNodeOk_node2343,
    periodNodeOk_node2344, periodNodeOk_node2345, periodNodeOk_node2346, periodNodeOk_node2347,
    periodNodeOk_node2348, periodNodeOk_node2349, periodNodeOk_node2350, periodNodeOk_node2351,
    periodNodeOk_node2352, periodNodeOk_node2353, periodNodeOk_node2354, periodNodeOk_node2355,
    periodNodeOk_node2356, periodNodeOk_node2357, periodNodeOk_node2358, periodNodeOk_node2359,
    periodNodeOk_node2360, periodNodeOk_node2361, periodNodeOk_node2362, periodNodeOk_node2363,
    periodNodeOk_node2364, periodNodeOk_node2365, periodNodeOk_node2366, periodNodeOk_node2367]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
