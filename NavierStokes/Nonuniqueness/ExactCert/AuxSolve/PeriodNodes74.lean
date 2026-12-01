/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes62
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2368 to 2399 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2368 ≤ a ≤ 2399`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `62` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds74`: the stored words of the 32 nodes.
* `periodNodeOk_node2368` to `periodNodeOk_node2399`: one node each.
* `periodNodeOk_block74`: the 32 nodes together.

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

/-- The stored words of the nodes `2368` to `2399`: four words of 64 bits a node, a node a line. -/
def periodBounds74 : List ℕ := [
  0x000000b3900b4f3b, 0x000000b39017e2d3, 0x00000000032689ff, 0x00000000003ee1f4,
  0x000000b581d5cbd0, 0x000000b581e25f68, 0x000000000334178b, 0x00000000003ee1f4,
  0x000000b777f14432, 0x000000b777fdd7ca, 0x000000000341e041, 0x00000000003ee1f4,
  0x000000b971ab961c, 0x000000b971b829b4, 0x00000000034fe29d, 0x00000000003ee1f4,
  0x000000bb6ec86dec, 0x000000bb6ed50184, 0x00000000035e1cce, 0x00000000003ee1f4,
  0x000000bd6f9501dc, 0x000000bd6fa19574, 0x00000000036c8d51, 0x00000000003ee1f4,
  0x000000bf74de1d9c, 0x000000bf74eab134, 0x00000000037b3372, 0x00000000003ee1f4,
  0x000000c17fca0dc0, 0x000000c17fd6a158, 0x00000000038a0fab, 0x00000000003ee1f4,
  0x000000c3919e39f5, 0x000000c391aacd8d, 0x00000000039923be, 0x00000000003ee1f4,
  0x000000c5ab7cdbdd, 0x000000c5ab896f75, 0x0000000003a87289, 0x00000000003ee1f4,
  0x000000c7ce292fd0, 0x000000c7ce35c368, 0x0000000003b7ff9d, 0x00000000003ee1f4,
  0x000000c9f9df4b44, 0x000000c9f9ebdedc, 0x0000000003c7cea3, 0x00000000003ee1f4,
  0x000000cc2e48b3b0, 0x000000cc2e554748, 0x0000000003d7e2c8, 0x00000000003ee1f4,
  0x000000ce6a90be0a, 0x000000ce6a9d51a2, 0x0000000003e83e36, 0x00000000003ee1f4,
  0x000000d0ad94ee41, 0x000000d0ada181da, 0x0000000003f8e1cc, 0x00000000003ee1f4,
  0x000000d2f62769d7, 0x000000d2f633fd6f, 0x000000000409cd1e, 0x00000000003ee1f4,
  0x000000d543556763, 0x000000d54361fafb, 0x00000000041afebc, 0x00000000003ee1f5,
  0x000000d794a24a61, 0x000000d794aeddf9, 0x00000000042c74b6, 0x00000000003ee1f5,
  0x000000d9ea2a30ee, 0x000000d9ea36c486, 0x00000000043e2d41, 0x00000000003ee1f5,
  0x000000dc44a3cc82, 0x000000dc44b0601a, 0x0000000004502756, 0x00000000003ee1f5,
  0x000000dea540681e, 0x000000dea54cfbb6, 0x0000000004626328, 0x00000000003ee1f5,
  0x000000e10d7073ac, 0x000000e10d7d0744, 0x000000000474e25c, 0x00000000003ee1f5,
  0x000000e37e991d0e, 0x000000e37ea5b0a6, 0x000000000487a7ed, 0x00000000003ee1f5,
  0x000000e5f9cafffd, 0x000000e5f9d79395, 0x00000000049ab7c5, 0x00000000003ee1f5,
  0x000000e87f89f92e, 0x000000e87f968cc6, 0x0000000004ae161e, 0x00000000003ee1f5,
  0x000000eb0fb2ad6a, 0x000000eb0fbf4102, 0x0000000004c1c6d8, 0x00000000003ee1f5,
  0x000000eda9841823, 0x000000eda990abbb, 0x0000000004d5ccd4, 0x00000000003ee1f5,
  0x000000f04bcbc65c, 0x000000f04bd859f4, 0x0000000004ea2991, 0x00000000003ee1f5,
  0x000000f2f52bd970, 0x000000f2f5386d08, 0x0000000004fedd11, 0x00000000003ee1f5,
  0x000000f5a46c1f99, 0x000000f5a478b331, 0x000000000513e615, 0x00000000003ee1f5,
  0x000000f858c4c6ce, 0x000000f858d15a66, 0x00000000052942a1, 0x00000000003ee1f5,
  0x000000fb121220ec, 0x000000fb121eb485, 0x00000000053ef0a9, 0x00000000003ee1f5]

/-- The node `a = 2368` passes its test. -/
theorem periodNodeOk_node2368 : periodNodeOk periodBounds74 2368 = true := by
  cega

/-- The node `a = 2369` passes its test. -/
theorem periodNodeOk_node2369 : periodNodeOk periodBounds74 2369 = true := by
  cega

/-- The node `a = 2370` passes its test. -/
theorem periodNodeOk_node2370 : periodNodeOk periodBounds74 2370 = true := by
  cega

/-- The node `a = 2371` passes its test. -/
theorem periodNodeOk_node2371 : periodNodeOk periodBounds74 2371 = true := by
  cega

/-- The node `a = 2372` passes its test. -/
theorem periodNodeOk_node2372 : periodNodeOk periodBounds74 2372 = true := by
  cega

/-- The node `a = 2373` passes its test. -/
theorem periodNodeOk_node2373 : periodNodeOk periodBounds74 2373 = true := by
  cega

/-- The node `a = 2374` passes its test. -/
theorem periodNodeOk_node2374 : periodNodeOk periodBounds74 2374 = true := by
  cega

/-- The node `a = 2375` passes its test. -/
theorem periodNodeOk_node2375 : periodNodeOk periodBounds74 2375 = true := by
  cega

/-- The node `a = 2376` passes its test. -/
theorem periodNodeOk_node2376 : periodNodeOk periodBounds74 2376 = true := by
  cega

/-- The node `a = 2377` passes its test. -/
theorem periodNodeOk_node2377 : periodNodeOk periodBounds74 2377 = true := by
  cega

/-- The node `a = 2378` passes its test. -/
theorem periodNodeOk_node2378 : periodNodeOk periodBounds74 2378 = true := by
  cega

/-- The node `a = 2379` passes its test. -/
theorem periodNodeOk_node2379 : periodNodeOk periodBounds74 2379 = true := by
  cega

/-- The node `a = 2380` passes its test. -/
theorem periodNodeOk_node2380 : periodNodeOk periodBounds74 2380 = true := by
  cega

/-- The node `a = 2381` passes its test. -/
theorem periodNodeOk_node2381 : periodNodeOk periodBounds74 2381 = true := by
  cega

/-- The node `a = 2382` passes its test. -/
theorem periodNodeOk_node2382 : periodNodeOk periodBounds74 2382 = true := by
  cega

/-- The node `a = 2383` passes its test. -/
theorem periodNodeOk_node2383 : periodNodeOk periodBounds74 2383 = true := by
  cega

/-- The node `a = 2384` passes its test. -/
theorem periodNodeOk_node2384 : periodNodeOk periodBounds74 2384 = true := by
  cega

/-- The node `a = 2385` passes its test. -/
theorem periodNodeOk_node2385 : periodNodeOk periodBounds74 2385 = true := by
  cega

/-- The node `a = 2386` passes its test. -/
theorem periodNodeOk_node2386 : periodNodeOk periodBounds74 2386 = true := by
  cega

/-- The node `a = 2387` passes its test. -/
theorem periodNodeOk_node2387 : periodNodeOk periodBounds74 2387 = true := by
  cega

/-- The node `a = 2388` passes its test. -/
theorem periodNodeOk_node2388 : periodNodeOk periodBounds74 2388 = true := by
  cega

/-- The node `a = 2389` passes its test. -/
theorem periodNodeOk_node2389 : periodNodeOk periodBounds74 2389 = true := by
  cega

/-- The node `a = 2390` passes its test. -/
theorem periodNodeOk_node2390 : periodNodeOk periodBounds74 2390 = true := by
  cega

/-- The node `a = 2391` passes its test. -/
theorem periodNodeOk_node2391 : periodNodeOk periodBounds74 2391 = true := by
  cega

/-- The node `a = 2392` passes its test. -/
theorem periodNodeOk_node2392 : periodNodeOk periodBounds74 2392 = true := by
  cega

/-- The node `a = 2393` passes its test. -/
theorem periodNodeOk_node2393 : periodNodeOk periodBounds74 2393 = true := by
  cega

/-- The node `a = 2394` passes its test. -/
theorem periodNodeOk_node2394 : periodNodeOk periodBounds74 2394 = true := by
  cega

/-- The node `a = 2395` passes its test. -/
theorem periodNodeOk_node2395 : periodNodeOk periodBounds74 2395 = true := by
  cega

/-- The node `a = 2396` passes its test. -/
theorem periodNodeOk_node2396 : periodNodeOk periodBounds74 2396 = true := by
  cega

/-- The node `a = 2397` passes its test. -/
theorem periodNodeOk_node2397 : periodNodeOk periodBounds74 2397 = true := by
  cega

/-- The node `a = 2398` passes its test. -/
theorem periodNodeOk_node2398 : periodNodeOk periodBounds74 2398 = true := by
  cega

/-- The node `a = 2399` passes its test. -/
theorem periodNodeOk_node2399 : periodNodeOk periodBounds74 2399 = true := by
  cega

/-- The nodes `2368 ≤ a ≤ 2399` pass their tests. -/
theorem periodNodeOk_block74 (a : ℕ) (h₁ : 2368 ≤ a) (h₂ : a < 2400) :
    periodNodeOk periodBounds74 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2368, periodNodeOk_node2369, periodNodeOk_node2370, periodNodeOk_node2371,
    periodNodeOk_node2372, periodNodeOk_node2373, periodNodeOk_node2374, periodNodeOk_node2375,
    periodNodeOk_node2376, periodNodeOk_node2377, periodNodeOk_node2378, periodNodeOk_node2379,
    periodNodeOk_node2380, periodNodeOk_node2381, periodNodeOk_node2382, periodNodeOk_node2383,
    periodNodeOk_node2384, periodNodeOk_node2385, periodNodeOk_node2386, periodNodeOk_node2387,
    periodNodeOk_node2388, periodNodeOk_node2389, periodNodeOk_node2390, periodNodeOk_node2391,
    periodNodeOk_node2392, periodNodeOk_node2393, periodNodeOk_node2394, periodNodeOk_node2395,
    periodNodeOk_node2396, periodNodeOk_node2397, periodNodeOk_node2398, periodNodeOk_node2399]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
