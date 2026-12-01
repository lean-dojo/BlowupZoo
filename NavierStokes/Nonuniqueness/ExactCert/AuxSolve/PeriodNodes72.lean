/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes60
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2304 to 2335 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2304 ≤ a ≤ 2335`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `60` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds72`: the stored words of the 32 nodes.
* `periodNodeOk_node2304` to `periodNodeOk_node2335`: one node each.
* `periodNodeOk_block72`: the 32 nodes together.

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

/-- The stored words of the nodes `2304` to `2335`: four words of 64 bits a node, a node a line. -/
def periodBounds72 : List ℕ := [
  0x0000005c3d220476, 0x0000005c3d2e980e, 0x000000000114c32c, 0x00000000003ee1f4,
  0x0000005d2f43f44f, 0x0000005d2f5087e7, 0x0000000001195b8b, 0x00000000003ee1f4,
  0x0000005e22c8bba8, 0x0000005e22d54f40, 0x00000000011e07fb, 0x00000000003ee1f4,
  0x0000005f1817418b, 0x0000005f1823d523, 0x000000000122c7bd, 0x00000000003ee1f4,
  0x000000600fc574da, 0x000000600fd20872, 0x0000000001279a98, 0x00000000003ee1f4,
  0x000000610a7a4a82, 0x000000610a86de1a, 0x00000000012c8100, 0x00000000003ee1f4,
  0x0000006208cb7df3, 0x0000006208d8118b, 0x0000000001317c0d, 0x00000000003ee1f4,
  0x000000630b1e7ba0, 0x000000630b2b0f38, 0x0000000001368d5b, 0x00000000003ee1f4,
  0x0000006411934825, 0x00000064119fdbbd, 0x00000000013bb6c1, 0x00000000003ee1f4,
  0x000000651bfe24ae, 0x000000651c0ab846, 0x000000000140f9ff, 0x00000000003ee1f4,
  0x0000006629f1943d, 0x0000006629fe27d5, 0x0000000001465871, 0x00000000003ee1f4,
  0x000000673ad6e412, 0x000000673ae377aa, 0x00000000014bd2d1, 0x00000000003ee1f4,
  0x000000684e102eed, 0x000000684e1cc285, 0x0000000001516922, 0x00000000003ee1f4,
  0x00000069631caa0d, 0x0000006963293da5, 0x0000000001571ac4, 0x00000000003ee1f4,
  0x0000006a79b7603a, 0x0000006a79c3f3d2, 0x00000000015ce6a5, 0x00000000003ee1f4,
  0x0000006b91e98545, 0x0000006b91f618dd, 0x000000000162cb93, 0x00000000003ee1f4,
  0x0000006cac0c1a63, 0x0000006cac18adfb, 0x000000000168c898, 0x00000000003ee1f4,
  0x0000006dc8b82e54, 0x0000006dc8c4c1ec, 0x00000000016edd45, 0x00000000003ee1f4,
  0x0000006ee8a8d5c9, 0x0000006ee8b56961, 0x00000000017509e6, 0x00000000003ee1f4,
  0x000000700c952c20, 0x000000700ca1bfb8, 0x00000000017b4f8d, 0x00000000003ee1f4,
  0x00000071350a8728, 0x0000007135171ac0, 0x000000000181aff4, 0x00000000003ee1f4,
  0x00000072624f1cd8, 0x00000072625bb070, 0x0000000001882d2e, 0x00000000003ee1f4,
  0x000000739453a21d, 0x00000073946035b5, 0x00000000018ec953, 0x00000000003ee1f4,
  0x00000074cab74551, 0x00000074cac3d8e9, 0x0000000001958620, 0x00000000003ee1f4,
  0x0000007604dd7ea7, 0x0000007604ea123f, 0x00000000019c64a9, 0x00000000003ee1f4,
  0x0000007742115595, 0x00000077421de92d, 0x0000000001a36535, 0x00000000003ee1f4,
  0x0000007881aeba3b, 0x0000007881bb4dd3, 0x0000000001aa8744, 0x00000000003ee1f4,
  0x00000079c3491409, 0x00000079c355a7a1, 0x0000000001b1c9bf, 0x00000000003ee1f4,
  0x0000007b06c68afc, 0x0000007b06d31e94, 0x0000000001b92b50, 0x00000000003ee1f4,
  0x0000007c4c69d2d2, 0x0000007c4c76666a, 0x0000000001c0aac6, 0x00000000003ee1f4,
  0x0000007d94c7f275, 0x0000007d94d4860d, 0x0000000001c84773, 0x00000000003ee1f4,
  0x0000007ee0abdd1a, 0x0000007ee0b870b2, 0x0000000001d00174, 0x00000000003ee1f4]

/-- The node `a = 2304` passes its test. -/
theorem periodNodeOk_node2304 : periodNodeOk periodBounds72 2304 = true := by
  cega

/-- The node `a = 2305` passes its test. -/
theorem periodNodeOk_node2305 : periodNodeOk periodBounds72 2305 = true := by
  cega

/-- The node `a = 2306` passes its test. -/
theorem periodNodeOk_node2306 : periodNodeOk periodBounds72 2306 = true := by
  cega

/-- The node `a = 2307` passes its test. -/
theorem periodNodeOk_node2307 : periodNodeOk periodBounds72 2307 = true := by
  cega

/-- The node `a = 2308` passes its test. -/
theorem periodNodeOk_node2308 : periodNodeOk periodBounds72 2308 = true := by
  cega

/-- The node `a = 2309` passes its test. -/
theorem periodNodeOk_node2309 : periodNodeOk periodBounds72 2309 = true := by
  cega

/-- The node `a = 2310` passes its test. -/
theorem periodNodeOk_node2310 : periodNodeOk periodBounds72 2310 = true := by
  cega

/-- The node `a = 2311` passes its test. -/
theorem periodNodeOk_node2311 : periodNodeOk periodBounds72 2311 = true := by
  cega

/-- The node `a = 2312` passes its test. -/
theorem periodNodeOk_node2312 : periodNodeOk periodBounds72 2312 = true := by
  cega

/-- The node `a = 2313` passes its test. -/
theorem periodNodeOk_node2313 : periodNodeOk periodBounds72 2313 = true := by
  cega

/-- The node `a = 2314` passes its test. -/
theorem periodNodeOk_node2314 : periodNodeOk periodBounds72 2314 = true := by
  cega

/-- The node `a = 2315` passes its test. -/
theorem periodNodeOk_node2315 : periodNodeOk periodBounds72 2315 = true := by
  cega

/-- The node `a = 2316` passes its test. -/
theorem periodNodeOk_node2316 : periodNodeOk periodBounds72 2316 = true := by
  cega

/-- The node `a = 2317` passes its test. -/
theorem periodNodeOk_node2317 : periodNodeOk periodBounds72 2317 = true := by
  cega

/-- The node `a = 2318` passes its test. -/
theorem periodNodeOk_node2318 : periodNodeOk periodBounds72 2318 = true := by
  cega

/-- The node `a = 2319` passes its test. -/
theorem periodNodeOk_node2319 : periodNodeOk periodBounds72 2319 = true := by
  cega

/-- The node `a = 2320` passes its test. -/
theorem periodNodeOk_node2320 : periodNodeOk periodBounds72 2320 = true := by
  cega

/-- The node `a = 2321` passes its test. -/
theorem periodNodeOk_node2321 : periodNodeOk periodBounds72 2321 = true := by
  cega

/-- The node `a = 2322` passes its test. -/
theorem periodNodeOk_node2322 : periodNodeOk periodBounds72 2322 = true := by
  cega

/-- The node `a = 2323` passes its test. -/
theorem periodNodeOk_node2323 : periodNodeOk periodBounds72 2323 = true := by
  cega

/-- The node `a = 2324` passes its test. -/
theorem periodNodeOk_node2324 : periodNodeOk periodBounds72 2324 = true := by
  cega

/-- The node `a = 2325` passes its test. -/
theorem periodNodeOk_node2325 : periodNodeOk periodBounds72 2325 = true := by
  cega

/-- The node `a = 2326` passes its test. -/
theorem periodNodeOk_node2326 : periodNodeOk periodBounds72 2326 = true := by
  cega

/-- The node `a = 2327` passes its test. -/
theorem periodNodeOk_node2327 : periodNodeOk periodBounds72 2327 = true := by
  cega

/-- The node `a = 2328` passes its test. -/
theorem periodNodeOk_node2328 : periodNodeOk periodBounds72 2328 = true := by
  cega

/-- The node `a = 2329` passes its test. -/
theorem periodNodeOk_node2329 : periodNodeOk periodBounds72 2329 = true := by
  cega

/-- The node `a = 2330` passes its test. -/
theorem periodNodeOk_node2330 : periodNodeOk periodBounds72 2330 = true := by
  cega

/-- The node `a = 2331` passes its test. -/
theorem periodNodeOk_node2331 : periodNodeOk periodBounds72 2331 = true := by
  cega

/-- The node `a = 2332` passes its test. -/
theorem periodNodeOk_node2332 : periodNodeOk periodBounds72 2332 = true := by
  cega

/-- The node `a = 2333` passes its test. -/
theorem periodNodeOk_node2333 : periodNodeOk periodBounds72 2333 = true := by
  cega

/-- The node `a = 2334` passes its test. -/
theorem periodNodeOk_node2334 : periodNodeOk periodBounds72 2334 = true := by
  cega

/-- The node `a = 2335` passes its test. -/
theorem periodNodeOk_node2335 : periodNodeOk periodBounds72 2335 = true := by
  cega

/-- The nodes `2304 ≤ a ≤ 2335` pass their tests. -/
theorem periodNodeOk_block72 (a : ℕ) (h₁ : 2304 ≤ a) (h₂ : a < 2336) :
    periodNodeOk periodBounds72 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2304, periodNodeOk_node2305, periodNodeOk_node2306, periodNodeOk_node2307,
    periodNodeOk_node2308, periodNodeOk_node2309, periodNodeOk_node2310, periodNodeOk_node2311,
    periodNodeOk_node2312, periodNodeOk_node2313, periodNodeOk_node2314, periodNodeOk_node2315,
    periodNodeOk_node2316, periodNodeOk_node2317, periodNodeOk_node2318, periodNodeOk_node2319,
    periodNodeOk_node2320, periodNodeOk_node2321, periodNodeOk_node2322, periodNodeOk_node2323,
    periodNodeOk_node2324, periodNodeOk_node2325, periodNodeOk_node2326, periodNodeOk_node2327,
    periodNodeOk_node2328, periodNodeOk_node2329, periodNodeOk_node2330, periodNodeOk_node2331,
    periodNodeOk_node2332, periodNodeOk_node2333, periodNodeOk_node2334, periodNodeOk_node2335]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
