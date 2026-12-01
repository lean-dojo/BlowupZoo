/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes58
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2240 to 2271 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2240 ≤ a ≤ 2271`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `58` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds70`: the stored words of the 32 nodes.
* `periodNodeOk_node2240` to `periodNodeOk_node2271`: one node each.
* `periodNodeOk_block70`: the 32 nodes together.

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

/-- The stored words of the nodes `2240` to `2271`: four words of 64 bits a node, a node a line. -/
def periodBounds70 : List ℕ := [
  0x0000002fa8d9f01b, 0x0000002fa8e683b3, 0x00000000006e22fa, 0x00000000003ee1f4,
  0x00000030294cb8fc, 0x0000003029594c94, 0x00000000006f676b, 0x00000000003ee1f4,
  0x00000030ab1e1fcf, 0x00000030ab2ab367, 0x000000000070b1c2, 0x00000000003ee1f4,
  0x000000312e9d5f84, 0x000000312ea9f31c, 0x0000000000720251, 0x00000000003ee1f4,
  0x00000031b3ffffb1, 0x00000031b40c9349, 0x00000000007359b6, 0x00000000003ee1f4,
  0x000000323b56753f, 0x000000323b6308d7, 0x000000000074b8ba, 0x00000000003ee1f4,
  0x00000032c488a51d, 0x00000032c49538b5, 0x0000000000762032, 0x00000000003ee1f4,
  0x000000334f5b2dac, 0x000000334f67c144, 0x00000000007790d6, 0x00000000003ee1f4,
  0x00000033db7c79f0, 0x00000033db890d88, 0x0000000000790b20, 0x00000000003ee1f4,
  0x000000346896edee, 0x0000003468a38186, 0x00000000007a8f39, 0x00000000003ee1f4,
  0x00000034f6645273, 0x00000034f670e60b, 0x00000000007c1cf5, 0x00000000003ee1f4,
  0x0000003584be4b1a, 0x0000003584cadeb3, 0x00000000007db3e5, 0x00000000003ee1f4,
  0x0000003613a82da0, 0x0000003613b4c138, 0x00000000007f5372, 0x00000000003ee1f4,
  0x00000036a34fefca, 0x00000036a35c8362, 0x000000000080fb0b, 0x00000000003ee1f4,
  0x000000373405ca42, 0x0000003734125dda, 0x000000000082aa4d, 0x00000000003ee1f4,
  0x00000037c62c38fa, 0x00000037c638cc92, 0x0000000000846121, 0x00000000003ee1f4,
  0x000000385a23b77f, 0x000000385a304b17, 0x0000000000861fd0, 0x00000000003ee1f4,
  0x00000038f036952f, 0x00000038f04328c7, 0x000000000087e6fc, 0x00000000003ee1f4,
  0x000000398889482e, 0x000000398895dbc6, 0x000000000089b78a, 0x00000000003ee1f4,
  0x0000003a2312bb20, 0x0000003a231f4eb8, 0x00000000008b9276, 0x00000000003ee1f4,
  0x0000003abf9e63e1, 0x0000003abfaaf779, 0x00000000008d78ac, 0x00000000003ee1f4,
  0x0000003b5dd7db48, 0x0000003b5de46ee0, 0x00000000008f6ad4, 0x00000000003ee1f4,
  0x0000003bfd5d9f97, 0x0000003bfd6a3330, 0x000000000091693f, 0x00000000003ee1f4,
  0x0000003c9dd7127a, 0x0000003c9de3a612, 0x00000000009373d5, 0x00000000003ee1f4,
  0x0000003d3f08fa20, 0x0000003d3f158db8, 0x0000000000958a2a, 0x00000000003ee1f4,
  0x0000003de0e403fa, 0x0000003de0f09792, 0x000000000097ab95, 0x00000000003ee1f4,
  0x0000003e8389fcad, 0x0000003e83969045, 0x000000000099d768, 0x00000000003ee1f4,
  0x0000003f2748684b, 0x0000003f2754fbe3, 0x00000000009c0d19, 0x00000000003ee1f4,
  0x0000003fcc897592, 0x0000003fcc96092a, 0x00000000009e4c71, 0x00000000003ee1f4,
  0x0000004073be6b6b, 0x0000004073caff03, 0x0000000000a095a8, 0x00000000003ee1f4,
  0x000000411d482bed, 0x000000411d54bf85, 0x0000000000a2e95f, 0x00000000003ee1f4,
  0x00000041c962e56b, 0x00000041c96f7903, 0x0000000000a54891, 0x00000000003ee1f4]

/-- The node `a = 2240` passes its test. -/
theorem periodNodeOk_node2240 : periodNodeOk periodBounds70 2240 = true := by
  cega

/-- The node `a = 2241` passes its test. -/
theorem periodNodeOk_node2241 : periodNodeOk periodBounds70 2241 = true := by
  cega

/-- The node `a = 2242` passes its test. -/
theorem periodNodeOk_node2242 : periodNodeOk periodBounds70 2242 = true := by
  cega

/-- The node `a = 2243` passes its test. -/
theorem periodNodeOk_node2243 : periodNodeOk periodBounds70 2243 = true := by
  cega

/-- The node `a = 2244` passes its test. -/
theorem periodNodeOk_node2244 : periodNodeOk periodBounds70 2244 = true := by
  cega

/-- The node `a = 2245` passes its test. -/
theorem periodNodeOk_node2245 : periodNodeOk periodBounds70 2245 = true := by
  cega

/-- The node `a = 2246` passes its test. -/
theorem periodNodeOk_node2246 : periodNodeOk periodBounds70 2246 = true := by
  cega

/-- The node `a = 2247` passes its test. -/
theorem periodNodeOk_node2247 : periodNodeOk periodBounds70 2247 = true := by
  cega

/-- The node `a = 2248` passes its test. -/
theorem periodNodeOk_node2248 : periodNodeOk periodBounds70 2248 = true := by
  cega

/-- The node `a = 2249` passes its test. -/
theorem periodNodeOk_node2249 : periodNodeOk periodBounds70 2249 = true := by
  cega

/-- The node `a = 2250` passes its test. -/
theorem periodNodeOk_node2250 : periodNodeOk periodBounds70 2250 = true := by
  cega

/-- The node `a = 2251` passes its test. -/
theorem periodNodeOk_node2251 : periodNodeOk periodBounds70 2251 = true := by
  cega

/-- The node `a = 2252` passes its test. -/
theorem periodNodeOk_node2252 : periodNodeOk periodBounds70 2252 = true := by
  cega

/-- The node `a = 2253` passes its test. -/
theorem periodNodeOk_node2253 : periodNodeOk periodBounds70 2253 = true := by
  cega

/-- The node `a = 2254` passes its test. -/
theorem periodNodeOk_node2254 : periodNodeOk periodBounds70 2254 = true := by
  cega

/-- The node `a = 2255` passes its test. -/
theorem periodNodeOk_node2255 : periodNodeOk periodBounds70 2255 = true := by
  cega

/-- The node `a = 2256` passes its test. -/
theorem periodNodeOk_node2256 : periodNodeOk periodBounds70 2256 = true := by
  cega

/-- The node `a = 2257` passes its test. -/
theorem periodNodeOk_node2257 : periodNodeOk periodBounds70 2257 = true := by
  cega

/-- The node `a = 2258` passes its test. -/
theorem periodNodeOk_node2258 : periodNodeOk periodBounds70 2258 = true := by
  cega

/-- The node `a = 2259` passes its test. -/
theorem periodNodeOk_node2259 : periodNodeOk periodBounds70 2259 = true := by
  cega

/-- The node `a = 2260` passes its test. -/
theorem periodNodeOk_node2260 : periodNodeOk periodBounds70 2260 = true := by
  cega

/-- The node `a = 2261` passes its test. -/
theorem periodNodeOk_node2261 : periodNodeOk periodBounds70 2261 = true := by
  cega

/-- The node `a = 2262` passes its test. -/
theorem periodNodeOk_node2262 : periodNodeOk periodBounds70 2262 = true := by
  cega

/-- The node `a = 2263` passes its test. -/
theorem periodNodeOk_node2263 : periodNodeOk periodBounds70 2263 = true := by
  cega

/-- The node `a = 2264` passes its test. -/
theorem periodNodeOk_node2264 : periodNodeOk periodBounds70 2264 = true := by
  cega

/-- The node `a = 2265` passes its test. -/
theorem periodNodeOk_node2265 : periodNodeOk periodBounds70 2265 = true := by
  cega

/-- The node `a = 2266` passes its test. -/
theorem periodNodeOk_node2266 : periodNodeOk periodBounds70 2266 = true := by
  cega

/-- The node `a = 2267` passes its test. -/
theorem periodNodeOk_node2267 : periodNodeOk periodBounds70 2267 = true := by
  cega

/-- The node `a = 2268` passes its test. -/
theorem periodNodeOk_node2268 : periodNodeOk periodBounds70 2268 = true := by
  cega

/-- The node `a = 2269` passes its test. -/
theorem periodNodeOk_node2269 : periodNodeOk periodBounds70 2269 = true := by
  cega

/-- The node `a = 2270` passes its test. -/
theorem periodNodeOk_node2270 : periodNodeOk periodBounds70 2270 = true := by
  cega

/-- The node `a = 2271` passes its test. -/
theorem periodNodeOk_node2271 : periodNodeOk periodBounds70 2271 = true := by
  cega

/-- The nodes `2240 ≤ a ≤ 2271` pass their tests. -/
theorem periodNodeOk_block70 (a : ℕ) (h₁ : 2240 ≤ a) (h₂ : a < 2272) :
    periodNodeOk periodBounds70 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2240, periodNodeOk_node2241, periodNodeOk_node2242, periodNodeOk_node2243,
    periodNodeOk_node2244, periodNodeOk_node2245, periodNodeOk_node2246, periodNodeOk_node2247,
    periodNodeOk_node2248, periodNodeOk_node2249, periodNodeOk_node2250, periodNodeOk_node2251,
    periodNodeOk_node2252, periodNodeOk_node2253, periodNodeOk_node2254, periodNodeOk_node2255,
    periodNodeOk_node2256, periodNodeOk_node2257, periodNodeOk_node2258, periodNodeOk_node2259,
    periodNodeOk_node2260, periodNodeOk_node2261, periodNodeOk_node2262, periodNodeOk_node2263,
    periodNodeOk_node2264, periodNodeOk_node2265, periodNodeOk_node2266, periodNodeOk_node2267,
    periodNodeOk_node2268, periodNodeOk_node2269, periodNodeOk_node2270, periodNodeOk_node2271]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
