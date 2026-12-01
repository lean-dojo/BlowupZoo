/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes152
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5248 to 5279 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5248 ≤ a ≤ 5279`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `152` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds164`: the stored words of the 32 nodes.
* `periodNodeOk_node5248` to `periodNodeOk_node5279`: one node each.
* `periodNodeOk_block164`: the 32 nodes together.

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

/-- The stored words of the nodes `5248` to `5279`: four words of 64 bits a node, a node a line. -/
def periodBounds164 : List ℕ := [
  0x000003f9b3356c94, 0x000003f9b342002c, 0x0000001320109c18, 0x000000000046e8f7,
  0x000003f3945d8619, 0x000003f3946a19b1, 0x00000012a9cc9322, 0x000000000046a180,
  0x000003ed812de9de, 0x000003ed813a7d76, 0x0000001236ac1a20, 0x0000000000465cf0,
  0x000003e77c0d3f39, 0x000003e77c19d2d1, 0x00000011c6984db5, 0x0000000000461b20,
  0x000003e188597411, 0x000003e1886607a9, 0x00000011597b0054, 0x000000000045dbdd,
  0x000003dba9d6cdf6, 0x000003dba9e3618e, 0x00000010ef3ea3d4, 0x0000000000459eee,
  0x000003d5e3fcdf69, 0x000003d5e4097301, 0x0000001087ce37c4, 0x0000000000456419,
  0x000003d03944be37, 0x000003d0395151cf, 0x0000001023153ef2, 0x0000000000452b2f,
  0x000003caaa9c2dfe, 0x000003caaaa8c196, 0x0000000fc0ffbd07, 0x000000000044f40d,
  0x000003c5371b129e, 0x000003c53727a636, 0x0000000f617a3b5e, 0x000000000044bea0,
  0x000003bfdc0c9740, 0x000003bfdc192ad8, 0x0000000f0471d2ae, 0x0000000000448ae4,
  0x000003ba954da537, 0x000003ba955a38cf, 0x0000000ea9d43640, 0x00000000004458e0,
  0x000003b55df0fcdb, 0x000003b55dfd9073, 0x0000000e518fbd18, 0x00000000004428a1,
  0x000003b0310a0682, 0x000003b031169a1a, 0x0000000dfb93660c, 0x000000000043fa33,
  0x000003ab0a76383d, 0x000003ab0a82cbd5, 0x0000000da7ced50d, 0x000000000043cd9a,
  0x000003a5e77ca918, 0x000003a5e7893cb0, 0x0000000d56324959, 0x000000000043a2d1,
  0x000003a0c724947b, 0x000003a0c7312813, 0x0000000d06ae8de3, 0x00000000004379c3,
  0x0000039baa33b641, 0x0000039baa4049d9, 0x0000000cb934e6a2, 0x0000000000435253,
  0x0000039692d82109, 0x0000039692e4b4a1, 0x0000000c6db6fdf1, 0x0000000000432c59,
  0x000003918411e83d, 0x00000391841e7bd5, 0x0000000c2426d54e, 0x00000000004307b0,
  0x0000038c80fc751d, 0x0000038c810908b5, 0x0000000bdc76bbcd, 0x000000000042e432,
  0x000003878c1c3cc4, 0x000003878c28d05c, 0x0000000b96994b87, 0x000000000042c1c5,
  0x00000382a6d3ba2c, 0x00000382a6e04dc4, 0x0000000b52816d9d, 0x000000000042a058,
  0x0000037dd11a91c1, 0x0000037dd1272559, 0x0000000b10226317, 0x0000000000427fe8,
  0x000003790984932e, 0x00000379099126c6, 0x0000000acf6fcfdb, 0x0000000000426079,
  0x000003744d95c2db, 0x000003744da25673, 0x0000000a905dc4b0, 0x0000000000424218,
  0x0000036f9a4fd761, 0x0000036f9a5c6af9, 0x0000000a52e0c564, 0x00000000004224d1,
  0x0000036aecd8be72, 0x0000036aece5520a, 0x0000000a16edc939, 0x00000000004208ac,
  0x000003664314740e, 0x00000366432107a6, 0x00000009dc7a3505, 0x000000000041edaa,
  0x000003619c106175, 0x000003619c1cf50d, 0x00000009a37bcfc2, 0x000000000041d3c4,
  0x0000035cf82a5650, 0x0000035cf836e9e8, 0x000000096be8b3ab, 0x000000000041bae8,
  0x0000035858ed620d, 0x0000035858f9f5a5, 0x0000000935b73e91, 0x000000000041a2ff]

/-- The node `a = 5248` passes its test. -/
theorem periodNodeOk_node5248 : periodNodeOk periodBounds164 5248 = true := by
  cega

/-- The node `a = 5249` passes its test. -/
theorem periodNodeOk_node5249 : periodNodeOk periodBounds164 5249 = true := by
  cega

/-- The node `a = 5250` passes its test. -/
theorem periodNodeOk_node5250 : periodNodeOk periodBounds164 5250 = true := by
  cega

/-- The node `a = 5251` passes its test. -/
theorem periodNodeOk_node5251 : periodNodeOk periodBounds164 5251 = true := by
  cega

/-- The node `a = 5252` passes its test. -/
theorem periodNodeOk_node5252 : periodNodeOk periodBounds164 5252 = true := by
  cega

/-- The node `a = 5253` passes its test. -/
theorem periodNodeOk_node5253 : periodNodeOk periodBounds164 5253 = true := by
  cega

/-- The node `a = 5254` passes its test. -/
theorem periodNodeOk_node5254 : periodNodeOk periodBounds164 5254 = true := by
  cega

/-- The node `a = 5255` passes its test. -/
theorem periodNodeOk_node5255 : periodNodeOk periodBounds164 5255 = true := by
  cega

/-- The node `a = 5256` passes its test. -/
theorem periodNodeOk_node5256 : periodNodeOk periodBounds164 5256 = true := by
  cega

/-- The node `a = 5257` passes its test. -/
theorem periodNodeOk_node5257 : periodNodeOk periodBounds164 5257 = true := by
  cega

/-- The node `a = 5258` passes its test. -/
theorem periodNodeOk_node5258 : periodNodeOk periodBounds164 5258 = true := by
  cega

/-- The node `a = 5259` passes its test. -/
theorem periodNodeOk_node5259 : periodNodeOk periodBounds164 5259 = true := by
  cega

/-- The node `a = 5260` passes its test. -/
theorem periodNodeOk_node5260 : periodNodeOk periodBounds164 5260 = true := by
  cega

/-- The node `a = 5261` passes its test. -/
theorem periodNodeOk_node5261 : periodNodeOk periodBounds164 5261 = true := by
  cega

/-- The node `a = 5262` passes its test. -/
theorem periodNodeOk_node5262 : periodNodeOk periodBounds164 5262 = true := by
  cega

/-- The node `a = 5263` passes its test. -/
theorem periodNodeOk_node5263 : periodNodeOk periodBounds164 5263 = true := by
  cega

/-- The node `a = 5264` passes its test. -/
theorem periodNodeOk_node5264 : periodNodeOk periodBounds164 5264 = true := by
  cega

/-- The node `a = 5265` passes its test. -/
theorem periodNodeOk_node5265 : periodNodeOk periodBounds164 5265 = true := by
  cega

/-- The node `a = 5266` passes its test. -/
theorem periodNodeOk_node5266 : periodNodeOk periodBounds164 5266 = true := by
  cega

/-- The node `a = 5267` passes its test. -/
theorem periodNodeOk_node5267 : periodNodeOk periodBounds164 5267 = true := by
  cega

/-- The node `a = 5268` passes its test. -/
theorem periodNodeOk_node5268 : periodNodeOk periodBounds164 5268 = true := by
  cega

/-- The node `a = 5269` passes its test. -/
theorem periodNodeOk_node5269 : periodNodeOk periodBounds164 5269 = true := by
  cega

/-- The node `a = 5270` passes its test. -/
theorem periodNodeOk_node5270 : periodNodeOk periodBounds164 5270 = true := by
  cega

/-- The node `a = 5271` passes its test. -/
theorem periodNodeOk_node5271 : periodNodeOk periodBounds164 5271 = true := by
  cega

/-- The node `a = 5272` passes its test. -/
theorem periodNodeOk_node5272 : periodNodeOk periodBounds164 5272 = true := by
  cega

/-- The node `a = 5273` passes its test. -/
theorem periodNodeOk_node5273 : periodNodeOk periodBounds164 5273 = true := by
  cega

/-- The node `a = 5274` passes its test. -/
theorem periodNodeOk_node5274 : periodNodeOk periodBounds164 5274 = true := by
  cega

/-- The node `a = 5275` passes its test. -/
theorem periodNodeOk_node5275 : periodNodeOk periodBounds164 5275 = true := by
  cega

/-- The node `a = 5276` passes its test. -/
theorem periodNodeOk_node5276 : periodNodeOk periodBounds164 5276 = true := by
  cega

/-- The node `a = 5277` passes its test. -/
theorem periodNodeOk_node5277 : periodNodeOk periodBounds164 5277 = true := by
  cega

/-- The node `a = 5278` passes its test. -/
theorem periodNodeOk_node5278 : periodNodeOk periodBounds164 5278 = true := by
  cega

/-- The node `a = 5279` passes its test. -/
theorem periodNodeOk_node5279 : periodNodeOk periodBounds164 5279 = true := by
  cega

/-- The nodes `5248 ≤ a ≤ 5279` pass their tests. -/
theorem periodNodeOk_block164 (a : ℕ) (h₁ : 5248 ≤ a) (h₂ : a < 5280) :
    periodNodeOk periodBounds164 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5248, periodNodeOk_node5249, periodNodeOk_node5250, periodNodeOk_node5251,
    periodNodeOk_node5252, periodNodeOk_node5253, periodNodeOk_node5254, periodNodeOk_node5255,
    periodNodeOk_node5256, periodNodeOk_node5257, periodNodeOk_node5258, periodNodeOk_node5259,
    periodNodeOk_node5260, periodNodeOk_node5261, periodNodeOk_node5262, periodNodeOk_node5263,
    periodNodeOk_node5264, periodNodeOk_node5265, periodNodeOk_node5266, periodNodeOk_node5267,
    periodNodeOk_node5268, periodNodeOk_node5269, periodNodeOk_node5270, periodNodeOk_node5271,
    periodNodeOk_node5272, periodNodeOk_node5273, periodNodeOk_node5274, periodNodeOk_node5275,
    periodNodeOk_node5276, periodNodeOk_node5277, periodNodeOk_node5278, periodNodeOk_node5279]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
