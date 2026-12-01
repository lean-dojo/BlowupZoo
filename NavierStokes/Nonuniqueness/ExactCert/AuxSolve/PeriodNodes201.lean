/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes189
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6432 to 6463 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6432 ≤ a ≤ 6463`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `189` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds201`: the stored words of the 32 nodes.
* `periodNodeOk_node6432` to `periodNodeOk_node6463`: one node each.
* `periodNodeOk_block201`: the 32 nodes together.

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

/-- The stored words of the nodes `6432` to `6463`: four words of 64 bits a node, a node a line. -/
def periodBounds201 : List ℕ := [
  0x0000009767a2d73c, 0x0000009767af6ad4, 0x0000000006e4bf3f, 0x00000000003ee1f7,
  0x00000099e5f03a4c, 0x00000099e5fccde4, 0x000000000701219d, 0x00000000003ee1f7,
  0x0000009c6fe3eb6b, 0x0000009c6ff07f03, 0x00000000071df381, 0x00000000003ee1f7,
  0x0000009f06384b88, 0x0000009f0644df20, 0x00000000073b3a68, 0x00000000003ee1f7,
  0x000000a1a90e4dae, 0x000000a1a91ae146, 0x000000000758fb0a, 0x00000000003ee1f7,
  0x000000a457e947d4, 0x000000a457f5db6c, 0x00000000077738a1, 0x00000000003ee1f7,
  0x000000a711cd8eed, 0x000000a711da2285, 0x000000000795f493, 0x00000000003ee1f7,
  0x000000a9d57c1c84, 0x000000a9d588b01c, 0x0000000007b52e7c, 0x00000000003ee1f8,
  0x000000aca1bee4fd, 0x000000aca1cb7895, 0x0000000007d4e499, 0x00000000003ee1f8,
  0x000000af75b56749, 0x000000af75c1fae1, 0x0000000007f51493, 0x00000000003ee1f8,
  0x000000b25110680b, 0x000000b2511cfba3, 0x000000000815bc5e, 0x00000000003ee1f8,
  0x000000b5342f0ac0, 0x000000b5343b9e58, 0x000000000836db1e, 0x00000000003ee1f8,
  0x000000b82015fc49, 0x000000b820228fe1, 0x00000000085871bf, 0x00000000003ee1f8,
  0x000000bb1641b8ff, 0x000000bb164e4c97, 0x00000000087a8337, 0x00000000003ee1f9,
  0x000000be185d3e79, 0x000000be1869d211, 0x00000000089d1454, 0x00000000003ee1f9,
  0x000000c127ecc99d, 0x000000c127f95d35, 0x0000000008c02b1e, 0x00000000003ee1f9,
  0x000000c445ff3123, 0x000000c4460bc4bb, 0x0000000008e3cdf7, 0x00000000003ee1f9,
  0x000000c772f75688, 0x000000c77303ea20, 0x00000000090802a8, 0x00000000003ee1f9,
  0x000000caae7a4490, 0x000000caae86d828, 0x00000000092ccd85, 0x00000000003ee1f9,
  0x000000cdf786de3c, 0x000000cdf79371d4, 0x00000000095230e8, 0x00000000003ee1fa,
  0x000000d14cb30942, 0x000000d14cbf9cda, 0x0000000009782d20, 0x00000000003ee1fa,
  0x000000d4ac81deb0, 0x000000d4ac8e7248, 0x00000000099ec0c9, 0x00000000003ee1fa,
  0x000000d815c07abf, 0x000000d815cd0e57, 0x0000000009c5e995, 0x00000000003ee1fa,
  0x000000db87d4f384, 0x000000db87e1871c, 0x0000000009eda541, 0x00000000003ee1fb,
  0x000000df02ed77a6, 0x000000df02fa0b3e, 0x000000000a15f29b, 0x00000000003ee1fb,
  0x000000e288043bf5, 0x000000e28810cf8d, 0x000000000a3ed246, 0x00000000003ee1fb,
  0x000000e618b64939, 0x000000e618c2dcd1, 0x000000000a684722, 0x00000000003ee1fb,
  0x000000e9b6f54b6a, 0x000000e9b701df02, 0x000000000a925639, 0x00000000003ee1fc,
  0x000000ed64a4ea69, 0x000000ed64b17e01, 0x000000000abd0631, 0x00000000003ee1fc,
  0x000000f123390aba, 0x000000f123459e52, 0x000000000ae85e63, 0x00000000003ee1fc,
  0x000000f4f36a8918, 0x000000f4f3771cb0, 0x000000000b1465c6, 0x00000000003ee1fc,
  0x000000f8d513885d, 0x000000f8d5201bf5, 0x000000000b4121f7, 0x00000000003ee1fd]

/-- The node `a = 6432` passes its test. -/
theorem periodNodeOk_node6432 : periodNodeOk periodBounds201 6432 = true := by
  cega

/-- The node `a = 6433` passes its test. -/
theorem periodNodeOk_node6433 : periodNodeOk periodBounds201 6433 = true := by
  cega

/-- The node `a = 6434` passes its test. -/
theorem periodNodeOk_node6434 : periodNodeOk periodBounds201 6434 = true := by
  cega

/-- The node `a = 6435` passes its test. -/
theorem periodNodeOk_node6435 : periodNodeOk periodBounds201 6435 = true := by
  cega

/-- The node `a = 6436` passes its test. -/
theorem periodNodeOk_node6436 : periodNodeOk periodBounds201 6436 = true := by
  cega

/-- The node `a = 6437` passes its test. -/
theorem periodNodeOk_node6437 : periodNodeOk periodBounds201 6437 = true := by
  cega

/-- The node `a = 6438` passes its test. -/
theorem periodNodeOk_node6438 : periodNodeOk periodBounds201 6438 = true := by
  cega

/-- The node `a = 6439` passes its test. -/
theorem periodNodeOk_node6439 : periodNodeOk periodBounds201 6439 = true := by
  cega

/-- The node `a = 6440` passes its test. -/
theorem periodNodeOk_node6440 : periodNodeOk periodBounds201 6440 = true := by
  cega

/-- The node `a = 6441` passes its test. -/
theorem periodNodeOk_node6441 : periodNodeOk periodBounds201 6441 = true := by
  cega

/-- The node `a = 6442` passes its test. -/
theorem periodNodeOk_node6442 : periodNodeOk periodBounds201 6442 = true := by
  cega

/-- The node `a = 6443` passes its test. -/
theorem periodNodeOk_node6443 : periodNodeOk periodBounds201 6443 = true := by
  cega

/-- The node `a = 6444` passes its test. -/
theorem periodNodeOk_node6444 : periodNodeOk periodBounds201 6444 = true := by
  cega

/-- The node `a = 6445` passes its test. -/
theorem periodNodeOk_node6445 : periodNodeOk periodBounds201 6445 = true := by
  cega

/-- The node `a = 6446` passes its test. -/
theorem periodNodeOk_node6446 : periodNodeOk periodBounds201 6446 = true := by
  cega

/-- The node `a = 6447` passes its test. -/
theorem periodNodeOk_node6447 : periodNodeOk periodBounds201 6447 = true := by
  cega

/-- The node `a = 6448` passes its test. -/
theorem periodNodeOk_node6448 : periodNodeOk periodBounds201 6448 = true := by
  cega

/-- The node `a = 6449` passes its test. -/
theorem periodNodeOk_node6449 : periodNodeOk periodBounds201 6449 = true := by
  cega

/-- The node `a = 6450` passes its test. -/
theorem periodNodeOk_node6450 : periodNodeOk periodBounds201 6450 = true := by
  cega

/-- The node `a = 6451` passes its test. -/
theorem periodNodeOk_node6451 : periodNodeOk periodBounds201 6451 = true := by
  cega

/-- The node `a = 6452` passes its test. -/
theorem periodNodeOk_node6452 : periodNodeOk periodBounds201 6452 = true := by
  cega

/-- The node `a = 6453` passes its test. -/
theorem periodNodeOk_node6453 : periodNodeOk periodBounds201 6453 = true := by
  cega

/-- The node `a = 6454` passes its test. -/
theorem periodNodeOk_node6454 : periodNodeOk periodBounds201 6454 = true := by
  cega

/-- The node `a = 6455` passes its test. -/
theorem periodNodeOk_node6455 : periodNodeOk periodBounds201 6455 = true := by
  cega

/-- The node `a = 6456` passes its test. -/
theorem periodNodeOk_node6456 : periodNodeOk periodBounds201 6456 = true := by
  cega

/-- The node `a = 6457` passes its test. -/
theorem periodNodeOk_node6457 : periodNodeOk periodBounds201 6457 = true := by
  cega

/-- The node `a = 6458` passes its test. -/
theorem periodNodeOk_node6458 : periodNodeOk periodBounds201 6458 = true := by
  cega

/-- The node `a = 6459` passes its test. -/
theorem periodNodeOk_node6459 : periodNodeOk periodBounds201 6459 = true := by
  cega

/-- The node `a = 6460` passes its test. -/
theorem periodNodeOk_node6460 : periodNodeOk periodBounds201 6460 = true := by
  cega

/-- The node `a = 6461` passes its test. -/
theorem periodNodeOk_node6461 : periodNodeOk periodBounds201 6461 = true := by
  cega

/-- The node `a = 6462` passes its test. -/
theorem periodNodeOk_node6462 : periodNodeOk periodBounds201 6462 = true := by
  cega

/-- The node `a = 6463` passes its test. -/
theorem periodNodeOk_node6463 : periodNodeOk periodBounds201 6463 = true := by
  cega

/-- The nodes `6432 ≤ a ≤ 6463` pass their tests. -/
theorem periodNodeOk_block201 (a : ℕ) (h₁ : 6432 ≤ a) (h₂ : a < 6464) :
    periodNodeOk periodBounds201 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6432, periodNodeOk_node6433, periodNodeOk_node6434, periodNodeOk_node6435,
    periodNodeOk_node6436, periodNodeOk_node6437, periodNodeOk_node6438, periodNodeOk_node6439,
    periodNodeOk_node6440, periodNodeOk_node6441, periodNodeOk_node6442, periodNodeOk_node6443,
    periodNodeOk_node6444, periodNodeOk_node6445, periodNodeOk_node6446, periodNodeOk_node6447,
    periodNodeOk_node6448, periodNodeOk_node6449, periodNodeOk_node6450, periodNodeOk_node6451,
    periodNodeOk_node6452, periodNodeOk_node6453, periodNodeOk_node6454, periodNodeOk_node6455,
    periodNodeOk_node6456, periodNodeOk_node6457, periodNodeOk_node6458, periodNodeOk_node6459,
    periodNodeOk_node6460, periodNodeOk_node6461, periodNodeOk_node6462, periodNodeOk_node6463]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
