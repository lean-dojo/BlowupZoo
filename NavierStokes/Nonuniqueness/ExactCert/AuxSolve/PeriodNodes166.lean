/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes154
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5312 to 5343 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5312 ≤ a ≤ 5343`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `154` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds166`: the stored words of the 32 nodes.
* `periodNodeOk_node5312` to `periodNodeOk_node5343`: one node each.
* `periodNodeOk_block166`: the 32 nodes together.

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

/-- The stored words of the nodes `5312` to `5343`: four words of 64 bits a node, a node a line. -/
def periodBounds166 : List ℕ := [
  0x000002d152c3edc0, 0x000002d152d08158, 0x000000047b0ee265, 0x00000000003fcde9,
  0x000002cdb42e05da, 0x000002cdb43a9972, 0x00000004633f1bbc, 0x00000000003fc62b,
  0x000002ca1a7e288b, 0x000002ca1a8abc23, 0x000000044bfb1de7, 0x00000000003fbeb0,
  0x000002c683a02fb2, 0x000002c683acc34a, 0x00000004353f6fc1, 0x00000000003fb77f,
  0x000002c2ee25ede3, 0x000002c2ee32817b, 0x000000041f08c18b, 0x00000000003fb09c,
  0x000002bf59926cd5, 0x000002bf599f006d, 0x000000040953e5a3, 0x00000000003faa05,
  0x000002bbc66eea64, 0x000002bbc67b7dfd, 0x00000003f41dc70d, 0x00000000003fa3b6,
  0x000002b836267574, 0x000002b83633090c, 0x00000003df635fde, 0x00000000003f9da8,
  0x000002b4aab18c59, 0x000002b4aabe1ff2, 0x00000003cb21b15c, 0x00000000003f97d0,
  0x000002b12624b1c6, 0x000002b12631455e, 0x00000003b755bf7c, 0x00000000003f9224,
  0x000002adaa3a32c8, 0x000002adaa46c660, 0x00000003a3fc9070, 0x00000000003f8c9c,
  0x000002aa37eff2a5, 0x000002aa37fc863d, 0x0000000391133036, 0x00000000003f8734,
  0x000002a6cf4e18c0, 0x000002a6cf5aac58, 0x000000037e96b72d, 0x00000000003f81e8,
  0x000002a36f63556f, 0x000002a36f6fe907, 0x000000036c845213, 0x00000000003f7cbb,
  0x000002a01678235f, 0x000002a01684b6f7, 0x000000035ad94983, 0x00000000003f77b2,
  0x0000029cc26e0a99, 0x0000029cc27a9e31, 0x000000034993073c, 0x00000000003f72d1,
  0x0000029971357cb0, 0x0000029971421048, 0x0000000338af17f6, 0x00000000003f6e1e,
  0x00000296213f6b5f, 0x00000296214bfef7, 0x00000003282b294c, 0x00000000003f699d,
  0x00000292d1d0f740, 0x00000292d1dd8ad8, 0x0000000318050430, 0x00000000003f654f,
  0x0000028f83271c67, 0x0000028f8333afff, 0x00000003083a850c, 0x00000000003f6133,
  0x0000028c3663bbb0, 0x0000028c36704f48, 0x00000002f8c99338, 0x00000000003f5d43,
  0x00000288ed498e37, 0x00000288ed5621cf, 0x00000002e9b01996, 0x00000000003f5979,
  0x00000285a9d6a238, 0x00000285a9e335d0, 0x00000002daec01c1, 0x00000000003f55cd,
  0x000002826dd34911, 0x000002826ddfdca9, 0x00000002cc7b32cb, 0x00000000003f5239,
  0x0000027f3a6d43b6, 0x0000027f3a79d74e, 0x00000002be5b939e, 0x00000000003f4eb9,
  0x0000027c0ff47a4e, 0x0000027c10010de6, 0x00000002b08b105b, 0x00000000003f4b49,
  0x00000278edc7eb38, 0x00000278edd47ed0, 0x00000002a307a16a, 0x00000000003f47ea,
  0x00000275d2777f4a, 0x00000275d28412e2, 0x0000000295cf528b, 0x00000000003f449f,
  0x00000272bc13c1ea, 0x00000272bc205582, 0x0000000288e04854, 0x00000000003f416c,
  0x0000026fa899c35f, 0x0000026fa8a656f7, 0x000000027c38c2d7, 0x00000000003f3e55,
  0x0000026c9662a0ce, 0x0000026c966f3466, 0x000000026fd71cd5, 0x00000000003f3b5e,
  0x00000269847d695f, 0x000002698489fcf7, 0x0000000263b9c7b2, 0x00000000003f388a]

/-- The node `a = 5312` passes its test. -/
theorem periodNodeOk_node5312 : periodNodeOk periodBounds166 5312 = true := by
  cega

/-- The node `a = 5313` passes its test. -/
theorem periodNodeOk_node5313 : periodNodeOk periodBounds166 5313 = true := by
  cega

/-- The node `a = 5314` passes its test. -/
theorem periodNodeOk_node5314 : periodNodeOk periodBounds166 5314 = true := by
  cega

/-- The node `a = 5315` passes its test. -/
theorem periodNodeOk_node5315 : periodNodeOk periodBounds166 5315 = true := by
  cega

/-- The node `a = 5316` passes its test. -/
theorem periodNodeOk_node5316 : periodNodeOk periodBounds166 5316 = true := by
  cega

/-- The node `a = 5317` passes its test. -/
theorem periodNodeOk_node5317 : periodNodeOk periodBounds166 5317 = true := by
  cega

/-- The node `a = 5318` passes its test. -/
theorem periodNodeOk_node5318 : periodNodeOk periodBounds166 5318 = true := by
  cega

/-- The node `a = 5319` passes its test. -/
theorem periodNodeOk_node5319 : periodNodeOk periodBounds166 5319 = true := by
  cega

/-- The node `a = 5320` passes its test. -/
theorem periodNodeOk_node5320 : periodNodeOk periodBounds166 5320 = true := by
  cega

/-- The node `a = 5321` passes its test. -/
theorem periodNodeOk_node5321 : periodNodeOk periodBounds166 5321 = true := by
  cega

/-- The node `a = 5322` passes its test. -/
theorem periodNodeOk_node5322 : periodNodeOk periodBounds166 5322 = true := by
  cega

/-- The node `a = 5323` passes its test. -/
theorem periodNodeOk_node5323 : periodNodeOk periodBounds166 5323 = true := by
  cega

/-- The node `a = 5324` passes its test. -/
theorem periodNodeOk_node5324 : periodNodeOk periodBounds166 5324 = true := by
  cega

/-- The node `a = 5325` passes its test. -/
theorem periodNodeOk_node5325 : periodNodeOk periodBounds166 5325 = true := by
  cega

/-- The node `a = 5326` passes its test. -/
theorem periodNodeOk_node5326 : periodNodeOk periodBounds166 5326 = true := by
  cega

/-- The node `a = 5327` passes its test. -/
theorem periodNodeOk_node5327 : periodNodeOk periodBounds166 5327 = true := by
  cega

/-- The node `a = 5328` passes its test. -/
theorem periodNodeOk_node5328 : periodNodeOk periodBounds166 5328 = true := by
  cega

/-- The node `a = 5329` passes its test. -/
theorem periodNodeOk_node5329 : periodNodeOk periodBounds166 5329 = true := by
  cega

/-- The node `a = 5330` passes its test. -/
theorem periodNodeOk_node5330 : periodNodeOk periodBounds166 5330 = true := by
  cega

/-- The node `a = 5331` passes its test. -/
theorem periodNodeOk_node5331 : periodNodeOk periodBounds166 5331 = true := by
  cega

/-- The node `a = 5332` passes its test. -/
theorem periodNodeOk_node5332 : periodNodeOk periodBounds166 5332 = true := by
  cega

/-- The node `a = 5333` passes its test. -/
theorem periodNodeOk_node5333 : periodNodeOk periodBounds166 5333 = true := by
  cega

/-- The node `a = 5334` passes its test. -/
theorem periodNodeOk_node5334 : periodNodeOk periodBounds166 5334 = true := by
  cega

/-- The node `a = 5335` passes its test. -/
theorem periodNodeOk_node5335 : periodNodeOk periodBounds166 5335 = true := by
  cega

/-- The node `a = 5336` passes its test. -/
theorem periodNodeOk_node5336 : periodNodeOk periodBounds166 5336 = true := by
  cega

/-- The node `a = 5337` passes its test. -/
theorem periodNodeOk_node5337 : periodNodeOk periodBounds166 5337 = true := by
  cega

/-- The node `a = 5338` passes its test. -/
theorem periodNodeOk_node5338 : periodNodeOk periodBounds166 5338 = true := by
  cega

/-- The node `a = 5339` passes its test. -/
theorem periodNodeOk_node5339 : periodNodeOk periodBounds166 5339 = true := by
  cega

/-- The node `a = 5340` passes its test. -/
theorem periodNodeOk_node5340 : periodNodeOk periodBounds166 5340 = true := by
  cega

/-- The node `a = 5341` passes its test. -/
theorem periodNodeOk_node5341 : periodNodeOk periodBounds166 5341 = true := by
  cega

/-- The node `a = 5342` passes its test. -/
theorem periodNodeOk_node5342 : periodNodeOk periodBounds166 5342 = true := by
  cega

/-- The node `a = 5343` passes its test. -/
theorem periodNodeOk_node5343 : periodNodeOk periodBounds166 5343 = true := by
  cega

/-- The nodes `5312 ≤ a ≤ 5343` pass their tests. -/
theorem periodNodeOk_block166 (a : ℕ) (h₁ : 5312 ≤ a) (h₂ : a < 5344) :
    periodNodeOk periodBounds166 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5312, periodNodeOk_node5313, periodNodeOk_node5314, periodNodeOk_node5315,
    periodNodeOk_node5316, periodNodeOk_node5317, periodNodeOk_node5318, periodNodeOk_node5319,
    periodNodeOk_node5320, periodNodeOk_node5321, periodNodeOk_node5322, periodNodeOk_node5323,
    periodNodeOk_node5324, periodNodeOk_node5325, periodNodeOk_node5326, periodNodeOk_node5327,
    periodNodeOk_node5328, periodNodeOk_node5329, periodNodeOk_node5330, periodNodeOk_node5331,
    periodNodeOk_node5332, periodNodeOk_node5333, periodNodeOk_node5334, periodNodeOk_node5335,
    periodNodeOk_node5336, periodNodeOk_node5337, periodNodeOk_node5338, periodNodeOk_node5339,
    periodNodeOk_node5340, periodNodeOk_node5341, periodNodeOk_node5342, periodNodeOk_node5343]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
