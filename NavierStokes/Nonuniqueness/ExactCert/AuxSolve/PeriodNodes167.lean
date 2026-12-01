/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes155
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5344 to 5375 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5344 ≤ a ≤ 5375`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `155` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds167`: the stored words of the 32 nodes.
* `periodNodeOk_node5344` to `periodNodeOk_node5375`: one node each.
* `periodNodeOk_block167`: the 32 nodes together.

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

/-- The stored words of the nodes `5344` to `5375`: four words of 64 bits a node, a node a line. -/
def periodBounds167 : List ℕ := [
  0x0000026672df99cf, 0x0000026672ec2d67, 0x0000000257df44f1, 0x00000000003f35d7,
  0x0000026362627108, 0x00000263626f04a0, 0x000000024c461ebb, 0x00000000003f3343,
  0x00000260548f052a, 0x00000260549b98c2, 0x0000000240ece0ef, 0x00000000003f30ca,
  0x0000025d4b455f6f, 0x0000025d4b51f307, 0x0000000235d21433, 0x00000000003f2e66,
  0x0000025a48520c81, 0x0000025a485ea019, 0x000000022af43c02, 0x00000000003f2c13,
  0x000002574d08a426, 0x000002574d1537be, 0x000000022051d809, 0x00000000003f29cc,
  0x0000025459f8a73d, 0x000002545a053ad5, 0x0000000215e96863, 0x00000000003f278f,
  0x000002516ecce325, 0x000002516ed976bd, 0x000000020bb973b3, 0x00000000003f255c,
  0x0000024e8a5cdc5d, 0x0000024e8a696ff5, 0x0000000201c08daf, 0x00000000003f2333,
  0x0000024baaece9e0, 0x0000024baaf97d78, 0x00000001f7fd5c9e, 0x00000000003f2117,
  0x00000248ce8eeee5, 0x00000248ce9b827d, 0x00000001ee6e9c90, 0x00000000003f1f0d,
  0x00000245f38dd3b8, 0x00000245f39a6750, 0x00000001e5131f94, 0x00000000003f1d17,
  0x0000024318cb5499, 0x0000024318d7e831, 0x00000001dbe9cae9, 0x00000000003f1b37,
  0x000002403dfb45ac, 0x000002403e07d944, 0x00000001d2f191bf, 0x00000000003f196e,
  0x0000023d63afe467, 0x0000023d63bc77ff, 0x00000001ca296eb3, 0x00000000003f17bb,
  0x0000023a8b35b186, 0x0000023a8b42451e, 0x00000001c1905d66, 0x00000000003f161c,
  0x00000237b647c365, 0x00000237b65456fd, 0x00000001b9255588, 0x00000000003f148c,
  0x00000234e6ad5e19, 0x00000234e6b9f1b1, 0x00000001b0e74869, 0x00000000003f1308,
  0x000002321dd5c6f9, 0x000002321de25a91, 0x00000001a8d52168, 0x00000000003f118c,
  0x0000022f5c876977, 0x0000022f5c93fd0f, 0x00000001a0edc930, 0x00000000003f1015,
  0x0000022ca2b39055, 0x0000022ca2c023ed, 0x0000000199302ae2, 0x00000000003f0ea4,
  0x00000229ef7896ca, 0x00000229ef852a62, 0x00000001919b3a01, 0x00000000003f0d39,
  0x0000022741529024, 0x00000227415f23bc, 0x000000018a2df7ce, 0x00000000003f0bd5,
  0x00000224966fe477, 0x00000224967c780f, 0x0000000182e776db, 0x00000000003f0a7b,
  0x00000221ed16e07c, 0x00000221ed237414, 0x000000017bc6dc0a, 0x00000000003f092d,
  0x0000021f44052895, 0x0000021f4411bc2d, 0x0000000174cb5ccf, 0x00000000003f07ed,
  0x0000021c9ab3a56c, 0x0000021c9ac03904, 0x000000016df43b08, 0x00000000003f06bd,
  0x00000219f170543d, 0x00000219f17ce7d5, 0x000000016740bf68, 0x00000000003f059d,
  0x0000021749495122, 0x000002174955e4ba, 0x0000000160b0339b, 0x00000000003f048a,
  0x00000214a3cec2db, 0x00000214a3db5673, 0x000000015a41dd6a, 0x00000000003f0383,
  0x0000021202b9b5d2, 0x0000021202c6496a, 0x0000000153f4fbe5, 0x00000000003f0285,
  0x0000020f678b1038, 0x0000020f6797a3d0, 0x000000014dc8c71e, 0x00000000003f018c]

/-- The node `a = 5344` passes its test. -/
theorem periodNodeOk_node5344 : periodNodeOk periodBounds167 5344 = true := by
  cega

/-- The node `a = 5345` passes its test. -/
theorem periodNodeOk_node5345 : periodNodeOk periodBounds167 5345 = true := by
  cega

/-- The node `a = 5346` passes its test. -/
theorem periodNodeOk_node5346 : periodNodeOk periodBounds167 5346 = true := by
  cega

/-- The node `a = 5347` passes its test. -/
theorem periodNodeOk_node5347 : periodNodeOk periodBounds167 5347 = true := by
  cega

/-- The node `a = 5348` passes its test. -/
theorem periodNodeOk_node5348 : periodNodeOk periodBounds167 5348 = true := by
  cega

/-- The node `a = 5349` passes its test. -/
theorem periodNodeOk_node5349 : periodNodeOk periodBounds167 5349 = true := by
  cega

/-- The node `a = 5350` passes its test. -/
theorem periodNodeOk_node5350 : periodNodeOk periodBounds167 5350 = true := by
  cega

/-- The node `a = 5351` passes its test. -/
theorem periodNodeOk_node5351 : periodNodeOk periodBounds167 5351 = true := by
  cega

/-- The node `a = 5352` passes its test. -/
theorem periodNodeOk_node5352 : periodNodeOk periodBounds167 5352 = true := by
  cega

/-- The node `a = 5353` passes its test. -/
theorem periodNodeOk_node5353 : periodNodeOk periodBounds167 5353 = true := by
  cega

/-- The node `a = 5354` passes its test. -/
theorem periodNodeOk_node5354 : periodNodeOk periodBounds167 5354 = true := by
  cega

/-- The node `a = 5355` passes its test. -/
theorem periodNodeOk_node5355 : periodNodeOk periodBounds167 5355 = true := by
  cega

/-- The node `a = 5356` passes its test. -/
theorem periodNodeOk_node5356 : periodNodeOk periodBounds167 5356 = true := by
  cega

/-- The node `a = 5357` passes its test. -/
theorem periodNodeOk_node5357 : periodNodeOk periodBounds167 5357 = true := by
  cega

/-- The node `a = 5358` passes its test. -/
theorem periodNodeOk_node5358 : periodNodeOk periodBounds167 5358 = true := by
  cega

/-- The node `a = 5359` passes its test. -/
theorem periodNodeOk_node5359 : periodNodeOk periodBounds167 5359 = true := by
  cega

/-- The node `a = 5360` passes its test. -/
theorem periodNodeOk_node5360 : periodNodeOk periodBounds167 5360 = true := by
  cega

/-- The node `a = 5361` passes its test. -/
theorem periodNodeOk_node5361 : periodNodeOk periodBounds167 5361 = true := by
  cega

/-- The node `a = 5362` passes its test. -/
theorem periodNodeOk_node5362 : periodNodeOk periodBounds167 5362 = true := by
  cega

/-- The node `a = 5363` passes its test. -/
theorem periodNodeOk_node5363 : periodNodeOk periodBounds167 5363 = true := by
  cega

/-- The node `a = 5364` passes its test. -/
theorem periodNodeOk_node5364 : periodNodeOk periodBounds167 5364 = true := by
  cega

/-- The node `a = 5365` passes its test. -/
theorem periodNodeOk_node5365 : periodNodeOk periodBounds167 5365 = true := by
  cega

/-- The node `a = 5366` passes its test. -/
theorem periodNodeOk_node5366 : periodNodeOk periodBounds167 5366 = true := by
  cega

/-- The node `a = 5367` passes its test. -/
theorem periodNodeOk_node5367 : periodNodeOk periodBounds167 5367 = true := by
  cega

/-- The node `a = 5368` passes its test. -/
theorem periodNodeOk_node5368 : periodNodeOk periodBounds167 5368 = true := by
  cega

/-- The node `a = 5369` passes its test. -/
theorem periodNodeOk_node5369 : periodNodeOk periodBounds167 5369 = true := by
  cega

/-- The node `a = 5370` passes its test. -/
theorem periodNodeOk_node5370 : periodNodeOk periodBounds167 5370 = true := by
  cega

/-- The node `a = 5371` passes its test. -/
theorem periodNodeOk_node5371 : periodNodeOk periodBounds167 5371 = true := by
  cega

/-- The node `a = 5372` passes its test. -/
theorem periodNodeOk_node5372 : periodNodeOk periodBounds167 5372 = true := by
  cega

/-- The node `a = 5373` passes its test. -/
theorem periodNodeOk_node5373 : periodNodeOk periodBounds167 5373 = true := by
  cega

/-- The node `a = 5374` passes its test. -/
theorem periodNodeOk_node5374 : periodNodeOk periodBounds167 5374 = true := by
  cega

/-- The node `a = 5375` passes its test. -/
theorem periodNodeOk_node5375 : periodNodeOk periodBounds167 5375 = true := by
  cega

/-- The nodes `5344 ≤ a ≤ 5375` pass their tests. -/
theorem periodNodeOk_block167 (a : ℕ) (h₁ : 5344 ≤ a) (h₂ : a < 5376) :
    periodNodeOk periodBounds167 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5344, periodNodeOk_node5345, periodNodeOk_node5346, periodNodeOk_node5347,
    periodNodeOk_node5348, periodNodeOk_node5349, periodNodeOk_node5350, periodNodeOk_node5351,
    periodNodeOk_node5352, periodNodeOk_node5353, periodNodeOk_node5354, periodNodeOk_node5355,
    periodNodeOk_node5356, periodNodeOk_node5357, periodNodeOk_node5358, periodNodeOk_node5359,
    periodNodeOk_node5360, periodNodeOk_node5361, periodNodeOk_node5362, periodNodeOk_node5363,
    periodNodeOk_node5364, periodNodeOk_node5365, periodNodeOk_node5366, periodNodeOk_node5367,
    periodNodeOk_node5368, periodNodeOk_node5369, periodNodeOk_node5370, periodNodeOk_node5371,
    periodNodeOk_node5372, periodNodeOk_node5373, periodNodeOk_node5374, periodNodeOk_node5375]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
