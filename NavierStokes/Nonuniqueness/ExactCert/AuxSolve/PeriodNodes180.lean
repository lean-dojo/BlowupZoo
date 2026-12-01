/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes168
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5760 to 5791 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5760 ≤ a ≤ 5791`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `168` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds180`: the stored words of the 32 nodes.
* `periodNodeOk_node5760` to `periodNodeOk_node5791`: one node each.
* `periodNodeOk_block180`: the 32 nodes together.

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

/-- The stored words of the nodes `5760` to `5791`: four words of 64 bits a node, a node a line. -/
def periodBounds180 : List ℕ := [
  0x0000003968649906, 0x0000003968712c9e, 0x0000000000a7ad57, 0x00000000003ee1f4,
  0x00000038f03584d5, 0x00000038f042186d, 0x0000000000a541c1, 0x00000000003ee1f4,
  0x0000003879405c18, 0x00000038794cefb0, 0x0000000000a2e2cc, 0x00000000003ee1f4,
  0x0000003803921f41, 0x00000038039eb2d9, 0x0000000000a08f4d, 0x00000000003ee1f4,
  0x000000378f10fd63, 0x000000378f1d90fb, 0x00000000009e464a, 0x00000000003ee1f4,
  0x000000371b824a49, 0x000000371b8edde1, 0x00000000009c071f, 0x00000000003ee1f4,
  0x00000036a89785e9, 0x00000036a8a41981, 0x000000000099d199, 0x00000000003ee1f4,
  0x0000003635ff8e3d, 0x00000036360c21d5, 0x000000000097a5ef, 0x00000000003ee1f4,
  0x00000035c37830ae, 0x00000035c384c446, 0x00000000009584ab, 0x00000000003ee1f4,
  0x0000003550dc43f3, 0x0000003550e8d78b, 0x0000000000936e7f, 0x00000000003ee1f4,
  0x00000034de2b41ad, 0x00000034de37d545, 0x0000000000916412, 0x00000000003ee1f4,
  0x000000346b88cf48, 0x000000346b9562e0, 0x00000000008f65d2, 0x00000000003ee1f4,
  0x00000033f9346f91, 0x00000033f9410329, 0x00000000008d73d6, 0x00000000003ee1f4,
  0x00000033877b49e8, 0x000000338787dd80, 0x00000000008b8dce, 0x00000000003ee1f4,
  0x0000003316a731cf, 0x0000003316b3c567, 0x000000000089b30d, 0x00000000003ee1f4,
  0x00000032a6eea27e, 0x00000032a6fb3616, 0x000000000087e2aa, 0x00000000003ee1f4,
  0x0000003238691e86, 0x000000323875b21e, 0x0000000000861ba4, 0x00000000003ee1f4,
  0x00000031cb0a66fb, 0x00000031cb16fa93, 0x0000000000845d19, 0x00000000003ee1f4,
  0x000000315ea57ea8, 0x000000315eb21240, 0x000000000082a664, 0x00000000003ee1f4,
  0x00000030f2f6bd7b, 0x00000030f3035113, 0x000000000080f73f, 0x00000000003ee1f4,
  0x0000003087b2b194, 0x0000003087bf452c, 0x00000000007f4fc0, 0x00000000003ee1f4,
  0x000000301c9683cf, 0x000000301ca31767, 0x00000000007db04c, 0x00000000003ee1f4,
  0x0000002fb1764841, 0x0000002fb182dbd9, 0x00000000007c1977, 0x00000000003ee1f4,
  0x0000002f464621e2, 0x0000002f4652b57a, 0x00000000007a8bd5, 0x00000000003ee1f4,
  0x0000002edb1c4e37, 0x0000002edb28e1cf, 0x00000000007907d8, 0x00000000003ee1f4,
  0x0000002e702bc308, 0x0000002e703856a0, 0x0000000000778dab, 0x00000000003ee1f4,
  0x0000002e05b8a7fb, 0x0000002e05c53b93, 0x0000000000761d26, 0x00000000003ee1f4,
  0x0000002d9c094442, 0x0000002d9c15d7da, 0x000000000074b5cc, 0x00000000003ee1f4,
  0x0000002d3356af8e, 0x0000002d33634326, 0x00000000007356e4, 0x00000000003ee1f4,
  0x0000002ccbc09385, 0x0000002ccbcd271d, 0x000000000071ff9a, 0x00000000003ee1f4,
  0x0000002c65469604, 0x0000002c6553299c, 0x000000000070af22, 0x00000000003ee1f4,
  0x0000002bffc8c530, 0x0000002bffd558c8, 0x00000000006f64e1, 0x00000000003ee1f4]

/-- The node `a = 5760` passes its test. -/
theorem periodNodeOk_node5760 : periodNodeOk periodBounds180 5760 = true := by
  cega

/-- The node `a = 5761` passes its test. -/
theorem periodNodeOk_node5761 : periodNodeOk periodBounds180 5761 = true := by
  cega

/-- The node `a = 5762` passes its test. -/
theorem periodNodeOk_node5762 : periodNodeOk periodBounds180 5762 = true := by
  cega

/-- The node `a = 5763` passes its test. -/
theorem periodNodeOk_node5763 : periodNodeOk periodBounds180 5763 = true := by
  cega

/-- The node `a = 5764` passes its test. -/
theorem periodNodeOk_node5764 : periodNodeOk periodBounds180 5764 = true := by
  cega

/-- The node `a = 5765` passes its test. -/
theorem periodNodeOk_node5765 : periodNodeOk periodBounds180 5765 = true := by
  cega

/-- The node `a = 5766` passes its test. -/
theorem periodNodeOk_node5766 : periodNodeOk periodBounds180 5766 = true := by
  cega

/-- The node `a = 5767` passes its test. -/
theorem periodNodeOk_node5767 : periodNodeOk periodBounds180 5767 = true := by
  cega

/-- The node `a = 5768` passes its test. -/
theorem periodNodeOk_node5768 : periodNodeOk periodBounds180 5768 = true := by
  cega

/-- The node `a = 5769` passes its test. -/
theorem periodNodeOk_node5769 : periodNodeOk periodBounds180 5769 = true := by
  cega

/-- The node `a = 5770` passes its test. -/
theorem periodNodeOk_node5770 : periodNodeOk periodBounds180 5770 = true := by
  cega

/-- The node `a = 5771` passes its test. -/
theorem periodNodeOk_node5771 : periodNodeOk periodBounds180 5771 = true := by
  cega

/-- The node `a = 5772` passes its test. -/
theorem periodNodeOk_node5772 : periodNodeOk periodBounds180 5772 = true := by
  cega

/-- The node `a = 5773` passes its test. -/
theorem periodNodeOk_node5773 : periodNodeOk periodBounds180 5773 = true := by
  cega

/-- The node `a = 5774` passes its test. -/
theorem periodNodeOk_node5774 : periodNodeOk periodBounds180 5774 = true := by
  cega

/-- The node `a = 5775` passes its test. -/
theorem periodNodeOk_node5775 : periodNodeOk periodBounds180 5775 = true := by
  cega

/-- The node `a = 5776` passes its test. -/
theorem periodNodeOk_node5776 : periodNodeOk periodBounds180 5776 = true := by
  cega

/-- The node `a = 5777` passes its test. -/
theorem periodNodeOk_node5777 : periodNodeOk periodBounds180 5777 = true := by
  cega

/-- The node `a = 5778` passes its test. -/
theorem periodNodeOk_node5778 : periodNodeOk periodBounds180 5778 = true := by
  cega

/-- The node `a = 5779` passes its test. -/
theorem periodNodeOk_node5779 : periodNodeOk periodBounds180 5779 = true := by
  cega

/-- The node `a = 5780` passes its test. -/
theorem periodNodeOk_node5780 : periodNodeOk periodBounds180 5780 = true := by
  cega

/-- The node `a = 5781` passes its test. -/
theorem periodNodeOk_node5781 : periodNodeOk periodBounds180 5781 = true := by
  cega

/-- The node `a = 5782` passes its test. -/
theorem periodNodeOk_node5782 : periodNodeOk periodBounds180 5782 = true := by
  cega

/-- The node `a = 5783` passes its test. -/
theorem periodNodeOk_node5783 : periodNodeOk periodBounds180 5783 = true := by
  cega

/-- The node `a = 5784` passes its test. -/
theorem periodNodeOk_node5784 : periodNodeOk periodBounds180 5784 = true := by
  cega

/-- The node `a = 5785` passes its test. -/
theorem periodNodeOk_node5785 : periodNodeOk periodBounds180 5785 = true := by
  cega

/-- The node `a = 5786` passes its test. -/
theorem periodNodeOk_node5786 : periodNodeOk periodBounds180 5786 = true := by
  cega

/-- The node `a = 5787` passes its test. -/
theorem periodNodeOk_node5787 : periodNodeOk periodBounds180 5787 = true := by
  cega

/-- The node `a = 5788` passes its test. -/
theorem periodNodeOk_node5788 : periodNodeOk periodBounds180 5788 = true := by
  cega

/-- The node `a = 5789` passes its test. -/
theorem periodNodeOk_node5789 : periodNodeOk periodBounds180 5789 = true := by
  cega

/-- The node `a = 5790` passes its test. -/
theorem periodNodeOk_node5790 : periodNodeOk periodBounds180 5790 = true := by
  cega

/-- The node `a = 5791` passes its test. -/
theorem periodNodeOk_node5791 : periodNodeOk periodBounds180 5791 = true := by
  cega

/-- The nodes `5760 ≤ a ≤ 5791` pass their tests. -/
theorem periodNodeOk_block180 (a : ℕ) (h₁ : 5760 ≤ a) (h₂ : a < 5792) :
    periodNodeOk periodBounds180 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5760, periodNodeOk_node5761, periodNodeOk_node5762, periodNodeOk_node5763,
    periodNodeOk_node5764, periodNodeOk_node5765, periodNodeOk_node5766, periodNodeOk_node5767,
    periodNodeOk_node5768, periodNodeOk_node5769, periodNodeOk_node5770, periodNodeOk_node5771,
    periodNodeOk_node5772, periodNodeOk_node5773, periodNodeOk_node5774, periodNodeOk_node5775,
    periodNodeOk_node5776, periodNodeOk_node5777, periodNodeOk_node5778, periodNodeOk_node5779,
    periodNodeOk_node5780, periodNodeOk_node5781, periodNodeOk_node5782, periodNodeOk_node5783,
    periodNodeOk_node5784, periodNodeOk_node5785, periodNodeOk_node5786, periodNodeOk_node5787,
    periodNodeOk_node5788, periodNodeOk_node5789, periodNodeOk_node5790, periodNodeOk_node5791]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
