/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes165
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5664 to 5695 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5664 ≤ a ≤ 5695`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `165` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds177`: the stored words of the 32 nodes.
* `periodNodeOk_node5664` to `periodNodeOk_node5695`: one node each.
* `periodNodeOk_block177`: the 32 nodes together.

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

/-- The stored words of the nodes `5664` to `5695`: four words of 64 bits a node, a node a line. -/
def periodBounds177 : List ℕ := [
  0x00000071dd79337f, 0x00000071dd85c717, 0x00000000032614ff, 0x00000000003ee1f4,
  0x0000007122b5c5bb, 0x0000007122c25953, 0x000000000318c682, 0x00000000003ee1f4,
  0x00000070689535ab, 0x0000007068a1c943, 0x00000000030bb382, 0x00000000003ee1f4,
  0x0000006fafa2cd18, 0x0000006fafaf60b0, 0x0000000002feda6a, 0x00000000003ee1f4,
  0x0000006ef852c6f6, 0x0000006ef85f5a8e, 0x0000000002f238a6, 0x00000000003ee1f4,
  0x0000006e42e92459, 0x0000006e42f5b7f1, 0x0000000002e5cb0e, 0x00000000003ee1f4,
  0x0000006d8f6b2863, 0x0000006d8f77bbfb, 0x0000000002d98e70, 0x00000000003ee1f4,
  0x0000006cdd9e908a, 0x0000006cddab2423, 0x0000000002cd8012, 0x00000000003ee1f4,
  0x0000006c2d16a48c, 0x0000006c2d233824, 0x0000000002c19e28, 0x00000000003ee1f4,
  0x0000006b7d4c31f5, 0x0000006b7d58c58e, 0x0000000002b5e805, 0x00000000003ee1f4,
  0x0000006acdbb1f43, 0x0000006acdc7b2db, 0x0000000002aa5e15, 0x00000000003ee1f4,
  0x0000006a1dff0ae9, 0x0000006a1e0b9e81, 0x00000000029f019c, 0x00000000003ee1f4,
  0x000000696de8af07, 0x000000696df5429f, 0x000000000293d43e, 0x00000000003ee1f4,
  0x00000068bd87710c, 0x00000068bd9404a4, 0x000000000288d784, 0x00000000003ee1f4,
  0x000000680d253185, 0x000000680d31c51d, 0x00000000027e0c5d, 0x00000000003ee1f4,
  0x000000675d35789a, 0x000000675d420c32, 0x00000000027372c6, 0x00000000003ee1f4,
  0x00000066ae3bd050, 0x00000066ae4863e8, 0x00000000026909b1, 0x00000000003ee1f4,
  0x0000006600aef068, 0x0000006600bb8400, 0x00000000025ecf1b, 0x00000000003ee1f4,
  0x0000006554def8e1, 0x0000006554eb8c79, 0x000000000254c05e, 0x00000000003ee1f4,
  0x00000064aae441d2, 0x00000064aaf0d56a, 0x00000000024adaa3, 0x00000000003ee1f4,
  0x00000064029a68e3, 0x0000006402a6fc7b, 0x0000000002411b63, 0x00000000003ee1f4,
  0x000000635ba89e15, 0x000000635bb531ad, 0x00000000023780cb, 0x00000000003ee1f4,
  0x00000062b5954eb9, 0x00000062b5a1e251, 0x00000000022e0a00, 0x00000000003ee1f4,
  0x000000620fe0ce83, 0x000000620fed621b, 0x000000000224b726, 0x00000000003ee1f4,
  0x000000616a21170c, 0x000000616a2daaa4, 0x00000000021b8938, 0x00000000003ee1f4,
  0x00000060c4188346, 0x00000060c42516de, 0x00000000021281a4, 0x00000000003ee1f4,
  0x000000601dc29a50, 0x000000601dcf2de8, 0x000000000209a1e2, 0x00000000003ee1f4,
  0x0000005f77544094, 0x0000005f7760d42c, 0x000000000200eafd, 0x00000000003ee1f4,
  0x0000005ed12f732c, 0x0000005ed13c06c4, 0x0000000001f85d40, 0x00000000003ee1f4,
  0x0000005e2bcd63f9, 0x0000005e2bd9f791, 0x0000000001eff80b, 0x00000000003ee1f4,
  0x0000005d87a3d108, 0x0000005d87b064a0, 0x0000000001e7b9d6, 0x00000000003ee1f4,
  0x0000005ce50b637e, 0x0000005ce517f716, 0x0000000001dfa075, 0x00000000003ee1f4]

/-- The node `a = 5664` passes its test. -/
theorem periodNodeOk_node5664 : periodNodeOk periodBounds177 5664 = true := by
  cega

/-- The node `a = 5665` passes its test. -/
theorem periodNodeOk_node5665 : periodNodeOk periodBounds177 5665 = true := by
  cega

/-- The node `a = 5666` passes its test. -/
theorem periodNodeOk_node5666 : periodNodeOk periodBounds177 5666 = true := by
  cega

/-- The node `a = 5667` passes its test. -/
theorem periodNodeOk_node5667 : periodNodeOk periodBounds177 5667 = true := by
  cega

/-- The node `a = 5668` passes its test. -/
theorem periodNodeOk_node5668 : periodNodeOk periodBounds177 5668 = true := by
  cega

/-- The node `a = 5669` passes its test. -/
theorem periodNodeOk_node5669 : periodNodeOk periodBounds177 5669 = true := by
  cega

/-- The node `a = 5670` passes its test. -/
theorem periodNodeOk_node5670 : periodNodeOk periodBounds177 5670 = true := by
  cega

/-- The node `a = 5671` passes its test. -/
theorem periodNodeOk_node5671 : periodNodeOk periodBounds177 5671 = true := by
  cega

/-- The node `a = 5672` passes its test. -/
theorem periodNodeOk_node5672 : periodNodeOk periodBounds177 5672 = true := by
  cega

/-- The node `a = 5673` passes its test. -/
theorem periodNodeOk_node5673 : periodNodeOk periodBounds177 5673 = true := by
  cega

/-- The node `a = 5674` passes its test. -/
theorem periodNodeOk_node5674 : periodNodeOk periodBounds177 5674 = true := by
  cega

/-- The node `a = 5675` passes its test. -/
theorem periodNodeOk_node5675 : periodNodeOk periodBounds177 5675 = true := by
  cega

/-- The node `a = 5676` passes its test. -/
theorem periodNodeOk_node5676 : periodNodeOk periodBounds177 5676 = true := by
  cega

/-- The node `a = 5677` passes its test. -/
theorem periodNodeOk_node5677 : periodNodeOk periodBounds177 5677 = true := by
  cega

/-- The node `a = 5678` passes its test. -/
theorem periodNodeOk_node5678 : periodNodeOk periodBounds177 5678 = true := by
  cega

/-- The node `a = 5679` passes its test. -/
theorem periodNodeOk_node5679 : periodNodeOk periodBounds177 5679 = true := by
  cega

/-- The node `a = 5680` passes its test. -/
theorem periodNodeOk_node5680 : periodNodeOk periodBounds177 5680 = true := by
  cega

/-- The node `a = 5681` passes its test. -/
theorem periodNodeOk_node5681 : periodNodeOk periodBounds177 5681 = true := by
  cega

/-- The node `a = 5682` passes its test. -/
theorem periodNodeOk_node5682 : periodNodeOk periodBounds177 5682 = true := by
  cega

/-- The node `a = 5683` passes its test. -/
theorem periodNodeOk_node5683 : periodNodeOk periodBounds177 5683 = true := by
  cega

/-- The node `a = 5684` passes its test. -/
theorem periodNodeOk_node5684 : periodNodeOk periodBounds177 5684 = true := by
  cega

/-- The node `a = 5685` passes its test. -/
theorem periodNodeOk_node5685 : periodNodeOk periodBounds177 5685 = true := by
  cega

/-- The node `a = 5686` passes its test. -/
theorem periodNodeOk_node5686 : periodNodeOk periodBounds177 5686 = true := by
  cega

/-- The node `a = 5687` passes its test. -/
theorem periodNodeOk_node5687 : periodNodeOk periodBounds177 5687 = true := by
  cega

/-- The node `a = 5688` passes its test. -/
theorem periodNodeOk_node5688 : periodNodeOk periodBounds177 5688 = true := by
  cega

/-- The node `a = 5689` passes its test. -/
theorem periodNodeOk_node5689 : periodNodeOk periodBounds177 5689 = true := by
  cega

/-- The node `a = 5690` passes its test. -/
theorem periodNodeOk_node5690 : periodNodeOk periodBounds177 5690 = true := by
  cega

/-- The node `a = 5691` passes its test. -/
theorem periodNodeOk_node5691 : periodNodeOk periodBounds177 5691 = true := by
  cega

/-- The node `a = 5692` passes its test. -/
theorem periodNodeOk_node5692 : periodNodeOk periodBounds177 5692 = true := by
  cega

/-- The node `a = 5693` passes its test. -/
theorem periodNodeOk_node5693 : periodNodeOk periodBounds177 5693 = true := by
  cega

/-- The node `a = 5694` passes its test. -/
theorem periodNodeOk_node5694 : periodNodeOk periodBounds177 5694 = true := by
  cega

/-- The node `a = 5695` passes its test. -/
theorem periodNodeOk_node5695 : periodNodeOk periodBounds177 5695 = true := by
  cega

/-- The nodes `5664 ≤ a ≤ 5695` pass their tests. -/
theorem periodNodeOk_block177 (a : ℕ) (h₁ : 5664 ≤ a) (h₂ : a < 5696) :
    periodNodeOk periodBounds177 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5664, periodNodeOk_node5665, periodNodeOk_node5666, periodNodeOk_node5667,
    periodNodeOk_node5668, periodNodeOk_node5669, periodNodeOk_node5670, periodNodeOk_node5671,
    periodNodeOk_node5672, periodNodeOk_node5673, periodNodeOk_node5674, periodNodeOk_node5675,
    periodNodeOk_node5676, periodNodeOk_node5677, periodNodeOk_node5678, periodNodeOk_node5679,
    periodNodeOk_node5680, periodNodeOk_node5681, periodNodeOk_node5682, periodNodeOk_node5683,
    periodNodeOk_node5684, periodNodeOk_node5685, periodNodeOk_node5686, periodNodeOk_node5687,
    periodNodeOk_node5688, periodNodeOk_node5689, periodNodeOk_node5690, periodNodeOk_node5691,
    periodNodeOk_node5692, periodNodeOk_node5693, periodNodeOk_node5694, periodNodeOk_node5695]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
