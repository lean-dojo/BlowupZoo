/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes73
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2720 to 2751 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2720 ≤ a ≤ 2751`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `73` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds85`: the stored words of the 32 nodes.
* `periodNodeOk_node2720` to `periodNodeOk_node2751`: one node each.
* `periodNodeOk_block85`: the 32 nodes together.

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

/-- The stored words of the nodes `2720` to `2751`: four words of 64 bits a node, a node a line. -/
def periodBounds85 : List ℕ := [
  0x00002c824b4e8e71, 0x00002c824b5b2209, 0x000000047bdf2c62, 0x00000000003fcde9,
  0x00002d14aaef7bed, 0x00002d14aafc0f85, 0x00000004943ded92, 0x00000000003fd5e4,
  0x00002da911388452, 0x00002da9114517ea, 0x00000004ad2fcee0, 0x00000000003fde15,
  0x00002e3fa582afa9, 0x00002e3fa58f4341, 0x00000004c6b8cd10, 0x00000000003fe679,
  0x00002ed888cea263, 0x00002ed888db35fb, 0x00000004e0dd0454, 0x00000000003fef0f,
  0x00002f73d028092c, 0x00002f73d0349cc4, 0x00000004fba0a6a5, 0x00000000003ff7df,
  0x00003011819bbbdc, 0x0000301181a84f74, 0x000000051707f35d, 0x00000000004000f2,
  0x000030b1947690f8, 0x000030b194832490, 0x0000000533173227, 0x0000000000400a54,
  0x00003153f4cd5f69, 0x00003153f4d9f301, 0x000000054fd2b2a5, 0x0000000000401415,
  0x000031f88995f46e, 0x000031f889a28806, 0x000000056d3ed136, 0x0000000000401e40,
  0x0000329f3c04cf06, 0x0000329f3c11629e, 0x000000058b60000b, 0x00000000004028de,
  0x00003347fe95797c, 0x00003347fea20d14, 0x00000005aa3ad2e8, 0x00000000004033f3,
  0x000033f2d22e68ae, 0x000033f2d23afc46, 0x00000005c9d40b29, 0x0000000000403f7d,
  0x0000349fc8353a58, 0x0000349fc841cdf0, 0x00000005ea30a1a7, 0x0000000000404b77,
  0x0000354f0110b208, 0x0000354f011d45a0, 0x000000060b55cc7f, 0x00000000004057d6,
  0x00003600a75e5da3, 0x00003600a76af13b, 0x000000062d48ff8c, 0x0000000000406492,
  0x000036b4e8ddbb95, 0x000036b4e8ea4f2d, 0x00000006500fe7b9, 0x00000000004071a7,
  0x0000376bee97e3de, 0x0000376beea47776, 0x0000000673b06241, 0x0000000000407f11,
  0x00003825d5fb184d, 0x00003825d607abe5, 0x0000000698307217, 0x0000000000408cd8,
  0x000038e2ac721464, 0x000038e2ac7ea7fc, 0x00000006bd9635fa, 0x0000000000409b07,
  0x000039a26e792d32, 0x000039a26e85c0ca, 0x00000006e3e7e1c7, 0x000000000040a9af,
  0x00003a650a736f2e, 0x00003a650a8002c6, 0x000000070b2bbcd9, 0x000000000040b8e3,
  0x00003b2a66b08f2a, 0x00003b2a66bd22c2, 0x000000073368263f, 0x000000000040c8b6,
  0x00003bf2695eb0ff, 0x00003bf2696b4497, 0x000000075ca39e4c, 0x000000000040d938,
  0x00003cbd00b0f1ab, 0x00003cbd00bd8543, 0x0000000786e4d3cd, 0x000000000040ea70,
  0x00003d8a297007d7, 0x00003d8a297c9b6f, 0x00000007b232b260, 0x000000000040fc62,
  0x00003e59f27be2fc, 0x00003e59f2887694, 0x00000007de946f1e, 0x0000000000410f07,
  0x00003f2c7c6c1367, 0x00003f2c7c78a6ff, 0x000000080c119126, 0x0000000000412256,
  0x00004001f5552ce9, 0x00004001f561c081, 0x000000083ab1f45c, 0x0000000000413645,
  0x000040da91936cf9, 0x000040da91a00091, 0x000000086a7dc614, 0x0000000000414aca,
  0x000041b68325efbf, 0x000041b683328357, 0x000000089b7d7ca7, 0x0000000000415fe2,
  0x00004295f17b5b18, 0x00004295f187eeb0, 0x00000008cdb9cc1e, 0x0000000000417594]

/-- The node `a = 2720` passes its test. -/
theorem periodNodeOk_node2720 : periodNodeOk periodBounds85 2720 = true := by
  cega

/-- The node `a = 2721` passes its test. -/
theorem periodNodeOk_node2721 : periodNodeOk periodBounds85 2721 = true := by
  cega

/-- The node `a = 2722` passes its test. -/
theorem periodNodeOk_node2722 : periodNodeOk periodBounds85 2722 = true := by
  cega

/-- The node `a = 2723` passes its test. -/
theorem periodNodeOk_node2723 : periodNodeOk periodBounds85 2723 = true := by
  cega

/-- The node `a = 2724` passes its test. -/
theorem periodNodeOk_node2724 : periodNodeOk periodBounds85 2724 = true := by
  cega

/-- The node `a = 2725` passes its test. -/
theorem periodNodeOk_node2725 : periodNodeOk periodBounds85 2725 = true := by
  cega

/-- The node `a = 2726` passes its test. -/
theorem periodNodeOk_node2726 : periodNodeOk periodBounds85 2726 = true := by
  cega

/-- The node `a = 2727` passes its test. -/
theorem periodNodeOk_node2727 : periodNodeOk periodBounds85 2727 = true := by
  cega

/-- The node `a = 2728` passes its test. -/
theorem periodNodeOk_node2728 : periodNodeOk periodBounds85 2728 = true := by
  cega

/-- The node `a = 2729` passes its test. -/
theorem periodNodeOk_node2729 : periodNodeOk periodBounds85 2729 = true := by
  cega

/-- The node `a = 2730` passes its test. -/
theorem periodNodeOk_node2730 : periodNodeOk periodBounds85 2730 = true := by
  cega

/-- The node `a = 2731` passes its test. -/
theorem periodNodeOk_node2731 : periodNodeOk periodBounds85 2731 = true := by
  cega

/-- The node `a = 2732` passes its test. -/
theorem periodNodeOk_node2732 : periodNodeOk periodBounds85 2732 = true := by
  cega

/-- The node `a = 2733` passes its test. -/
theorem periodNodeOk_node2733 : periodNodeOk periodBounds85 2733 = true := by
  cega

/-- The node `a = 2734` passes its test. -/
theorem periodNodeOk_node2734 : periodNodeOk periodBounds85 2734 = true := by
  cega

/-- The node `a = 2735` passes its test. -/
theorem periodNodeOk_node2735 : periodNodeOk periodBounds85 2735 = true := by
  cega

/-- The node `a = 2736` passes its test. -/
theorem periodNodeOk_node2736 : periodNodeOk periodBounds85 2736 = true := by
  cega

/-- The node `a = 2737` passes its test. -/
theorem periodNodeOk_node2737 : periodNodeOk periodBounds85 2737 = true := by
  cega

/-- The node `a = 2738` passes its test. -/
theorem periodNodeOk_node2738 : periodNodeOk periodBounds85 2738 = true := by
  cega

/-- The node `a = 2739` passes its test. -/
theorem periodNodeOk_node2739 : periodNodeOk periodBounds85 2739 = true := by
  cega

/-- The node `a = 2740` passes its test. -/
theorem periodNodeOk_node2740 : periodNodeOk periodBounds85 2740 = true := by
  cega

/-- The node `a = 2741` passes its test. -/
theorem periodNodeOk_node2741 : periodNodeOk periodBounds85 2741 = true := by
  cega

/-- The node `a = 2742` passes its test. -/
theorem periodNodeOk_node2742 : periodNodeOk periodBounds85 2742 = true := by
  cega

/-- The node `a = 2743` passes its test. -/
theorem periodNodeOk_node2743 : periodNodeOk periodBounds85 2743 = true := by
  cega

/-- The node `a = 2744` passes its test. -/
theorem periodNodeOk_node2744 : periodNodeOk periodBounds85 2744 = true := by
  cega

/-- The node `a = 2745` passes its test. -/
theorem periodNodeOk_node2745 : periodNodeOk periodBounds85 2745 = true := by
  cega

/-- The node `a = 2746` passes its test. -/
theorem periodNodeOk_node2746 : periodNodeOk periodBounds85 2746 = true := by
  cega

/-- The node `a = 2747` passes its test. -/
theorem periodNodeOk_node2747 : periodNodeOk periodBounds85 2747 = true := by
  cega

/-- The node `a = 2748` passes its test. -/
theorem periodNodeOk_node2748 : periodNodeOk periodBounds85 2748 = true := by
  cega

/-- The node `a = 2749` passes its test. -/
theorem periodNodeOk_node2749 : periodNodeOk periodBounds85 2749 = true := by
  cega

/-- The node `a = 2750` passes its test. -/
theorem periodNodeOk_node2750 : periodNodeOk periodBounds85 2750 = true := by
  cega

/-- The node `a = 2751` passes its test. -/
theorem periodNodeOk_node2751 : periodNodeOk periodBounds85 2751 = true := by
  cega

/-- The nodes `2720 ≤ a ≤ 2751` pass their tests. -/
theorem periodNodeOk_block85 (a : ℕ) (h₁ : 2720 ≤ a) (h₂ : a < 2752) :
    periodNodeOk periodBounds85 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2720, periodNodeOk_node2721, periodNodeOk_node2722, periodNodeOk_node2723,
    periodNodeOk_node2724, periodNodeOk_node2725, periodNodeOk_node2726, periodNodeOk_node2727,
    periodNodeOk_node2728, periodNodeOk_node2729, periodNodeOk_node2730, periodNodeOk_node2731,
    periodNodeOk_node2732, periodNodeOk_node2733, periodNodeOk_node2734, periodNodeOk_node2735,
    periodNodeOk_node2736, periodNodeOk_node2737, periodNodeOk_node2738, periodNodeOk_node2739,
    periodNodeOk_node2740, periodNodeOk_node2741, periodNodeOk_node2742, periodNodeOk_node2743,
    periodNodeOk_node2744, periodNodeOk_node2745, periodNodeOk_node2746, periodNodeOk_node2747,
    periodNodeOk_node2748, periodNodeOk_node2749, periodNodeOk_node2750, periodNodeOk_node2751]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
