/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes198
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6720 to 6751 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6720 ≤ a ≤ 6751`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `198` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds210`: the stored words of the 32 nodes.
* `periodNodeOk_node6720` to `periodNodeOk_node6751`: one node each.
* `periodNodeOk_block210`: the 32 nodes together.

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

/-- The stored words of the nodes `6720` to `6751`: four words of 64 bits a node, a node a line. -/
def periodBounds210 : List ℕ := [
  0x000021e9491fa14d, 0x000021e9492c34e5, 0x0000000338af17f6, 0x00000000003f6e1e,
  0x0000225ce61a7eb2, 0x0000225ce627124b, 0x000000034993073c, 0x00000000003f72d1,
  0x000022d1e1d0635a, 0x000022d1e1dcf6f2, 0x000000035ad94983, 0x00000000003f77b2,
  0x000023484e8415db, 0x000023484e90a973, 0x000000036c845213, 0x00000000003f7cbb,
  0x000023c0483ffa5f, 0x000023c0484c8df7, 0x000000037e96b72d, 0x00000000003f81e8,
  0x00002439f0282d98, 0x00002439f034c130, 0x0000000391133036, 0x00000000003f8734,
  0x000024b5669d7ae9, 0x000024b566aa0e82, 0x00000003a3fc9070, 0x00000000003f8c9c,
  0x00002532c5781322, 0x00002532c584a6ba, 0x00000003b755bf7c, 0x00000000003f9224,
  0x000025b21ba0792b, 0x000025b21bad0cc3, 0x00000003cb21b15c, 0x00000000003f97d0,
  0x000026336b05086f, 0x000026336b119c07, 0x00000003df635fde, 0x00000000003f9da8,
  0x000026b6a969c279, 0x000026b6a9765611, 0x00000003f41dc70d, 0x00000000003fa3b6,
  0x0000273bc3f1c69b, 0x0000273bc3fe5a33, 0x000000040953e5a3, 0x00000000003faa05,
  0x000027c2a4a7a776, 0x000027c2a4b43b0e, 0x000000041f08c18b, 0x00000000003fb09c,
  0x0000284b38d564fe, 0x0000284b38e1f896, 0x00000004353f6fc1, 0x00000000003fb77f,
  0x000028d576c8bd46, 0x000028d576d550de, 0x000000044bfb1de7, 0x00000000003fbeb0,
  0x0000296161ba2c2d, 0x0000296161c6bfc5, 0x00000004633f1bbc, 0x00000000003fc62b,
  0x000029ef0af0ae84, 0x000029ef0afd421c, 0x000000047b0ee265, 0x00000000003fcde9,
  0x00002a7e8fd57737, 0x00002a7e8fe20acf, 0x00000004936e181f, 0x00000000003fd5e4,
  0x00002b101557acb8, 0x00002b1015644050, 0x00000004ac608f8e, 0x00000000003fde15,
  0x00002ba3c19a4c14, 0x00002ba3c1a6dfac, 0x00000004c5ea42f7, 0x00000000003fe679,
  0x00002c39b54acc4b, 0x00002c39b5575fe3, 0x00000004e00f4c83, 0x00000000003fef0f,
  0x00002cd2061765bd, 0x00002cd20623f955, 0x00000004fad3dd62, 0x00000000003ff7df,
  0x00002d6cbb82243c, 0x00002d6cbb8eb7d4, 0x00000005163c35f8, 0x00000000004000f2,
  0x00002e09cece0a61, 0x00002e09ceda9df9, 0x00000005324ca101, 0x0000000000400a54,
  0x00002ea92e185f5a, 0x00002ea92e24f2f2, 0x000000054f097301, 0x0000000000401415,
  0x00002f4ac1fe0d33, 0x00002f4ac20aa0cb, 0x000000056c770e66, 0x0000000000401e40,
  0x00002fee749a4464, 0x00002fee74a6d7fc, 0x000000058a99ebc6, 0x00000000004028de,
  0x0000309438595317, 0x000030943865e6af, 0x00000005a976a4a3, 0x00000000004033f3,
  0x0000313c0d1cb384, 0x0000313c0d29471c, 0x00000005c911fea4, 0x0000000000403f7d,
  0x000031e6028590d1, 0x000031e602922469, 0x00000005e970f4f1, 0x0000000000404b77,
  0x0000329236d7a29f, 0x0000329236e43637, 0x000000060a98bde7, 0x00000000004057d6,
  0x00003340d2a55125, 0x00003340d2b1e4bd, 0x000000062c8ecbfd, 0x0000000000406492]

/-- The node `a = 6720` passes its test. -/
theorem periodNodeOk_node6720 : periodNodeOk periodBounds210 6720 = true := by
  cega

/-- The node `a = 6721` passes its test. -/
theorem periodNodeOk_node6721 : periodNodeOk periodBounds210 6721 = true := by
  cega

/-- The node `a = 6722` passes its test. -/
theorem periodNodeOk_node6722 : periodNodeOk periodBounds210 6722 = true := by
  cega

/-- The node `a = 6723` passes its test. -/
theorem periodNodeOk_node6723 : periodNodeOk periodBounds210 6723 = true := by
  cega

/-- The node `a = 6724` passes its test. -/
theorem periodNodeOk_node6724 : periodNodeOk periodBounds210 6724 = true := by
  cega

/-- The node `a = 6725` passes its test. -/
theorem periodNodeOk_node6725 : periodNodeOk periodBounds210 6725 = true := by
  cega

/-- The node `a = 6726` passes its test. -/
theorem periodNodeOk_node6726 : periodNodeOk periodBounds210 6726 = true := by
  cega

/-- The node `a = 6727` passes its test. -/
theorem periodNodeOk_node6727 : periodNodeOk periodBounds210 6727 = true := by
  cega

/-- The node `a = 6728` passes its test. -/
theorem periodNodeOk_node6728 : periodNodeOk periodBounds210 6728 = true := by
  cega

/-- The node `a = 6729` passes its test. -/
theorem periodNodeOk_node6729 : periodNodeOk periodBounds210 6729 = true := by
  cega

/-- The node `a = 6730` passes its test. -/
theorem periodNodeOk_node6730 : periodNodeOk periodBounds210 6730 = true := by
  cega

/-- The node `a = 6731` passes its test. -/
theorem periodNodeOk_node6731 : periodNodeOk periodBounds210 6731 = true := by
  cega

/-- The node `a = 6732` passes its test. -/
theorem periodNodeOk_node6732 : periodNodeOk periodBounds210 6732 = true := by
  cega

/-- The node `a = 6733` passes its test. -/
theorem periodNodeOk_node6733 : periodNodeOk periodBounds210 6733 = true := by
  cega

/-- The node `a = 6734` passes its test. -/
theorem periodNodeOk_node6734 : periodNodeOk periodBounds210 6734 = true := by
  cega

/-- The node `a = 6735` passes its test. -/
theorem periodNodeOk_node6735 : periodNodeOk periodBounds210 6735 = true := by
  cega

/-- The node `a = 6736` passes its test. -/
theorem periodNodeOk_node6736 : periodNodeOk periodBounds210 6736 = true := by
  cega

/-- The node `a = 6737` passes its test. -/
theorem periodNodeOk_node6737 : periodNodeOk periodBounds210 6737 = true := by
  cega

/-- The node `a = 6738` passes its test. -/
theorem periodNodeOk_node6738 : periodNodeOk periodBounds210 6738 = true := by
  cega

/-- The node `a = 6739` passes its test. -/
theorem periodNodeOk_node6739 : periodNodeOk periodBounds210 6739 = true := by
  cega

/-- The node `a = 6740` passes its test. -/
theorem periodNodeOk_node6740 : periodNodeOk periodBounds210 6740 = true := by
  cega

/-- The node `a = 6741` passes its test. -/
theorem periodNodeOk_node6741 : periodNodeOk periodBounds210 6741 = true := by
  cega

/-- The node `a = 6742` passes its test. -/
theorem periodNodeOk_node6742 : periodNodeOk periodBounds210 6742 = true := by
  cega

/-- The node `a = 6743` passes its test. -/
theorem periodNodeOk_node6743 : periodNodeOk periodBounds210 6743 = true := by
  cega

/-- The node `a = 6744` passes its test. -/
theorem periodNodeOk_node6744 : periodNodeOk periodBounds210 6744 = true := by
  cega

/-- The node `a = 6745` passes its test. -/
theorem periodNodeOk_node6745 : periodNodeOk periodBounds210 6745 = true := by
  cega

/-- The node `a = 6746` passes its test. -/
theorem periodNodeOk_node6746 : periodNodeOk periodBounds210 6746 = true := by
  cega

/-- The node `a = 6747` passes its test. -/
theorem periodNodeOk_node6747 : periodNodeOk periodBounds210 6747 = true := by
  cega

/-- The node `a = 6748` passes its test. -/
theorem periodNodeOk_node6748 : periodNodeOk periodBounds210 6748 = true := by
  cega

/-- The node `a = 6749` passes its test. -/
theorem periodNodeOk_node6749 : periodNodeOk periodBounds210 6749 = true := by
  cega

/-- The node `a = 6750` passes its test. -/
theorem periodNodeOk_node6750 : periodNodeOk periodBounds210 6750 = true := by
  cega

/-- The node `a = 6751` passes its test. -/
theorem periodNodeOk_node6751 : periodNodeOk periodBounds210 6751 = true := by
  cega

/-- The nodes `6720 ≤ a ≤ 6751` pass their tests. -/
theorem periodNodeOk_block210 (a : ℕ) (h₁ : 6720 ≤ a) (h₂ : a < 6752) :
    periodNodeOk periodBounds210 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6720, periodNodeOk_node6721, periodNodeOk_node6722, periodNodeOk_node6723,
    periodNodeOk_node6724, periodNodeOk_node6725, periodNodeOk_node6726, periodNodeOk_node6727,
    periodNodeOk_node6728, periodNodeOk_node6729, periodNodeOk_node6730, periodNodeOk_node6731,
    periodNodeOk_node6732, periodNodeOk_node6733, periodNodeOk_node6734, periodNodeOk_node6735,
    periodNodeOk_node6736, periodNodeOk_node6737, periodNodeOk_node6738, periodNodeOk_node6739,
    periodNodeOk_node6740, periodNodeOk_node6741, periodNodeOk_node6742, periodNodeOk_node6743,
    periodNodeOk_node6744, periodNodeOk_node6745, periodNodeOk_node6746, periodNodeOk_node6747,
    periodNodeOk_node6748, periodNodeOk_node6749, periodNodeOk_node6750, periodNodeOk_node6751]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
