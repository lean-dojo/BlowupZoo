/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes199
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6752 to 6783 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6752 ≤ a ≤ 6783`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `199` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds211`: the stored words of the 32 nodes.
* `periodNodeOk_node6752` to `periodNodeOk_node6783`: one node each.
* `periodNodeOk_block211`: the 32 nodes together.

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

/-- The stored words of the nodes `6752` to `6783`: four words of 64 bits a node, a node a line. -/
def periodBounds211 : List ℕ := [
  0x000033f2022d1473, 0x000033f20239a80b, 0x000000064f58c9d4, 0x00000000004071a7,
  0x000034a5edd5e005, 0x000034a5ede2739e, 0x0000000672fc928b, 0x0000000000407f11,
  0x0000355cb36f11f6, 0x0000355cb37ba58e, 0x0000000697802826, 0x0000000000408cd8,
  0x0000361661b34c31, 0x0000361661bfdfc9, 0x00000006bce9aa85, 0x0000000000409b07,
  0x000036d2f71444ad, 0x000036d2f720d845, 0x00000006e33f511d, 0x000000000040a9af,
  0x00003792642162d6, 0x00003792642df66e, 0x000000070a87694b, 0x000000000040b8e3,
  0x000038549111fd7d, 0x00003854911e9115, 0x0000000732c859fb, 0x000000000040c8b6,
  0x0000391965495deb, 0x000039196555f183, 0x000000075c08ac39, 0x000000000040d938,
  0x000039e0cf35cbb8, 0x000039e0cf425f50, 0x00000007864f1744, 0x000000000040ea70,
  0x00003aaacad01cd8, 0x00003aaacadcb070, 0x00000007b1a28dc6, 0x000000000040fc62,
  0x00003b7765470981, 0x00003b7765539d19, 0x00000007de0a49b4, 0x0000000000410f07,
  0x00003c46bcfb7fd5, 0x00003c46bd08136d, 0x000000080b8dd487, 0x0000000000412256,
  0x00003d18fdc07253, 0x00003d18fdcd05eb, 0x000000083a350a3c, 0x0000000000413645,
  0x00003dee5a23c100, 0x00003dee5a305498, 0x000000086a0816ce, 0x0000000000414aca,
  0x00003ec7032fb5ee, 0x00003ec7033c4986, 0x000000089b0f6ef6, 0x0000000000415fe2,
  0x00003fa3206f1a8b, 0x00003fa3207bae23, 0x00000008cd53c627, 0x0000000000417594,
  0x00004082c9f4e1f2, 0x00004082ca01758a, 0x0000000900de0462, 0x0000000000418beb,
  0x0000416605bd4460, 0x0000416605c9d7f8, 0x0000000935b73e91, 0x000000000041a2ff,
  0x0000424cc9077193, 0x0000424cc914052b, 0x000000096be8b3ab, 0x000000000041bae8,
  0x00004336fd6b4d28, 0x00004336fd77e0c0, 0x00000009a37bcfc2, 0x000000000041d3c4,
  0x00004424889cdbb5, 0x0000442488a96f4d, 0x00000009dc7a3505, 0x000000000041edaa,
  0x000045155534e1df, 0x0000451555417577, 0x0000000a16edc939, 0x00000000004208ac,
  0x000046095a96acad, 0x000046095aa34045, 0x0000000a52e0c564, 0x00000000004224d1,
  0x00004700a23613ea, 0x00004700a242a782, 0x0000000a905dc4b0, 0x0000000000424218,
  0x000047fb490f09b7, 0x000047fb491b9d4f, 0x0000000acf6fcfdb, 0x0000000000426079,
  0x000048f97cf32caf, 0x000048f97cffc047, 0x0000000b10226317, 0x0000000000427fe8,
  0x000049fb763b2e1b, 0x000049fb7647c1b3, 0x0000000b52816d9d, 0x000000000042a058,
  0x00004b016f353f5a, 0x00004b016f41d2f2, 0x0000000b96994b87, 0x000000000042c1c5,
  0x00004c0b9b29a803, 0x00004c0b9b363b9b, 0x0000000bdc76bbcd, 0x000000000042e432,
  0x00004d1a1ee6c63c, 0x00004d1a1ef359d4, 0x0000000c2426d54e, 0x00000000004307b0,
  0x00004e2d0c70cb55, 0x00004e2d0c7d5eee, 0x0000000c6db6fdf1, 0x0000000000432c59,
  0x00004f4462c1fcbb, 0x00004f4462ce9053, 0x0000000cb934e6a2, 0x0000000000435253]

/-- The node `a = 6752` passes its test. -/
theorem periodNodeOk_node6752 : periodNodeOk periodBounds211 6752 = true := by
  cega

/-- The node `a = 6753` passes its test. -/
theorem periodNodeOk_node6753 : periodNodeOk periodBounds211 6753 = true := by
  cega

/-- The node `a = 6754` passes its test. -/
theorem periodNodeOk_node6754 : periodNodeOk periodBounds211 6754 = true := by
  cega

/-- The node `a = 6755` passes its test. -/
theorem periodNodeOk_node6755 : periodNodeOk periodBounds211 6755 = true := by
  cega

/-- The node `a = 6756` passes its test. -/
theorem periodNodeOk_node6756 : periodNodeOk periodBounds211 6756 = true := by
  cega

/-- The node `a = 6757` passes its test. -/
theorem periodNodeOk_node6757 : periodNodeOk periodBounds211 6757 = true := by
  cega

/-- The node `a = 6758` passes its test. -/
theorem periodNodeOk_node6758 : periodNodeOk periodBounds211 6758 = true := by
  cega

/-- The node `a = 6759` passes its test. -/
theorem periodNodeOk_node6759 : periodNodeOk periodBounds211 6759 = true := by
  cega

/-- The node `a = 6760` passes its test. -/
theorem periodNodeOk_node6760 : periodNodeOk periodBounds211 6760 = true := by
  cega

/-- The node `a = 6761` passes its test. -/
theorem periodNodeOk_node6761 : periodNodeOk periodBounds211 6761 = true := by
  cega

/-- The node `a = 6762` passes its test. -/
theorem periodNodeOk_node6762 : periodNodeOk periodBounds211 6762 = true := by
  cega

/-- The node `a = 6763` passes its test. -/
theorem periodNodeOk_node6763 : periodNodeOk periodBounds211 6763 = true := by
  cega

/-- The node `a = 6764` passes its test. -/
theorem periodNodeOk_node6764 : periodNodeOk periodBounds211 6764 = true := by
  cega

/-- The node `a = 6765` passes its test. -/
theorem periodNodeOk_node6765 : periodNodeOk periodBounds211 6765 = true := by
  cega

/-- The node `a = 6766` passes its test. -/
theorem periodNodeOk_node6766 : periodNodeOk periodBounds211 6766 = true := by
  cega

/-- The node `a = 6767` passes its test. -/
theorem periodNodeOk_node6767 : periodNodeOk periodBounds211 6767 = true := by
  cega

/-- The node `a = 6768` passes its test. -/
theorem periodNodeOk_node6768 : periodNodeOk periodBounds211 6768 = true := by
  cega

/-- The node `a = 6769` passes its test. -/
theorem periodNodeOk_node6769 : periodNodeOk periodBounds211 6769 = true := by
  cega

/-- The node `a = 6770` passes its test. -/
theorem periodNodeOk_node6770 : periodNodeOk periodBounds211 6770 = true := by
  cega

/-- The node `a = 6771` passes its test. -/
theorem periodNodeOk_node6771 : periodNodeOk periodBounds211 6771 = true := by
  cega

/-- The node `a = 6772` passes its test. -/
theorem periodNodeOk_node6772 : periodNodeOk periodBounds211 6772 = true := by
  cega

/-- The node `a = 6773` passes its test. -/
theorem periodNodeOk_node6773 : periodNodeOk periodBounds211 6773 = true := by
  cega

/-- The node `a = 6774` passes its test. -/
theorem periodNodeOk_node6774 : periodNodeOk periodBounds211 6774 = true := by
  cega

/-- The node `a = 6775` passes its test. -/
theorem periodNodeOk_node6775 : periodNodeOk periodBounds211 6775 = true := by
  cega

/-- The node `a = 6776` passes its test. -/
theorem periodNodeOk_node6776 : periodNodeOk periodBounds211 6776 = true := by
  cega

/-- The node `a = 6777` passes its test. -/
theorem periodNodeOk_node6777 : periodNodeOk periodBounds211 6777 = true := by
  cega

/-- The node `a = 6778` passes its test. -/
theorem periodNodeOk_node6778 : periodNodeOk periodBounds211 6778 = true := by
  cega

/-- The node `a = 6779` passes its test. -/
theorem periodNodeOk_node6779 : periodNodeOk periodBounds211 6779 = true := by
  cega

/-- The node `a = 6780` passes its test. -/
theorem periodNodeOk_node6780 : periodNodeOk periodBounds211 6780 = true := by
  cega

/-- The node `a = 6781` passes its test. -/
theorem periodNodeOk_node6781 : periodNodeOk periodBounds211 6781 = true := by
  cega

/-- The node `a = 6782` passes its test. -/
theorem periodNodeOk_node6782 : periodNodeOk periodBounds211 6782 = true := by
  cega

/-- The node `a = 6783` passes its test. -/
theorem periodNodeOk_node6783 : periodNodeOk periodBounds211 6783 = true := by
  cega

/-- The nodes `6752 ≤ a ≤ 6783` pass their tests. -/
theorem periodNodeOk_block211 (a : ℕ) (h₁ : 6752 ≤ a) (h₂ : a < 6784) :
    periodNodeOk periodBounds211 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6752, periodNodeOk_node6753, periodNodeOk_node6754, periodNodeOk_node6755,
    periodNodeOk_node6756, periodNodeOk_node6757, periodNodeOk_node6758, periodNodeOk_node6759,
    periodNodeOk_node6760, periodNodeOk_node6761, periodNodeOk_node6762, periodNodeOk_node6763,
    periodNodeOk_node6764, periodNodeOk_node6765, periodNodeOk_node6766, periodNodeOk_node6767,
    periodNodeOk_node6768, periodNodeOk_node6769, periodNodeOk_node6770, periodNodeOk_node6771,
    periodNodeOk_node6772, periodNodeOk_node6773, periodNodeOk_node6774, periodNodeOk_node6775,
    periodNodeOk_node6776, periodNodeOk_node6777, periodNodeOk_node6778, periodNodeOk_node6779,
    periodNodeOk_node6780, periodNodeOk_node6781, periodNodeOk_node6782, periodNodeOk_node6783]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
