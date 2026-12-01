/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes74
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2752 to 2783 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2752 ≤ a ≤ 2783`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `74` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds86`: the stored words of the 32 nodes.
* `periodNodeOk_node2752` to `periodNodeOk_node2783`: one node each.
* `periodNodeOk_block86`: the 32 nodes together.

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

/-- The stored words of the nodes `2752` to `2783`: four words of 64 bits a node, a node a line. -/
def periodBounds86 : List ℕ := [
  0x00004378f37dd517, 0x00004378f38a68af, 0x00000009013b9adb, 0x0000000000418beb,
  0x0000445f8d33ff68, 0x0000445f8d409300, 0x00000009360bf937, 0x000000000041a2ff,
  0x00004549b188daec, 0x00004549b1956e84, 0x000000096c341e72, 0x000000000041bae8,
  0x0000463747e66011, 0x0000463747f2f3a9, 0x00000009a3bd6c3f, 0x000000000041d3c4,
  0x0000472834777370, 0x0000472834840708, 0x00000009dcb178c9, 0x000000000041edaa,
  0x0000481c614ca801, 0x0000481c61593b99, 0x0000000a171a1d89, 0x00000000004208ac,
  0x00004913c666cfc7, 0x00004913c673635f, 0x0000000a5301885e, 0x00000000004224d1,
  0x00004a0e6ee142e7, 0x00004a0e6eedd67f, 0x0000000a90724b9c, 0x0000000000424218,
  0x00004b0c7a120793, 0x00004b0c7a1e9b2b, 0x0000000acf776a17, 0x0000000000426079,
  0x00004c0e185656f6, 0x00004c0e1862ea8e, 0x0000000b101c5d03, 0x0000000000427fe8,
  0x00004d138434d4c5, 0x00004d138441685d, 0x0000000b526d12be, 0x000000000042a058,
  0x00004e1cf94ddfb4, 0x00004e1cf95a734c, 0x0000000b9675e760, 0x000000000042c1c5,
  0x00004f2aab0f4c7c, 0x00004f2aab1be014, 0x0000000bdc439925, 0x000000000042e432,
  0x0000503cbd2fd5e5, 0x0000503cbd3c697d, 0x0000000c23e33bde, 0x00000000004307b0,
  0x000051533f94320d, 0x000051533fa0c5a5, 0x0000000c6d622ef3, 0x0000000000432c59,
  0x0000526e2e815686, 0x0000526e2e8dea1e, 0x0000000cb8ce18d5, 0x0000000000435253,
  0x0000538d770e0ed4, 0x0000538d771aa26c, 0x0000000d0634e9da, 0x00000000004379c3,
  0x000054b0fed5e4c7, 0x000054b0fee2785f, 0x0000000d55a4e6ca, 0x000000000043a2d1,
  0x000055d8ad3543c8, 0x000055d8ad41d760, 0x0000000da72cb9b0, 0x000000000043cd9a,
  0x0000570473fcef8f, 0x0000570474098327, 0x0000000dfadb863b, 0x000000000043fa33,
  0x0000583455a76406, 0x0000583455b3f79e, 0x0000000e50c0fe11, 0x00000000004428a1,
  0x0000596867a968ae, 0x0000596867b5fc46, 0x0000000ea8ed716a, 0x00000000004458e0,
  0x00005aa0d059987e, 0x00005aa0d0662c16, 0x0000000f0371d92a, 0x0000000000448ae4,
  0x00005bddc0ee3c72, 0x00005bddc0fad00a, 0x0000000f605fd903, 0x000000000044bea0,
  0x00005d1f6cfa6697, 0x00005d1f6d06fa2f, 0x0000000fbfc9b9ee, 0x000000000044f40d,
  0x00005e66016ce6b8, 0x00005e6601797a50, 0x0000001021c25f2a, 0x0000000000452b2f,
  0x00005fb19d398db7, 0x00005fb19d46214f, 0x00000010865d3903, 0x0000000000456419,
  0x000061024d7d481d, 0x000061024d89dbb5, 0x00000010edae397b, 0x0000000000459eee,
  0x000062580e29c0c4, 0x000062580e36545c, 0x0000001157c9ce7a, 0x000000000045dbdd,
  0x000063b2cf3f2427, 0x000063b2cf4bb7bf, 0x00000011c4c4e425, 0x0000000000461b20,
  0x000065127d8b07a2, 0x000065127d979b3a, 0x0000001234b4f044, 0x0000000000465cf0,
  0x000066770d06a82c, 0x000066770d133bc4, 0x00000012a7b0059e, 0x000000000046a180]

/-- The node `a = 2752` passes its test. -/
theorem periodNodeOk_node2752 : periodNodeOk periodBounds86 2752 = true := by
  cega

/-- The node `a = 2753` passes its test. -/
theorem periodNodeOk_node2753 : periodNodeOk periodBounds86 2753 = true := by
  cega

/-- The node `a = 2754` passes its test. -/
theorem periodNodeOk_node2754 : periodNodeOk periodBounds86 2754 = true := by
  cega

/-- The node `a = 2755` passes its test. -/
theorem periodNodeOk_node2755 : periodNodeOk periodBounds86 2755 = true := by
  cega

/-- The node `a = 2756` passes its test. -/
theorem periodNodeOk_node2756 : periodNodeOk periodBounds86 2756 = true := by
  cega

/-- The node `a = 2757` passes its test. -/
theorem periodNodeOk_node2757 : periodNodeOk periodBounds86 2757 = true := by
  cega

/-- The node `a = 2758` passes its test. -/
theorem periodNodeOk_node2758 : periodNodeOk periodBounds86 2758 = true := by
  cega

/-- The node `a = 2759` passes its test. -/
theorem periodNodeOk_node2759 : periodNodeOk periodBounds86 2759 = true := by
  cega

/-- The node `a = 2760` passes its test. -/
theorem periodNodeOk_node2760 : periodNodeOk periodBounds86 2760 = true := by
  cega

/-- The node `a = 2761` passes its test. -/
theorem periodNodeOk_node2761 : periodNodeOk periodBounds86 2761 = true := by
  cega

/-- The node `a = 2762` passes its test. -/
theorem periodNodeOk_node2762 : periodNodeOk periodBounds86 2762 = true := by
  cega

/-- The node `a = 2763` passes its test. -/
theorem periodNodeOk_node2763 : periodNodeOk periodBounds86 2763 = true := by
  cega

/-- The node `a = 2764` passes its test. -/
theorem periodNodeOk_node2764 : periodNodeOk periodBounds86 2764 = true := by
  cega

/-- The node `a = 2765` passes its test. -/
theorem periodNodeOk_node2765 : periodNodeOk periodBounds86 2765 = true := by
  cega

/-- The node `a = 2766` passes its test. -/
theorem periodNodeOk_node2766 : periodNodeOk periodBounds86 2766 = true := by
  cega

/-- The node `a = 2767` passes its test. -/
theorem periodNodeOk_node2767 : periodNodeOk periodBounds86 2767 = true := by
  cega

/-- The node `a = 2768` passes its test. -/
theorem periodNodeOk_node2768 : periodNodeOk periodBounds86 2768 = true := by
  cega

/-- The node `a = 2769` passes its test. -/
theorem periodNodeOk_node2769 : periodNodeOk periodBounds86 2769 = true := by
  cega

/-- The node `a = 2770` passes its test. -/
theorem periodNodeOk_node2770 : periodNodeOk periodBounds86 2770 = true := by
  cega

/-- The node `a = 2771` passes its test. -/
theorem periodNodeOk_node2771 : periodNodeOk periodBounds86 2771 = true := by
  cega

/-- The node `a = 2772` passes its test. -/
theorem periodNodeOk_node2772 : periodNodeOk periodBounds86 2772 = true := by
  cega

/-- The node `a = 2773` passes its test. -/
theorem periodNodeOk_node2773 : periodNodeOk periodBounds86 2773 = true := by
  cega

/-- The node `a = 2774` passes its test. -/
theorem periodNodeOk_node2774 : periodNodeOk periodBounds86 2774 = true := by
  cega

/-- The node `a = 2775` passes its test. -/
theorem periodNodeOk_node2775 : periodNodeOk periodBounds86 2775 = true := by
  cega

/-- The node `a = 2776` passes its test. -/
theorem periodNodeOk_node2776 : periodNodeOk periodBounds86 2776 = true := by
  cega

/-- The node `a = 2777` passes its test. -/
theorem periodNodeOk_node2777 : periodNodeOk periodBounds86 2777 = true := by
  cega

/-- The node `a = 2778` passes its test. -/
theorem periodNodeOk_node2778 : periodNodeOk periodBounds86 2778 = true := by
  cega

/-- The node `a = 2779` passes its test. -/
theorem periodNodeOk_node2779 : periodNodeOk periodBounds86 2779 = true := by
  cega

/-- The node `a = 2780` passes its test. -/
theorem periodNodeOk_node2780 : periodNodeOk periodBounds86 2780 = true := by
  cega

/-- The node `a = 2781` passes its test. -/
theorem periodNodeOk_node2781 : periodNodeOk periodBounds86 2781 = true := by
  cega

/-- The node `a = 2782` passes its test. -/
theorem periodNodeOk_node2782 : periodNodeOk periodBounds86 2782 = true := by
  cega

/-- The node `a = 2783` passes its test. -/
theorem periodNodeOk_node2783 : periodNodeOk periodBounds86 2783 = true := by
  cega

/-- The nodes `2752 ≤ a ≤ 2783` pass their tests. -/
theorem periodNodeOk_block86 (a : ℕ) (h₁ : 2752 ≤ a) (h₂ : a < 2784) :
    periodNodeOk periodBounds86 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2752, periodNodeOk_node2753, periodNodeOk_node2754, periodNodeOk_node2755,
    periodNodeOk_node2756, periodNodeOk_node2757, periodNodeOk_node2758, periodNodeOk_node2759,
    periodNodeOk_node2760, periodNodeOk_node2761, periodNodeOk_node2762, periodNodeOk_node2763,
    periodNodeOk_node2764, periodNodeOk_node2765, periodNodeOk_node2766, periodNodeOk_node2767,
    periodNodeOk_node2768, periodNodeOk_node2769, periodNodeOk_node2770, periodNodeOk_node2771,
    periodNodeOk_node2772, periodNodeOk_node2773, periodNodeOk_node2774, periodNodeOk_node2775,
    periodNodeOk_node2776, periodNodeOk_node2777, periodNodeOk_node2778, periodNodeOk_node2779,
    periodNodeOk_node2780, periodNodeOk_node2781, periodNodeOk_node2782, periodNodeOk_node2783]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
