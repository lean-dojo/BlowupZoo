/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 64 to 95 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `64 ≤ a ≤ 95`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds2`: the stored words of the 32 nodes.
* `periodNodeOk_node64` to `periodNodeOk_node95`: one node each.
* `periodNodeOk_block2`: the 32 nodes together.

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

/-- The stored words of the nodes `64` to `95`: four words of 64 bits a node, a node a line. -/
def periodBounds2 : List ℕ := [
  0x00893ad77e04a282, 0x00893ad77e11361a, 0x0000000018ba8812, 0x0000000003e33c94,
  0x0089fe2e5c115487, 0x0089fe2e5c1de81f, 0x000000001a18f38b, 0x00000000040b7b6d,
  0x008aa86ae8e978ab, 0x008aa86ae8f60c43, 0x000000001b850583, 0x0000000004355777,
  0x008b39d3ca318f79, 0x008b39d3ca3e2311, 0x000000001cfddc38, 0x0000000004607990,
  0x008bb2b794c64c75, 0x008bb2b794d2e00d, 0x000000001e826f40, 0x00000000048c7e03,
  0x008c1372572bda57, 0x008c137257386def, 0x000000002011d284, 0x0000000004b90b43,
  0x008c5c72f40f3712, 0x008c5c72f41bcaaa, 0x0000000021ab7445, 0x0000000004e5e6c8,
  0x008c8e3ed23e7e35, 0x008c8e3ed24b11cd, 0x00000000234f47d7, 0x00000000051302f5,
  0x008ca972c211c35b, 0x008ca972c21e56f3, 0x0000000024fdd2e6, 0x00000000054082a0,
  0x008caec0a145f9af, 0x008caec0a1528d47, 0x0000000026b819ff, 0x00000000056eb165,
  0x008c9eea0d4579f8, 0x008c9eea0d520d90, 0x00000000287f70a7, 0x00000000059df2e2,
  0x008c7ab922e67eaa, 0x008c7ab922f31242, 0x000000002a5537b0, 0x0000000005ceacee,
  0x008c42f8b99eb1cc, 0x008c42f8b9ab4565, 0x000000002c3a9846, 0x00000000060131c5,
  0x008bf86da4f26c69, 0x008bf86da4ff0002, 0x000000002e304acd, 0x000000000635aed6,
  0x008b9bd25258d329, 0x008b9bd2526566c1, 0x00000000303675f7, 0x00000000066c2397,
  0x008b2dd5a03ceaa9, 0x008b2dd5a0497e41, 0x00000000324cad7c, 0x0000000006a4622b,
  0x008aaf1d1ff0e50c, 0x008aaf1d1ffd78a4, 0x000000003472112d, 0x0000000006de19c9,
  0x008a204a34d35d30, 0x008a204a34dff0c8, 0x0000000036a58628, 0x000000000718e8bc,
  0x00898200d550ef27, 0x00898200d55d82bf, 0x0000000038e5fdf8, 0x0000000007547256,
  0x0088d4ee42cfc3dd, 0x0088d4ee42dc5775, 0x000000003b32bc00, 0x00000000079073dd,
  0x008819cdffbd01e8, 0x008819cdffc99580, 0x000000003d8b8999, 0x0000000007ccd3ac,
  0x0087516baac1b499, 0x0087516baace4831, 0x000000003ff0cce6, 0x000000000809a6ef,
  0x00867ca11efaf79d, 0x00867ca11f078b35, 0x0000000042637d10, 0x0000000008472cbe,
  0x00859c511ae57a8b, 0x00859c511af20e23, 0x0000000044e4f671, 0x000000000885bfd9,
  0x0084b15f7fb383c8, 0x0084b15f7fc01760, 0x000000004776b85b, 0x0000000008c5c2a1,
  0x0083bca8c705a926, 0x0083bca8c7123cbe, 0x000000004a1a1b10, 0x00000000090789cd,
  0x0082befa7955f536, 0x0082befa796288ce, 0x000000004cd00e0d, 0x00000000094b4a9a,
  0x0081b90e37ff71ae, 0x0081b90e380c0546, 0x000000004f98ecf7, 0x0000000009910ff5,
  0x0080ab886211cd7c, 0x0080ab88621e6114, 0x0000000052747486, 0x0000000009d8b8d4,
  0x007f96fa975142a3, 0x007f96fa975dd63b, 0x000000005561da32, 0x000000000a21ffe7,
  0x007e7be986032ce7, 0x007e7be9860fc07f, 0x00000000586001d8, 0x000000000a6c8b12,
  0x007d5ad4b1d3a661, 0x007d5ad4b1e039f9, 0x000000005b6dc5ec, 0x000000000ab7ff61]

/-- The node `a = 64` passes its test. -/
theorem periodNodeOk_node64 : periodNodeOk periodBounds2 64 = true := by
  cega

/-- The node `a = 65` passes its test. -/
theorem periodNodeOk_node65 : periodNodeOk periodBounds2 65 = true := by
  cega

/-- The node `a = 66` passes its test. -/
theorem periodNodeOk_node66 : periodNodeOk periodBounds2 66 = true := by
  cega

/-- The node `a = 67` passes its test. -/
theorem periodNodeOk_node67 : periodNodeOk periodBounds2 67 = true := by
  cega

/-- The node `a = 68` passes its test. -/
theorem periodNodeOk_node68 : periodNodeOk periodBounds2 68 = true := by
  cega

/-- The node `a = 69` passes its test. -/
theorem periodNodeOk_node69 : periodNodeOk periodBounds2 69 = true := by
  cega

/-- The node `a = 70` passes its test. -/
theorem periodNodeOk_node70 : periodNodeOk periodBounds2 70 = true := by
  cega

/-- The node `a = 71` passes its test. -/
theorem periodNodeOk_node71 : periodNodeOk periodBounds2 71 = true := by
  cega

/-- The node `a = 72` passes its test. -/
theorem periodNodeOk_node72 : periodNodeOk periodBounds2 72 = true := by
  cega

/-- The node `a = 73` passes its test. -/
theorem periodNodeOk_node73 : periodNodeOk periodBounds2 73 = true := by
  cega

/-- The node `a = 74` passes its test. -/
theorem periodNodeOk_node74 : periodNodeOk periodBounds2 74 = true := by
  cega

/-- The node `a = 75` passes its test. -/
theorem periodNodeOk_node75 : periodNodeOk periodBounds2 75 = true := by
  cega

/-- The node `a = 76` passes its test. -/
theorem periodNodeOk_node76 : periodNodeOk periodBounds2 76 = true := by
  cega

/-- The node `a = 77` passes its test. -/
theorem periodNodeOk_node77 : periodNodeOk periodBounds2 77 = true := by
  cega

/-- The node `a = 78` passes its test. -/
theorem periodNodeOk_node78 : periodNodeOk periodBounds2 78 = true := by
  cega

/-- The node `a = 79` passes its test. -/
theorem periodNodeOk_node79 : periodNodeOk periodBounds2 79 = true := by
  cega

/-- The node `a = 80` passes its test. -/
theorem periodNodeOk_node80 : periodNodeOk periodBounds2 80 = true := by
  cega

/-- The node `a = 81` passes its test. -/
theorem periodNodeOk_node81 : periodNodeOk periodBounds2 81 = true := by
  cega

/-- The node `a = 82` passes its test. -/
theorem periodNodeOk_node82 : periodNodeOk periodBounds2 82 = true := by
  cega

/-- The node `a = 83` passes its test. -/
theorem periodNodeOk_node83 : periodNodeOk periodBounds2 83 = true := by
  cega

/-- The node `a = 84` passes its test. -/
theorem periodNodeOk_node84 : periodNodeOk periodBounds2 84 = true := by
  cega

/-- The node `a = 85` passes its test. -/
theorem periodNodeOk_node85 : periodNodeOk periodBounds2 85 = true := by
  cega

/-- The node `a = 86` passes its test. -/
theorem periodNodeOk_node86 : periodNodeOk periodBounds2 86 = true := by
  cega

/-- The node `a = 87` passes its test. -/
theorem periodNodeOk_node87 : periodNodeOk periodBounds2 87 = true := by
  cega

/-- The node `a = 88` passes its test. -/
theorem periodNodeOk_node88 : periodNodeOk periodBounds2 88 = true := by
  cega

/-- The node `a = 89` passes its test. -/
theorem periodNodeOk_node89 : periodNodeOk periodBounds2 89 = true := by
  cega

/-- The node `a = 90` passes its test. -/
theorem periodNodeOk_node90 : periodNodeOk periodBounds2 90 = true := by
  cega

/-- The node `a = 91` passes its test. -/
theorem periodNodeOk_node91 : periodNodeOk periodBounds2 91 = true := by
  cega

/-- The node `a = 92` passes its test. -/
theorem periodNodeOk_node92 : periodNodeOk periodBounds2 92 = true := by
  cega

/-- The node `a = 93` passes its test. -/
theorem periodNodeOk_node93 : periodNodeOk periodBounds2 93 = true := by
  cega

/-- The node `a = 94` passes its test. -/
theorem periodNodeOk_node94 : periodNodeOk periodBounds2 94 = true := by
  cega

/-- The node `a = 95` passes its test. -/
theorem periodNodeOk_node95 : periodNodeOk periodBounds2 95 = true := by
  cega

/-- The nodes `64 ≤ a ≤ 95` pass their tests. -/
theorem periodNodeOk_block2 (a : ℕ) (h₁ : 64 ≤ a) (h₂ : a < 96) :
    periodNodeOk periodBounds2 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node64, periodNodeOk_node65, periodNodeOk_node66, periodNodeOk_node67,
    periodNodeOk_node68, periodNodeOk_node69, periodNodeOk_node70, periodNodeOk_node71,
    periodNodeOk_node72, periodNodeOk_node73, periodNodeOk_node74, periodNodeOk_node75,
    periodNodeOk_node76, periodNodeOk_node77, periodNodeOk_node78, periodNodeOk_node79,
    periodNodeOk_node80, periodNodeOk_node81, periodNodeOk_node82, periodNodeOk_node83,
    periodNodeOk_node84, periodNodeOk_node85, periodNodeOk_node86, periodNodeOk_node87,
    periodNodeOk_node88, periodNodeOk_node89, periodNodeOk_node90, periodNodeOk_node91,
    periodNodeOk_node92, periodNodeOk_node93, periodNodeOk_node94, periodNodeOk_node95]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
