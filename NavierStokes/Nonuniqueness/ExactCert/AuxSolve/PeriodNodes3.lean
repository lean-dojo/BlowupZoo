/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 96 to 127 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `96 ≤ a ≤ 127`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds3`: the stored words of the 32 nodes.
* `periodNodeOk_node96` to `periodNodeOk_node127`: one node each.
* `periodNodeOk_block3`: the 32 nodes together.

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

/-- The stored words of the nodes `96` to `127`: four words of 64 bits a node, a node a line. -/
def periodBounds3 : List ℕ := [
  0x007c343e68327bbe, 0x007c343e683f0f56, 0x000000005e8a4295, 0x000000000b041533,
  0x007b08b202f98b9d, 0x007b08b203061f35, 0x0000000061b51302, 0x000000000b50a7fc,
  0x0079d8c6f860e434, 0x0079d8c6f86d77cc, 0x0000000064ee7335, 0x000000000b9dbe1f,
  0x0078a51ff438243e, 0x0078a51ff444b7d6, 0x0000000068373e8b, 0x000000000beb8702,
  0x00776e6623b40483, 0x00776e6623c0981b, 0x000000006b90cb31, 0x000000000c3a5015,
  0x00763541befa4948, 0x00763541bf06dce0, 0x000000006efcaa88, 0x000000000c8a7366,
  0x0074fa517b450773, 0x0074fa517b519b0b, 0x00000000727c5c6a, 0x000000000cdc43e3,
  0x0073be22cb900037, 0x0073be22cb9c93cf, 0x0000000076110610, 0x000000000d2ffb99,
  0x0072812ca43454f4, 0x0072812ca440e88d, 0x0000000079bb3c71, 0x000000000d85afa0,
  0x007143cde723c9c9, 0x007143cde7305d61, 0x000000007d7aedde, 0x000000000ddd4c1d,
  0x0070064fd2a8b2ab, 0x0070064fd2b54643, 0x00000000814f6fe2, 0x000000000e3698fe,
  0x006ec8ebed4bc5a3, 0x006ec8ebed58593b, 0x000000008537aeb4, 0x000000000e91466b,
  0x006d8bd424501adf, 0x006d8bd4245cae77, 0x000000008932743a, 0x000000000eecfe46,
  0x006c4f3b523b9a03, 0x006c4f3b52482d9b, 0x000000008d3eb748, 0x000000000f4976f3,
  0x006b135c480df6e4, 0x006b135c481a8a7c, 0x00000000915be1a4, 0x000000000fa68347,
  0x0069d87dc8da83d6, 0x0069d87dc8e7176e, 0x000000009589fd4c, 0x0000000010041bfd,
  0x00689ef29b7f9a5e, 0x00689ef29b8c2df6, 0x0000000099c9bebc, 0x00000000106260ae,
  0x00676715be627ce4, 0x00676715be6f107c, 0x000000009e1c69bb, 0x0000000010c19013,
  0x00663143ac1ca7e0, 0x00663143ac293b78, 0x00000000a28396a0, 0x000000001121f99d,
  0x0064fdd2470b49a3, 0x0064fdd24717dd3b, 0x00000000a700e4cc, 0x000000001183ebb0,
  0x0063cd0947a9af83, 0x0063cd0947b6431b, 0x00000000ab95ab56, 0x0000000011e7a284,
  0x00629f1ce35607de, 0x00629f1ce3629b76, 0x00000000b042b920, 0x00000000124d3b45,
  0x0061742bdc5ec66c, 0x0061742bdc6b5a04, 0x00000000b5083255, 0x0000000012b4ae0a,
  0x00604c416909142d, 0x00604c416915a7c5, 0x00000000b9e592fe, 0x00000000131dcfcd,
  0x005f275a87a18745, 0x005f275a87ae1add, 0x00000000bed9d667, 0x0000000013885bd2,
  0x005e056d9627a091, 0x005e056d96343429, 0x00000000c3e3bb14, 0x0000000013f4027e,
  0x005ce6728539e246, 0x005ce672854675df, 0x00000000c90214a9, 0x0000000014607a7a,
  0x005bca69dca43b36, 0x005bca69dcb0cece, 0x00000000ce3419dc, 0x0000000014cd904e,
  0x005ab1610e50e30e, 0x005ab1610e5d76a6, 0x00000000d3799d36, 0x00000000153b3111,
  0x00599b733417887d, 0x00599b7334241c15, 0x00000000d8d323ea, 0x0000000015a96dba,
  0x005888c62896646f, 0x005888c628a2f807, 0x00000000de41d57a, 0x0000000016187676,
  0x00577984bf6120da, 0x00577984bf6db472, 0x00000000e3c7479e, 0x0000000016888f35]

/-- The node `a = 96` passes its test. -/
theorem periodNodeOk_node96 : periodNodeOk periodBounds3 96 = true := by
  cega

/-- The node `a = 97` passes its test. -/
theorem periodNodeOk_node97 : periodNodeOk periodBounds3 97 = true := by
  cega

/-- The node `a = 98` passes its test. -/
theorem periodNodeOk_node98 : periodNodeOk periodBounds3 98 = true := by
  cega

/-- The node `a = 99` passes its test. -/
theorem periodNodeOk_node99 : periodNodeOk periodBounds3 99 = true := by
  cega

/-- The node `a = 100` passes its test. -/
theorem periodNodeOk_node100 : periodNodeOk periodBounds3 100 = true := by
  cega

/-- The node `a = 101` passes its test. -/
theorem periodNodeOk_node101 : periodNodeOk periodBounds3 101 = true := by
  cega

/-- The node `a = 102` passes its test. -/
theorem periodNodeOk_node102 : periodNodeOk periodBounds3 102 = true := by
  cega

/-- The node `a = 103` passes its test. -/
theorem periodNodeOk_node103 : periodNodeOk periodBounds3 103 = true := by
  cega

/-- The node `a = 104` passes its test. -/
theorem periodNodeOk_node104 : periodNodeOk periodBounds3 104 = true := by
  cega

/-- The node `a = 105` passes its test. -/
theorem periodNodeOk_node105 : periodNodeOk periodBounds3 105 = true := by
  cega

/-- The node `a = 106` passes its test. -/
theorem periodNodeOk_node106 : periodNodeOk periodBounds3 106 = true := by
  cega

/-- The node `a = 107` passes its test. -/
theorem periodNodeOk_node107 : periodNodeOk periodBounds3 107 = true := by
  cega

/-- The node `a = 108` passes its test. -/
theorem periodNodeOk_node108 : periodNodeOk periodBounds3 108 = true := by
  cega

/-- The node `a = 109` passes its test. -/
theorem periodNodeOk_node109 : periodNodeOk periodBounds3 109 = true := by
  cega

/-- The node `a = 110` passes its test. -/
theorem periodNodeOk_node110 : periodNodeOk periodBounds3 110 = true := by
  cega

/-- The node `a = 111` passes its test. -/
theorem periodNodeOk_node111 : periodNodeOk periodBounds3 111 = true := by
  cega

/-- The node `a = 112` passes its test. -/
theorem periodNodeOk_node112 : periodNodeOk periodBounds3 112 = true := by
  cega

/-- The node `a = 113` passes its test. -/
theorem periodNodeOk_node113 : periodNodeOk periodBounds3 113 = true := by
  cega

/-- The node `a = 114` passes its test. -/
theorem periodNodeOk_node114 : periodNodeOk periodBounds3 114 = true := by
  cega

/-- The node `a = 115` passes its test. -/
theorem periodNodeOk_node115 : periodNodeOk periodBounds3 115 = true := by
  cega

/-- The node `a = 116` passes its test. -/
theorem periodNodeOk_node116 : periodNodeOk periodBounds3 116 = true := by
  cega

/-- The node `a = 117` passes its test. -/
theorem periodNodeOk_node117 : periodNodeOk periodBounds3 117 = true := by
  cega

/-- The node `a = 118` passes its test. -/
theorem periodNodeOk_node118 : periodNodeOk periodBounds3 118 = true := by
  cega

/-- The node `a = 119` passes its test. -/
theorem periodNodeOk_node119 : periodNodeOk periodBounds3 119 = true := by
  cega

/-- The node `a = 120` passes its test. -/
theorem periodNodeOk_node120 : periodNodeOk periodBounds3 120 = true := by
  cega

/-- The node `a = 121` passes its test. -/
theorem periodNodeOk_node121 : periodNodeOk periodBounds3 121 = true := by
  cega

/-- The node `a = 122` passes its test. -/
theorem periodNodeOk_node122 : periodNodeOk periodBounds3 122 = true := by
  cega

/-- The node `a = 123` passes its test. -/
theorem periodNodeOk_node123 : periodNodeOk periodBounds3 123 = true := by
  cega

/-- The node `a = 124` passes its test. -/
theorem periodNodeOk_node124 : periodNodeOk periodBounds3 124 = true := by
  cega

/-- The node `a = 125` passes its test. -/
theorem periodNodeOk_node125 : periodNodeOk periodBounds3 125 = true := by
  cega

/-- The node `a = 126` passes its test. -/
theorem periodNodeOk_node126 : periodNodeOk periodBounds3 126 = true := by
  cega

/-- The node `a = 127` passes its test. -/
theorem periodNodeOk_node127 : periodNodeOk periodBounds3 127 = true := by
  cega

/-- The nodes `96 ≤ a ≤ 127` pass their tests. -/
theorem periodNodeOk_block3 (a : ℕ) (h₁ : 96 ≤ a) (h₂ : a < 128) :
    periodNodeOk periodBounds3 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node96, periodNodeOk_node97, periodNodeOk_node98, periodNodeOk_node99,
    periodNodeOk_node100, periodNodeOk_node101, periodNodeOk_node102, periodNodeOk_node103,
    periodNodeOk_node104, periodNodeOk_node105, periodNodeOk_node106, periodNodeOk_node107,
    periodNodeOk_node108, periodNodeOk_node109, periodNodeOk_node110, periodNodeOk_node111,
    periodNodeOk_node112, periodNodeOk_node113, periodNodeOk_node114, periodNodeOk_node115,
    periodNodeOk_node116, periodNodeOk_node117, periodNodeOk_node118, periodNodeOk_node119,
    periodNodeOk_node120, periodNodeOk_node121, periodNodeOk_node122, periodNodeOk_node123,
    periodNodeOk_node124, periodNodeOk_node125, periodNodeOk_node126, periodNodeOk_node127]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
