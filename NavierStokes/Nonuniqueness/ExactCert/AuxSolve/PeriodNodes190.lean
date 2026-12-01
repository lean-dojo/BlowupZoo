/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes178
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6080 to 6111 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6080 ≤ a ≤ 6111`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `178` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds190`: the stored words of the 32 nodes.
* `periodNodeOk_node6080` to `periodNodeOk_node6111`: one node each.
* `periodNodeOk_block190`: the 32 nodes together.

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

/-- The stored words of the nodes `6080` to `6111`: four words of 64 bits a node, a node a line. -/
def periodBounds190 : List ℕ := [
  0x0000000000301d5a, 0x00000000003cb0f2, 0x00000000003ee3c4, 0x00000000003ee1f4,
  0x000000000035624e, 0x000000000041f5e6, 0x00000000003ee405, 0x00000000003ee1f4,
  0x00000000003af73e, 0x0000000000478ad6, 0x00000000003ee44b, 0x00000000003ee1f4,
  0x000000000041076f, 0x00000000004d9b07, 0x00000000003ee494, 0x00000000003ee1f4,
  0x000000000047cb86, 0x0000000000545f1e, 0x00000000003ee4dd, 0x00000000003ee1f4,
  0x00000000004f78e4, 0x00000000005c0c7c, 0x00000000003ee527, 0x00000000003ee1f4,
  0x00000000005831bd, 0x000000000064c555, 0x00000000003ee572, 0x00000000003ee1f4,
  0x000000000061fdfc, 0x00000000006e9194, 0x00000000003ee5c3, 0x00000000003ee1f4,
  0x00000000006ccef8, 0x0000000000796290, 0x00000000003ee61b, 0x00000000003ee1f4,
  0x0000000000788984, 0x0000000000851d1c, 0x00000000003ee680, 0x00000000003ee1f4,
  0x0000000000850fb9, 0x000000000091a351, 0x00000000003ee6f4, 0x00000000003ee1f4,
  0x00000000009246ee, 0x00000000009eda86, 0x00000000003ee779, 0x00000000003ee1f4,
  0x0000000000a01b43, 0x0000000000acaedb, 0x00000000003ee810, 0x00000000003ee1f4,
  0x0000000000ae849b, 0x0000000000bb1833, 0x00000000003ee8ba, 0x00000000003ee1f4,
  0x0000000000bd8e93, 0x0000000000ca222b, 0x00000000003ee974, 0x00000000003ee1f4,
  0x0000000000cd6050, 0x0000000000d9f3e8, 0x00000000003eea3c, 0x00000000003ee1f4,
  0x0000000000de3e0e, 0x0000000000ead1a6, 0x00000000003eeb0d, 0x00000000003ee1f4,
  0x0000000000f08029, 0x0000000000fd13c1, 0x00000000003eebe3, 0x00000000003ee1f4,
  0x00000000010480cf, 0x0000000001111467, 0x00000000003eecbe, 0x00000000003ee1f4,
  0x00000000011a873d, 0x0000000001271ad5, 0x00000000003eed9e, 0x00000000003ee1f4,
  0x000000000132b8cc, 0x00000000013f4c64, 0x00000000003eee88, 0x00000000003ee1f4,
  0x00000000014d14d7, 0x000000000159a86f, 0x00000000003eef82, 0x00000000003ee1f4,
  0x0000000001697b07, 0x0000000001760e9f, 0x00000000003ef093, 0x00000000003ee1f4,
  0x000000000187b7aa, 0x0000000001944b42, 0x00000000003ef1c1, 0x00000000003ee1f4,
  0x0000000001a791b6, 0x0000000001b4254e, 0x00000000003ef310, 0x00000000003ee1f4,
  0x0000000001c8d87e, 0x0000000001d56c16, 0x00000000003ef484, 0x00000000003ee1f4,
  0x0000000001eb7165, 0x0000000001f804fd, 0x00000000003ef61c, 0x00000000003ee1f4,
  0x00000000020f6511, 0x00000000021bf8a9, 0x00000000003ef7d6, 0x00000000003ee1f4,
  0x000000000234e934, 0x0000000002417ccc, 0x00000000003ef9ad, 0x00000000003ee1f4,
  0x00000000025c61bf, 0x000000000268f557, 0x00000000003efb9a, 0x00000000003ee1f4,
  0x00000000028655a9, 0x000000000292e941, 0x00000000003efd96, 0x00000000003ee1f4,
  0x0000000002b35807, 0x0000000002bfeb9f, 0x00000000003effa0, 0x00000000003ee1f4]

/-- The node `a = 6080` passes its test. -/
theorem periodNodeOk_node6080 : periodNodeOk periodBounds190 6080 = true := by
  cega

/-- The node `a = 6081` passes its test. -/
theorem periodNodeOk_node6081 : periodNodeOk periodBounds190 6081 = true := by
  cega

/-- The node `a = 6082` passes its test. -/
theorem periodNodeOk_node6082 : periodNodeOk periodBounds190 6082 = true := by
  cega

/-- The node `a = 6083` passes its test. -/
theorem periodNodeOk_node6083 : periodNodeOk periodBounds190 6083 = true := by
  cega

/-- The node `a = 6084` passes its test. -/
theorem periodNodeOk_node6084 : periodNodeOk periodBounds190 6084 = true := by
  cega

/-- The node `a = 6085` passes its test. -/
theorem periodNodeOk_node6085 : periodNodeOk periodBounds190 6085 = true := by
  cega

/-- The node `a = 6086` passes its test. -/
theorem periodNodeOk_node6086 : periodNodeOk periodBounds190 6086 = true := by
  cega

/-- The node `a = 6087` passes its test. -/
theorem periodNodeOk_node6087 : periodNodeOk periodBounds190 6087 = true := by
  cega

/-- The node `a = 6088` passes its test. -/
theorem periodNodeOk_node6088 : periodNodeOk periodBounds190 6088 = true := by
  cega

/-- The node `a = 6089` passes its test. -/
theorem periodNodeOk_node6089 : periodNodeOk periodBounds190 6089 = true := by
  cega

/-- The node `a = 6090` passes its test. -/
theorem periodNodeOk_node6090 : periodNodeOk periodBounds190 6090 = true := by
  cega

/-- The node `a = 6091` passes its test. -/
theorem periodNodeOk_node6091 : periodNodeOk periodBounds190 6091 = true := by
  cega

/-- The node `a = 6092` passes its test. -/
theorem periodNodeOk_node6092 : periodNodeOk periodBounds190 6092 = true := by
  cega

/-- The node `a = 6093` passes its test. -/
theorem periodNodeOk_node6093 : periodNodeOk periodBounds190 6093 = true := by
  cega

/-- The node `a = 6094` passes its test. -/
theorem periodNodeOk_node6094 : periodNodeOk periodBounds190 6094 = true := by
  cega

/-- The node `a = 6095` passes its test. -/
theorem periodNodeOk_node6095 : periodNodeOk periodBounds190 6095 = true := by
  cega

/-- The node `a = 6096` passes its test. -/
theorem periodNodeOk_node6096 : periodNodeOk periodBounds190 6096 = true := by
  cega

/-- The node `a = 6097` passes its test. -/
theorem periodNodeOk_node6097 : periodNodeOk periodBounds190 6097 = true := by
  cega

/-- The node `a = 6098` passes its test. -/
theorem periodNodeOk_node6098 : periodNodeOk periodBounds190 6098 = true := by
  cega

/-- The node `a = 6099` passes its test. -/
theorem periodNodeOk_node6099 : periodNodeOk periodBounds190 6099 = true := by
  cega

/-- The node `a = 6100` passes its test. -/
theorem periodNodeOk_node6100 : periodNodeOk periodBounds190 6100 = true := by
  cega

/-- The node `a = 6101` passes its test. -/
theorem periodNodeOk_node6101 : periodNodeOk periodBounds190 6101 = true := by
  cega

/-- The node `a = 6102` passes its test. -/
theorem periodNodeOk_node6102 : periodNodeOk periodBounds190 6102 = true := by
  cega

/-- The node `a = 6103` passes its test. -/
theorem periodNodeOk_node6103 : periodNodeOk periodBounds190 6103 = true := by
  cega

/-- The node `a = 6104` passes its test. -/
theorem periodNodeOk_node6104 : periodNodeOk periodBounds190 6104 = true := by
  cega

/-- The node `a = 6105` passes its test. -/
theorem periodNodeOk_node6105 : periodNodeOk periodBounds190 6105 = true := by
  cega

/-- The node `a = 6106` passes its test. -/
theorem periodNodeOk_node6106 : periodNodeOk periodBounds190 6106 = true := by
  cega

/-- The node `a = 6107` passes its test. -/
theorem periodNodeOk_node6107 : periodNodeOk periodBounds190 6107 = true := by
  cega

/-- The node `a = 6108` passes its test. -/
theorem periodNodeOk_node6108 : periodNodeOk periodBounds190 6108 = true := by
  cega

/-- The node `a = 6109` passes its test. -/
theorem periodNodeOk_node6109 : periodNodeOk periodBounds190 6109 = true := by
  cega

/-- The node `a = 6110` passes its test. -/
theorem periodNodeOk_node6110 : periodNodeOk periodBounds190 6110 = true := by
  cega

/-- The node `a = 6111` passes its test. -/
theorem periodNodeOk_node6111 : periodNodeOk periodBounds190 6111 = true := by
  cega

/-- The nodes `6080 ≤ a ≤ 6111` pass their tests. -/
theorem periodNodeOk_block190 (a : ℕ) (h₁ : 6080 ≤ a) (h₂ : a < 6112) :
    periodNodeOk periodBounds190 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6080, periodNodeOk_node6081, periodNodeOk_node6082, periodNodeOk_node6083,
    periodNodeOk_node6084, periodNodeOk_node6085, periodNodeOk_node6086, periodNodeOk_node6087,
    periodNodeOk_node6088, periodNodeOk_node6089, periodNodeOk_node6090, periodNodeOk_node6091,
    periodNodeOk_node6092, periodNodeOk_node6093, periodNodeOk_node6094, periodNodeOk_node6095,
    periodNodeOk_node6096, periodNodeOk_node6097, periodNodeOk_node6098, periodNodeOk_node6099,
    periodNodeOk_node6100, periodNodeOk_node6101, periodNodeOk_node6102, periodNodeOk_node6103,
    periodNodeOk_node6104, periodNodeOk_node6105, periodNodeOk_node6106, periodNodeOk_node6107,
    periodNodeOk_node6108, periodNodeOk_node6109, periodNodeOk_node6110, periodNodeOk_node6111]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
