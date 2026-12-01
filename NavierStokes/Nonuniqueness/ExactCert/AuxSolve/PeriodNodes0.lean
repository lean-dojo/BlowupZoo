/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 0 to 31 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `0 ≤ a ≤ 31`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds0`: the stored words of the 32 nodes.
* `periodNodeOk_node0` to `periodNodeOk_node31`: one node each.
* `periodNodeOk_block0`: the 32 nodes together.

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

/-- The stored words of the nodes `0` to `31`: four words of 64 bits a node, a node a line. -/
def periodBounds0 : List ℕ := [
  0x0000011d58376ee6, 0x0000011d5844027e, 0x00000000004111d3, 0x00000000004111d3,
  0x00001582dd8e2fec, 0x00001582dd9ac384, 0x000000000041136d, 0x0000000000410c98,
  0x000052a7aade4a83, 0x000052a7aaeade1b, 0x0000000000413165, 0x00000000004115ae,
  0x0000b86ea9c07830, 0x0000b86ea9cd0bc8, 0x000000000041a943, 0x00000000004169ea,
  0x000146a1193f5723, 0x000146a1194beabb, 0x000000000042bbfc, 0x00000000004249ac,
  0x0001fce86bb5b17c, 0x0001fce86bc24514, 0x0000000000448d5c, 0x000000000043d811,
  0x0002dacae95e153e, 0x0002dacae96aa8d6, 0x0000000000471676, 0x0000000000460c30,
  0x0003dfac8b6afedb, 0x0003dfac8b779273, 0x00000000004a31ef, 0x000000000048bb5c,
  0x00050ad32ddfed2b, 0x00050ad32dec80c4, 0x00000000004db987, 0x00000000004bb46f,
  0x00065b6ba0100f46, 0x00065b6ba01ca2de, 0x000000000051a287, 0x00000000004edb25,
  0x0007d08d1a9a1aa4, 0x0007d08d1aa6ae3c, 0x00000000005608c3, 0x00000000005233ff,
  0x0009693a05af2379, 0x0009693a05bbb711, 0x00000000005b2330, 0x000000000055dbc8,
  0x000b245ec2c42957, 0x000b245ec2d0bcef, 0x0000000000612a69, 0x000000000059f241,
  0x000d00d03c76f4cd, 0x000d00d03c838865, 0x000000000068408e, 0x00000000005e85cb,
  0x000efd4bd13f976c, 0x000efd4bd14c2b04, 0x000000000070676e, 0x0000000000638b82,
  0x00111879143b50e0, 0x001118791447e478, 0x000000000079886c, 0x000000000068e619,
  0x001350ecb39e6726, 0x001350ecb3aafabe, 0x00000000008387d2, 0x00000000006e7531,
  0x0015a52b5628f403, 0x0015a52b5635879b, 0x00000000008e58fa, 0x0000000000742326,
  0x001813ab9e128712, 0x001813ab9e1f1aaa, 0x00000000009a0b1d, 0x000000000079eac9,
  0x001a9ad74c15af8e, 0x001a9ad74c224326, 0x0000000000a6ccdd, 0x00000000007fd4da,
  0x001d390c14374a0e, 0x001d390c1443dda6, 0x0000000000b4e96c, 0x000000000085f20f,
  0x001fec9cb622a303, 0x001fec9cb62f369b, 0x0000000000c4c32b, 0x00000000008c56cf,
  0x0022b3d271b915ae, 0x0022b3d271c5a946, 0x0000000000d6ccd7, 0x0000000000931a29,
  0x00258cee73588d8b, 0x00258cee73652123, 0x0000000000eb7fa6, 0x00000000009a55ac,
  0x0028762abe39b47f, 0x0028762abe464817, 0x0000000001034ca3, 0x0000000000a2225c,
  0x002b6dba7f793428, 0x002b6dba7f85c7c0, 0x00000000011e8b16, 0x0000000000aa919d,
  0x002e71ca4259e225, 0x002e71ca426675bd, 0x00000000013d69ad, 0x0000000000b3a4c0,
  0x00318080c7563ba2, 0x00318080c762cf3a, 0x00000000015fe9d2, 0x0000000000bd4857,
  0x00349801096df0ea, 0x00349801097a8482, 0x000000000185e9db, 0x0000000000c7573b,
  0x0037b66d6930cd3a, 0x0037b66d693d60d2, 0x0000000001af3cfc, 0x0000000000d1a572,
  0x003ad9eb62cb3536, 0x003ad9eb62d7c8ce, 0x0000000001dbca09, 0x0000000000dc0ee9,
  0x003e00a6fa538dda, 0x003e00a6fa602172, 0x00000000020ba753, 0x0000000000e6843b]

/-- The node `a = 0` passes its test. -/
theorem periodNodeOk_node0 : periodNodeOk periodBounds0 0 = true := by
  cega

/-- The node `a = 1` passes its test. -/
theorem periodNodeOk_node1 : periodNodeOk periodBounds0 1 = true := by
  cega

/-- The node `a = 2` passes its test. -/
theorem periodNodeOk_node2 : periodNodeOk periodBounds0 2 = true := by
  cega

/-- The node `a = 3` passes its test. -/
theorem periodNodeOk_node3 : periodNodeOk periodBounds0 3 = true := by
  cega

/-- The node `a = 4` passes its test. -/
theorem periodNodeOk_node4 : periodNodeOk periodBounds0 4 = true := by
  cega

/-- The node `a = 5` passes its test. -/
theorem periodNodeOk_node5 : periodNodeOk periodBounds0 5 = true := by
  cega

/-- The node `a = 6` passes its test. -/
theorem periodNodeOk_node6 : periodNodeOk periodBounds0 6 = true := by
  cega

/-- The node `a = 7` passes its test. -/
theorem periodNodeOk_node7 : periodNodeOk periodBounds0 7 = true := by
  cega

/-- The node `a = 8` passes its test. -/
theorem periodNodeOk_node8 : periodNodeOk periodBounds0 8 = true := by
  cega

/-- The node `a = 9` passes its test. -/
theorem periodNodeOk_node9 : periodNodeOk periodBounds0 9 = true := by
  cega

/-- The node `a = 10` passes its test. -/
theorem periodNodeOk_node10 : periodNodeOk periodBounds0 10 = true := by
  cega

/-- The node `a = 11` passes its test. -/
theorem periodNodeOk_node11 : periodNodeOk periodBounds0 11 = true := by
  cega

/-- The node `a = 12` passes its test. -/
theorem periodNodeOk_node12 : periodNodeOk periodBounds0 12 = true := by
  cega

/-- The node `a = 13` passes its test. -/
theorem periodNodeOk_node13 : periodNodeOk periodBounds0 13 = true := by
  cega

/-- The node `a = 14` passes its test. -/
theorem periodNodeOk_node14 : periodNodeOk periodBounds0 14 = true := by
  cega

/-- The node `a = 15` passes its test. -/
theorem periodNodeOk_node15 : periodNodeOk periodBounds0 15 = true := by
  cega

/-- The node `a = 16` passes its test. -/
theorem periodNodeOk_node16 : periodNodeOk periodBounds0 16 = true := by
  cega

/-- The node `a = 17` passes its test. -/
theorem periodNodeOk_node17 : periodNodeOk periodBounds0 17 = true := by
  cega

/-- The node `a = 18` passes its test. -/
theorem periodNodeOk_node18 : periodNodeOk periodBounds0 18 = true := by
  cega

/-- The node `a = 19` passes its test. -/
theorem periodNodeOk_node19 : periodNodeOk periodBounds0 19 = true := by
  cega

/-- The node `a = 20` passes its test. -/
theorem periodNodeOk_node20 : periodNodeOk periodBounds0 20 = true := by
  cega

/-- The node `a = 21` passes its test. -/
theorem periodNodeOk_node21 : periodNodeOk periodBounds0 21 = true := by
  cega

/-- The node `a = 22` passes its test. -/
theorem periodNodeOk_node22 : periodNodeOk periodBounds0 22 = true := by
  cega

/-- The node `a = 23` passes its test. -/
theorem periodNodeOk_node23 : periodNodeOk periodBounds0 23 = true := by
  cega

/-- The node `a = 24` passes its test. -/
theorem periodNodeOk_node24 : periodNodeOk periodBounds0 24 = true := by
  cega

/-- The node `a = 25` passes its test. -/
theorem periodNodeOk_node25 : periodNodeOk periodBounds0 25 = true := by
  cega

/-- The node `a = 26` passes its test. -/
theorem periodNodeOk_node26 : periodNodeOk periodBounds0 26 = true := by
  cega

/-- The node `a = 27` passes its test. -/
theorem periodNodeOk_node27 : periodNodeOk periodBounds0 27 = true := by
  cega

/-- The node `a = 28` passes its test. -/
theorem periodNodeOk_node28 : periodNodeOk periodBounds0 28 = true := by
  cega

/-- The node `a = 29` passes its test. -/
theorem periodNodeOk_node29 : periodNodeOk periodBounds0 29 = true := by
  cega

/-- The node `a = 30` passes its test. -/
theorem periodNodeOk_node30 : periodNodeOk periodBounds0 30 = true := by
  cega

/-- The node `a = 31` passes its test. -/
theorem periodNodeOk_node31 : periodNodeOk periodBounds0 31 = true := by
  cega

/-- The nodes `0 ≤ a ≤ 31` pass their tests. -/
theorem periodNodeOk_block0 (a : ℕ) (h₁ : 0 ≤ a) (h₂ : a < 32) :
    periodNodeOk periodBounds0 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node0, periodNodeOk_node1, periodNodeOk_node2, periodNodeOk_node3,
    periodNodeOk_node4, periodNodeOk_node5, periodNodeOk_node6, periodNodeOk_node7,
    periodNodeOk_node8, periodNodeOk_node9, periodNodeOk_node10, periodNodeOk_node11,
    periodNodeOk_node12, periodNodeOk_node13, periodNodeOk_node14, periodNodeOk_node15,
    periodNodeOk_node16, periodNodeOk_node17, periodNodeOk_node18, periodNodeOk_node19,
    periodNodeOk_node20, periodNodeOk_node21, periodNodeOk_node22, periodNodeOk_node23,
    periodNodeOk_node24, periodNodeOk_node25, periodNodeOk_node26, periodNodeOk_node27,
    periodNodeOk_node28, periodNodeOk_node29, periodNodeOk_node30, periodNodeOk_node31]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
