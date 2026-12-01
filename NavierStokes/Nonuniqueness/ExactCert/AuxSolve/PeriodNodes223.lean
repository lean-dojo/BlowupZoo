/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes211
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7136 to 7167 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7136 ≤ a ≤ 7167`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `211` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds223`: the stored words of the 32 nodes.
* `periodNodeOk_node7136` to `periodNodeOk_node7167`: one node each.
* `periodNodeOk_block223`: the 32 nodes together.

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

/-- The stored words of the nodes `7136` to `7167`: four words of 64 bits a node, a node a line. -/
def periodBounds223 : List ℕ := [
  0x00a1428bca4b384b, 0x00a1428bca57cbe3, 0x00426bb6000a2e9d, 0x0002394a05468fa2,
  0x009f452622e52b20, 0x009f452622f1beb8, 0x0041bace66527b13, 0x000228132df84189,
  0x009d4299d26a9f15, 0x009d4299d27732ad, 0x0040fb07d667d43c, 0x0002173645eac2a9,
  0x009b3aed198fddf9, 0x009b3aed199c7191, 0x00402cded32c8a74, 0x000206b4e738f920,
  0x00992e22dda3c568, 0x00992e22ddb05900, 0x003f50de29ac255f, 0x0001f690380c4158,
  0x00971c3d20eab0e8, 0x00971c3d20f74480, 0x003e679e0741c2ed, 0x0001e6c8f4d2c08b,
  0x0095053f07af1f4d, 0x0095053f07bbb2e5, 0x003d71c2f71c4f5a, 0x0001d75f7a43ce48,
  0x0092e92e6597d8f6, 0x0092e92e65a46c8e, 0x003c6ffcca4525c2, 0x0001c853cf1f801b,
  0x0090c814e1d866f0, 0x0090c814e1e4fa88, 0x003b63056d82d9a5, 0x0001b9a5ad98bc8d,
  0x008ea200cfa3cc3d, 0x008ea200cfb05fd5, 0x003a4b9fb0965649, 0x0001ab548c5b7e79,
  0x008c7705dfaba335, 0x008c7705dfb836cd, 0x00392a96026433a2, 0x00019d5fa72323a0,
  0x008a473dcde948ee, 0x008a473dcdf5dc86, 0x003800b9259f6ffe, 0x00018fc606d6c855,
  0x008812c925064336, 0x008812c92512d6ce, 0x0036cedee17e6684, 0x000182868923d37e,
  0x0085d9d020ea63bf, 0x0085d9d020f6f757, 0x003595e0b1e82628, 0x0001759fe790f2a1,
  0x00839c83a804d2ec, 0x00839c83a8116685, 0x0034569a7a60eb0d, 0x00016910be05d84c,
  0x00815b1e4304721a, 0x00815b1e431105b2, 0x003311e93eca6633, 0x00015cd790c60d08,
  0x007f15e4f09490d5, 0x007f15e4f0a1246e, 0x0031c8a9e4d1df8a, 0x000150f2d1defe84,
  0x007ccd27b0adf9a0, 0x007ccd27b0ba8d38, 0x00307bb800a53f99, 0x00014560e60b228d,
  0x007a8141a99baf78, 0x007a8141a9a84310, 0x002f2becaf42c4cf, 0x00013a20290d7137,
  0x00783298d678b9da, 0x00783298d6854d72, 0x002dda1d806f48fd, 0x00012f2ef189a482,
  0x0075e19d409186b0, 0x0075e19d409e1a48, 0x002c871b72160906, 0x0001248b945e95df,
  0x00738ec7d6c5ec5b, 0x00738ec7d6d27ff3, 0x002b33b1fe8bc501, 0x00011a346788c318,
  0x00713a9903eb3289, 0x00713a9903f7c621, 0x0029e0a63ee6a2ab, 0x00011027c49388dd,
  0x006ee5972c5a8ae2, 0x006ee5972c671e7a, 0x00288eb62254f293, 0x000106640aa00845,
  0x006c904d3a009038, 0x006c904d3a0d23d0, 0x00273e97bb176f5c, 0x0000fce7a0090271,
  0x006a3b4955e66450, 0x006a3b4955f2f7e8, 0x0025f0f8a18035e0, 0x0000f3b0f3ab421b,
  0x0067e71be06aa931, 0x0067e71be0773cc9, 0x0024a67d6d174399, 0x0000eabe7dda7023,
  0x00659456a96a3287, 0x00659456a976c620, 0x00235fc143c85430, 0x0000e20ec10a698f,
  0x0063438c5af702da, 0x0063438c5b039672, 0x00221d557ec550ae, 0x0000d9a04a355270,
  0x0060f54fff08151a, 0x0060f54fff14a8b2, 0x0020dfc16494dc60, 0x0000d171b106a6e2,
  0x005eaa3484c32ba0, 0x005eaa3484cfbf38, 0x001fa781f7969aa4, 0x0000c98197d36a12,
  0x005c62cc2d1dd6c8, 0x005c62cc2d2a6a60, 0x001e7509d81f029b, 0x0000c1ceab6745dc]

/-- The node `a = 7136` passes its test. -/
theorem periodNodeOk_node7136 : periodNodeOk periodBounds223 7136 = true := by
  cega

/-- The node `a = 7137` passes its test. -/
theorem periodNodeOk_node7137 : periodNodeOk periodBounds223 7137 = true := by
  cega

/-- The node `a = 7138` passes its test. -/
theorem periodNodeOk_node7138 : periodNodeOk periodBounds223 7138 = true := by
  cega

/-- The node `a = 7139` passes its test. -/
theorem periodNodeOk_node7139 : periodNodeOk periodBounds223 7139 = true := by
  cega

/-- The node `a = 7140` passes its test. -/
theorem periodNodeOk_node7140 : periodNodeOk periodBounds223 7140 = true := by
  cega

/-- The node `a = 7141` passes its test. -/
theorem periodNodeOk_node7141 : periodNodeOk periodBounds223 7141 = true := by
  cega

/-- The node `a = 7142` passes its test. -/
theorem periodNodeOk_node7142 : periodNodeOk periodBounds223 7142 = true := by
  cega

/-- The node `a = 7143` passes its test. -/
theorem periodNodeOk_node7143 : periodNodeOk periodBounds223 7143 = true := by
  cega

/-- The node `a = 7144` passes its test. -/
theorem periodNodeOk_node7144 : periodNodeOk periodBounds223 7144 = true := by
  cega

/-- The node `a = 7145` passes its test. -/
theorem periodNodeOk_node7145 : periodNodeOk periodBounds223 7145 = true := by
  cega

/-- The node `a = 7146` passes its test. -/
theorem periodNodeOk_node7146 : periodNodeOk periodBounds223 7146 = true := by
  cega

/-- The node `a = 7147` passes its test. -/
theorem periodNodeOk_node7147 : periodNodeOk periodBounds223 7147 = true := by
  cega

/-- The node `a = 7148` passes its test. -/
theorem periodNodeOk_node7148 : periodNodeOk periodBounds223 7148 = true := by
  cega

/-- The node `a = 7149` passes its test. -/
theorem periodNodeOk_node7149 : periodNodeOk periodBounds223 7149 = true := by
  cega

/-- The node `a = 7150` passes its test. -/
theorem periodNodeOk_node7150 : periodNodeOk periodBounds223 7150 = true := by
  cega

/-- The node `a = 7151` passes its test. -/
theorem periodNodeOk_node7151 : periodNodeOk periodBounds223 7151 = true := by
  cega

/-- The node `a = 7152` passes its test. -/
theorem periodNodeOk_node7152 : periodNodeOk periodBounds223 7152 = true := by
  cega

/-- The node `a = 7153` passes its test. -/
theorem periodNodeOk_node7153 : periodNodeOk periodBounds223 7153 = true := by
  cega

/-- The node `a = 7154` passes its test. -/
theorem periodNodeOk_node7154 : periodNodeOk periodBounds223 7154 = true := by
  cega

/-- The node `a = 7155` passes its test. -/
theorem periodNodeOk_node7155 : periodNodeOk periodBounds223 7155 = true := by
  cega

/-- The node `a = 7156` passes its test. -/
theorem periodNodeOk_node7156 : periodNodeOk periodBounds223 7156 = true := by
  cega

/-- The node `a = 7157` passes its test. -/
theorem periodNodeOk_node7157 : periodNodeOk periodBounds223 7157 = true := by
  cega

/-- The node `a = 7158` passes its test. -/
theorem periodNodeOk_node7158 : periodNodeOk periodBounds223 7158 = true := by
  cega

/-- The node `a = 7159` passes its test. -/
theorem periodNodeOk_node7159 : periodNodeOk periodBounds223 7159 = true := by
  cega

/-- The node `a = 7160` passes its test. -/
theorem periodNodeOk_node7160 : periodNodeOk periodBounds223 7160 = true := by
  cega

/-- The node `a = 7161` passes its test. -/
theorem periodNodeOk_node7161 : periodNodeOk periodBounds223 7161 = true := by
  cega

/-- The node `a = 7162` passes its test. -/
theorem periodNodeOk_node7162 : periodNodeOk periodBounds223 7162 = true := by
  cega

/-- The node `a = 7163` passes its test. -/
theorem periodNodeOk_node7163 : periodNodeOk periodBounds223 7163 = true := by
  cega

/-- The node `a = 7164` passes its test. -/
theorem periodNodeOk_node7164 : periodNodeOk periodBounds223 7164 = true := by
  cega

/-- The node `a = 7165` passes its test. -/
theorem periodNodeOk_node7165 : periodNodeOk periodBounds223 7165 = true := by
  cega

/-- The node `a = 7166` passes its test. -/
theorem periodNodeOk_node7166 : periodNodeOk periodBounds223 7166 = true := by
  cega

/-- The node `a = 7167` passes its test. -/
theorem periodNodeOk_node7167 : periodNodeOk periodBounds223 7167 = true := by
  cega

/-- The nodes `7136 ≤ a ≤ 7167` pass their tests. -/
theorem periodNodeOk_block223 (a : ℕ) (h₁ : 7136 ≤ a) (h₂ : a < 7168) :
    periodNodeOk periodBounds223 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7136, periodNodeOk_node7137, periodNodeOk_node7138, periodNodeOk_node7139,
    periodNodeOk_node7140, periodNodeOk_node7141, periodNodeOk_node7142, periodNodeOk_node7143,
    periodNodeOk_node7144, periodNodeOk_node7145, periodNodeOk_node7146, periodNodeOk_node7147,
    periodNodeOk_node7148, periodNodeOk_node7149, periodNodeOk_node7150, periodNodeOk_node7151,
    periodNodeOk_node7152, periodNodeOk_node7153, periodNodeOk_node7154, periodNodeOk_node7155,
    periodNodeOk_node7156, periodNodeOk_node7157, periodNodeOk_node7158, periodNodeOk_node7159,
    periodNodeOk_node7160, periodNodeOk_node7161, periodNodeOk_node7162, periodNodeOk_node7163,
    periodNodeOk_node7164, periodNodeOk_node7165, periodNodeOk_node7166, periodNodeOk_node7167]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
