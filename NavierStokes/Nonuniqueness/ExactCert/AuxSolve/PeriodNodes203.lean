/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes191
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6496 to 6527 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6496 ≤ a ≤ 6527`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `191` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds203`: the stored words of the 32 nodes.
* `periodNodeOk_node6496` to `periodNodeOk_node6527`: one node each.
* `periodNodeOk_block203`: the 32 nodes together.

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

/-- The stored words of the nodes `6496` to `6527`: four words of 64 bits a node, a node a line. -/
def periodBounds203 : List ℕ := [
  0x0000019b8fc81013, 0x0000019b8fd4a3ab, 0x0000000012c91d19, 0x00000000003ee211,
  0x000001a1af0d9636, 0x000001a1af1a29ce, 0x000000001313d723, 0x00000000003ee212,
  0x000001a7e1e102c3, 0x000001a7e1ed965b, 0x00000000135fa97f, 0x00000000003ee213,
  0x000001ae2b686d82, 0x000001ae2b75011a, 0x0000000013ac9cd6, 0x00000000003ee213,
  0x000001b48ea76eb2, 0x000001b48eb4024a, 0x0000000013fabbdc, 0x00000000003ee214,
  0x000001bb0de34251, 0x000001bb0defd5e9, 0x00000000144a120f, 0x00000000003ee215,
  0x000001c1aa2db6fc, 0x000001c1aa3a4a94, 0x00000000149aaa3b, 0x00000000003ee216,
  0x000001c863318a14, 0x000001c8633e1dac, 0x0000000014ec8d2a, 0x00000000003ee217,
  0x000001cf374d1222, 0x000001cf3759a5ba, 0x00000000153fc0cc, 0x00000000003ee219,
  0x000001d623f73e68, 0x000001d62403d200, 0x00000000159447f6, 0x00000000003ee21a,
  0x000001dd265a7d77, 0x000001dd2667110f, 0x0000000015ea22dd, 0x00000000003ee21c,
  0x000001e43c049e12, 0x000001e43c1131aa, 0x000000001641502d, 0x00000000003ee21d,
  0x000001eb638520a4, 0x000001eb6391b43d, 0x000000001699ce7f, 0x00000000003ee21f,
  0x000001f29cd646ff, 0x000001f29ce2da97, 0x0000000016f39dd9, 0x00000000003ee220,
  0x000001f9e9782e8f, 0x000001f9e984c227, 0x00000000174ec0f5, 0x00000000003ee222,
  0x000002014c362537, 0x000002014c42b8cf, 0x0000000017ab3deb, 0x00000000003ee223,
  0x00000208c8a17012, 0x00000208c8ae03aa, 0x0000000018091e35, 0x00000000003ee225,
  0x00000210625d90a1, 0x00000210626a2439, 0x0000000018686de7, 0x00000000003ee226,
  0x000002181c64e35d, 0x000002181c7176f5, 0x0000000018c93a68, 0x00000000003ee228,
  0x0000021ff86ecfef, 0x0000021ff87b6387, 0x00000000192b90d3, 0x00000000003ee229,
  0x00000227f69a2589, 0x00000227f6a6b921, 0x00000000198f7c70, 0x00000000003ee22b,
  0x0000023015700216, 0x00000230157c95ae, 0x0000000019f50595, 0x00000000003ee22d,
  0x000002385240b28f, 0x00000238524d4627, 0x000000001a5c3130, 0x00000000003ee22f,
  0x00000240a9c83f11, 0x00000240a9d4d2a9, 0x000000001ac50111, 0x00000000003ee231,
  0x0000024918f80455, 0x00000249190497ed, 0x000000001b2f74f8, 0x00000000003ee233,
  0x000002519db98ae9, 0x000002519dc61e81, 0x000000001b9b8c15, 0x00000000003ee236,
  0x0000025a377f1764, 0x0000025a378baafc, 0x000000001c0946c3, 0x00000000003ee238,
  0x00000262e7808a20, 0x00000262e78d1db8, 0x000000001c78a801, 0x00000000003ee23b,
  0x0000026bb09517eb, 0x0000026bb0a1ab83, 0x000000001ce9b66d, 0x00000000003ee23d,
  0x0000027496b04215, 0x0000027496bcd5ad, 0x000000001d5c7c7c, 0x00000000003ee23f,
  0x0000027d9e1d469e, 0x0000027d9e29da36, 0x000000001dd107d9, 0x00000000003ee241,
  0x00000286caa34a78, 0x00000286caafde10, 0x000000001e47681d, 0x00000000003ee244]

/-- The node `a = 6496` passes its test. -/
theorem periodNodeOk_node6496 : periodNodeOk periodBounds203 6496 = true := by
  cega

/-- The node `a = 6497` passes its test. -/
theorem periodNodeOk_node6497 : periodNodeOk periodBounds203 6497 = true := by
  cega

/-- The node `a = 6498` passes its test. -/
theorem periodNodeOk_node6498 : periodNodeOk periodBounds203 6498 = true := by
  cega

/-- The node `a = 6499` passes its test. -/
theorem periodNodeOk_node6499 : periodNodeOk periodBounds203 6499 = true := by
  cega

/-- The node `a = 6500` passes its test. -/
theorem periodNodeOk_node6500 : periodNodeOk periodBounds203 6500 = true := by
  cega

/-- The node `a = 6501` passes its test. -/
theorem periodNodeOk_node6501 : periodNodeOk periodBounds203 6501 = true := by
  cega

/-- The node `a = 6502` passes its test. -/
theorem periodNodeOk_node6502 : periodNodeOk periodBounds203 6502 = true := by
  cega

/-- The node `a = 6503` passes its test. -/
theorem periodNodeOk_node6503 : periodNodeOk periodBounds203 6503 = true := by
  cega

/-- The node `a = 6504` passes its test. -/
theorem periodNodeOk_node6504 : periodNodeOk periodBounds203 6504 = true := by
  cega

/-- The node `a = 6505` passes its test. -/
theorem periodNodeOk_node6505 : periodNodeOk periodBounds203 6505 = true := by
  cega

/-- The node `a = 6506` passes its test. -/
theorem periodNodeOk_node6506 : periodNodeOk periodBounds203 6506 = true := by
  cega

/-- The node `a = 6507` passes its test. -/
theorem periodNodeOk_node6507 : periodNodeOk periodBounds203 6507 = true := by
  cega

/-- The node `a = 6508` passes its test. -/
theorem periodNodeOk_node6508 : periodNodeOk periodBounds203 6508 = true := by
  cega

/-- The node `a = 6509` passes its test. -/
theorem periodNodeOk_node6509 : periodNodeOk periodBounds203 6509 = true := by
  cega

/-- The node `a = 6510` passes its test. -/
theorem periodNodeOk_node6510 : periodNodeOk periodBounds203 6510 = true := by
  cega

/-- The node `a = 6511` passes its test. -/
theorem periodNodeOk_node6511 : periodNodeOk periodBounds203 6511 = true := by
  cega

/-- The node `a = 6512` passes its test. -/
theorem periodNodeOk_node6512 : periodNodeOk periodBounds203 6512 = true := by
  cega

/-- The node `a = 6513` passes its test. -/
theorem periodNodeOk_node6513 : periodNodeOk periodBounds203 6513 = true := by
  cega

/-- The node `a = 6514` passes its test. -/
theorem periodNodeOk_node6514 : periodNodeOk periodBounds203 6514 = true := by
  cega

/-- The node `a = 6515` passes its test. -/
theorem periodNodeOk_node6515 : periodNodeOk periodBounds203 6515 = true := by
  cega

/-- The node `a = 6516` passes its test. -/
theorem periodNodeOk_node6516 : periodNodeOk periodBounds203 6516 = true := by
  cega

/-- The node `a = 6517` passes its test. -/
theorem periodNodeOk_node6517 : periodNodeOk periodBounds203 6517 = true := by
  cega

/-- The node `a = 6518` passes its test. -/
theorem periodNodeOk_node6518 : periodNodeOk periodBounds203 6518 = true := by
  cega

/-- The node `a = 6519` passes its test. -/
theorem periodNodeOk_node6519 : periodNodeOk periodBounds203 6519 = true := by
  cega

/-- The node `a = 6520` passes its test. -/
theorem periodNodeOk_node6520 : periodNodeOk periodBounds203 6520 = true := by
  cega

/-- The node `a = 6521` passes its test. -/
theorem periodNodeOk_node6521 : periodNodeOk periodBounds203 6521 = true := by
  cega

/-- The node `a = 6522` passes its test. -/
theorem periodNodeOk_node6522 : periodNodeOk periodBounds203 6522 = true := by
  cega

/-- The node `a = 6523` passes its test. -/
theorem periodNodeOk_node6523 : periodNodeOk periodBounds203 6523 = true := by
  cega

/-- The node `a = 6524` passes its test. -/
theorem periodNodeOk_node6524 : periodNodeOk periodBounds203 6524 = true := by
  cega

/-- The node `a = 6525` passes its test. -/
theorem periodNodeOk_node6525 : periodNodeOk periodBounds203 6525 = true := by
  cega

/-- The node `a = 6526` passes its test. -/
theorem periodNodeOk_node6526 : periodNodeOk periodBounds203 6526 = true := by
  cega

/-- The node `a = 6527` passes its test. -/
theorem periodNodeOk_node6527 : periodNodeOk periodBounds203 6527 = true := by
  cega

/-- The nodes `6496 ≤ a ≤ 6527` pass their tests. -/
theorem periodNodeOk_block203 (a : ℕ) (h₁ : 6496 ≤ a) (h₂ : a < 6528) :
    periodNodeOk periodBounds203 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6496, periodNodeOk_node6497, periodNodeOk_node6498, periodNodeOk_node6499,
    periodNodeOk_node6500, periodNodeOk_node6501, periodNodeOk_node6502, periodNodeOk_node6503,
    periodNodeOk_node6504, periodNodeOk_node6505, periodNodeOk_node6506, periodNodeOk_node6507,
    periodNodeOk_node6508, periodNodeOk_node6509, periodNodeOk_node6510, periodNodeOk_node6511,
    periodNodeOk_node6512, periodNodeOk_node6513, periodNodeOk_node6514, periodNodeOk_node6515,
    periodNodeOk_node6516, periodNodeOk_node6517, periodNodeOk_node6518, periodNodeOk_node6519,
    periodNodeOk_node6520, periodNodeOk_node6521, periodNodeOk_node6522, periodNodeOk_node6523,
    periodNodeOk_node6524, periodNodeOk_node6525, periodNodeOk_node6526, periodNodeOk_node6527]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
