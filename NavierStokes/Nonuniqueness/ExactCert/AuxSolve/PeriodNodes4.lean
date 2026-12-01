/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 128 to 159 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `128 ≤ a ≤ 159`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds4`: the stored words of the 32 nodes.
* `periodNodeOk_node128` to `periodNodeOk_node159`: one node each.
* `periodNodeOk_block4`: the 32 nodes together.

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

/-- The stored words of the nodes `128` to `159`: four words of 64 bits a node, a node a line. -/
def periodBounds4 : List ℕ := [
  0x00566dd7824a6bd8, 0x00566dd78256ff70, 0x00000000e96531b7, 0x0000000016fa0017,
  0x005565dda4138c9e, 0x005565dda4202036, 0x00000000ef1d187f, 0x00000000176d054e,
  0x005461a7bf8d6287, 0x005461a7bf99f61f, 0x00000000f4f0045b, 0x0000000017e1c1db,
  0x00536135885effa4, 0x00536135886b933c, 0x00000000fade526e, 0x00000000185837fa,
  0x00526476e580e371, 0x00526476e58d7709, 0x0000000100e7aad0, 0x0000000018d04896,
  0x00516b502beb62dd, 0x00516b502bf7f675, 0x00000001070b1e5b, 0x000000001949b9e0,
  0x005075a0828b768c, 0x005075a082980a24, 0x000000010d4765db, 0x0000000019c44392,
  0x004f8349030cd9ca, 0x004f834903196d62, 0x00000001139b3525, 0x000000001a3f9e33,
  0x004e9433068282ea, 0x004e9433068f1682, 0x000000011a058ff3, 0x000000001abb9219,
  0x004da8544245604c, 0x004da8544251f3e4, 0x0000000120860ddf, 0x000000001b3802c9,
  0x004cbfafdd420329, 0x004cbfafdd4e96c1, 0x00000001271cfe47, 0x000000001bb4f441,
  0x004bda5459a54f02, 0x004bda5459b1e29a, 0x000000012dcb6401, 0x000000001c3288fa,
  0x004af856e7039445, 0x004af856e71027dd, 0x000000013492c989, 0x000000001cb0f93d,
  0x004a19cd4167cbb5, 0x004a19cd41745f4d, 0x000000013b74f718, 0x000000001d3085d6,
  0x00493ec78977dbe3, 0x00493ec789846f7b, 0x0000000142739acb, 0x000000001db16930,
  0x0048674b74336fbf, 0x0048674b74400357, 0x00000001498ff5ee, 0x000000001e33ca1f,
  0x00479351d63bcd08, 0x00479351d64860a0, 0x0000000150caa1a0, 0x000000001eb7b316,
  0x0046c2c6ffefe225, 0x0046c2c6fffc75bd, 0x00000001582377d6, 0x000000001f3d0f8d,
  0x0045f58dbe621168, 0x0045f58dbe6ea500, 0x000000015f99a628, 0x000000001fc3b00b,
  0x00452b84439623ce, 0x00452b8443a2b766, 0x00000001672be68a, 0x00000000204b53ee,
  0x00446489d3f61ab9, 0x00446489d402ae51, 0x000000016ed8d1ef, 0x0000000020d3b6c9,
  0x0043a083f3a56609, 0x0043a083f3b1f9a1, 0x00000001769f3ae4, 0x00000000215c9e80,
  0x0042df61f375a423, 0x0042df61f38237bb, 0x000000017e7e7c39, 0x0000000021e5e706,
  0x0042211e2262c9bf, 0x0042211e226f5d57, 0x000000018676aa41, 0x00000000226f891a,
  0x004165bc7611b23c, 0x004165bc761e45d4, 0x000000018e889ba1, 0x0000000022f99a9e,
  0x0040ad4710c9b32c, 0x0040ad4710d646c4, 0x0000000196b5c752, 0x0000000023844875,
  0x003ff7c982215a17, 0x003ff7c9822dedaf, 0x000000019effff38, 0x00000000240fcb76,
  0x003f454bdde8596a, 0x003f454bddf4ed03, 0x00000001a7691642, 0x00000000249c5aef,
  0x003e95cebf543633, 0x003e95cebf60c9cb, 0x00000001aff285bd, 0x00000000252a1fc2,
  0x003de9490b3ad15f, 0x003de9490b4764f7, 0x00000001b89d25b5, 0x0000000025b92ad3,
  0x003d3fa7d71331ed, 0x003d3fa7d71fc585, 0x00000001c169082e, 0x00000000264970bb,
  0x003c98d05e4d42d5, 0x003c98d05e59d66d, 0x00000001ca557f94, 0x0000000026dacb94]

/-- The node `a = 128` passes its test. -/
theorem periodNodeOk_node128 : periodNodeOk periodBounds4 128 = true := by
  cega

/-- The node `a = 129` passes its test. -/
theorem periodNodeOk_node129 : periodNodeOk periodBounds4 129 = true := by
  cega

/-- The node `a = 130` passes its test. -/
theorem periodNodeOk_node130 : periodNodeOk periodBounds4 130 = true := by
  cega

/-- The node `a = 131` passes its test. -/
theorem periodNodeOk_node131 : periodNodeOk periodBounds4 131 = true := by
  cega

/-- The node `a = 132` passes its test. -/
theorem periodNodeOk_node132 : periodNodeOk periodBounds4 132 = true := by
  cega

/-- The node `a = 133` passes its test. -/
theorem periodNodeOk_node133 : periodNodeOk periodBounds4 133 = true := by
  cega

/-- The node `a = 134` passes its test. -/
theorem periodNodeOk_node134 : periodNodeOk periodBounds4 134 = true := by
  cega

/-- The node `a = 135` passes its test. -/
theorem periodNodeOk_node135 : periodNodeOk periodBounds4 135 = true := by
  cega

/-- The node `a = 136` passes its test. -/
theorem periodNodeOk_node136 : periodNodeOk periodBounds4 136 = true := by
  cega

/-- The node `a = 137` passes its test. -/
theorem periodNodeOk_node137 : periodNodeOk periodBounds4 137 = true := by
  cega

/-- The node `a = 138` passes its test. -/
theorem periodNodeOk_node138 : periodNodeOk periodBounds4 138 = true := by
  cega

/-- The node `a = 139` passes its test. -/
theorem periodNodeOk_node139 : periodNodeOk periodBounds4 139 = true := by
  cega

/-- The node `a = 140` passes its test. -/
theorem periodNodeOk_node140 : periodNodeOk periodBounds4 140 = true := by
  cega

/-- The node `a = 141` passes its test. -/
theorem periodNodeOk_node141 : periodNodeOk periodBounds4 141 = true := by
  cega

/-- The node `a = 142` passes its test. -/
theorem periodNodeOk_node142 : periodNodeOk periodBounds4 142 = true := by
  cega

/-- The node `a = 143` passes its test. -/
theorem periodNodeOk_node143 : periodNodeOk periodBounds4 143 = true := by
  cega

/-- The node `a = 144` passes its test. -/
theorem periodNodeOk_node144 : periodNodeOk periodBounds4 144 = true := by
  cega

/-- The node `a = 145` passes its test. -/
theorem periodNodeOk_node145 : periodNodeOk periodBounds4 145 = true := by
  cega

/-- The node `a = 146` passes its test. -/
theorem periodNodeOk_node146 : periodNodeOk periodBounds4 146 = true := by
  cega

/-- The node `a = 147` passes its test. -/
theorem periodNodeOk_node147 : periodNodeOk periodBounds4 147 = true := by
  cega

/-- The node `a = 148` passes its test. -/
theorem periodNodeOk_node148 : periodNodeOk periodBounds4 148 = true := by
  cega

/-- The node `a = 149` passes its test. -/
theorem periodNodeOk_node149 : periodNodeOk periodBounds4 149 = true := by
  cega

/-- The node `a = 150` passes its test. -/
theorem periodNodeOk_node150 : periodNodeOk periodBounds4 150 = true := by
  cega

/-- The node `a = 151` passes its test. -/
theorem periodNodeOk_node151 : periodNodeOk periodBounds4 151 = true := by
  cega

/-- The node `a = 152` passes its test. -/
theorem periodNodeOk_node152 : periodNodeOk periodBounds4 152 = true := by
  cega

/-- The node `a = 153` passes its test. -/
theorem periodNodeOk_node153 : periodNodeOk periodBounds4 153 = true := by
  cega

/-- The node `a = 154` passes its test. -/
theorem periodNodeOk_node154 : periodNodeOk periodBounds4 154 = true := by
  cega

/-- The node `a = 155` passes its test. -/
theorem periodNodeOk_node155 : periodNodeOk periodBounds4 155 = true := by
  cega

/-- The node `a = 156` passes its test. -/
theorem periodNodeOk_node156 : periodNodeOk periodBounds4 156 = true := by
  cega

/-- The node `a = 157` passes its test. -/
theorem periodNodeOk_node157 : periodNodeOk periodBounds4 157 = true := by
  cega

/-- The node `a = 158` passes its test. -/
theorem periodNodeOk_node158 : periodNodeOk periodBounds4 158 = true := by
  cega

/-- The node `a = 159` passes its test. -/
theorem periodNodeOk_node159 : periodNodeOk periodBounds4 159 = true := by
  cega

/-- The nodes `128 ≤ a ≤ 159` pass their tests. -/
theorem periodNodeOk_block4 (a : ℕ) (h₁ : 128 ≤ a) (h₂ : a < 160) :
    periodNodeOk periodBounds4 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node128, periodNodeOk_node129, periodNodeOk_node130, periodNodeOk_node131,
    periodNodeOk_node132, periodNodeOk_node133, periodNodeOk_node134, periodNodeOk_node135,
    periodNodeOk_node136, periodNodeOk_node137, periodNodeOk_node138, periodNodeOk_node139,
    periodNodeOk_node140, periodNodeOk_node141, periodNodeOk_node142, periodNodeOk_node143,
    periodNodeOk_node144, periodNodeOk_node145, periodNodeOk_node146, periodNodeOk_node147,
    periodNodeOk_node148, periodNodeOk_node149, periodNodeOk_node150, periodNodeOk_node151,
    periodNodeOk_node152, periodNodeOk_node153, periodNodeOk_node154, periodNodeOk_node155,
    periodNodeOk_node156, periodNodeOk_node157, periodNodeOk_node158, periodNodeOk_node159]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
