/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes104
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3712 to 3743 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3712 ≤ a ≤ 3743`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `104` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds116`: the stored words of the 32 nodes.
* `periodNodeOk_node3712` to `periodNodeOk_node3743`: one node each.
* `periodNodeOk_block116`: the 32 nodes together.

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

/-- The stored words of the nodes `3712` to `3743`: four words of 64 bits a node, a node a line. -/
def periodBounds116 : List ℕ := [
  0x001f4b3ad5cbd0bd, 0x001f4b3ad5d86455, 0x0000000dd3ac38c7, 0x000000005f5a1409,
  0x001f781415e2ce14, 0x001f781415ef61ac, 0x0000000dac6b5497, 0x000000005f8cac57,
  0x001fa4e6b5f40580, 0x001fa4e6b6009918, 0x0000000d8592f1ec, 0x000000005fbc3900,
  0x001fd1a81c3c1721, 0x001fd1a81c48aab9, 0x0000000d5f21dce8, 0x000000005fe8b87e,
  0x001ffe50790df979, 0x001ffe50791a8d11, 0x0000000d3915a3a0, 0x0000000060121cbf,
  0x00202ada961cdc33, 0x00202ada96296fcb, 0x0000000d136adc00, 0x0000000060384e92,
  0x002057430a235668, 0x002057430a2fea00, 0x0000000cee1da0f5, 0x00000000605b3329,
  0x00208386fea68640, 0x00208386feb319d8, 0x0000000cc92a2b35, 0x00000000607ab285,
  0x0020afa2cdc96ac5, 0x0020afa2cdd5fe5d, 0x0000000ca48d63d9, 0x000000006096bd5d,
  0x0020db90c6b60cac, 0x0020db90c6c2a044, 0x0000000c804550c8, 0x0000000060af5142,
  0x002107485eabe48d, 0x002107485eb87825, 0x0000000c5c514336, 0x0000000060c479f7,
  0x002132bdfd79135d, 0x002132bdfd85a6f5, 0x0000000c38b1be71, 0x0000000060d64fbe,
  0x00215de372fb3b90, 0x00215de37307cf28, 0x0000000c15681cd8, 0x0000000060e4f2eb,
  0x002188a8feec2b02, 0x002188a8fef8be9a, 0x0000000bf2760755, 0x0000000060f085b0,
  0x0021b2feb41a3f34, 0x0021b2feb426d2cc, 0x0000000bcfdcdd8c, 0x0000000060f92588,
  0x0021dcd5eb2ea2fb, 0x0021dcd5eb3b3693, 0x0000000bad9d3016, 0x0000000060fee5b2,
  0x002206227462b73a, 0x00220622746f4ad2, 0x0000000b8bb66a02, 0x000000006101cbde,
  0x00222edb44c6270c, 0x00222edb44d2baa4, 0x0000000b6a26bc33, 0x000000006101cfdf,
  0x002256fa788042e4, 0x002256fa788cd67c, 0x0000000b48eb4ec4, 0x0000000060fede63,
  0x00227e7ca957aa35, 0x00227e7ca9643dcd, 0x0000000b2800ad2a, 0x0000000060f8de2f,
  0x0022a55fbef20e2e, 0x0022a55fbefea1c6, 0x0000000b07635504, 0x0000000060efb6bd,
  0x0022cba17be5ab14, 0x0022cba17bf23eac, 0x0000000ae710481a, 0x0000000060e356cf,
  0x0022f13e1970a1fd, 0x0022f13e197d3595, 0x0000000ac7058189, 0x0000000060d3b98a,
  0x0023162f40b6eeae, 0x0023162f40c38246, 0x0000000aa7423476, 0x0000000060c0e8e1,
  0x00233a6b9cd884ca, 0x00233a6b9ce51862, 0x0000000a87c6c6f0, 0x0000000060aafcd3,
  0x00235de72139bc59, 0x00235de721464ff1, 0x0000000a68948a6f, 0x000000006092178c,
  0x00238093f9524b32, 0x00238093f95edeca, 0x0000000a49ad4205, 0x0000000060765f4f,
  0x0023a263f2caa18e, 0x0023a263f2d73526, 0x0000000a2b12914c, 0x000000006057f77d,
  0x0023c34a1740b1db, 0x0023c34a174d4573, 0x0000000a0cc573f0, 0x000000006036fa32,
  0x0023e33c1f176b50, 0x0023e33c1f23fee8, 0x00000009eec5dbbf, 0x00000000601373f1,
  0x002402336da3f8b9, 0x002402336db08c51, 0x00000009d1128a54, 0x000000005fed623d,
  0x0024202d60091fd1, 0x0024202d6015b369, 0x00000009b3a92e78, 0x000000005fc4b583]

/-- The node `a = 3712` passes its test. -/
theorem periodNodeOk_node3712 : periodNodeOk periodBounds116 3712 = true := by
  cega

/-- The node `a = 3713` passes its test. -/
theorem periodNodeOk_node3713 : periodNodeOk periodBounds116 3713 = true := by
  cega

/-- The node `a = 3714` passes its test. -/
theorem periodNodeOk_node3714 : periodNodeOk periodBounds116 3714 = true := by
  cega

/-- The node `a = 3715` passes its test. -/
theorem periodNodeOk_node3715 : periodNodeOk periodBounds116 3715 = true := by
  cega

/-- The node `a = 3716` passes its test. -/
theorem periodNodeOk_node3716 : periodNodeOk periodBounds116 3716 = true := by
  cega

/-- The node `a = 3717` passes its test. -/
theorem periodNodeOk_node3717 : periodNodeOk periodBounds116 3717 = true := by
  cega

/-- The node `a = 3718` passes its test. -/
theorem periodNodeOk_node3718 : periodNodeOk periodBounds116 3718 = true := by
  cega

/-- The node `a = 3719` passes its test. -/
theorem periodNodeOk_node3719 : periodNodeOk periodBounds116 3719 = true := by
  cega

/-- The node `a = 3720` passes its test. -/
theorem periodNodeOk_node3720 : periodNodeOk periodBounds116 3720 = true := by
  cega

/-- The node `a = 3721` passes its test. -/
theorem periodNodeOk_node3721 : periodNodeOk periodBounds116 3721 = true := by
  cega

/-- The node `a = 3722` passes its test. -/
theorem periodNodeOk_node3722 : periodNodeOk periodBounds116 3722 = true := by
  cega

/-- The node `a = 3723` passes its test. -/
theorem periodNodeOk_node3723 : periodNodeOk periodBounds116 3723 = true := by
  cega

/-- The node `a = 3724` passes its test. -/
theorem periodNodeOk_node3724 : periodNodeOk periodBounds116 3724 = true := by
  cega

/-- The node `a = 3725` passes its test. -/
theorem periodNodeOk_node3725 : periodNodeOk periodBounds116 3725 = true := by
  cega

/-- The node `a = 3726` passes its test. -/
theorem periodNodeOk_node3726 : periodNodeOk periodBounds116 3726 = true := by
  cega

/-- The node `a = 3727` passes its test. -/
theorem periodNodeOk_node3727 : periodNodeOk periodBounds116 3727 = true := by
  cega

/-- The node `a = 3728` passes its test. -/
theorem periodNodeOk_node3728 : periodNodeOk periodBounds116 3728 = true := by
  cega

/-- The node `a = 3729` passes its test. -/
theorem periodNodeOk_node3729 : periodNodeOk periodBounds116 3729 = true := by
  cega

/-- The node `a = 3730` passes its test. -/
theorem periodNodeOk_node3730 : periodNodeOk periodBounds116 3730 = true := by
  cega

/-- The node `a = 3731` passes its test. -/
theorem periodNodeOk_node3731 : periodNodeOk periodBounds116 3731 = true := by
  cega

/-- The node `a = 3732` passes its test. -/
theorem periodNodeOk_node3732 : periodNodeOk periodBounds116 3732 = true := by
  cega

/-- The node `a = 3733` passes its test. -/
theorem periodNodeOk_node3733 : periodNodeOk periodBounds116 3733 = true := by
  cega

/-- The node `a = 3734` passes its test. -/
theorem periodNodeOk_node3734 : periodNodeOk periodBounds116 3734 = true := by
  cega

/-- The node `a = 3735` passes its test. -/
theorem periodNodeOk_node3735 : periodNodeOk periodBounds116 3735 = true := by
  cega

/-- The node `a = 3736` passes its test. -/
theorem periodNodeOk_node3736 : periodNodeOk periodBounds116 3736 = true := by
  cega

/-- The node `a = 3737` passes its test. -/
theorem periodNodeOk_node3737 : periodNodeOk periodBounds116 3737 = true := by
  cega

/-- The node `a = 3738` passes its test. -/
theorem periodNodeOk_node3738 : periodNodeOk periodBounds116 3738 = true := by
  cega

/-- The node `a = 3739` passes its test. -/
theorem periodNodeOk_node3739 : periodNodeOk periodBounds116 3739 = true := by
  cega

/-- The node `a = 3740` passes its test. -/
theorem periodNodeOk_node3740 : periodNodeOk periodBounds116 3740 = true := by
  cega

/-- The node `a = 3741` passes its test. -/
theorem periodNodeOk_node3741 : periodNodeOk periodBounds116 3741 = true := by
  cega

/-- The node `a = 3742` passes its test. -/
theorem periodNodeOk_node3742 : periodNodeOk periodBounds116 3742 = true := by
  cega

/-- The node `a = 3743` passes its test. -/
theorem periodNodeOk_node3743 : periodNodeOk periodBounds116 3743 = true := by
  cega

/-- The nodes `3712 ≤ a ≤ 3743` pass their tests. -/
theorem periodNodeOk_block116 (a : ℕ) (h₁ : 3712 ≤ a) (h₂ : a < 3744) :
    periodNodeOk periodBounds116 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3712, periodNodeOk_node3713, periodNodeOk_node3714, periodNodeOk_node3715,
    periodNodeOk_node3716, periodNodeOk_node3717, periodNodeOk_node3718, periodNodeOk_node3719,
    periodNodeOk_node3720, periodNodeOk_node3721, periodNodeOk_node3722, periodNodeOk_node3723,
    periodNodeOk_node3724, periodNodeOk_node3725, periodNodeOk_node3726, periodNodeOk_node3727,
    periodNodeOk_node3728, periodNodeOk_node3729, periodNodeOk_node3730, periodNodeOk_node3731,
    periodNodeOk_node3732, periodNodeOk_node3733, periodNodeOk_node3734, periodNodeOk_node3735,
    periodNodeOk_node3736, periodNodeOk_node3737, periodNodeOk_node3738, periodNodeOk_node3739,
    periodNodeOk_node3740, periodNodeOk_node3741, periodNodeOk_node3742, periodNodeOk_node3743]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
