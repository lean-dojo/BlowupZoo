/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes109
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3872 to 3903 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3872 ≤ a ≤ 3903`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `109` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds121`: the stored words of the 32 nodes.
* `periodNodeOk_node3872` to `periodNodeOk_node3903`: one node each.
* `periodNodeOk_block121`: the 32 nodes together.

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

/-- The stored words of the nodes `3872` to `3903`: four words of 64 bits a node, a node a line. -/
def periodBounds121 : List ℕ := [
  0x0029b152d3a16cff, 0x0029b152d3ae0097, 0x0000000150caa1a0, 0x000000001eb7b316,
  0x0029bd3185b8d1a2, 0x0029bd3185c5653a, 0x00000001498ff5ee, 0x000000001e33ca1f,
  0x0029c8db5fb3c3b5, 0x0029c8db5fc0574d, 0x0000000142739acb, 0x000000001db16930,
  0x0029d45a55120c81, 0x0029d45a551ea019, 0x000000013b74f718, 0x000000001d3085d6,
  0x0029dfb63a24a9ab, 0x0029dfb63a313d43, 0x000000013492c989, 0x000000001cb0f93d,
  0x0029eaf5acbe73f5, 0x0029eaf5accb078d, 0x000000012dcb6401, 0x000000001c3288fa,
  0x0029f61fb0aaea88, 0x0029f61fb0b77e20, 0x00000001271cfe47, 0x000000001bb4f441,
  0x002a013dafb7e967, 0x002a013dafc47cff, 0x0000000120860ddf, 0x000000001b3802c9,
  0x002a0c5d6a39349e, 0x002a0c5d6a45c836, 0x000000011a058ff3, 0x000000001abb9219,
  0x002a17925b130f70, 0x002a17925b1fa308, 0x00000001139b3525, 0x000000001a3f9e33,
  0x002a22f628bce0c3, 0x002a22f628c9745b, 0x000000010d4765db, 0x0000000019c44392,
  0x002a2ea7f11064c9, 0x002a2ea7f11cf861, 0x00000001070b1e5b, 0x000000001949b9e0,
  0x002a3aca838e3d67, 0x002a3aca839ad0ff, 0x0000000100e7aad0, 0x0000000018d04896,
  0x002a4781e207ae75, 0x002a4781e214420d, 0x00000000fade526e, 0x00000000185837fa,
  0x002a54f08fc841eb, 0x002a54f08fd4d583, 0x00000000f4f0045b, 0x0000000017e1c1db,
  0x002a63354777c4e8, 0x002a633547845880, 0x00000000ef1d187f, 0x00000000176d054e,
  0x002a72699d403dd5, 0x002a72699d4cd16d, 0x00000000e96531b7, 0x0000000016fa0017,
  0x002a82a1e26c87cf, 0x002a82a1e2791b67, 0x00000000e3c7479e, 0x0000000016888f35,
  0x002a93ee5b9fc96e, 0x002a93ee5bac5d06, 0x00000000de41d57a, 0x0000000016187676,
  0x002aa65d8f6ba4b4, 0x002aa65d8f78384c, 0x00000000d8d323ea, 0x0000000015a96dba,
  0x002ab9ff2ebea6c1, 0x002ab9ff2ecb3a59, 0x00000000d3799d36, 0x00000000153b3111,
  0x002acee6eaf202d7, 0x002acee6eafe966f, 0x00000000ce3419dc, 0x0000000014cd904e,
  0x002ae52e8436785f, 0x002ae52e84430bf7, 0x00000000c90214a9, 0x0000000014607a7a,
  0x002afcf67e438567, 0x002afcf67e5018ff, 0x00000000c3e3bb14, 0x0000000013f4027e,
  0x002b16653455636b, 0x002b16653461f703, 0x00000000bed9d667, 0x0000000013885bd2,
  0x002b31a4678cb589, 0x002b31a467994921, 0x00000000b9e592fe, 0x00000000131dcfcd,
  0x002b4eddc1df48ab, 0x002b4eddc1ebdc44, 0x00000000b5083255, 0x0000000012b4ae0a,
  0x002b6e370a531297, 0x002b6e370a5fa630, 0x00000000b042b920, 0x00000000124d3b45,
  0x002b8fcedc6c1487, 0x002b8fcedc78a81f, 0x00000000ab95ab56, 0x0000000011e7a284,
  0x002bb3ba9916d698, 0x002bb3ba99236a30, 0x00000000a700e4cc, 0x000000001183ebb0,
  0x002bda0603861e88, 0x002bda060392b220, 0x00000000a28396a0, 0x000000001121f99d,
  0x002c02b4a044840c, 0x002c02b4a05117a4, 0x000000009e1c69bb, 0x0000000010c19013]

/-- The node `a = 3872` passes its test. -/
theorem periodNodeOk_node3872 : periodNodeOk periodBounds121 3872 = true := by
  cega

/-- The node `a = 3873` passes its test. -/
theorem periodNodeOk_node3873 : periodNodeOk periodBounds121 3873 = true := by
  cega

/-- The node `a = 3874` passes its test. -/
theorem periodNodeOk_node3874 : periodNodeOk periodBounds121 3874 = true := by
  cega

/-- The node `a = 3875` passes its test. -/
theorem periodNodeOk_node3875 : periodNodeOk periodBounds121 3875 = true := by
  cega

/-- The node `a = 3876` passes its test. -/
theorem periodNodeOk_node3876 : periodNodeOk periodBounds121 3876 = true := by
  cega

/-- The node `a = 3877` passes its test. -/
theorem periodNodeOk_node3877 : periodNodeOk periodBounds121 3877 = true := by
  cega

/-- The node `a = 3878` passes its test. -/
theorem periodNodeOk_node3878 : periodNodeOk periodBounds121 3878 = true := by
  cega

/-- The node `a = 3879` passes its test. -/
theorem periodNodeOk_node3879 : periodNodeOk periodBounds121 3879 = true := by
  cega

/-- The node `a = 3880` passes its test. -/
theorem periodNodeOk_node3880 : periodNodeOk periodBounds121 3880 = true := by
  cega

/-- The node `a = 3881` passes its test. -/
theorem periodNodeOk_node3881 : periodNodeOk periodBounds121 3881 = true := by
  cega

/-- The node `a = 3882` passes its test. -/
theorem periodNodeOk_node3882 : periodNodeOk periodBounds121 3882 = true := by
  cega

/-- The node `a = 3883` passes its test. -/
theorem periodNodeOk_node3883 : periodNodeOk periodBounds121 3883 = true := by
  cega

/-- The node `a = 3884` passes its test. -/
theorem periodNodeOk_node3884 : periodNodeOk periodBounds121 3884 = true := by
  cega

/-- The node `a = 3885` passes its test. -/
theorem periodNodeOk_node3885 : periodNodeOk periodBounds121 3885 = true := by
  cega

/-- The node `a = 3886` passes its test. -/
theorem periodNodeOk_node3886 : periodNodeOk periodBounds121 3886 = true := by
  cega

/-- The node `a = 3887` passes its test. -/
theorem periodNodeOk_node3887 : periodNodeOk periodBounds121 3887 = true := by
  cega

/-- The node `a = 3888` passes its test. -/
theorem periodNodeOk_node3888 : periodNodeOk periodBounds121 3888 = true := by
  cega

/-- The node `a = 3889` passes its test. -/
theorem periodNodeOk_node3889 : periodNodeOk periodBounds121 3889 = true := by
  cega

/-- The node `a = 3890` passes its test. -/
theorem periodNodeOk_node3890 : periodNodeOk periodBounds121 3890 = true := by
  cega

/-- The node `a = 3891` passes its test. -/
theorem periodNodeOk_node3891 : periodNodeOk periodBounds121 3891 = true := by
  cega

/-- The node `a = 3892` passes its test. -/
theorem periodNodeOk_node3892 : periodNodeOk periodBounds121 3892 = true := by
  cega

/-- The node `a = 3893` passes its test. -/
theorem periodNodeOk_node3893 : periodNodeOk periodBounds121 3893 = true := by
  cega

/-- The node `a = 3894` passes its test. -/
theorem periodNodeOk_node3894 : periodNodeOk periodBounds121 3894 = true := by
  cega

/-- The node `a = 3895` passes its test. -/
theorem periodNodeOk_node3895 : periodNodeOk periodBounds121 3895 = true := by
  cega

/-- The node `a = 3896` passes its test. -/
theorem periodNodeOk_node3896 : periodNodeOk periodBounds121 3896 = true := by
  cega

/-- The node `a = 3897` passes its test. -/
theorem periodNodeOk_node3897 : periodNodeOk periodBounds121 3897 = true := by
  cega

/-- The node `a = 3898` passes its test. -/
theorem periodNodeOk_node3898 : periodNodeOk periodBounds121 3898 = true := by
  cega

/-- The node `a = 3899` passes its test. -/
theorem periodNodeOk_node3899 : periodNodeOk periodBounds121 3899 = true := by
  cega

/-- The node `a = 3900` passes its test. -/
theorem periodNodeOk_node3900 : periodNodeOk periodBounds121 3900 = true := by
  cega

/-- The node `a = 3901` passes its test. -/
theorem periodNodeOk_node3901 : periodNodeOk periodBounds121 3901 = true := by
  cega

/-- The node `a = 3902` passes its test. -/
theorem periodNodeOk_node3902 : periodNodeOk periodBounds121 3902 = true := by
  cega

/-- The node `a = 3903` passes its test. -/
theorem periodNodeOk_node3903 : periodNodeOk periodBounds121 3903 = true := by
  cega

/-- The nodes `3872 ≤ a ≤ 3903` pass their tests. -/
theorem periodNodeOk_block121 (a : ℕ) (h₁ : 3872 ≤ a) (h₂ : a < 3904) :
    periodNodeOk periodBounds121 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3872, periodNodeOk_node3873, periodNodeOk_node3874, periodNodeOk_node3875,
    periodNodeOk_node3876, periodNodeOk_node3877, periodNodeOk_node3878, periodNodeOk_node3879,
    periodNodeOk_node3880, periodNodeOk_node3881, periodNodeOk_node3882, periodNodeOk_node3883,
    periodNodeOk_node3884, periodNodeOk_node3885, periodNodeOk_node3886, periodNodeOk_node3887,
    periodNodeOk_node3888, periodNodeOk_node3889, periodNodeOk_node3890, periodNodeOk_node3891,
    periodNodeOk_node3892, periodNodeOk_node3893, periodNodeOk_node3894, periodNodeOk_node3895,
    periodNodeOk_node3896, periodNodeOk_node3897, periodNodeOk_node3898, periodNodeOk_node3899,
    periodNodeOk_node3900, periodNodeOk_node3901, periodNodeOk_node3902, periodNodeOk_node3903]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
