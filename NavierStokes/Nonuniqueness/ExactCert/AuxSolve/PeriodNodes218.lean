/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes206
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6976 to 7007 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6976 ≤ a ≤ 7007`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `206` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds218`: the stored words of the 32 nodes.
* `periodNodeOk_node6976` to `periodNodeOk_node7007`: one node each.
* `periodNodeOk_block218`: the 32 nodes together.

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

/-- The stored words of the nodes `6976` to `7007`: four words of 64 bits a node, a node a line. -/
def periodBounds218 : List ℕ := [
  0x000429d7f582084d, 0x000429d7f58e9be5, 0x000017fd29301de6, 0x00000000657a4d33,
  0x000439f297482544, 0x000439f29754b8dc, 0x000019323804d039, 0x000000006bce2964,
  0x00044a5fd11b6e6f, 0x00044a5fd1280207, 0x00001a79cef23888, 0x0000000072636af8,
  0x00045b230220ae57, 0x00045b23022d41ef, 0x00001bd53fb87c11, 0x00000000792ffc13,
  0x00046c3f79b61196, 0x00046c3f79c2a52e, 0x00001d45f835757a, 0x0000000080258d42,
  0x00047db86c64eec2, 0x00047db86c71825a, 0x00001ecd8518d8e4, 0x000000008730b9af,
  0x00048f90fa81ca87, 0x00048f90fa8e5e1f, 0x0000206d94e76d5e, 0x000000008e382140,
  0x0004a1cc484a1cfb, 0x0004a1cc4856b093, 0x00002227fb58adfb, 0x00000000951b8b15,
  0x0004b46da38a20d5, 0x0004b46da396b46d, 0x000023feb51c0c34, 0x000000009bb32f76,
  0x0004c778afe58e00, 0x0004c778aff22198, 0x000025f3ec155cc4, 0x00000000a1cf5ae3,
  0x0004daf1916d693d, 0x0004daf19179fcd5, 0x00002809fc22d02c, 0x00000000a738b5e1,
  0x0004eedd0d9338ef, 0x0004eedd0d9fcc87, 0x00002a4378825cd9, 0x00000000abb1a18a,
  0x000503409cb82fa7, 0x000503409cc4c33f, 0x00002ca331f0dd5d, 0x00000000aef94af8,
  0x000518226a173a2a, 0x000518226a23cdc2, 0x00002f2c3da287da, 0x00000000b0d15b87,
  0x00052d8943d61eeb, 0x00052d8943e2b283, 0x000031e1fd3b0114, 0x00000000b10787bc,
  0x0005437c80bbb7b5, 0x0005437c80c84b4d, 0x000034c827f35dfc, 0x00000000af84b8aa,
  0x00055a03e38a17fc, 0x00055a03e396ab94, 0x000037e2d5262aea, 0x00000000ac642cd9,
  0x0005712784b9837b, 0x0005712784c61713, 0x00003b3688855263, 0x00000000a815c00b,
  0x000588efca1f652e, 0x000588efca2bf8c7, 0x00003ec8404bd4ee, 0x00000000a38f9872,
  0x0005a165712b5edd, 0x0005a1657137f275, 0x0000429d85ce14d6, 0x00000000a094d229,
  0x0005ba91ac7282e2, 0x0005ba91ac7f167a, 0x000046bc80df7459, 0x00000000a21875b3,
  0x0005d47e5117eed2, 0x0005d47e5124826a, 0x00004b2c0e9ba5d1, 0x00000000acc6252c,
  0x0005ef360d2a125d, 0x0005ef360d36a5f5, 0x00004ff3dc3dd3e0, 0x00000000c7bc864f,
  0x00060ac49e09848c, 0x00060ac49e161824, 0x0000551c86d02f3e, 0x00000000fd8896e4,
  0x00062736fdd7aabc, 0x00062736fde43e54, 0x00005aafc0a3e44c, 0x000000015d74dcc0,
  0x0006449b80cc2dc6, 0x0006449b80d8c15e, 0x000060b87dac4402, 0x00000001fd43cde9,
  0x00066301dec2f9ae, 0x00066301decf8d46, 0x0000674328081748, 0x00000002fb71e644,
  0x0006827b2996e97c, 0x0006827b29a37d14, 0x00006e5dde39578c, 0x000000048221a271,
  0x0006a319b4fb076d, 0x0006a319b5079b05, 0x00007618bcc52254, 0x00000006cad9f12d,
  0x0006c4f0f78fbf1a, 0x0006c4f0f79c52b2, 0x00007e8635324e96, 0x0000000a23467910,
  0x0006e8156e3ab5bc, 0x0006e8156e474954, 0x000087bb749a685f, 0x0000000ef33012bf,
  0x00070c9c8a053373, 0x00070c9c8a11c70b, 0x000091d0dc3bd822, 0x00000015c3eab348]

/-- The node `a = 6976` passes its test. -/
theorem periodNodeOk_node6976 : periodNodeOk periodBounds218 6976 = true := by
  cega

/-- The node `a = 6977` passes its test. -/
theorem periodNodeOk_node6977 : periodNodeOk periodBounds218 6977 = true := by
  cega

/-- The node `a = 6978` passes its test. -/
theorem periodNodeOk_node6978 : periodNodeOk periodBounds218 6978 = true := by
  cega

/-- The node `a = 6979` passes its test. -/
theorem periodNodeOk_node6979 : periodNodeOk periodBounds218 6979 = true := by
  cega

/-- The node `a = 6980` passes its test. -/
theorem periodNodeOk_node6980 : periodNodeOk periodBounds218 6980 = true := by
  cega

/-- The node `a = 6981` passes its test. -/
theorem periodNodeOk_node6981 : periodNodeOk periodBounds218 6981 = true := by
  cega

/-- The node `a = 6982` passes its test. -/
theorem periodNodeOk_node6982 : periodNodeOk periodBounds218 6982 = true := by
  cega

/-- The node `a = 6983` passes its test. -/
theorem periodNodeOk_node6983 : periodNodeOk periodBounds218 6983 = true := by
  cega

/-- The node `a = 6984` passes its test. -/
theorem periodNodeOk_node6984 : periodNodeOk periodBounds218 6984 = true := by
  cega

/-- The node `a = 6985` passes its test. -/
theorem periodNodeOk_node6985 : periodNodeOk periodBounds218 6985 = true := by
  cega

/-- The node `a = 6986` passes its test. -/
theorem periodNodeOk_node6986 : periodNodeOk periodBounds218 6986 = true := by
  cega

/-- The node `a = 6987` passes its test. -/
theorem periodNodeOk_node6987 : periodNodeOk periodBounds218 6987 = true := by
  cega

/-- The node `a = 6988` passes its test. -/
theorem periodNodeOk_node6988 : periodNodeOk periodBounds218 6988 = true := by
  cega

/-- The node `a = 6989` passes its test. -/
theorem periodNodeOk_node6989 : periodNodeOk periodBounds218 6989 = true := by
  cega

/-- The node `a = 6990` passes its test. -/
theorem periodNodeOk_node6990 : periodNodeOk periodBounds218 6990 = true := by
  cega

/-- The node `a = 6991` passes its test. -/
theorem periodNodeOk_node6991 : periodNodeOk periodBounds218 6991 = true := by
  cega

/-- The node `a = 6992` passes its test. -/
theorem periodNodeOk_node6992 : periodNodeOk periodBounds218 6992 = true := by
  cega

/-- The node `a = 6993` passes its test. -/
theorem periodNodeOk_node6993 : periodNodeOk periodBounds218 6993 = true := by
  cega

/-- The node `a = 6994` passes its test. -/
theorem periodNodeOk_node6994 : periodNodeOk periodBounds218 6994 = true := by
  cega

/-- The node `a = 6995` passes its test. -/
theorem periodNodeOk_node6995 : periodNodeOk periodBounds218 6995 = true := by
  cega

/-- The node `a = 6996` passes its test. -/
theorem periodNodeOk_node6996 : periodNodeOk periodBounds218 6996 = true := by
  cega

/-- The node `a = 6997` passes its test. -/
theorem periodNodeOk_node6997 : periodNodeOk periodBounds218 6997 = true := by
  cega

/-- The node `a = 6998` passes its test. -/
theorem periodNodeOk_node6998 : periodNodeOk periodBounds218 6998 = true := by
  cega

/-- The node `a = 6999` passes its test. -/
theorem periodNodeOk_node6999 : periodNodeOk periodBounds218 6999 = true := by
  cega

/-- The node `a = 7000` passes its test. -/
theorem periodNodeOk_node7000 : periodNodeOk periodBounds218 7000 = true := by
  cega

/-- The node `a = 7001` passes its test. -/
theorem periodNodeOk_node7001 : periodNodeOk periodBounds218 7001 = true := by
  cega

/-- The node `a = 7002` passes its test. -/
theorem periodNodeOk_node7002 : periodNodeOk periodBounds218 7002 = true := by
  cega

/-- The node `a = 7003` passes its test. -/
theorem periodNodeOk_node7003 : periodNodeOk periodBounds218 7003 = true := by
  cega

/-- The node `a = 7004` passes its test. -/
theorem periodNodeOk_node7004 : periodNodeOk periodBounds218 7004 = true := by
  cega

/-- The node `a = 7005` passes its test. -/
theorem periodNodeOk_node7005 : periodNodeOk periodBounds218 7005 = true := by
  cega

/-- The node `a = 7006` passes its test. -/
theorem periodNodeOk_node7006 : periodNodeOk periodBounds218 7006 = true := by
  cega

/-- The node `a = 7007` passes its test. -/
theorem periodNodeOk_node7007 : periodNodeOk periodBounds218 7007 = true := by
  cega

/-- The nodes `6976 ≤ a ≤ 7007` pass their tests. -/
theorem periodNodeOk_block218 (a : ℕ) (h₁ : 6976 ≤ a) (h₂ : a < 7008) :
    periodNodeOk periodBounds218 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6976, periodNodeOk_node6977, periodNodeOk_node6978, periodNodeOk_node6979,
    periodNodeOk_node6980, periodNodeOk_node6981, periodNodeOk_node6982, periodNodeOk_node6983,
    periodNodeOk_node6984, periodNodeOk_node6985, periodNodeOk_node6986, periodNodeOk_node6987,
    periodNodeOk_node6988, periodNodeOk_node6989, periodNodeOk_node6990, periodNodeOk_node6991,
    periodNodeOk_node6992, periodNodeOk_node6993, periodNodeOk_node6994, periodNodeOk_node6995,
    periodNodeOk_node6996, periodNodeOk_node6997, periodNodeOk_node6998, periodNodeOk_node6999,
    periodNodeOk_node7000, periodNodeOk_node7001, periodNodeOk_node7002, periodNodeOk_node7003,
    periodNodeOk_node7004, periodNodeOk_node7005, periodNodeOk_node7006, periodNodeOk_node7007]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
