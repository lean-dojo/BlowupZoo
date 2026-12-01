/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes10
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 704 to 735 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `704 ≤ a ≤ 735`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `10` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds22`: the stored words of the 32 nodes.
* `periodNodeOk_node704` to `periodNodeOk_node735`: one node each.
* `periodNodeOk_block22`: the 32 nodes together.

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

/-- The stored words of the nodes `704` to `735`: four words of 64 bits a node, a node a line. -/
def periodBounds22 : List ℕ := [
  0x000010b04eb02f78, 0x000010b04ebcc310, 0x00001d0496c66590, 0x000001f2484076b2,
  0x00000fb870e65754, 0x00000fb870f2eaec, 0x00001da295f2123f, 0x000001ff29d5c58f,
  0x00000ed50fca743c, 0x00000ed50fd707d4, 0x00001e446bca6836, 0x0000020c58fcc7d8,
  0x00000e0603c924b0, 0x00000e0603d5b848, 0x00001eea3a082579, 0x00000219d6e82623,
  0x00000d4b23b7d469, 0x00000d4b23c46801, 0x00001f942426d9f6, 0x00000227a4c4e4f7,
  0x00000ca447b239c7, 0x00000ca447becd5f, 0x000020424f818e98, 0x00000235c3b99f03,
  0x00000c114e57d10e, 0x00000c114e6464a6, 0x000020f4e3712286, 0x0000024434e5a118,
  0x00000b9222f6c0c9, 0x00000b9223035461, 0x000021ac096c7aa4, 0x00000252f95feb2d,
  0x00000b26c324fc72, 0x00000b26c331900a, 0x00002267ed2aa62a, 0x0000026212361e21,
  0x00000acf429394be, 0x00000acf42a02856, 0x00002328bcc71f00, 0x00000271806b60f0,
  0x00000a8bcc726c88, 0x00000a8bcc7f0020, 0x000023eea8e84e0a, 0x0000028144f748a3,
  0x00000a5ca26734ad, 0x00000a5ca273c845, 0x000024b9e4e87a59, 0x0000029160c4cc87,
  0x00000a4219c664b7, 0x00000a4219d2f84f, 0x0000258aa70148b5, 0x000002a1d4b14c55,
  0x00000a3c983cee74, 0x00000a3c9849820c, 0x000026612879efe8, 0x000002b2a18ba902,
  0x00000a4c9143b613, 0x00000a4c915049ab, 0x0000273da5d84699, 0x000002c3c8136bb9,
  0x00000a728573d50a, 0x00000a72858068a2, 0x000028205f14d1fd, 0x000002d548f7f2ce,
  0x00000aaf0431f021, 0x00000aaf043e83b9, 0x0000290997d2004b, 0x000002e724d79a64,
  0x00000b02af5ab6ab, 0x00000b02af674a43, 0x000029f99796bedc, 0x000002f95c3ed773,
  0x00000b6e3fe96fcc, 0x00000b6e3ff60364, 0x00002af0aa0ca05f, 0x0000030befa73ee4,
  0x00000bf28a374cfe, 0x00000bf28a43e096, 0x00002bef1f41cad2, 0x0000031edf767780,
  0x00000c908088a6f6, 0x00000c9080953a8e, 0x00002cf54beee52b, 0x000003322bfd1b20,
  0x00000d493315fc64, 0x00000d4933228ffc, 0x00002e0389c13a28, 0x00000345d57590b7,
  0x00000e1dcd702661, 0x00000e1dcd7cb9f9, 0x00002f1a37a94101, 0x00000359dc02ec33,
  0x00000f0f91d94dbe, 0x00000f0f91e5e156, 0x00003039ba2db88f, 0x0000036e3fafe23e,
  0x0000101fd3c50c25, 0x0000101fd3d19fbd, 0x000031627bc37f47, 0x00000383006ddc40,
  0x0000114ff309deeb, 0x0000114ff3167283, 0x00003294ed2a550c, 0x000003981e1434e7,
  0x000012a1594c9709, 0x000012a159592aa1, 0x000033d185cebac1, 0x000003ad985fa05f,
  0x000014157ac62112, 0x000014157ad2b4aa, 0x00003518c4312f3d, 0x000003c36ef1bddd,
  0x000015addabbc6c3, 0x000015addac85a5b, 0x0000366b2e531800, 0x000003d9a150cbfb,
  0x0000176c12ffe490, 0x0000176c130c7828, 0x000037c95229b36c, 0x000003f02ee7777d,
  0x00001951dcd8e9c5, 0x00001951dce57d5d, 0x00003933c6177f78, 0x000004071704bcce,
  0x00001b61190d7afd, 0x00001b61191a0e95, 0x00003aab296c86ee, 0x0000041e58dbd7f5]

/-- The node `a = 704` passes its test. -/
theorem periodNodeOk_node704 : periodNodeOk periodBounds22 704 = true := by
  cega

/-- The node `a = 705` passes its test. -/
theorem periodNodeOk_node705 : periodNodeOk periodBounds22 705 = true := by
  cega

/-- The node `a = 706` passes its test. -/
theorem periodNodeOk_node706 : periodNodeOk periodBounds22 706 = true := by
  cega

/-- The node `a = 707` passes its test. -/
theorem periodNodeOk_node707 : periodNodeOk periodBounds22 707 = true := by
  cega

/-- The node `a = 708` passes its test. -/
theorem periodNodeOk_node708 : periodNodeOk periodBounds22 708 = true := by
  cega

/-- The node `a = 709` passes its test. -/
theorem periodNodeOk_node709 : periodNodeOk periodBounds22 709 = true := by
  cega

/-- The node `a = 710` passes its test. -/
theorem periodNodeOk_node710 : periodNodeOk periodBounds22 710 = true := by
  cega

/-- The node `a = 711` passes its test. -/
theorem periodNodeOk_node711 : periodNodeOk periodBounds22 711 = true := by
  cega

/-- The node `a = 712` passes its test. -/
theorem periodNodeOk_node712 : periodNodeOk periodBounds22 712 = true := by
  cega

/-- The node `a = 713` passes its test. -/
theorem periodNodeOk_node713 : periodNodeOk periodBounds22 713 = true := by
  cega

/-- The node `a = 714` passes its test. -/
theorem periodNodeOk_node714 : periodNodeOk periodBounds22 714 = true := by
  cega

/-- The node `a = 715` passes its test. -/
theorem periodNodeOk_node715 : periodNodeOk periodBounds22 715 = true := by
  cega

/-- The node `a = 716` passes its test. -/
theorem periodNodeOk_node716 : periodNodeOk periodBounds22 716 = true := by
  cega

/-- The node `a = 717` passes its test. -/
theorem periodNodeOk_node717 : periodNodeOk periodBounds22 717 = true := by
  cega

/-- The node `a = 718` passes its test. -/
theorem periodNodeOk_node718 : periodNodeOk periodBounds22 718 = true := by
  cega

/-- The node `a = 719` passes its test. -/
theorem periodNodeOk_node719 : periodNodeOk periodBounds22 719 = true := by
  cega

/-- The node `a = 720` passes its test. -/
theorem periodNodeOk_node720 : periodNodeOk periodBounds22 720 = true := by
  cega

/-- The node `a = 721` passes its test. -/
theorem periodNodeOk_node721 : periodNodeOk periodBounds22 721 = true := by
  cega

/-- The node `a = 722` passes its test. -/
theorem periodNodeOk_node722 : periodNodeOk periodBounds22 722 = true := by
  cega

/-- The node `a = 723` passes its test. -/
theorem periodNodeOk_node723 : periodNodeOk periodBounds22 723 = true := by
  cega

/-- The node `a = 724` passes its test. -/
theorem periodNodeOk_node724 : periodNodeOk periodBounds22 724 = true := by
  cega

/-- The node `a = 725` passes its test. -/
theorem periodNodeOk_node725 : periodNodeOk periodBounds22 725 = true := by
  cega

/-- The node `a = 726` passes its test. -/
theorem periodNodeOk_node726 : periodNodeOk periodBounds22 726 = true := by
  cega

/-- The node `a = 727` passes its test. -/
theorem periodNodeOk_node727 : periodNodeOk periodBounds22 727 = true := by
  cega

/-- The node `a = 728` passes its test. -/
theorem periodNodeOk_node728 : periodNodeOk periodBounds22 728 = true := by
  cega

/-- The node `a = 729` passes its test. -/
theorem periodNodeOk_node729 : periodNodeOk periodBounds22 729 = true := by
  cega

/-- The node `a = 730` passes its test. -/
theorem periodNodeOk_node730 : periodNodeOk periodBounds22 730 = true := by
  cega

/-- The node `a = 731` passes its test. -/
theorem periodNodeOk_node731 : periodNodeOk periodBounds22 731 = true := by
  cega

/-- The node `a = 732` passes its test. -/
theorem periodNodeOk_node732 : periodNodeOk periodBounds22 732 = true := by
  cega

/-- The node `a = 733` passes its test. -/
theorem periodNodeOk_node733 : periodNodeOk periodBounds22 733 = true := by
  cega

/-- The node `a = 734` passes its test. -/
theorem periodNodeOk_node734 : periodNodeOk periodBounds22 734 = true := by
  cega

/-- The node `a = 735` passes its test. -/
theorem periodNodeOk_node735 : periodNodeOk periodBounds22 735 = true := by
  cega

/-- The nodes `704 ≤ a ≤ 735` pass their tests. -/
theorem periodNodeOk_block22 (a : ℕ) (h₁ : 704 ≤ a) (h₂ : a < 736) :
    periodNodeOk periodBounds22 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node704, periodNodeOk_node705, periodNodeOk_node706, periodNodeOk_node707,
    periodNodeOk_node708, periodNodeOk_node709, periodNodeOk_node710, periodNodeOk_node711,
    periodNodeOk_node712, periodNodeOk_node713, periodNodeOk_node714, periodNodeOk_node715,
    periodNodeOk_node716, periodNodeOk_node717, periodNodeOk_node718, periodNodeOk_node719,
    periodNodeOk_node720, periodNodeOk_node721, periodNodeOk_node722, periodNodeOk_node723,
    periodNodeOk_node724, periodNodeOk_node725, periodNodeOk_node726, periodNodeOk_node727,
    periodNodeOk_node728, periodNodeOk_node729, periodNodeOk_node730, periodNodeOk_node731,
    periodNodeOk_node732, periodNodeOk_node733, periodNodeOk_node734, periodNodeOk_node735]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
