/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes5
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 544 to 575 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `544 ≤ a ≤ 575`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `5` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds17`: the stored words of the 32 nodes.
* `periodNodeOk_node544` to `periodNodeOk_node575`: one node each.
* `periodNodeOk_block17`: the 32 nodes together.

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

/-- The stored words of the nodes `544` to `575`: four words of 64 bits a node, a node a line. -/
def periodBounds17 : List ℕ := [
  0x0002d5565f6db4ab, 0x0002d5565f7a4843, 0x0000014a1d61ddde, 0x00000007ef5d7146,
  0x0002cdd928716cfe, 0x0002cdd9287e0096, 0x0000014fe4fc7295, 0x0000000827cf4bf3,
  0x0002c6995fd840bb, 0x0002c6995fe4d453, 0x00000155c9c96562, 0x0000000861a9c29d,
  0x0002bf985be03898, 0x0002bf985beccc30, 0x0000015bcc63956b, 0x000000089cf55f2d,
  0x0002b8d6a68572f9, 0x0002b8d6a6920691, 0x00000161ed6a7e65, 0x00000008d9bae9d5,
  0x0002b253c6c35c7e, 0x0002b253c6cff016, 0x000001682d82e83a, 0x000000091803700f,
  0x0002ac0e3e19312c, 0x0002ac0e3e25c4c4, 0x0000016e8d57368f, 0x0000000957d8494e,
  0x0002a603ba23ec07, 0x0002a603ba307f9f, 0x000001750d974b05, 0x00000009994318b6,
  0x0002a0316f050ab2, 0x0002a0316f119e4a, 0x0000017baef80514, 0x00000009dc4dcbb5,
  0x00029a9486b9bc37, 0x00029a9486c64fcf, 0x0000018272328026, 0x0000000a2102963e,
  0x0002952a8d38098f, 0x0002952a8d449d27, 0x0000018958033f15, 0x0000000a676bedd3,
  0x00028ff1c20a0bf4, 0x00028ff1c2169f8c, 0x0000019061297867, 0x0000000aaf9484e2,
  0x00028ae93e0e5d72, 0x00028ae93e1af10a, 0x000001978e66af9d, 0x0000000af98747f0,
  0x00028610e5bef965, 0x00028610e5cb8cfd, 0x0000019ee07eb70c, 0x0000000b454f5db0,
  0x000281692bbaf6a9, 0x000281692bc78a41, 0x000001a658381ee9, 0x0000000b92f82a7f,
  0x00027cf2b1b7a4f7, 0x00027cf2b1c4388f, 0x000001adf65cfe56, 0x0000000be28d570d,
  0x000278addd1a9982, 0x000278addd272d1a, 0x000001b5bbbbef77, 0x0000000c341ad93d,
  0x0002749a76cc3f26, 0x0002749a76d8d2be, 0x000001bda9290c8c, 0x0000000c87acfdd4,
  0x000270b76af700bf, 0x000270b76b039457, 0x000001c5bf7ebbd4, 0x0000000cdd507149,
  0x00026d02b62e7577, 0x00026d02b63b090f, 0x000001cdff9e22d5, 0x0000000d35124650,
  0x00026979838e41ff, 0x00026979839ad597, 0x000001d66a6f2d4a, 0x0000000d8efff925,
  0x0002661874dfc4d4, 0x0002661874ec586c, 0x000001df00e02bb9, 0x0000000deb276f5c,
  0x000262dc04e816b6, 0x000262dc04f4aa4e, 0x000001e7c3e524c2, 0x0000000e4996f4c3,
  0x00025fc0ee798f73, 0x00025fc0ee86230c, 0x000001f0b4770555, 0x0000000eaa5d36a5,
  0x00025cc481f2d8ad, 0x00025cc481ff6c45, 0x000001f9d392e33a, 0x0000000f0d893f08,
  0x000259e4d6bd8d08, 0x000259e4d6ca20a0, 0x00000203223981ad, 0x0000000f732a71a0,
  0x00025720ce561632, 0x00025720ce62a9ca, 0x0000020ca16f392d, 0x0000000fdb508be6,
  0x00025477e8af3d93, 0x00025477e8bbd12b, 0x00000216523c4e2d, 0x00000010460ba8f6,
  0x000251e9f4091ac5, 0x000251e9f415ae5d, 0x0000022035ada9ed, 0x00000010b36c4933,
  0x00024f76aa3e68cb, 0x00024f76aa4afc63, 0x0000022a4cd5d373, 0x0000001123835cbe,
  0x00024d1d515e0ecb, 0x00024d1d516aa263, 0x0000023498cdf88d, 0x0000001196624f36,
  0x00024adc7462f65b, 0x00024adc746f89f3, 0x0000023f1ab6d369, 0x000000120c1b12f4]

/-- The node `a = 544` passes its test. -/
theorem periodNodeOk_node544 : periodNodeOk periodBounds17 544 = true := by
  cega

/-- The node `a = 545` passes its test. -/
theorem periodNodeOk_node545 : periodNodeOk periodBounds17 545 = true := by
  cega

/-- The node `a = 546` passes its test. -/
theorem periodNodeOk_node546 : periodNodeOk periodBounds17 546 = true := by
  cega

/-- The node `a = 547` passes its test. -/
theorem periodNodeOk_node547 : periodNodeOk periodBounds17 547 = true := by
  cega

/-- The node `a = 548` passes its test. -/
theorem periodNodeOk_node548 : periodNodeOk periodBounds17 548 = true := by
  cega

/-- The node `a = 549` passes its test. -/
theorem periodNodeOk_node549 : periodNodeOk periodBounds17 549 = true := by
  cega

/-- The node `a = 550` passes its test. -/
theorem periodNodeOk_node550 : periodNodeOk periodBounds17 550 = true := by
  cega

/-- The node `a = 551` passes its test. -/
theorem periodNodeOk_node551 : periodNodeOk periodBounds17 551 = true := by
  cega

/-- The node `a = 552` passes its test. -/
theorem periodNodeOk_node552 : periodNodeOk periodBounds17 552 = true := by
  cega

/-- The node `a = 553` passes its test. -/
theorem periodNodeOk_node553 : periodNodeOk periodBounds17 553 = true := by
  cega

/-- The node `a = 554` passes its test. -/
theorem periodNodeOk_node554 : periodNodeOk periodBounds17 554 = true := by
  cega

/-- The node `a = 555` passes its test. -/
theorem periodNodeOk_node555 : periodNodeOk periodBounds17 555 = true := by
  cega

/-- The node `a = 556` passes its test. -/
theorem periodNodeOk_node556 : periodNodeOk periodBounds17 556 = true := by
  cega

/-- The node `a = 557` passes its test. -/
theorem periodNodeOk_node557 : periodNodeOk periodBounds17 557 = true := by
  cega

/-- The node `a = 558` passes its test. -/
theorem periodNodeOk_node558 : periodNodeOk periodBounds17 558 = true := by
  cega

/-- The node `a = 559` passes its test. -/
theorem periodNodeOk_node559 : periodNodeOk periodBounds17 559 = true := by
  cega

/-- The node `a = 560` passes its test. -/
theorem periodNodeOk_node560 : periodNodeOk periodBounds17 560 = true := by
  cega

/-- The node `a = 561` passes its test. -/
theorem periodNodeOk_node561 : periodNodeOk periodBounds17 561 = true := by
  cega

/-- The node `a = 562` passes its test. -/
theorem periodNodeOk_node562 : periodNodeOk periodBounds17 562 = true := by
  cega

/-- The node `a = 563` passes its test. -/
theorem periodNodeOk_node563 : periodNodeOk periodBounds17 563 = true := by
  cega

/-- The node `a = 564` passes its test. -/
theorem periodNodeOk_node564 : periodNodeOk periodBounds17 564 = true := by
  cega

/-- The node `a = 565` passes its test. -/
theorem periodNodeOk_node565 : periodNodeOk periodBounds17 565 = true := by
  cega

/-- The node `a = 566` passes its test. -/
theorem periodNodeOk_node566 : periodNodeOk periodBounds17 566 = true := by
  cega

/-- The node `a = 567` passes its test. -/
theorem periodNodeOk_node567 : periodNodeOk periodBounds17 567 = true := by
  cega

/-- The node `a = 568` passes its test. -/
theorem periodNodeOk_node568 : periodNodeOk periodBounds17 568 = true := by
  cega

/-- The node `a = 569` passes its test. -/
theorem periodNodeOk_node569 : periodNodeOk periodBounds17 569 = true := by
  cega

/-- The node `a = 570` passes its test. -/
theorem periodNodeOk_node570 : periodNodeOk periodBounds17 570 = true := by
  cega

/-- The node `a = 571` passes its test. -/
theorem periodNodeOk_node571 : periodNodeOk periodBounds17 571 = true := by
  cega

/-- The node `a = 572` passes its test. -/
theorem periodNodeOk_node572 : periodNodeOk periodBounds17 572 = true := by
  cega

/-- The node `a = 573` passes its test. -/
theorem periodNodeOk_node573 : periodNodeOk periodBounds17 573 = true := by
  cega

/-- The node `a = 574` passes its test. -/
theorem periodNodeOk_node574 : periodNodeOk periodBounds17 574 = true := by
  cega

/-- The node `a = 575` passes its test. -/
theorem periodNodeOk_node575 : periodNodeOk periodBounds17 575 = true := by
  cega

/-- The nodes `544 ≤ a ≤ 575` pass their tests. -/
theorem periodNodeOk_block17 (a : ℕ) (h₁ : 544 ≤ a) (h₂ : a < 576) :
    periodNodeOk periodBounds17 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node544, periodNodeOk_node545, periodNodeOk_node546, periodNodeOk_node547,
    periodNodeOk_node548, periodNodeOk_node549, periodNodeOk_node550, periodNodeOk_node551,
    periodNodeOk_node552, periodNodeOk_node553, periodNodeOk_node554, periodNodeOk_node555,
    periodNodeOk_node556, periodNodeOk_node557, periodNodeOk_node558, periodNodeOk_node559,
    periodNodeOk_node560, periodNodeOk_node561, periodNodeOk_node562, periodNodeOk_node563,
    periodNodeOk_node564, periodNodeOk_node565, periodNodeOk_node566, periodNodeOk_node567,
    periodNodeOk_node568, periodNodeOk_node569, periodNodeOk_node570, periodNodeOk_node571,
    periodNodeOk_node572, periodNodeOk_node573, periodNodeOk_node574, periodNodeOk_node575]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
