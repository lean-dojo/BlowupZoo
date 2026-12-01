/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes229
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7712 to 7743 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7712 ≤ a ≤ 7743`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `229` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds241`: the stored words of the 32 nodes.
* `periodNodeOk_node7712` to `periodNodeOk_node7743`: one node each.
* `periodNodeOk_block241`: the 32 nodes together.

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

/-- The stored words of the nodes `7712` to `7743`: four words of 64 bits a node, a node a line. -/
def periodBounds241 : List ℕ := [
  0x000b7f938b3c4120, 0x000b7f938b48d4b8, 0x0000000f13c18c84, 0x000000005a6e5d80,
  0x000b8a8766c48287, 0x000b8a8766d1161f, 0x0000000f01b6ccaa, 0x000000005ad54dfa,
  0x000b959a31b14e87, 0x000b959a31bde21f, 0x0000000eef8afe7a, 0x000000005b390ac8,
  0x000ba0ce720e1958, 0x000ba0ce721aacf0, 0x0000000edd3dfc00, 0x000000005b99a9ba,
  0x000bac273e1a6b41, 0x000bac273e26fed9, 0x0000000ecacf611f, 0x000000005bf7393b,
  0x000bb7a93a1e942b, 0x000bb7a93a2b27c3, 0x0000000eb83e949f, 0x000000005c51bc7d,
  0x000bc35b459cbb56, 0x000bc35b45a94eee, 0x0000000ea58ade88, 0x000000005ca92a29,
  0x000bcf46af3ae0f3, 0x000bcf46af47748b, 0x0000000e92b386f9, 0x000000005cfd6dd9,
  0x000bdb76e2013bbc, 0x000bdb76e20dcf55, 0x0000000e7fb7f6f2, 0x000000005d4e6c14,
  0x000be7f89d026c96, 0x000be7f89d0f002e, 0x0000000e6c97d42f, 0x000000005d9c07f4,
  0x000bf4d8e0f54b94, 0x000bf4d8e101df2c, 0x0000000e59531239, 0x000000005de62938,
  0x000c0223cfa65b9c, 0x000c0223cfb2ef34, 0x0000000e45e9f519, 0x000000005e2cc17d,
  0x000c0fe3bc1418a2, 0x000c0fe3bc20ac3a, 0x0000000e325d0520, 0x000000005e6fcf64,
  0x000c1e209f5400af, 0x000c1e209f609447, 0x0000000e1eacf63e, 0x000000005eaf5eee,
  0x000c2ce0109e60d7, 0x000c2ce010aaf46f, 0x0000000e0ada880c, 0x000000005eeb86fb,
  0x000c3c25c2a6c264, 0x000c3c25c2b355fc, 0x0000000df6e6653c, 0x000000005f24646e,
  0x000c4bf46b69cec1, 0x000c4bf46b766259, 0x0000000de2d1091f, 0x000000005f5a1409,
  0x000c5c4ee3d8bdda, 0x000c5c4ee3e55172, 0x0000000dce9ab0dc, 0x000000005f8cac57,
  0x000c6d393f99b535, 0x000c6d393fa648cd, 0x0000000dba435b47, 0x000000005fbc3900,
  0x000c7eb99de430fb, 0x000c7eb99df0c493, 0x0000000da5cad763, 0x000000005fe8b87e,
  0x000c90d883b5ba28, 0x000c90d883c24dc1, 0x0000000d9130de5d, 0x0000000060121cbf,
  0x000ca3a0aa093abf, 0x000ca3a0aa15ce57, 0x0000000d7c753395, 0x0000000060384e92,
  0x000cb71e4a38b6ea, 0x000cb71e4a454a82, 0x0000000d6797c3e5, 0x00000000605b3329,
  0x000ccb5e0fbffcb2, 0x000ccb5e0fcc904a, 0x0000000d5298bda4, 0x00000000607ab285,
  0x000ce06bea831562, 0x000ce06bea8fa8fa, 0x0000000d3d789c41, 0x000000006096bd5d,
  0x000cf6520354d0bb, 0x000cf65203616453, 0x0000000d2838250a, 0x0000000060af5142,
  0x000d0d180cd14299, 0x000d0d180cddd631, 0x0000000d12d855af, 0x0000000060c479f7,
  0x000d24c316c40e3e, 0x000d24c316d0a1d6, 0x0000000cfd5a481a, 0x0000000060d64fbe,
  0x000d3d55ee7fd8c6, 0x000d3d55ee8c6c5e, 0x0000000ce7bf117c, 0x0000000060e4f2eb,
  0x000d56d1f84e8932, 0x000d56d1f85b1cca, 0x0000000cd207a369, 0x0000000060f085b0,
  0x000d7138538b66e3, 0x000d71385397fa7b, 0x0000000cbc34b584, 0x0000000060f92588,
  0x000d8c8b09c3c834, 0x000d8c8b09d05bcc, 0x0000000ca646bc64, 0x0000000060fee5b2]

/-- The node `a = 7712` passes its test. -/
theorem periodNodeOk_node7712 : periodNodeOk periodBounds241 7712 = true := by
  cega

/-- The node `a = 7713` passes its test. -/
theorem periodNodeOk_node7713 : periodNodeOk periodBounds241 7713 = true := by
  cega

/-- The node `a = 7714` passes its test. -/
theorem periodNodeOk_node7714 : periodNodeOk periodBounds241 7714 = true := by
  cega

/-- The node `a = 7715` passes its test. -/
theorem periodNodeOk_node7715 : periodNodeOk periodBounds241 7715 = true := by
  cega

/-- The node `a = 7716` passes its test. -/
theorem periodNodeOk_node7716 : periodNodeOk periodBounds241 7716 = true := by
  cega

/-- The node `a = 7717` passes its test. -/
theorem periodNodeOk_node7717 : periodNodeOk periodBounds241 7717 = true := by
  cega

/-- The node `a = 7718` passes its test. -/
theorem periodNodeOk_node7718 : periodNodeOk periodBounds241 7718 = true := by
  cega

/-- The node `a = 7719` passes its test. -/
theorem periodNodeOk_node7719 : periodNodeOk periodBounds241 7719 = true := by
  cega

/-- The node `a = 7720` passes its test. -/
theorem periodNodeOk_node7720 : periodNodeOk periodBounds241 7720 = true := by
  cega

/-- The node `a = 7721` passes its test. -/
theorem periodNodeOk_node7721 : periodNodeOk periodBounds241 7721 = true := by
  cega

/-- The node `a = 7722` passes its test. -/
theorem periodNodeOk_node7722 : periodNodeOk periodBounds241 7722 = true := by
  cega

/-- The node `a = 7723` passes its test. -/
theorem periodNodeOk_node7723 : periodNodeOk periodBounds241 7723 = true := by
  cega

/-- The node `a = 7724` passes its test. -/
theorem periodNodeOk_node7724 : periodNodeOk periodBounds241 7724 = true := by
  cega

/-- The node `a = 7725` passes its test. -/
theorem periodNodeOk_node7725 : periodNodeOk periodBounds241 7725 = true := by
  cega

/-- The node `a = 7726` passes its test. -/
theorem periodNodeOk_node7726 : periodNodeOk periodBounds241 7726 = true := by
  cega

/-- The node `a = 7727` passes its test. -/
theorem periodNodeOk_node7727 : periodNodeOk periodBounds241 7727 = true := by
  cega

/-- The node `a = 7728` passes its test. -/
theorem periodNodeOk_node7728 : periodNodeOk periodBounds241 7728 = true := by
  cega

/-- The node `a = 7729` passes its test. -/
theorem periodNodeOk_node7729 : periodNodeOk periodBounds241 7729 = true := by
  cega

/-- The node `a = 7730` passes its test. -/
theorem periodNodeOk_node7730 : periodNodeOk periodBounds241 7730 = true := by
  cega

/-- The node `a = 7731` passes its test. -/
theorem periodNodeOk_node7731 : periodNodeOk periodBounds241 7731 = true := by
  cega

/-- The node `a = 7732` passes its test. -/
theorem periodNodeOk_node7732 : periodNodeOk periodBounds241 7732 = true := by
  cega

/-- The node `a = 7733` passes its test. -/
theorem periodNodeOk_node7733 : periodNodeOk periodBounds241 7733 = true := by
  cega

/-- The node `a = 7734` passes its test. -/
theorem periodNodeOk_node7734 : periodNodeOk periodBounds241 7734 = true := by
  cega

/-- The node `a = 7735` passes its test. -/
theorem periodNodeOk_node7735 : periodNodeOk periodBounds241 7735 = true := by
  cega

/-- The node `a = 7736` passes its test. -/
theorem periodNodeOk_node7736 : periodNodeOk periodBounds241 7736 = true := by
  cega

/-- The node `a = 7737` passes its test. -/
theorem periodNodeOk_node7737 : periodNodeOk periodBounds241 7737 = true := by
  cega

/-- The node `a = 7738` passes its test. -/
theorem periodNodeOk_node7738 : periodNodeOk periodBounds241 7738 = true := by
  cega

/-- The node `a = 7739` passes its test. -/
theorem periodNodeOk_node7739 : periodNodeOk periodBounds241 7739 = true := by
  cega

/-- The node `a = 7740` passes its test. -/
theorem periodNodeOk_node7740 : periodNodeOk periodBounds241 7740 = true := by
  cega

/-- The node `a = 7741` passes its test. -/
theorem periodNodeOk_node7741 : periodNodeOk periodBounds241 7741 = true := by
  cega

/-- The node `a = 7742` passes its test. -/
theorem periodNodeOk_node7742 : periodNodeOk periodBounds241 7742 = true := by
  cega

/-- The node `a = 7743` passes its test. -/
theorem periodNodeOk_node7743 : periodNodeOk periodBounds241 7743 = true := by
  cega

/-- The nodes `7712 ≤ a ≤ 7743` pass their tests. -/
theorem periodNodeOk_block241 (a : ℕ) (h₁ : 7712 ≤ a) (h₂ : a < 7744) :
    periodNodeOk periodBounds241 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7712, periodNodeOk_node7713, periodNodeOk_node7714, periodNodeOk_node7715,
    periodNodeOk_node7716, periodNodeOk_node7717, periodNodeOk_node7718, periodNodeOk_node7719,
    periodNodeOk_node7720, periodNodeOk_node7721, periodNodeOk_node7722, periodNodeOk_node7723,
    periodNodeOk_node7724, periodNodeOk_node7725, periodNodeOk_node7726, periodNodeOk_node7727,
    periodNodeOk_node7728, periodNodeOk_node7729, periodNodeOk_node7730, periodNodeOk_node7731,
    periodNodeOk_node7732, periodNodeOk_node7733, periodNodeOk_node7734, periodNodeOk_node7735,
    periodNodeOk_node7736, periodNodeOk_node7737, periodNodeOk_node7738, periodNodeOk_node7739,
    periodNodeOk_node7740, periodNodeOk_node7741, periodNodeOk_node7742, periodNodeOk_node7743]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
