/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes234
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7872 to 7903 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7872 ≤ a ≤ 7903`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `234` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds246`: the stored words of the 32 nodes.
* `periodNodeOk_node7872` to `periodNodeOk_node7903`: one node each.
* `periodNodeOk_block246`: the 32 nodes together.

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

/-- The stored words of the nodes `7872` to `7903`: four words of 64 bits a node, a node a line. -/
def periodBounds246 : List ℕ := [
  0x0039e9f767eabc8c, 0x0039e9f767f75024, 0x00000002319179c0, 0x00000000276d026d,
  0x003a75017af8ba7c, 0x003a75017b054e14, 0x0000000224f5f201, 0x0000000026dacb94,
  0x003b028e6adccb24, 0x003b028e6ae95ebc, 0x00000002188919f5, 0x00000000264970bb,
  0x003b92b9d62cf33f, 0x003b92b9d63986d7, 0x000000020c4ba62a, 0x0000000025b92ad3,
  0x003c259f3ecb72d9, 0x003c259f3ed80671, 0x00000002003df22d, 0x00000000252a1fc2,
  0x003cbb5915ebf767, 0x003cbb5915f88aff, 0x00000001f45fe71a, 0x00000000249c5aef,
  0x003d53ffed53e7fb, 0x003d53ffed607b93, 0x00000001e8b0fa47, 0x00000000240fcb76,
  0x003defaa0acd14ce, 0x003defaa0ad9a866, 0x00000001dd304480, 0x0000000023844875,
  0x003e8e6b88ebbab9, 0x003e8e6b88f84e51, 0x00000001d1dcace4, 0x0000000022f99a9e,
  0x003f30570f8bc620, 0x003f30570f9859b8, 0x00000001c6b51e4a, 0x00000000226f891a,
  0x003fd57f05162a27, 0x003fd57f0522bdbf, 0x00000001bbb8bb9c, 0x0000000021e5e706,
  0x00407df6f2e05c15, 0x00407df6f2ecefad, 0x00000001b0e707d0, 0x00000000215c9e80,
  0x004129d4bfa7f075, 0x004129d4bfb4840d, 0x00000001a63ff881, 0x0000000020d3b6c9,
  0x0041d93164b611f3, 0x0041d93164c2a58b, 0x000000019bc3ef00, 0x00000000204b53ee,
  0x00428c28de35ec99, 0x00428c28de428031, 0x000000019173992d, 0x000000001fc3b00b,
  0x004342d94683ef6b, 0x004342d946908303, 0x00000001874fc0d4, 0x000000001f3d0f8d,
  0x0043fd61418bc061, 0x0043fd61419853f9, 0x000000017d591422, 0x000000001eb7b316,
  0x0044bbde0aa7c62a, 0x0044bbde0ab459c2, 0x00000001738ff36b, 0x000000001e33ca1f,
  0x00457e699241542d, 0x00457e69924de7c5, 0x0000000169f44f25, 0x000000001db16930,
  0x004645191b365620, 0x004645191b42e9b8, 0x0000000160859d8c, 0x000000001d3085d6,
  0x00470ffcb1ff12e3, 0x00470ffcb20ba67b, 0x000000015742ea4e, 0x000000001cb0f93d,
  0x0047df1fabae7fcd, 0x0047df1fabbb1365, 0x000000014e2afcf4, 0x000000001c3288fa,
  0x0048b28a20022451, 0x0048b28a200eb7e9, 0x00000001453c8de1, 0x000000001bb4f441,
  0x00498a43131be8de, 0x00498a4313287c76, 0x000000013c767e87, 0x000000001b3802c9,
  0x004a6652d060081c, 0x004a6652d06c9bb4, 0x0000000133d8088f, 0x000000001abb9219,
  0x004b46c4dfe754b3, 0x004b46c4dff3e84b, 0x000000012b60d991, 0x000000001a3f9e33,
  0x004c2ba90d538a36, 0x004c2ba90d601dce, 0x0000000123111517, 0x0000000019c44392,
  0x004d15132973a73c, 0x004d151329803ad4, 0x000000011ae93c4d, 0x000000001949b9e0,
  0x004e03197c104a75, 0x004e03197c1cde0d, 0x0000000112ea0098, 0x0000000018d04896,
  0x004ef5d22c553f4a, 0x004ef5d22c61d2e2, 0x000000010b140b0b, 0x00000000185837fa,
  0x004fed502777b0bb, 0x004fed5027844453, 0x000000010367c50d, 0x0000000017e1c1db,
  0x0050e9a02eedb83b, 0x0050e9a02efa4bd3, 0x00000000fbe52e5b, 0x00000000176d054e]

/-- The node `a = 7872` passes its test. -/
theorem periodNodeOk_node7872 : periodNodeOk periodBounds246 7872 = true := by
  cega

/-- The node `a = 7873` passes its test. -/
theorem periodNodeOk_node7873 : periodNodeOk periodBounds246 7873 = true := by
  cega

/-- The node `a = 7874` passes its test. -/
theorem periodNodeOk_node7874 : periodNodeOk periodBounds246 7874 = true := by
  cega

/-- The node `a = 7875` passes its test. -/
theorem periodNodeOk_node7875 : periodNodeOk periodBounds246 7875 = true := by
  cega

/-- The node `a = 7876` passes its test. -/
theorem periodNodeOk_node7876 : periodNodeOk periodBounds246 7876 = true := by
  cega

/-- The node `a = 7877` passes its test. -/
theorem periodNodeOk_node7877 : periodNodeOk periodBounds246 7877 = true := by
  cega

/-- The node `a = 7878` passes its test. -/
theorem periodNodeOk_node7878 : periodNodeOk periodBounds246 7878 = true := by
  cega

/-- The node `a = 7879` passes its test. -/
theorem periodNodeOk_node7879 : periodNodeOk periodBounds246 7879 = true := by
  cega

/-- The node `a = 7880` passes its test. -/
theorem periodNodeOk_node7880 : periodNodeOk periodBounds246 7880 = true := by
  cega

/-- The node `a = 7881` passes its test. -/
theorem periodNodeOk_node7881 : periodNodeOk periodBounds246 7881 = true := by
  cega

/-- The node `a = 7882` passes its test. -/
theorem periodNodeOk_node7882 : periodNodeOk periodBounds246 7882 = true := by
  cega

/-- The node `a = 7883` passes its test. -/
theorem periodNodeOk_node7883 : periodNodeOk periodBounds246 7883 = true := by
  cega

/-- The node `a = 7884` passes its test. -/
theorem periodNodeOk_node7884 : periodNodeOk periodBounds246 7884 = true := by
  cega

/-- The node `a = 7885` passes its test. -/
theorem periodNodeOk_node7885 : periodNodeOk periodBounds246 7885 = true := by
  cega

/-- The node `a = 7886` passes its test. -/
theorem periodNodeOk_node7886 : periodNodeOk periodBounds246 7886 = true := by
  cega

/-- The node `a = 7887` passes its test. -/
theorem periodNodeOk_node7887 : periodNodeOk periodBounds246 7887 = true := by
  cega

/-- The node `a = 7888` passes its test. -/
theorem periodNodeOk_node7888 : periodNodeOk periodBounds246 7888 = true := by
  cega

/-- The node `a = 7889` passes its test. -/
theorem periodNodeOk_node7889 : periodNodeOk periodBounds246 7889 = true := by
  cega

/-- The node `a = 7890` passes its test. -/
theorem periodNodeOk_node7890 : periodNodeOk periodBounds246 7890 = true := by
  cega

/-- The node `a = 7891` passes its test. -/
theorem periodNodeOk_node7891 : periodNodeOk periodBounds246 7891 = true := by
  cega

/-- The node `a = 7892` passes its test. -/
theorem periodNodeOk_node7892 : periodNodeOk periodBounds246 7892 = true := by
  cega

/-- The node `a = 7893` passes its test. -/
theorem periodNodeOk_node7893 : periodNodeOk periodBounds246 7893 = true := by
  cega

/-- The node `a = 7894` passes its test. -/
theorem periodNodeOk_node7894 : periodNodeOk periodBounds246 7894 = true := by
  cega

/-- The node `a = 7895` passes its test. -/
theorem periodNodeOk_node7895 : periodNodeOk periodBounds246 7895 = true := by
  cega

/-- The node `a = 7896` passes its test. -/
theorem periodNodeOk_node7896 : periodNodeOk periodBounds246 7896 = true := by
  cega

/-- The node `a = 7897` passes its test. -/
theorem periodNodeOk_node7897 : periodNodeOk periodBounds246 7897 = true := by
  cega

/-- The node `a = 7898` passes its test. -/
theorem periodNodeOk_node7898 : periodNodeOk periodBounds246 7898 = true := by
  cega

/-- The node `a = 7899` passes its test. -/
theorem periodNodeOk_node7899 : periodNodeOk periodBounds246 7899 = true := by
  cega

/-- The node `a = 7900` passes its test. -/
theorem periodNodeOk_node7900 : periodNodeOk periodBounds246 7900 = true := by
  cega

/-- The node `a = 7901` passes its test. -/
theorem periodNodeOk_node7901 : periodNodeOk periodBounds246 7901 = true := by
  cega

/-- The node `a = 7902` passes its test. -/
theorem periodNodeOk_node7902 : periodNodeOk periodBounds246 7902 = true := by
  cega

/-- The node `a = 7903` passes its test. -/
theorem periodNodeOk_node7903 : periodNodeOk periodBounds246 7903 = true := by
  cega

/-- The nodes `7872 ≤ a ≤ 7903` pass their tests. -/
theorem periodNodeOk_block246 (a : ℕ) (h₁ : 7872 ≤ a) (h₂ : a < 7904) :
    periodNodeOk periodBounds246 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7872, periodNodeOk_node7873, periodNodeOk_node7874, periodNodeOk_node7875,
    periodNodeOk_node7876, periodNodeOk_node7877, periodNodeOk_node7878, periodNodeOk_node7879,
    periodNodeOk_node7880, periodNodeOk_node7881, periodNodeOk_node7882, periodNodeOk_node7883,
    periodNodeOk_node7884, periodNodeOk_node7885, periodNodeOk_node7886, periodNodeOk_node7887,
    periodNodeOk_node7888, periodNodeOk_node7889, periodNodeOk_node7890, periodNodeOk_node7891,
    periodNodeOk_node7892, periodNodeOk_node7893, periodNodeOk_node7894, periodNodeOk_node7895,
    periodNodeOk_node7896, periodNodeOk_node7897, periodNodeOk_node7898, periodNodeOk_node7899,
    periodNodeOk_node7900, periodNodeOk_node7901, periodNodeOk_node7902, periodNodeOk_node7903]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
