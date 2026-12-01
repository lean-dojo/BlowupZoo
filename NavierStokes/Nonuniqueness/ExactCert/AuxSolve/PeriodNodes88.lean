/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes76
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2816 to 2847 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2816 ≤ a ≤ 2847`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `76` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds88`: the stored words of the 32 nodes.
* `periodNodeOk_node2816` to `periodNodeOk_node2847`: one node each.
* `periodNodeOk_block88`: the 32 nodes together.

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

/-- The stored words of the nodes `2816` to `2847`: four words of 64 bits a node, a node a line. -/
def periodBounds88 : List ℕ := [
  0x0000a0eea387f4f8, 0x0000a0eea3948890, 0x0000002b348fb6c2, 0x00000000005899b7,
  0x0000a31074a960b0, 0x0000a31074b5f448, 0x0000002c5e95b0e3, 0x0000000000599572,
  0x0000a53837d97971, 0x0000a53837e60d0a, 0x0000002d9177c8ab, 0x00000000005a9ab5,
  0x0000a765eea50cf1, 0x0000a765eeb1a089, 0x0000002ecd7fea65, 0x00000000005baa0c,
  0x0000a9997e4ca93a, 0x0000a9997e593cd2, 0x0000003012fa6090, 0x00000000005cc427,
  0x0000abd2b7c9fc79, 0x0000abd2b7d69011, 0x000000316235eaa3, 0x00000000005de9d1,
  0x0000ae1164f127b2, 0x0000ae1164fdbb4a, 0x00000032bb83e2ee, 0x00000000005f1be1,
  0x0000b05557eff575, 0x0000b05557fc890d, 0x000000341f387187, 0x0000000000605b22,
  0x0000b29e79d687e9, 0x0000b29e79e31b81, 0x000000358daac76d, 0x000000000061a84a,
  0x0000b4ecd4f8038e, 0x0000b4ecd5049726, 0x0000003707355b6d, 0x00000000006303ed,
  0x0000b74098cafc82, 0x0000b74098d7901a, 0x000000388c3621fd, 0x0000000000646e78,
  0x0000b99a16549530, 0x0000b99a166128c8, 0x0000003a1d0eba89, 0x000000000065e841,
  0x0000bbf9b5c94211, 0x0000bbf9b5d5d5a9, 0x0000003bba248f2c, 0x0000000000677191,
  0x0000be5fe78e8c44, 0x0000be5fe79b1fdc, 0x0000003d63e0e70d, 0x0000000000690ab9,
  0x0000c0cd13d38655, 0x0000c0cd13e019ed, 0x0000003f1ab0eee0, 0x00000000006ab42c,
  0x0000c3418c4d988a, 0x0000c3418c5a2c22, 0x00000040df05bdb5, 0x00000000006c6e8a,
  0x0000c5bd8338033b, 0x0000c5bd834496d3, 0x00000042b1545d99, 0x00000000006e3ab0,
  0x0000c8410994c6e8, 0x0000c84109a15a80, 0x000000449215df3b, 0x00000000007019b2,
  0x0000cacc151a98ae, 0x0000cacc15272c46, 0x0000004681c77dec, 0x0000000000720cd4,
  0x0000cd5e8c8b7ba3, 0x0000cd5e8c980f3b, 0x0000004880ead63e, 0x0000000000741572,
  0x0000cff857c05ac7, 0x0000cff857ccee5f, 0x0000004a90062dd2, 0x00000000007634ee,
  0x0000d2996fd96d14, 0x0000d2996fe600ac, 0x0000004cafa4c788, 0x0000000000786c92,
  0x0000d541ebed3179, 0x0000d541ebf9c511, 0x0000004ee0573cd2, 0x00000000007abd83,
  0x0000d7f20749b59e, 0x0000d7f207564936, 0x0000005122b3d41d, 0x00000000007d28bb,
  0x0000daaa1fc053f5, 0x0000daaa1fcce78d, 0x000000537756cd31, 0x00000000007faf0c,
  0x0000dd6aac361398, 0x0000dd6aac42a730, 0x00000055dee29efa, 0x0000000000825135,
  0x0000e0342d6e6ada, 0x0000e0342d7afe72, 0x000000585a0025e2, 0x0000000000850ff8,
  0x0000e3071c57942f, 0x0000e3071c6427c7, 0x0000005ae95ec5e0, 0x000000000087ec3e,
  0x0000e5e3d9ba7e82, 0x0000e5e3d9c7121a, 0x0000005d8db486e9, 0x00000000008ae72b,
  0x0000e8caa2f0cd1f, 0x0000e8caa2fd60b7, 0x0000006047be346a, 0x00000000008e0235,
  0x0000ebbb8e358f6d, 0x0000ebbb8e422305, 0x00000063183f88ca, 0x0000000000913f28,
  0x0000eeb68f826621, 0x0000eeb68f8ef9b9, 0x0000006600036c1e, 0x000000000094a01b]

/-- The node `a = 2816` passes its test. -/
theorem periodNodeOk_node2816 : periodNodeOk periodBounds88 2816 = true := by
  cega

/-- The node `a = 2817` passes its test. -/
theorem periodNodeOk_node2817 : periodNodeOk periodBounds88 2817 = true := by
  cega

/-- The node `a = 2818` passes its test. -/
theorem periodNodeOk_node2818 : periodNodeOk periodBounds88 2818 = true := by
  cega

/-- The node `a = 2819` passes its test. -/
theorem periodNodeOk_node2819 : periodNodeOk periodBounds88 2819 = true := by
  cega

/-- The node `a = 2820` passes its test. -/
theorem periodNodeOk_node2820 : periodNodeOk periodBounds88 2820 = true := by
  cega

/-- The node `a = 2821` passes its test. -/
theorem periodNodeOk_node2821 : periodNodeOk periodBounds88 2821 = true := by
  cega

/-- The node `a = 2822` passes its test. -/
theorem periodNodeOk_node2822 : periodNodeOk periodBounds88 2822 = true := by
  cega

/-- The node `a = 2823` passes its test. -/
theorem periodNodeOk_node2823 : periodNodeOk periodBounds88 2823 = true := by
  cega

/-- The node `a = 2824` passes its test. -/
theorem periodNodeOk_node2824 : periodNodeOk periodBounds88 2824 = true := by
  cega

/-- The node `a = 2825` passes its test. -/
theorem periodNodeOk_node2825 : periodNodeOk periodBounds88 2825 = true := by
  cega

/-- The node `a = 2826` passes its test. -/
theorem periodNodeOk_node2826 : periodNodeOk periodBounds88 2826 = true := by
  cega

/-- The node `a = 2827` passes its test. -/
theorem periodNodeOk_node2827 : periodNodeOk periodBounds88 2827 = true := by
  cega

/-- The node `a = 2828` passes its test. -/
theorem periodNodeOk_node2828 : periodNodeOk periodBounds88 2828 = true := by
  cega

/-- The node `a = 2829` passes its test. -/
theorem periodNodeOk_node2829 : periodNodeOk periodBounds88 2829 = true := by
  cega

/-- The node `a = 2830` passes its test. -/
theorem periodNodeOk_node2830 : periodNodeOk periodBounds88 2830 = true := by
  cega

/-- The node `a = 2831` passes its test. -/
theorem periodNodeOk_node2831 : periodNodeOk periodBounds88 2831 = true := by
  cega

/-- The node `a = 2832` passes its test. -/
theorem periodNodeOk_node2832 : periodNodeOk periodBounds88 2832 = true := by
  cega

/-- The node `a = 2833` passes its test. -/
theorem periodNodeOk_node2833 : periodNodeOk periodBounds88 2833 = true := by
  cega

/-- The node `a = 2834` passes its test. -/
theorem periodNodeOk_node2834 : periodNodeOk periodBounds88 2834 = true := by
  cega

/-- The node `a = 2835` passes its test. -/
theorem periodNodeOk_node2835 : periodNodeOk periodBounds88 2835 = true := by
  cega

/-- The node `a = 2836` passes its test. -/
theorem periodNodeOk_node2836 : periodNodeOk periodBounds88 2836 = true := by
  cega

/-- The node `a = 2837` passes its test. -/
theorem periodNodeOk_node2837 : periodNodeOk periodBounds88 2837 = true := by
  cega

/-- The node `a = 2838` passes its test. -/
theorem periodNodeOk_node2838 : periodNodeOk periodBounds88 2838 = true := by
  cega

/-- The node `a = 2839` passes its test. -/
theorem periodNodeOk_node2839 : periodNodeOk periodBounds88 2839 = true := by
  cega

/-- The node `a = 2840` passes its test. -/
theorem periodNodeOk_node2840 : periodNodeOk periodBounds88 2840 = true := by
  cega

/-- The node `a = 2841` passes its test. -/
theorem periodNodeOk_node2841 : periodNodeOk periodBounds88 2841 = true := by
  cega

/-- The node `a = 2842` passes its test. -/
theorem periodNodeOk_node2842 : periodNodeOk periodBounds88 2842 = true := by
  cega

/-- The node `a = 2843` passes its test. -/
theorem periodNodeOk_node2843 : periodNodeOk periodBounds88 2843 = true := by
  cega

/-- The node `a = 2844` passes its test. -/
theorem periodNodeOk_node2844 : periodNodeOk periodBounds88 2844 = true := by
  cega

/-- The node `a = 2845` passes its test. -/
theorem periodNodeOk_node2845 : periodNodeOk periodBounds88 2845 = true := by
  cega

/-- The node `a = 2846` passes its test. -/
theorem periodNodeOk_node2846 : periodNodeOk periodBounds88 2846 = true := by
  cega

/-- The node `a = 2847` passes its test. -/
theorem periodNodeOk_node2847 : periodNodeOk periodBounds88 2847 = true := by
  cega

/-- The nodes `2816 ≤ a ≤ 2847` pass their tests. -/
theorem periodNodeOk_block88 (a : ℕ) (h₁ : 2816 ≤ a) (h₂ : a < 2848) :
    periodNodeOk periodBounds88 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2816, periodNodeOk_node2817, periodNodeOk_node2818, periodNodeOk_node2819,
    periodNodeOk_node2820, periodNodeOk_node2821, periodNodeOk_node2822, periodNodeOk_node2823,
    periodNodeOk_node2824, periodNodeOk_node2825, periodNodeOk_node2826, periodNodeOk_node2827,
    periodNodeOk_node2828, periodNodeOk_node2829, periodNodeOk_node2830, periodNodeOk_node2831,
    periodNodeOk_node2832, periodNodeOk_node2833, periodNodeOk_node2834, periodNodeOk_node2835,
    periodNodeOk_node2836, periodNodeOk_node2837, periodNodeOk_node2838, periodNodeOk_node2839,
    periodNodeOk_node2840, periodNodeOk_node2841, periodNodeOk_node2842, periodNodeOk_node2843,
    periodNodeOk_node2844, periodNodeOk_node2845, periodNodeOk_node2846, periodNodeOk_node2847]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
