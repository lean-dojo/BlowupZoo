/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes147
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5088 to 5119 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5088 ≤ a ≤ 5119`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `147` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds159`: the stored words of the 32 nodes.
* `periodNodeOk_node5088` to `periodNodeOk_node5119`: one node each.
* `periodNodeOk_block159`: the 32 nodes together.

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

/-- The stored words of the nodes `5088` to `5119`: four words of 64 bits a node, a node a line. -/
def periodBounds159 : List ℕ := [
  0x00004a3cd39ab979, 0x00004a3cd3a74d11, 0x00000b83927f731b, 0x000000002561858f,
  0x0000482a7e1530d1, 0x0000482a7e21c469, 0x00000b073f0f464c, 0x00000000232fb2aa,
  0x0000462a294950c8, 0x0000462a2955e461, 0x00000a90ee0fe80b, 0x0000000021223431,
  0x0000443b0cddba86, 0x0000443b0cea4e1e, 0x00000a204a1bc62f, 0x000000001f368a56,
  0x0000425c6a83e79a, 0x0000425c6a907b32, 0x000009b5033aebec, 0x000000001d6a5d80,
  0x0000408d8f3ce26b, 0x0000408d8f497603, 0x0000094ece7e7355, 0x000000001bbb7e0e,
  0x00003ecdd4213818, 0x00003ecdd42dcbb0, 0x000008ed65a406c8, 0x000000001a27e3c2,
  0x00003d1c9e6430ee, 0x00003d1c9e70c486, 0x0000089086c0e1e7, 0x0000000018adacac,
  0x00003b795e785589, 0x00003b795e84e921, 0x00000837f3f3c4a1, 0x00000000174b1b7c,
  0x000039e38e6e9c5a, 0x000039e38e7b2ff2, 0x000007e3731d4842, 0x0000000015fe953b,
  0x0000385aafd7d581, 0x0000385aafe46919, 0x00000792cd9e035d, 0x0000000014c69e8b,
  0x000036de498dd57e, 0x000036de499a6916, 0x00000745d019e893, 0x0000000013a1d89a,
  0x0000356de5cf0c33, 0x0000356de5db9fcb, 0x000006fc4a405119, 0x00000000128efe04,
  0x000034091101d0e8, 0x00003409110e6480, 0x000006b60e982eb7, 0x00000000118cdffb,
  0x000032af594afd62, 0x000032af595790fa, 0x00000672f24ff1e4, 0x00000000109a63ce,
  0x000031604ef1c069, 0x000031604efe5401, 0x00000632cd10c5bf, 0x000000000fb68105,
  0x0000301b855e51e3, 0x0000301b856ae57b, 0x000005f578d4d9d4, 0x000000000ee0401a,
  0x00002ee0946445af, 0x00002ee09470d947, 0x000005bad1c08623, 0x000000000e16b9aa,
  0x00002daf197fab0d, 0x00002daf198c3ea5, 0x00000582b5fe2540, 0x000000000d591603,
  0x00002c86b8b4fd36, 0x00002c86b8c190ce, 0x0000054d059c8938, 0x000000000ca68cdf,
  0x00002b671cdb8722, 0x00002b671ce81aba, 0x00000519a26ff17d, 0x000000000bfe6505,
  0x00002a4ff73b9f9d, 0x00002a4ff7483335, 0x000004e86ff563be, 0x000000000b5ff3bf,
  0x00002940fe9076f8, 0x00002940fe9d0a90, 0x000004b953384195, 0x000000000aca9bf1,
  0x00002839eda0deac, 0x00002839edad7244, 0x0000048c32b9eba1, 0x000000000a3dccf4,
  0x0000273a81bb13d7, 0x0000273a81c7a76f, 0x00000460f65b3b4f, 0x0000000009b90121,
  0x000026427965f089, 0x0000264279728421, 0x0000043787479901, 0x00000000093bbc54,
  0x00002551938b54fd, 0x000025519397e895, 0x0000040fcfe175f9, 0x0000000008c58a75,
  0x000024678f400915, 0x000024678f4c9cad, 0x000003e9bbaff8ae, 0x000000000855fe41,
  0x000023842c264863, 0x000023842c32dbfb, 0x000003c5374db587, 0x0000000007ecb061,
  0x000022a72b44e1e2, 0x000022a72b51757a, 0x000003a230585b80, 0x0000000007893eea,
  0x000021d05015e995, 0x000021d050227d2d, 0x0000038095614940, 0x00000000072b4d2e,
  0x000020ff6188e267, 0x000020ff619575ff, 0x0000036055df0928, 0x0000000006d283dc]

/-- The node `a = 5088` passes its test. -/
theorem periodNodeOk_node5088 : periodNodeOk periodBounds159 5088 = true := by
  cega

/-- The node `a = 5089` passes its test. -/
theorem periodNodeOk_node5089 : periodNodeOk periodBounds159 5089 = true := by
  cega

/-- The node `a = 5090` passes its test. -/
theorem periodNodeOk_node5090 : periodNodeOk periodBounds159 5090 = true := by
  cega

/-- The node `a = 5091` passes its test. -/
theorem periodNodeOk_node5091 : periodNodeOk periodBounds159 5091 = true := by
  cega

/-- The node `a = 5092` passes its test. -/
theorem periodNodeOk_node5092 : periodNodeOk periodBounds159 5092 = true := by
  cega

/-- The node `a = 5093` passes its test. -/
theorem periodNodeOk_node5093 : periodNodeOk periodBounds159 5093 = true := by
  cega

/-- The node `a = 5094` passes its test. -/
theorem periodNodeOk_node5094 : periodNodeOk periodBounds159 5094 = true := by
  cega

/-- The node `a = 5095` passes its test. -/
theorem periodNodeOk_node5095 : periodNodeOk periodBounds159 5095 = true := by
  cega

/-- The node `a = 5096` passes its test. -/
theorem periodNodeOk_node5096 : periodNodeOk periodBounds159 5096 = true := by
  cega

/-- The node `a = 5097` passes its test. -/
theorem periodNodeOk_node5097 : periodNodeOk periodBounds159 5097 = true := by
  cega

/-- The node `a = 5098` passes its test. -/
theorem periodNodeOk_node5098 : periodNodeOk periodBounds159 5098 = true := by
  cega

/-- The node `a = 5099` passes its test. -/
theorem periodNodeOk_node5099 : periodNodeOk periodBounds159 5099 = true := by
  cega

/-- The node `a = 5100` passes its test. -/
theorem periodNodeOk_node5100 : periodNodeOk periodBounds159 5100 = true := by
  cega

/-- The node `a = 5101` passes its test. -/
theorem periodNodeOk_node5101 : periodNodeOk periodBounds159 5101 = true := by
  cega

/-- The node `a = 5102` passes its test. -/
theorem periodNodeOk_node5102 : periodNodeOk periodBounds159 5102 = true := by
  cega

/-- The node `a = 5103` passes its test. -/
theorem periodNodeOk_node5103 : periodNodeOk periodBounds159 5103 = true := by
  cega

/-- The node `a = 5104` passes its test. -/
theorem periodNodeOk_node5104 : periodNodeOk periodBounds159 5104 = true := by
  cega

/-- The node `a = 5105` passes its test. -/
theorem periodNodeOk_node5105 : periodNodeOk periodBounds159 5105 = true := by
  cega

/-- The node `a = 5106` passes its test. -/
theorem periodNodeOk_node5106 : periodNodeOk periodBounds159 5106 = true := by
  cega

/-- The node `a = 5107` passes its test. -/
theorem periodNodeOk_node5107 : periodNodeOk periodBounds159 5107 = true := by
  cega

/-- The node `a = 5108` passes its test. -/
theorem periodNodeOk_node5108 : periodNodeOk periodBounds159 5108 = true := by
  cega

/-- The node `a = 5109` passes its test. -/
theorem periodNodeOk_node5109 : periodNodeOk periodBounds159 5109 = true := by
  cega

/-- The node `a = 5110` passes its test. -/
theorem periodNodeOk_node5110 : periodNodeOk periodBounds159 5110 = true := by
  cega

/-- The node `a = 5111` passes its test. -/
theorem periodNodeOk_node5111 : periodNodeOk periodBounds159 5111 = true := by
  cega

/-- The node `a = 5112` passes its test. -/
theorem periodNodeOk_node5112 : periodNodeOk periodBounds159 5112 = true := by
  cega

/-- The node `a = 5113` passes its test. -/
theorem periodNodeOk_node5113 : periodNodeOk periodBounds159 5113 = true := by
  cega

/-- The node `a = 5114` passes its test. -/
theorem periodNodeOk_node5114 : periodNodeOk periodBounds159 5114 = true := by
  cega

/-- The node `a = 5115` passes its test. -/
theorem periodNodeOk_node5115 : periodNodeOk periodBounds159 5115 = true := by
  cega

/-- The node `a = 5116` passes its test. -/
theorem periodNodeOk_node5116 : periodNodeOk periodBounds159 5116 = true := by
  cega

/-- The node `a = 5117` passes its test. -/
theorem periodNodeOk_node5117 : periodNodeOk periodBounds159 5117 = true := by
  cega

/-- The node `a = 5118` passes its test. -/
theorem periodNodeOk_node5118 : periodNodeOk periodBounds159 5118 = true := by
  cega

/-- The node `a = 5119` passes its test. -/
theorem periodNodeOk_node5119 : periodNodeOk periodBounds159 5119 = true := by
  cega

/-- The nodes `5088 ≤ a ≤ 5119` pass their tests. -/
theorem periodNodeOk_block159 (a : ℕ) (h₁ : 5088 ≤ a) (h₂ : a < 5120) :
    periodNodeOk periodBounds159 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5088, periodNodeOk_node5089, periodNodeOk_node5090, periodNodeOk_node5091,
    periodNodeOk_node5092, periodNodeOk_node5093, periodNodeOk_node5094, periodNodeOk_node5095,
    periodNodeOk_node5096, periodNodeOk_node5097, periodNodeOk_node5098, periodNodeOk_node5099,
    periodNodeOk_node5100, periodNodeOk_node5101, periodNodeOk_node5102, periodNodeOk_node5103,
    periodNodeOk_node5104, periodNodeOk_node5105, periodNodeOk_node5106, periodNodeOk_node5107,
    periodNodeOk_node5108, periodNodeOk_node5109, periodNodeOk_node5110, periodNodeOk_node5111,
    periodNodeOk_node5112, periodNodeOk_node5113, periodNodeOk_node5114, periodNodeOk_node5115,
    periodNodeOk_node5116, periodNodeOk_node5117, periodNodeOk_node5118, periodNodeOk_node5119]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
