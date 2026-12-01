/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes103
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3680 to 3711 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3680 ≤ a ≤ 3711`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `103` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds115`: the stored words of the 32 nodes.
* `periodNodeOk_node3680` to `periodNodeOk_node3711`: one node each.
* `periodNodeOk_block115`: the 32 nodes together.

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

/-- The stored words of the nodes `3680` to `3711`: four words of 64 bits a node, a node a line. -/
def periodBounds115 : List ℕ := [
  0x001a55ad6189a2d3, 0x001a55ad6196366b, 0x00000013a9e09a38, 0x00000000524f2e0b,
  0x001a75b4267a87db, 0x001a75b426871b73, 0x00000013730c3918, 0x0000000052e765ee,
  0x001a965bec9d01d9, 0x001a965beca99571, 0x000000133ccc6335, 0x00000000537c9b68,
  0x001ab7a2bc71756c, 0x001ab7a2bc7e0904, 0x00000013072056b7, 0x00000000540ed537,
  0x001ad98426d12acf, 0x001ad98426ddbe67, 0x00000012d2085d09, 0x00000000549e21ac,
  0x001afbfa01a0c8bc, 0x001afbfa01ad5c54, 0x000000129d8539aa, 0x00000000552a915c,
  0x001b1efd7f962824, 0x001b1efd7fa2bbbc, 0x000000126997815a, 0x0000000055b4316f,
  0x001b428865921178, 0x001b4288659ea510, 0x00000012363efec8, 0x00000000563b06c7,
  0x001b66961805220a, 0x001b66961811b5a2, 0x00000012037a46b5, 0x0000000056bf0b06,
  0x001b8b24428e99e5, 0x001b8b24429b2d7e, 0x00000011d14692e5, 0x0000000057402c26,
  0x001bb032f236bcc1, 0x001bb032f2435059, 0x000000119f9feba2, 0x0000000057be4eaf,
  0x001bd5c41a5cd3ca, 0x001bd5c41a696762, 0x000000116e81963d, 0x000000005839521f,
  0x001bfbda9e346511, 0x001bfbda9e40f8a9, 0x000000113de6afeb, 0x0000000058b11691,
  0x001c2279148f3537, 0x001c2279149bc8cf, 0x000000110dcad2cb, 0x0000000059258269,
  0x001c49a08b64d961, 0x001c49a08b716cf9, 0x00000010de2aa0c8, 0x00000000599686c1,
  0x001c714f90ce3f87, 0x001c714f90dad31f, 0x00000010af0415e9, 0x000000005a0421a4,
  0x001c9981b8428fa7, 0x001c9981b84f233f, 0x000000108056904c, 0x000000005a6e5d80,
  0x001cc22fb81fb783, 0x001cc22fb82c4b1b, 0x0000001052228c57, 0x000000005ad54dfa,
  0x001ceb501a7f2091, 0x001ceb501a8bb429, 0x0000001024692465, 0x000000005b390ac8,
  0x001d14d85bdbb834, 0x001d14d85be84bcc, 0x0000000ff72b705c, 0x000000005b99a9ba,
  0x001d3ebe391c586c, 0x001d3ebe3928ec04, 0x0000000fca69e88a, 0x000000005bf7393b,
  0x001d68f8e2f8f801, 0x001d68f8e3058b99, 0x0000000f9e23ee22, 0x000000005c51bc7d,
  0x001d9381d1968592, 0x001d9381d1a3192a, 0x0000000f7257936c, 0x000000005ca92a29,
  0x001dbe5508093576, 0x001dbe550815c90e, 0x0000000f4701af62, 0x000000005cfd6dd9,
  0x001de970b7a1af82, 0x001de970b7ae431a, 0x0000000f1c1e3817, 0x000000005d4e6c14,
  0x001e14d456f9a814, 0x001e14d457063bac, 0x0000000ef1a8cfa8, 0x000000005d9c07f4,
  0x001e407f6026fd74, 0x001e407f6033910c, 0x0000000ec79d6474, 0x000000005de62938,
  0x001e6c6ffd2d7966, 0x001e6c6ffd3a0cfe, 0x0000000e9df8c16e, 0x000000005e2cc17d,
  0x001e98a1ed9d4938, 0x001e98a1eda9dcd0, 0x0000000e74b8eed9, 0x000000005e6fcf64,
  0x001ec50de3de8083, 0x001ec50de3eb141b, 0x0000000e4bdd4e78, 0x000000005eaf5eee,
  0x001ef1a97eeb12b1, 0x001ef1a97ef7a649, 0x0000000e23666d4e, 0x000000005eeb86fb,
  0x001f1e67e394ee0a, 0x001f1e67e3a181a2, 0x0000000dfb55957d, 0x000000005f24646e]

/-- The node `a = 3680` passes its test. -/
theorem periodNodeOk_node3680 : periodNodeOk periodBounds115 3680 = true := by
  cega

/-- The node `a = 3681` passes its test. -/
theorem periodNodeOk_node3681 : periodNodeOk periodBounds115 3681 = true := by
  cega

/-- The node `a = 3682` passes its test. -/
theorem periodNodeOk_node3682 : periodNodeOk periodBounds115 3682 = true := by
  cega

/-- The node `a = 3683` passes its test. -/
theorem periodNodeOk_node3683 : periodNodeOk periodBounds115 3683 = true := by
  cega

/-- The node `a = 3684` passes its test. -/
theorem periodNodeOk_node3684 : periodNodeOk periodBounds115 3684 = true := by
  cega

/-- The node `a = 3685` passes its test. -/
theorem periodNodeOk_node3685 : periodNodeOk periodBounds115 3685 = true := by
  cega

/-- The node `a = 3686` passes its test. -/
theorem periodNodeOk_node3686 : periodNodeOk periodBounds115 3686 = true := by
  cega

/-- The node `a = 3687` passes its test. -/
theorem periodNodeOk_node3687 : periodNodeOk periodBounds115 3687 = true := by
  cega

/-- The node `a = 3688` passes its test. -/
theorem periodNodeOk_node3688 : periodNodeOk periodBounds115 3688 = true := by
  cega

/-- The node `a = 3689` passes its test. -/
theorem periodNodeOk_node3689 : periodNodeOk periodBounds115 3689 = true := by
  cega

/-- The node `a = 3690` passes its test. -/
theorem periodNodeOk_node3690 : periodNodeOk periodBounds115 3690 = true := by
  cega

/-- The node `a = 3691` passes its test. -/
theorem periodNodeOk_node3691 : periodNodeOk periodBounds115 3691 = true := by
  cega

/-- The node `a = 3692` passes its test. -/
theorem periodNodeOk_node3692 : periodNodeOk periodBounds115 3692 = true := by
  cega

/-- The node `a = 3693` passes its test. -/
theorem periodNodeOk_node3693 : periodNodeOk periodBounds115 3693 = true := by
  cega

/-- The node `a = 3694` passes its test. -/
theorem periodNodeOk_node3694 : periodNodeOk periodBounds115 3694 = true := by
  cega

/-- The node `a = 3695` passes its test. -/
theorem periodNodeOk_node3695 : periodNodeOk periodBounds115 3695 = true := by
  cega

/-- The node `a = 3696` passes its test. -/
theorem periodNodeOk_node3696 : periodNodeOk periodBounds115 3696 = true := by
  cega

/-- The node `a = 3697` passes its test. -/
theorem periodNodeOk_node3697 : periodNodeOk periodBounds115 3697 = true := by
  cega

/-- The node `a = 3698` passes its test. -/
theorem periodNodeOk_node3698 : periodNodeOk periodBounds115 3698 = true := by
  cega

/-- The node `a = 3699` passes its test. -/
theorem periodNodeOk_node3699 : periodNodeOk periodBounds115 3699 = true := by
  cega

/-- The node `a = 3700` passes its test. -/
theorem periodNodeOk_node3700 : periodNodeOk periodBounds115 3700 = true := by
  cega

/-- The node `a = 3701` passes its test. -/
theorem periodNodeOk_node3701 : periodNodeOk periodBounds115 3701 = true := by
  cega

/-- The node `a = 3702` passes its test. -/
theorem periodNodeOk_node3702 : periodNodeOk periodBounds115 3702 = true := by
  cega

/-- The node `a = 3703` passes its test. -/
theorem periodNodeOk_node3703 : periodNodeOk periodBounds115 3703 = true := by
  cega

/-- The node `a = 3704` passes its test. -/
theorem periodNodeOk_node3704 : periodNodeOk periodBounds115 3704 = true := by
  cega

/-- The node `a = 3705` passes its test. -/
theorem periodNodeOk_node3705 : periodNodeOk periodBounds115 3705 = true := by
  cega

/-- The node `a = 3706` passes its test. -/
theorem periodNodeOk_node3706 : periodNodeOk periodBounds115 3706 = true := by
  cega

/-- The node `a = 3707` passes its test. -/
theorem periodNodeOk_node3707 : periodNodeOk periodBounds115 3707 = true := by
  cega

/-- The node `a = 3708` passes its test. -/
theorem periodNodeOk_node3708 : periodNodeOk periodBounds115 3708 = true := by
  cega

/-- The node `a = 3709` passes its test. -/
theorem periodNodeOk_node3709 : periodNodeOk periodBounds115 3709 = true := by
  cega

/-- The node `a = 3710` passes its test. -/
theorem periodNodeOk_node3710 : periodNodeOk periodBounds115 3710 = true := by
  cega

/-- The node `a = 3711` passes its test. -/
theorem periodNodeOk_node3711 : periodNodeOk periodBounds115 3711 = true := by
  cega

/-- The nodes `3680 ≤ a ≤ 3711` pass their tests. -/
theorem periodNodeOk_block115 (a : ℕ) (h₁ : 3680 ≤ a) (h₂ : a < 3712) :
    periodNodeOk periodBounds115 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3680, periodNodeOk_node3681, periodNodeOk_node3682, periodNodeOk_node3683,
    periodNodeOk_node3684, periodNodeOk_node3685, periodNodeOk_node3686, periodNodeOk_node3687,
    periodNodeOk_node3688, periodNodeOk_node3689, periodNodeOk_node3690, periodNodeOk_node3691,
    periodNodeOk_node3692, periodNodeOk_node3693, periodNodeOk_node3694, periodNodeOk_node3695,
    periodNodeOk_node3696, periodNodeOk_node3697, periodNodeOk_node3698, periodNodeOk_node3699,
    periodNodeOk_node3700, periodNodeOk_node3701, periodNodeOk_node3702, periodNodeOk_node3703,
    periodNodeOk_node3704, periodNodeOk_node3705, periodNodeOk_node3706, periodNodeOk_node3707,
    periodNodeOk_node3708, periodNodeOk_node3709, periodNodeOk_node3710, periodNodeOk_node3711]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
