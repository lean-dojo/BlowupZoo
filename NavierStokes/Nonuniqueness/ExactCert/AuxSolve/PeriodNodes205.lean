/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes193
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6560 to 6591 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6560 ≤ a ≤ 6591`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `193` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds205`: the stored words of the 32 nodes.
* `periodNodeOk_node6560` to `periodNodeOk_node6591`: one node each.
* `periodNodeOk_block205`: the 32 nodes together.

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

/-- The stored words of the nodes `6560` to `6591`: four words of 64 bits a node, a node a line. -/
def periodBounds205 : List ℕ := [
  0x00000405f7dd37ae, 0x00000405f7e9cb46, 0x00000000327db228, 0x00000000003ee2dc,
  0x000004145a8b4d23, 0x000004145a97e0bb, 0x0000000033496a45, 0x00000000003ee2e4,
  0x00000422e0deea29, 0x00000422e0eb7dc1, 0x00000000341869ef, 0x00000000003ee2ed,
  0x000004318d021861, 0x000004318d0eabf9, 0x0000000034eabba7, 0x00000000003ee2f5,
  0x00000440638f85a5, 0x00000440639c193d, 0x0000000035c06f0d, 0x00000000003ee2fe,
  0x0000044f6abd1e96, 0x0000044f6ac9b22e, 0x00000000369998ff, 0x00000000003ee306,
  0x0000045ea927b5a6, 0x0000045ea934493e, 0x000000003776529e, 0x00000000003ee30e,
  0x0000046e24823c26, 0x0000046e248ecfbe, 0x000000003856b76c, 0x00000000003ee316,
  0x0000047de07271d7, 0x0000047de07f056f, 0x00000000393ae2fb, 0x00000000003ee31e,
  0x0000048ddddc2f0c, 0x0000048ddde8c2a4, 0x000000003a22ee91, 0x00000000003ee327,
  0x0000049e1ac558ee, 0x0000049e1ad1ec86, 0x000000003b0eef6d, 0x00000000003ee331,
  0x000004ae92dbed5f, 0x000004ae92e880f7, 0x000000003bfef5ec, 0x00000000003ee33b,
  0x000004bf40842b15, 0x000004bf4090bead, 0x000000003cf30de2, 0x00000000003ee346,
  0x000004d01e3634cb, 0x000004d01e42c863, 0x000000003deb3fff, 0x00000000003ee352,
  0x000004e127df836d, 0x000004e127ec1705, 0x000000003ee7940d, 0x00000000003ee35f,
  0x000004f25bf9b672, 0x000004f25c064a0a, 0x000000003fe81371, 0x00000000003ee36b,
  0x00000503bc170fd9, 0x00000503bc23a372, 0x0000000040eccb7f, 0x00000000003ee379,
  0x000005154cc26620, 0x000005154ccef9b8, 0x0000000041f5cf07, 0x00000000003ee385,
  0x0000052714b63486, 0x0000052714c2c81e, 0x00000000430336cd, 0x00000000003ee392,
  0x000005391b942f02, 0x000005391ba0c29a, 0x00000000441520c4, 0x00000000003ee39f,
  0x0000054b6863c822, 0x0000054b68705bba, 0x00000000452bae40, 0x00000000003ee3ab,
  0x0000055e002bdb45, 0x0000055e00386edd, 0x0000000046470175, 0x00000000003ee3b7,
  0x00000570e4f71586, 0x00000570e503a91e, 0x0000000047673ad6, 0x00000000003ee3c5,
  0x00000584157caaee, 0x0000058415893e86, 0x00000000488c76e9, 0x00000000003ee3d2,
  0x000005978d83f625, 0x000005978d9089bd, 0x0000000049b6cd0a, 0x00000000003ee3e1,
  0x000005ab46f10eb0, 0x000005ab46fda248, 0x000000004ae64f6a, 0x00000000003ee3f2,
  0x000005bf3b42be0b, 0x000005bf3b4f51a3, 0x000000004c1b0c56, 0x00000000003ee403,
  0x000005d3652fca66, 0x000005d3653c5dfe, 0x000000004d55106e, 0x00000000003ee416,
  0x000005e7c2088bea, 0x000005e7c2151f82, 0x000000004e946971, 0x00000000003ee429,
  0x000005fc528cdb0b, 0x000005fc52996ea3, 0x000000004fd928e4, 0x00000000003ee43d,
  0x000006111b03c767, 0x000006111b105aff, 0x0000000051236619, 0x00000000003ee450,
  0x00000626228bfd56, 0x00000626229890ee, 0x0000000052733f0d, 0x00000000003ee464]

/-- The node `a = 6560` passes its test. -/
theorem periodNodeOk_node6560 : periodNodeOk periodBounds205 6560 = true := by
  cega

/-- The node `a = 6561` passes its test. -/
theorem periodNodeOk_node6561 : periodNodeOk periodBounds205 6561 = true := by
  cega

/-- The node `a = 6562` passes its test. -/
theorem periodNodeOk_node6562 : periodNodeOk periodBounds205 6562 = true := by
  cega

/-- The node `a = 6563` passes its test. -/
theorem periodNodeOk_node6563 : periodNodeOk periodBounds205 6563 = true := by
  cega

/-- The node `a = 6564` passes its test. -/
theorem periodNodeOk_node6564 : periodNodeOk periodBounds205 6564 = true := by
  cega

/-- The node `a = 6565` passes its test. -/
theorem periodNodeOk_node6565 : periodNodeOk periodBounds205 6565 = true := by
  cega

/-- The node `a = 6566` passes its test. -/
theorem periodNodeOk_node6566 : periodNodeOk periodBounds205 6566 = true := by
  cega

/-- The node `a = 6567` passes its test. -/
theorem periodNodeOk_node6567 : periodNodeOk periodBounds205 6567 = true := by
  cega

/-- The node `a = 6568` passes its test. -/
theorem periodNodeOk_node6568 : periodNodeOk periodBounds205 6568 = true := by
  cega

/-- The node `a = 6569` passes its test. -/
theorem periodNodeOk_node6569 : periodNodeOk periodBounds205 6569 = true := by
  cega

/-- The node `a = 6570` passes its test. -/
theorem periodNodeOk_node6570 : periodNodeOk periodBounds205 6570 = true := by
  cega

/-- The node `a = 6571` passes its test. -/
theorem periodNodeOk_node6571 : periodNodeOk periodBounds205 6571 = true := by
  cega

/-- The node `a = 6572` passes its test. -/
theorem periodNodeOk_node6572 : periodNodeOk periodBounds205 6572 = true := by
  cega

/-- The node `a = 6573` passes its test. -/
theorem periodNodeOk_node6573 : periodNodeOk periodBounds205 6573 = true := by
  cega

/-- The node `a = 6574` passes its test. -/
theorem periodNodeOk_node6574 : periodNodeOk periodBounds205 6574 = true := by
  cega

/-- The node `a = 6575` passes its test. -/
theorem periodNodeOk_node6575 : periodNodeOk periodBounds205 6575 = true := by
  cega

/-- The node `a = 6576` passes its test. -/
theorem periodNodeOk_node6576 : periodNodeOk periodBounds205 6576 = true := by
  cega

/-- The node `a = 6577` passes its test. -/
theorem periodNodeOk_node6577 : periodNodeOk periodBounds205 6577 = true := by
  cega

/-- The node `a = 6578` passes its test. -/
theorem periodNodeOk_node6578 : periodNodeOk periodBounds205 6578 = true := by
  cega

/-- The node `a = 6579` passes its test. -/
theorem periodNodeOk_node6579 : periodNodeOk periodBounds205 6579 = true := by
  cega

/-- The node `a = 6580` passes its test. -/
theorem periodNodeOk_node6580 : periodNodeOk periodBounds205 6580 = true := by
  cega

/-- The node `a = 6581` passes its test. -/
theorem periodNodeOk_node6581 : periodNodeOk periodBounds205 6581 = true := by
  cega

/-- The node `a = 6582` passes its test. -/
theorem periodNodeOk_node6582 : periodNodeOk periodBounds205 6582 = true := by
  cega

/-- The node `a = 6583` passes its test. -/
theorem periodNodeOk_node6583 : periodNodeOk periodBounds205 6583 = true := by
  cega

/-- The node `a = 6584` passes its test. -/
theorem periodNodeOk_node6584 : periodNodeOk periodBounds205 6584 = true := by
  cega

/-- The node `a = 6585` passes its test. -/
theorem periodNodeOk_node6585 : periodNodeOk periodBounds205 6585 = true := by
  cega

/-- The node `a = 6586` passes its test. -/
theorem periodNodeOk_node6586 : periodNodeOk periodBounds205 6586 = true := by
  cega

/-- The node `a = 6587` passes its test. -/
theorem periodNodeOk_node6587 : periodNodeOk periodBounds205 6587 = true := by
  cega

/-- The node `a = 6588` passes its test. -/
theorem periodNodeOk_node6588 : periodNodeOk periodBounds205 6588 = true := by
  cega

/-- The node `a = 6589` passes its test. -/
theorem periodNodeOk_node6589 : periodNodeOk periodBounds205 6589 = true := by
  cega

/-- The node `a = 6590` passes its test. -/
theorem periodNodeOk_node6590 : periodNodeOk periodBounds205 6590 = true := by
  cega

/-- The node `a = 6591` passes its test. -/
theorem periodNodeOk_node6591 : periodNodeOk periodBounds205 6591 = true := by
  cega

/-- The nodes `6560 ≤ a ≤ 6591` pass their tests. -/
theorem periodNodeOk_block205 (a : ℕ) (h₁ : 6560 ≤ a) (h₂ : a < 6592) :
    periodNodeOk periodBounds205 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6560, periodNodeOk_node6561, periodNodeOk_node6562, periodNodeOk_node6563,
    periodNodeOk_node6564, periodNodeOk_node6565, periodNodeOk_node6566, periodNodeOk_node6567,
    periodNodeOk_node6568, periodNodeOk_node6569, periodNodeOk_node6570, periodNodeOk_node6571,
    periodNodeOk_node6572, periodNodeOk_node6573, periodNodeOk_node6574, periodNodeOk_node6575,
    periodNodeOk_node6576, periodNodeOk_node6577, periodNodeOk_node6578, periodNodeOk_node6579,
    periodNodeOk_node6580, periodNodeOk_node6581, periodNodeOk_node6582, periodNodeOk_node6583,
    periodNodeOk_node6584, periodNodeOk_node6585, periodNodeOk_node6586, periodNodeOk_node6587,
    periodNodeOk_node6588, periodNodeOk_node6589, periodNodeOk_node6590, periodNodeOk_node6591]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
