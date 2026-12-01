/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes137
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4768 to 4799 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4768 ≤ a ≤ 4799`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `137` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds149`: the stored words of the 32 nodes.
* `periodNodeOk_node4768` to `periodNodeOk_node4799`: one node each.
* `periodNodeOk_block149`: the 32 nodes together.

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

/-- The stored words of the nodes `4768` to `4799`: four words of 64 bits a node, a node a line. -/
def periodBounds149 : List ℕ := [
  0x00088026a5b26e18, 0x00088026a5bf01b0, 0x00012abb3c1f65f0, 0x000005da6dd2e95d,
  0x00088116523fd81d, 0x00088116524c6bb5, 0x000132232680eaf3, 0x000005f70bac1964,
  0x000882581520e580, 0x00088258152d7918, 0x000139aa4944e9fd, 0x00000613e515a704,
  0x000883efe28ec4fd, 0x000883efe29b5895, 0x00014150543e69ac, 0x00000630f87ed6dd,
  0x000885e22c76aff0, 0x000885e22c834388, 0x00014914eccb7d2d, 0x0000064e447d482a,
  0x00088833cac7d039, 0x00088833cad463d1, 0x000150f7ade85a30, 0x0000066bc7d5ad61,
  0x00088ae9d7cd5ff1, 0x00088ae9d7d9f389, 0x000158f828543a7a, 0x0000068981853bd4,
  0x00088e0989537521, 0x00088e09896008b9, 0x00016115e2cc5bda, 0x000006a770cbcea2,
  0x000891980fca9a4f, 0x000891980fd72de7, 0x000169505a619d09, 0x000006c59536bb1a,
  0x0008959a82edb6b6, 0x0008959a82fa4a4e, 0x000171a702ecde3e, 0x000006e3eeac58d6,
  0x00089a15e013f8a9, 0x00089a15e0208c41, 0x00017a1947a588d8, 0x000007027d7844f7,
  0x00089f0f1a2e5cff, 0x00089f0f1a3af097, 0x000182a68bdca2d2, 0x0000072142586ccb,
  0x0008a48b377049fa, 0x0008a48b377cdd92, 0x00018b4e2bddd48e, 0x000007403e8aef4f,
  0x0008aa8f75af7cf4, 0x0008aa8f75bc108d, 0x0001940f7df708b7, 0x0000075f73dce5ae,
  0x0008b1216d40eb59, 0x0008b1216d4d7ef1, 0x00019ce9d3a70039, 0x0000077ee4ba20b4,
  0x0008b8472abe0d6e, 0x0008b8472acaa106, 0x0001a5dc7af37221, 0x0000079e943de482,
  0x0008c0073a83743f, 0x0008c0073a9007d7, 0x0001aee6bfe8147c, 0x000007be8644a5f1,
  0x0008c868a44a8a96, 0x0008c868a4571e2e, 0x0001b807ee411298, 0x000007debf7ec73c,
  0x0008d172d91e7f65, 0x0008d172d92b12fd, 0x0001c13f5344c32a, 0x000007ff45844d23,
  0x0008db2d9922c3a2, 0x0008db2d992f573a, 0x0001ca8c3fd19f8b, 0x000008201ee98401,
  0x0008e5a0d865a2c3, 0x0008e5a0d872365b, 0x0001d3ee0aa64e65, 0x0000084153548d4f,
  0x0008f0d4a9e3f10a, 0x0008f0d4a9f084a2, 0x0001dd6412e9dda0, 0x00000862eb93d1b4,
  0x0008fcd1360b9996, 0x0008fcd136182d2e, 0x0001e6edc2f9fa42, 0x00000884f1b5589c,
  0x0009099ebefdf7b7, 0x0009099ebf0a8b4f, 0x0001f08a9384224d, 0x000008a7711f0b27,
  0x00091745b1630b54, 0x00091745b16f9eec, 0x0001fa3a0eeda139, 0x000008ca76a7eb1e,
  0x000925cebda8bdff, 0x000925cebdb55197, 0x000203fbd50ce5f3, 0x000008ee10b246cb,
  0x00093542f3bdfd41, 0x00093542f3ca90d9, 0x00020dcf9f35b0ac, 0x000009124f46ef0d,
  0x000945abdb183e40, 0x000945abdb24d1d8, 0x000217b54498f5e5, 0x0000093744316ed0,
  0x00095713821be1b7, 0x000957138228754f, 0x000221acbef9446b, 0x0000095d031d3ac8,
  0x00096984827a911b, 0x00096984828724b3, 0x00022bb62fb4fde1, 0x00000983a1b3c859,
  0x00097d09fb23cbf5, 0x00097d09fb305f8d, 0x000235d1e528a1d4, 0x000009ab37bb7443,
  0x000991af833347ac, 0x000991af833fdb44, 0x00024000606c9013, 0x000009d3df371ec7]

/-- The node `a = 4768` passes its test. -/
theorem periodNodeOk_node4768 : periodNodeOk periodBounds149 4768 = true := by
  cega

/-- The node `a = 4769` passes its test. -/
theorem periodNodeOk_node4769 : periodNodeOk periodBounds149 4769 = true := by
  cega

/-- The node `a = 4770` passes its test. -/
theorem periodNodeOk_node4770 : periodNodeOk periodBounds149 4770 = true := by
  cega

/-- The node `a = 4771` passes its test. -/
theorem periodNodeOk_node4771 : periodNodeOk periodBounds149 4771 = true := by
  cega

/-- The node `a = 4772` passes its test. -/
theorem periodNodeOk_node4772 : periodNodeOk periodBounds149 4772 = true := by
  cega

/-- The node `a = 4773` passes its test. -/
theorem periodNodeOk_node4773 : periodNodeOk periodBounds149 4773 = true := by
  cega

/-- The node `a = 4774` passes its test. -/
theorem periodNodeOk_node4774 : periodNodeOk periodBounds149 4774 = true := by
  cega

/-- The node `a = 4775` passes its test. -/
theorem periodNodeOk_node4775 : periodNodeOk periodBounds149 4775 = true := by
  cega

/-- The node `a = 4776` passes its test. -/
theorem periodNodeOk_node4776 : periodNodeOk periodBounds149 4776 = true := by
  cega

/-- The node `a = 4777` passes its test. -/
theorem periodNodeOk_node4777 : periodNodeOk periodBounds149 4777 = true := by
  cega

/-- The node `a = 4778` passes its test. -/
theorem periodNodeOk_node4778 : periodNodeOk periodBounds149 4778 = true := by
  cega

/-- The node `a = 4779` passes its test. -/
theorem periodNodeOk_node4779 : periodNodeOk periodBounds149 4779 = true := by
  cega

/-- The node `a = 4780` passes its test. -/
theorem periodNodeOk_node4780 : periodNodeOk periodBounds149 4780 = true := by
  cega

/-- The node `a = 4781` passes its test. -/
theorem periodNodeOk_node4781 : periodNodeOk periodBounds149 4781 = true := by
  cega

/-- The node `a = 4782` passes its test. -/
theorem periodNodeOk_node4782 : periodNodeOk periodBounds149 4782 = true := by
  cega

/-- The node `a = 4783` passes its test. -/
theorem periodNodeOk_node4783 : periodNodeOk periodBounds149 4783 = true := by
  cega

/-- The node `a = 4784` passes its test. -/
theorem periodNodeOk_node4784 : periodNodeOk periodBounds149 4784 = true := by
  cega

/-- The node `a = 4785` passes its test. -/
theorem periodNodeOk_node4785 : periodNodeOk periodBounds149 4785 = true := by
  cega

/-- The node `a = 4786` passes its test. -/
theorem periodNodeOk_node4786 : periodNodeOk periodBounds149 4786 = true := by
  cega

/-- The node `a = 4787` passes its test. -/
theorem periodNodeOk_node4787 : periodNodeOk periodBounds149 4787 = true := by
  cega

/-- The node `a = 4788` passes its test. -/
theorem periodNodeOk_node4788 : periodNodeOk periodBounds149 4788 = true := by
  cega

/-- The node `a = 4789` passes its test. -/
theorem periodNodeOk_node4789 : periodNodeOk periodBounds149 4789 = true := by
  cega

/-- The node `a = 4790` passes its test. -/
theorem periodNodeOk_node4790 : periodNodeOk periodBounds149 4790 = true := by
  cega

/-- The node `a = 4791` passes its test. -/
theorem periodNodeOk_node4791 : periodNodeOk periodBounds149 4791 = true := by
  cega

/-- The node `a = 4792` passes its test. -/
theorem periodNodeOk_node4792 : periodNodeOk periodBounds149 4792 = true := by
  cega

/-- The node `a = 4793` passes its test. -/
theorem periodNodeOk_node4793 : periodNodeOk periodBounds149 4793 = true := by
  cega

/-- The node `a = 4794` passes its test. -/
theorem periodNodeOk_node4794 : periodNodeOk periodBounds149 4794 = true := by
  cega

/-- The node `a = 4795` passes its test. -/
theorem periodNodeOk_node4795 : periodNodeOk periodBounds149 4795 = true := by
  cega

/-- The node `a = 4796` passes its test. -/
theorem periodNodeOk_node4796 : periodNodeOk periodBounds149 4796 = true := by
  cega

/-- The node `a = 4797` passes its test. -/
theorem periodNodeOk_node4797 : periodNodeOk periodBounds149 4797 = true := by
  cega

/-- The node `a = 4798` passes its test. -/
theorem periodNodeOk_node4798 : periodNodeOk periodBounds149 4798 = true := by
  cega

/-- The node `a = 4799` passes its test. -/
theorem periodNodeOk_node4799 : periodNodeOk periodBounds149 4799 = true := by
  cega

/-- The nodes `4768 ≤ a ≤ 4799` pass their tests. -/
theorem periodNodeOk_block149 (a : ℕ) (h₁ : 4768 ≤ a) (h₂ : a < 4800) :
    periodNodeOk periodBounds149 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4768, periodNodeOk_node4769, periodNodeOk_node4770, periodNodeOk_node4771,
    periodNodeOk_node4772, periodNodeOk_node4773, periodNodeOk_node4774, periodNodeOk_node4775,
    periodNodeOk_node4776, periodNodeOk_node4777, periodNodeOk_node4778, periodNodeOk_node4779,
    periodNodeOk_node4780, periodNodeOk_node4781, periodNodeOk_node4782, periodNodeOk_node4783,
    periodNodeOk_node4784, periodNodeOk_node4785, periodNodeOk_node4786, periodNodeOk_node4787,
    periodNodeOk_node4788, periodNodeOk_node4789, periodNodeOk_node4790, periodNodeOk_node4791,
    periodNodeOk_node4792, periodNodeOk_node4793, periodNodeOk_node4794, periodNodeOk_node4795,
    periodNodeOk_node4796, periodNodeOk_node4797, periodNodeOk_node4798, periodNodeOk_node4799]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
