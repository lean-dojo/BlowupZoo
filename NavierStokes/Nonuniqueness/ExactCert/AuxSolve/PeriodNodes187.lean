/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes175
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5984 to 6015 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5984 ≤ a ≤ 6015`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `175` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds187`: the stored words of the 32 nodes.
* `periodNodeOk_node5984` to `periodNodeOk_node6015`: one node each.
* `periodNodeOk_block187`: the 32 nodes together.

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

/-- The stored words of the nodes `5984` to `6015`: four words of 64 bits a node, a node a line. -/
def periodBounds187 : List ℕ := [
  0x000000013a3f91d3, 0x000000013a4c256b, 0x00000000003ee23f, 0x00000000003ee1f4,
  0x000000012ac6dbfc, 0x000000012ad36f94, 0x00000000003ee238, 0x00000000003ee1f4,
  0x000000011ba55ec6, 0x000000011bb1f25e, 0x00000000003ee233, 0x00000000003ee1f4,
  0x000000010cd9e390, 0x000000010ce67728, 0x00000000003ee230, 0x00000000003ee1f4,
  0x00000000fe66301b, 0x00000000fe72c3b3, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x00000000f04ed9b1, 0x00000000f05b6d49, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x00000000e29a7a20, 0x00000000e2a70db8, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x00000000d550672a, 0x00000000d55cfac2, 0x00000000003ee22d, 0x00000000003ee1f4,
  0x00000000c87731cc, 0x00000000c883c564, 0x00000000003ee22c, 0x00000000003ee1f4,
  0x00000000bc1343dd, 0x00000000bc1fd775, 0x00000000003ee22a, 0x00000000003ee1f4,
  0x00000000b025e8d7, 0x00000000b0327c6f, 0x00000000003ee227, 0x00000000003ee1f4,
  0x00000000a4acf1ac, 0x00000000a4b98544, 0x00000000003ee226, 0x00000000003ee1f4,
  0x0000000099a3015b, 0x0000000099af94f3, 0x00000000003ee224, 0x00000000003ee1f4,
  0x000000008f0074b1, 0x000000008f0d0849, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000084bcc4b4, 0x0000000084c9584c, 0x00000000003ee224, 0x00000000003ee1f4,
  0x000000007ad03253, 0x000000007adcc5eb, 0x00000000003ee223, 0x00000000003ee1f4,
  0x00000000713574ec, 0x0000000071420884, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000067eb10aa, 0x0000000067f7a442, 0x00000000003ee220, 0x00000000003ee1f4,
  0x000000005ef3f45d, 0x000000005f0087f5, 0x00000000003ee220, 0x00000000003ee1f4,
  0x00000000565719ca, 0x000000005663ad62, 0x00000000003ee220, 0x00000000003ee1f4,
  0x000000004e1e21a0, 0x000000004e2ab538, 0x00000000003ee221, 0x00000000003ee1f4,
  0x00000000465333f9, 0x00000000465fc791, 0x00000000003ee222, 0x00000000003ee1f4,
  0x000000003efeadc1, 0x000000003f0b4159, 0x00000000003ee223, 0x00000000003ee1f4,
  0x00000000382534b5, 0x000000003831c84d, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000031c6a740, 0x0000000031d33ad8, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000002bde177e, 0x000000002beaab16, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000002662bc9f, 0x00000000266f5037, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000021499f46, 0x00000000215632de, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000001c87bd9a, 0x000000001c945132, 0x00000000003ee222, 0x00000000003ee1f4,
  0x00000000181463e4, 0x000000001820f77c, 0x00000000003ee21f, 0x00000000003ee1f4,
  0x0000000013eb640e, 0x0000000013f7f7a6, 0x00000000003ee21b, 0x00000000003ee1f4,
  0x00000000100eadfe, 0x00000000101b4196, 0x00000000003ee217, 0x00000000003ee1f4]

/-- The node `a = 5984` passes its test. -/
theorem periodNodeOk_node5984 : periodNodeOk periodBounds187 5984 = true := by
  cega

/-- The node `a = 5985` passes its test. -/
theorem periodNodeOk_node5985 : periodNodeOk periodBounds187 5985 = true := by
  cega

/-- The node `a = 5986` passes its test. -/
theorem periodNodeOk_node5986 : periodNodeOk periodBounds187 5986 = true := by
  cega

/-- The node `a = 5987` passes its test. -/
theorem periodNodeOk_node5987 : periodNodeOk periodBounds187 5987 = true := by
  cega

/-- The node `a = 5988` passes its test. -/
theorem periodNodeOk_node5988 : periodNodeOk periodBounds187 5988 = true := by
  cega

/-- The node `a = 5989` passes its test. -/
theorem periodNodeOk_node5989 : periodNodeOk periodBounds187 5989 = true := by
  cega

/-- The node `a = 5990` passes its test. -/
theorem periodNodeOk_node5990 : periodNodeOk periodBounds187 5990 = true := by
  cega

/-- The node `a = 5991` passes its test. -/
theorem periodNodeOk_node5991 : periodNodeOk periodBounds187 5991 = true := by
  cega

/-- The node `a = 5992` passes its test. -/
theorem periodNodeOk_node5992 : periodNodeOk periodBounds187 5992 = true := by
  cega

/-- The node `a = 5993` passes its test. -/
theorem periodNodeOk_node5993 : periodNodeOk periodBounds187 5993 = true := by
  cega

/-- The node `a = 5994` passes its test. -/
theorem periodNodeOk_node5994 : periodNodeOk periodBounds187 5994 = true := by
  cega

/-- The node `a = 5995` passes its test. -/
theorem periodNodeOk_node5995 : periodNodeOk periodBounds187 5995 = true := by
  cega

/-- The node `a = 5996` passes its test. -/
theorem periodNodeOk_node5996 : periodNodeOk periodBounds187 5996 = true := by
  cega

/-- The node `a = 5997` passes its test. -/
theorem periodNodeOk_node5997 : periodNodeOk periodBounds187 5997 = true := by
  cega

/-- The node `a = 5998` passes its test. -/
theorem periodNodeOk_node5998 : periodNodeOk periodBounds187 5998 = true := by
  cega

/-- The node `a = 5999` passes its test. -/
theorem periodNodeOk_node5999 : periodNodeOk periodBounds187 5999 = true := by
  cega

/-- The node `a = 6000` passes its test. -/
theorem periodNodeOk_node6000 : periodNodeOk periodBounds187 6000 = true := by
  cega

/-- The node `a = 6001` passes its test. -/
theorem periodNodeOk_node6001 : periodNodeOk periodBounds187 6001 = true := by
  cega

/-- The node `a = 6002` passes its test. -/
theorem periodNodeOk_node6002 : periodNodeOk periodBounds187 6002 = true := by
  cega

/-- The node `a = 6003` passes its test. -/
theorem periodNodeOk_node6003 : periodNodeOk periodBounds187 6003 = true := by
  cega

/-- The node `a = 6004` passes its test. -/
theorem periodNodeOk_node6004 : periodNodeOk periodBounds187 6004 = true := by
  cega

/-- The node `a = 6005` passes its test. -/
theorem periodNodeOk_node6005 : periodNodeOk periodBounds187 6005 = true := by
  cega

/-- The node `a = 6006` passes its test. -/
theorem periodNodeOk_node6006 : periodNodeOk periodBounds187 6006 = true := by
  cega

/-- The node `a = 6007` passes its test. -/
theorem periodNodeOk_node6007 : periodNodeOk periodBounds187 6007 = true := by
  cega

/-- The node `a = 6008` passes its test. -/
theorem periodNodeOk_node6008 : periodNodeOk periodBounds187 6008 = true := by
  cega

/-- The node `a = 6009` passes its test. -/
theorem periodNodeOk_node6009 : periodNodeOk periodBounds187 6009 = true := by
  cega

/-- The node `a = 6010` passes its test. -/
theorem periodNodeOk_node6010 : periodNodeOk periodBounds187 6010 = true := by
  cega

/-- The node `a = 6011` passes its test. -/
theorem periodNodeOk_node6011 : periodNodeOk periodBounds187 6011 = true := by
  cega

/-- The node `a = 6012` passes its test. -/
theorem periodNodeOk_node6012 : periodNodeOk periodBounds187 6012 = true := by
  cega

/-- The node `a = 6013` passes its test. -/
theorem periodNodeOk_node6013 : periodNodeOk periodBounds187 6013 = true := by
  cega

/-- The node `a = 6014` passes its test. -/
theorem periodNodeOk_node6014 : periodNodeOk periodBounds187 6014 = true := by
  cega

/-- The node `a = 6015` passes its test. -/
theorem periodNodeOk_node6015 : periodNodeOk periodBounds187 6015 = true := by
  cega

/-- The nodes `5984 ≤ a ≤ 6015` pass their tests. -/
theorem periodNodeOk_block187 (a : ℕ) (h₁ : 5984 ≤ a) (h₂ : a < 6016) :
    periodNodeOk periodBounds187 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5984, periodNodeOk_node5985, periodNodeOk_node5986, periodNodeOk_node5987,
    periodNodeOk_node5988, periodNodeOk_node5989, periodNodeOk_node5990, periodNodeOk_node5991,
    periodNodeOk_node5992, periodNodeOk_node5993, periodNodeOk_node5994, periodNodeOk_node5995,
    periodNodeOk_node5996, periodNodeOk_node5997, periodNodeOk_node5998, periodNodeOk_node5999,
    periodNodeOk_node6000, periodNodeOk_node6001, periodNodeOk_node6002, periodNodeOk_node6003,
    periodNodeOk_node6004, periodNodeOk_node6005, periodNodeOk_node6006, periodNodeOk_node6007,
    periodNodeOk_node6008, periodNodeOk_node6009, periodNodeOk_node6010, periodNodeOk_node6011,
    periodNodeOk_node6012, periodNodeOk_node6013, periodNodeOk_node6014, periodNodeOk_node6015]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
