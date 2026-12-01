/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes171
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5856 to 5887 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5856 ≤ a ≤ 5887`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `171` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds183`: the stored words of the 32 nodes.
* `periodNodeOk_node5856` to `periodNodeOk_node5887`: one node each.
* `periodNodeOk_block183`: the 32 nodes together.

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

/-- The stored words of the nodes `5856` to `5887`: four words of 64 bits a node, a node a line. -/
def periodBounds183 : List ℕ := [
  0x0000001641b1d367, 0x0000001641be66ff, 0x000000000045715c, 0x00000000003ee1f4,
  0x00000015fc790ebf, 0x00000015fc85a257, 0x00000000004535f4, 0x00000000003ee1f4,
  0x00000015b7f10b82, 0x00000015b7fd9f1a, 0x000000000044fbdc, 0x00000000003ee1f4,
  0x0000001573f6a7ed, 0x0000001574033b85, 0x000000000044c307, 0x00000000003ee1f4,
  0x0000001530626db4, 0x00000015306f014c, 0x0000000000448b82, 0x00000000003ee1f4,
  0x00000014ed111aee, 0x00000014ed1dae86, 0x0000000000445572, 0x00000000003ee1f4,
  0x00000014a9eb1873, 0x00000014a9f7ac0b, 0x0000000000442107, 0x00000000003ee1f4,
  0x0000001466e94558, 0x0000001466f5d8f0, 0x000000000043ee6b, 0x00000000003ee1f4,
  0x0000001424161bdd, 0x000000142422af75, 0x000000000043bdbc, 0x00000000003ee1f4,
  0x00000013e18b04fa, 0x00000013e1979892, 0x0000000000438f04, 0x00000000003ee1f4,
  0x000000139f6a8482, 0x000000139f77181a, 0x0000000000436232, 0x00000000003ee1f4,
  0x000000135dd891d7, 0x000000135de5256f, 0x000000000043371e, 0x00000000003ee1f4,
  0x000000131cf2cc7b, 0x000000131cff6013, 0x0000000000430d92, 0x00000000003ee1f4,
  0x00000012dcca38a4, 0x00000012dcd6cc3c, 0x000000000042e552, 0x00000000003ee1f4,
  0x000000129d5fd20d, 0x000000129d6c65a5, 0x000000000042be27, 0x00000000003ee1f4,
  0x000000125ea4a156, 0x000000125eb134ee, 0x00000000004297ea, 0x00000000003ee1f4,
  0x00000012207d3d44, 0x000000122089d0dc, 0x0000000000427289, 0x00000000003ee1f4,
  0x00000011e2c7e5e0, 0x00000011e2d47978, 0x0000000000424e0a, 0x00000000003ee1f4,
  0x00000011a563dc0a, 0x00000011a5706fa2, 0x0000000000422a85, 0x00000000003ee1f4,
  0x0000001168385994, 0x000000116844ed2d, 0x000000000042081d, 0x00000000003ee1f4,
  0x000000112b39aab2, 0x000000112b463e4a, 0x000000000041e6f5, 0x00000000003ee1f4,
  0x00000010ee6b5970, 0x00000010ee77ed08, 0x000000000041c729, 0x00000000003ee1f4,
  0x00000010b1df055f, 0x00000010b1eb98f7, 0x000000000041a8c4, 0x00000000003ee1f4,
  0x0000001075b03c87, 0x0000001075bcd01f, 0x0000000000418bc0, 0x00000000003ee1f4,
  0x0000001039fe4da9, 0x000000103a0ae141, 0x0000000000417002, 0x00000000003ee1f4,
  0x0000000ffee573eb, 0x0000000ffef20783, 0x0000000000415566, 0x00000000003ee1f4,
  0x0000000fc478d59e, 0x0000000fc4856936, 0x0000000000413bbc, 0x00000000003ee1f4,
  0x0000000f8abe98c5, 0x0000000f8acb2c5d, 0x00000000004122d9, 0x00000000003ee1f4,
  0x0000000f51aed6bb, 0x0000000f51bb6a53, 0x0000000000410a9b, 0x00000000003ee1f4,
  0x0000000f19359778, 0x0000000f19422b10, 0x000000000040f2ef, 0x00000000003ee1f4,
  0x0000000ee13756a4, 0x0000000ee143ea3c, 0x000000000040dbd5, 0x00000000003ee1f4,
  0x0000000ea9970bd3, 0x0000000ea9a39f6b, 0x000000000040c55b, 0x00000000003ee1f4]

/-- The node `a = 5856` passes its test. -/
theorem periodNodeOk_node5856 : periodNodeOk periodBounds183 5856 = true := by
  cega

/-- The node `a = 5857` passes its test. -/
theorem periodNodeOk_node5857 : periodNodeOk periodBounds183 5857 = true := by
  cega

/-- The node `a = 5858` passes its test. -/
theorem periodNodeOk_node5858 : periodNodeOk periodBounds183 5858 = true := by
  cega

/-- The node `a = 5859` passes its test. -/
theorem periodNodeOk_node5859 : periodNodeOk periodBounds183 5859 = true := by
  cega

/-- The node `a = 5860` passes its test. -/
theorem periodNodeOk_node5860 : periodNodeOk periodBounds183 5860 = true := by
  cega

/-- The node `a = 5861` passes its test. -/
theorem periodNodeOk_node5861 : periodNodeOk periodBounds183 5861 = true := by
  cega

/-- The node `a = 5862` passes its test. -/
theorem periodNodeOk_node5862 : periodNodeOk periodBounds183 5862 = true := by
  cega

/-- The node `a = 5863` passes its test. -/
theorem periodNodeOk_node5863 : periodNodeOk periodBounds183 5863 = true := by
  cega

/-- The node `a = 5864` passes its test. -/
theorem periodNodeOk_node5864 : periodNodeOk periodBounds183 5864 = true := by
  cega

/-- The node `a = 5865` passes its test. -/
theorem periodNodeOk_node5865 : periodNodeOk periodBounds183 5865 = true := by
  cega

/-- The node `a = 5866` passes its test. -/
theorem periodNodeOk_node5866 : periodNodeOk periodBounds183 5866 = true := by
  cega

/-- The node `a = 5867` passes its test. -/
theorem periodNodeOk_node5867 : periodNodeOk periodBounds183 5867 = true := by
  cega

/-- The node `a = 5868` passes its test. -/
theorem periodNodeOk_node5868 : periodNodeOk periodBounds183 5868 = true := by
  cega

/-- The node `a = 5869` passes its test. -/
theorem periodNodeOk_node5869 : periodNodeOk periodBounds183 5869 = true := by
  cega

/-- The node `a = 5870` passes its test. -/
theorem periodNodeOk_node5870 : periodNodeOk periodBounds183 5870 = true := by
  cega

/-- The node `a = 5871` passes its test. -/
theorem periodNodeOk_node5871 : periodNodeOk periodBounds183 5871 = true := by
  cega

/-- The node `a = 5872` passes its test. -/
theorem periodNodeOk_node5872 : periodNodeOk periodBounds183 5872 = true := by
  cega

/-- The node `a = 5873` passes its test. -/
theorem periodNodeOk_node5873 : periodNodeOk periodBounds183 5873 = true := by
  cega

/-- The node `a = 5874` passes its test. -/
theorem periodNodeOk_node5874 : periodNodeOk periodBounds183 5874 = true := by
  cega

/-- The node `a = 5875` passes its test. -/
theorem periodNodeOk_node5875 : periodNodeOk periodBounds183 5875 = true := by
  cega

/-- The node `a = 5876` passes its test. -/
theorem periodNodeOk_node5876 : periodNodeOk periodBounds183 5876 = true := by
  cega

/-- The node `a = 5877` passes its test. -/
theorem periodNodeOk_node5877 : periodNodeOk periodBounds183 5877 = true := by
  cega

/-- The node `a = 5878` passes its test. -/
theorem periodNodeOk_node5878 : periodNodeOk periodBounds183 5878 = true := by
  cega

/-- The node `a = 5879` passes its test. -/
theorem periodNodeOk_node5879 : periodNodeOk periodBounds183 5879 = true := by
  cega

/-- The node `a = 5880` passes its test. -/
theorem periodNodeOk_node5880 : periodNodeOk periodBounds183 5880 = true := by
  cega

/-- The node `a = 5881` passes its test. -/
theorem periodNodeOk_node5881 : periodNodeOk periodBounds183 5881 = true := by
  cega

/-- The node `a = 5882` passes its test. -/
theorem periodNodeOk_node5882 : periodNodeOk periodBounds183 5882 = true := by
  cega

/-- The node `a = 5883` passes its test. -/
theorem periodNodeOk_node5883 : periodNodeOk periodBounds183 5883 = true := by
  cega

/-- The node `a = 5884` passes its test. -/
theorem periodNodeOk_node5884 : periodNodeOk periodBounds183 5884 = true := by
  cega

/-- The node `a = 5885` passes its test. -/
theorem periodNodeOk_node5885 : periodNodeOk periodBounds183 5885 = true := by
  cega

/-- The node `a = 5886` passes its test. -/
theorem periodNodeOk_node5886 : periodNodeOk periodBounds183 5886 = true := by
  cega

/-- The node `a = 5887` passes its test. -/
theorem periodNodeOk_node5887 : periodNodeOk periodBounds183 5887 = true := by
  cega

/-- The nodes `5856 ≤ a ≤ 5887` pass their tests. -/
theorem periodNodeOk_block183 (a : ℕ) (h₁ : 5856 ≤ a) (h₂ : a < 5888) :
    periodNodeOk periodBounds183 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5856, periodNodeOk_node5857, periodNodeOk_node5858, periodNodeOk_node5859,
    periodNodeOk_node5860, periodNodeOk_node5861, periodNodeOk_node5862, periodNodeOk_node5863,
    periodNodeOk_node5864, periodNodeOk_node5865, periodNodeOk_node5866, periodNodeOk_node5867,
    periodNodeOk_node5868, periodNodeOk_node5869, periodNodeOk_node5870, periodNodeOk_node5871,
    periodNodeOk_node5872, periodNodeOk_node5873, periodNodeOk_node5874, periodNodeOk_node5875,
    periodNodeOk_node5876, periodNodeOk_node5877, periodNodeOk_node5878, periodNodeOk_node5879,
    periodNodeOk_node5880, periodNodeOk_node5881, periodNodeOk_node5882, periodNodeOk_node5883,
    periodNodeOk_node5884, periodNodeOk_node5885, periodNodeOk_node5886, periodNodeOk_node5887]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
