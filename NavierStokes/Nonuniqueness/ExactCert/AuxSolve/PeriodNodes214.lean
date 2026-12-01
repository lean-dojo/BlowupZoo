/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes202
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6848 to 6879 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6848 ≤ a ≤ 6879`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `202` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds214`: the stored words of the 32 nodes.
* `periodNodeOk_node6848` to `periodNodeOk_node6879`: one node each.
* `periodNodeOk_block214`: the 32 nodes together.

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

/-- The stored words of the nodes `6848` to `6879`: four words of 64 bits a node, a node a line. -/
def periodBounds214 : List ℕ := [
  0x0000c1234850a6cb, 0x0000c123485d3a63, 0x00000042cc8980df, 0x00000000006e3ab0,
  0x0000c39be392cf5f, 0x0000c39be39f62f7, 0x00000044ae8a1cd3, 0x00000000007019b2,
  0x0000c61bc546a7fa, 0x0000c61bc5533b92, 0x000000469f88aa0f, 0x0000000000720cd4,
  0x0000c8a2d762fc16, 0x0000c8a2d76f8fae, 0x00000048a007770f, 0x0000000000741572,
  0x0000cb310486dc5a, 0x0000cb3104936ff2, 0x0000004ab08d8930, 0x00000000007634ee,
  0x0000cdc647b161d2, 0x0000cdc647bdf56a, 0x0000004cd1a6ec55, 0x0000000000786c92,
  0x0000d062b8ae21dd, 0x0000d062b8bab575, 0x0000004f03e50730, 0x00000000007abd83,
  0x0000d30692578938, 0x0000d30692641cd0, 0x0000005147deed65, 0x00000000007d28bb,
  0x0000d5b231263934, 0x0000d5b23132cccc, 0x000000539e31a96a, 0x00000000007faf0c,
  0x0000d8660a382422, 0x0000d8660a44b7ba, 0x0000005607807a4f, 0x0000000000825135,
  0x0000db229caab76e, 0x0000db229cb74b06, 0x00000058847504c7, 0x0000000000850ff8,
  0x0000dde8606f889d, 0x0000dde8607c1c35, 0x0000005b15bf7a41, 0x000000000087ec3e,
  0x0000e0b7b65f7105, 0x0000e0b7b66c049d, 0x0000005dbc16bbb2, 0x00000000008ae72b,
  0x0000e390dd1899c7, 0x0000e390dd252d5f, 0x0000006078387f97, 0x00000000008e0235,
  0x0000e673ed332193, 0x0000e673ed3fb52b, 0x000000634ae982d0, 0x0000000000913f28,
  0x0000e960ddc4007a, 0x0000e960ddd09412, 0x0000006634f5ca65, 0x000000000094a01b,
  0x0000ec579054f056, 0x0000ec57906183ee, 0x000000693730f996, 0x000000000098275c,
  0x0000ef57e1cefd25, 0x0000ef57e1db90bd, 0x0000006c5276bbcc, 0x00000000009bd753,
  0x0000f261bcb20429, 0x0000f261bcbe97c1, 0x0000006f87ab3e8e, 0x00000000009fb25d,
  0x0000f57528991ca6, 0x0000f57528a5b03f, 0x00000072d7bbb4c1, 0x0000000000a3bab5,
  0x0000f89253935f39, 0x0000f892539ff2d1, 0x00000076439edb23, 0x0000000000a7f266,
  0x0000fbb993287334, 0x0000fbb9933506cc, 0x00000079cc557677, 0x0000000000ac5b48,
  0x0000feeb5cb131b4, 0x0000feeb5cbdc54c, 0x0000007d72eac615, 0x0000000000b0f718,
  0x0001022836981854, 0x0001022836a4abec, 0x000000813874e91f, 0x0000000000b5c792,
  0x00010570a5ad3676, 0x00010570a5b9ca0e, 0x000000851e1538a3, 0x0000000000bacea1,
  0x000108c51aa1c36c, 0x000108c51aae5704, 0x0000008924f89cbb, 0x0000000000c00e7e,
  0x00010c25e3c3aba0, 0x00010c25e3d03f38, 0x0000008d4e57e531, 0x0000000000c589d5,
  0x00010f93262e8ffc, 0x00010f93263b2394, 0x000000919b782f08, 0x0000000000cb43d1,
  0x0001130ce00daab7, 0x0001130ce01a3e50, 0x000000960dab5f06, 0x0000000000d1401d,
  0x00011692f3904c22, 0x00011692f39cdfba, 0x0000009aa650b663, 0x0000000000d782c9,
  0x00011a253846205a, 0x00011a253852b3f2, 0x0000009f66d582a9, 0x0000000000de1025,
  0x00011dc38f25314e, 0x00011dc38f31c4e6, 0x000000a450b5e552, 0x0000000000e4ec9d]

/-- The node `a = 6848` passes its test. -/
theorem periodNodeOk_node6848 : periodNodeOk periodBounds214 6848 = true := by
  cega

/-- The node `a = 6849` passes its test. -/
theorem periodNodeOk_node6849 : periodNodeOk periodBounds214 6849 = true := by
  cega

/-- The node `a = 6850` passes its test. -/
theorem periodNodeOk_node6850 : periodNodeOk periodBounds214 6850 = true := by
  cega

/-- The node `a = 6851` passes its test. -/
theorem periodNodeOk_node6851 : periodNodeOk periodBounds214 6851 = true := by
  cega

/-- The node `a = 6852` passes its test. -/
theorem periodNodeOk_node6852 : periodNodeOk periodBounds214 6852 = true := by
  cega

/-- The node `a = 6853` passes its test. -/
theorem periodNodeOk_node6853 : periodNodeOk periodBounds214 6853 = true := by
  cega

/-- The node `a = 6854` passes its test. -/
theorem periodNodeOk_node6854 : periodNodeOk periodBounds214 6854 = true := by
  cega

/-- The node `a = 6855` passes its test. -/
theorem periodNodeOk_node6855 : periodNodeOk periodBounds214 6855 = true := by
  cega

/-- The node `a = 6856` passes its test. -/
theorem periodNodeOk_node6856 : periodNodeOk periodBounds214 6856 = true := by
  cega

/-- The node `a = 6857` passes its test. -/
theorem periodNodeOk_node6857 : periodNodeOk periodBounds214 6857 = true := by
  cega

/-- The node `a = 6858` passes its test. -/
theorem periodNodeOk_node6858 : periodNodeOk periodBounds214 6858 = true := by
  cega

/-- The node `a = 6859` passes its test. -/
theorem periodNodeOk_node6859 : periodNodeOk periodBounds214 6859 = true := by
  cega

/-- The node `a = 6860` passes its test. -/
theorem periodNodeOk_node6860 : periodNodeOk periodBounds214 6860 = true := by
  cega

/-- The node `a = 6861` passes its test. -/
theorem periodNodeOk_node6861 : periodNodeOk periodBounds214 6861 = true := by
  cega

/-- The node `a = 6862` passes its test. -/
theorem periodNodeOk_node6862 : periodNodeOk periodBounds214 6862 = true := by
  cega

/-- The node `a = 6863` passes its test. -/
theorem periodNodeOk_node6863 : periodNodeOk periodBounds214 6863 = true := by
  cega

/-- The node `a = 6864` passes its test. -/
theorem periodNodeOk_node6864 : periodNodeOk periodBounds214 6864 = true := by
  cega

/-- The node `a = 6865` passes its test. -/
theorem periodNodeOk_node6865 : periodNodeOk periodBounds214 6865 = true := by
  cega

/-- The node `a = 6866` passes its test. -/
theorem periodNodeOk_node6866 : periodNodeOk periodBounds214 6866 = true := by
  cega

/-- The node `a = 6867` passes its test. -/
theorem periodNodeOk_node6867 : periodNodeOk periodBounds214 6867 = true := by
  cega

/-- The node `a = 6868` passes its test. -/
theorem periodNodeOk_node6868 : periodNodeOk periodBounds214 6868 = true := by
  cega

/-- The node `a = 6869` passes its test. -/
theorem periodNodeOk_node6869 : periodNodeOk periodBounds214 6869 = true := by
  cega

/-- The node `a = 6870` passes its test. -/
theorem periodNodeOk_node6870 : periodNodeOk periodBounds214 6870 = true := by
  cega

/-- The node `a = 6871` passes its test. -/
theorem periodNodeOk_node6871 : periodNodeOk periodBounds214 6871 = true := by
  cega

/-- The node `a = 6872` passes its test. -/
theorem periodNodeOk_node6872 : periodNodeOk periodBounds214 6872 = true := by
  cega

/-- The node `a = 6873` passes its test. -/
theorem periodNodeOk_node6873 : periodNodeOk periodBounds214 6873 = true := by
  cega

/-- The node `a = 6874` passes its test. -/
theorem periodNodeOk_node6874 : periodNodeOk periodBounds214 6874 = true := by
  cega

/-- The node `a = 6875` passes its test. -/
theorem periodNodeOk_node6875 : periodNodeOk periodBounds214 6875 = true := by
  cega

/-- The node `a = 6876` passes its test. -/
theorem periodNodeOk_node6876 : periodNodeOk periodBounds214 6876 = true := by
  cega

/-- The node `a = 6877` passes its test. -/
theorem periodNodeOk_node6877 : periodNodeOk periodBounds214 6877 = true := by
  cega

/-- The node `a = 6878` passes its test. -/
theorem periodNodeOk_node6878 : periodNodeOk periodBounds214 6878 = true := by
  cega

/-- The node `a = 6879` passes its test. -/
theorem periodNodeOk_node6879 : periodNodeOk periodBounds214 6879 = true := by
  cega

/-- The nodes `6848 ≤ a ≤ 6879` pass their tests. -/
theorem periodNodeOk_block214 (a : ℕ) (h₁ : 6848 ≤ a) (h₂ : a < 6880) :
    periodNodeOk periodBounds214 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6848, periodNodeOk_node6849, periodNodeOk_node6850, periodNodeOk_node6851,
    periodNodeOk_node6852, periodNodeOk_node6853, periodNodeOk_node6854, periodNodeOk_node6855,
    periodNodeOk_node6856, periodNodeOk_node6857, periodNodeOk_node6858, periodNodeOk_node6859,
    periodNodeOk_node6860, periodNodeOk_node6861, periodNodeOk_node6862, periodNodeOk_node6863,
    periodNodeOk_node6864, periodNodeOk_node6865, periodNodeOk_node6866, periodNodeOk_node6867,
    periodNodeOk_node6868, periodNodeOk_node6869, periodNodeOk_node6870, periodNodeOk_node6871,
    periodNodeOk_node6872, periodNodeOk_node6873, periodNodeOk_node6874, periodNodeOk_node6875,
    periodNodeOk_node6876, periodNodeOk_node6877, periodNodeOk_node6878, periodNodeOk_node6879]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
