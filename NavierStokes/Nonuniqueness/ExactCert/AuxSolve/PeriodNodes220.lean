/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes208
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7040 to 7071 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7040 ≤ a ≤ 7071`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `208` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds220`: the stored words of the 32 nodes.
* `periodNodeOk_node7040` to `periodNodeOk_node7071`: one node each.
* `periodNodeOk_block220`: the 32 nodes together.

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

/-- The stored words of the nodes `7040` to `7071`: four words of 64 bits a node, a node a line. -/
def periodBounds220 : List ℕ := [
  0x00125c508378a191, 0x00125c5083853529, 0x000fa0c7eb9b1080, 0x0000ac68c442c282,
  0x00131f03d3accad2, 0x00131f03d3b95e6a, 0x00113f847575ed27, 0x0000c20265ea6ccc,
  0x0013eff340bc929f, 0x0013eff340c92637, 0x0012f9b2a542a852, 0x0000d8fc25c34abb,
  0x0014d0a804c7fc15, 0x0014d0a804d48fad, 0x0014ce0f4ff90d77, 0x0000f13697af44dc,
  0x0015c2cd5b31960c, 0x0015c2cd5b3e29a4, 0x0016bac67390a775, 0x00010a8a1a98032b,
  0x0016c82dd0a5afe5, 0x0016c82dd0b2437d, 0x0018bd6e9fd38684, 0x000124c767f951b0,
  0x0017e2af3f84cecd, 0x0017e2af3f916265, 0x001ad308a1f4c6c7, 0x00013fb87f5d96cf,
  0x0019144d7cfe5232, 0x0019144d7d0ae5ca, 0x001cf803f10c0554, 0x00015b21eba8acb6,
  0x001a5f13c6e278ea, 0x001a5f13c6ef0c82, 0x001f28482d770e7a, 0x000176c45ab1cfb6,
  0x001bc5150ac2b31e, 0x001bc5150acf46b6, 0x00215f43cf897ba8, 0x0001925e7a3ce1ab,
  0x001d486324a382f9, 0x001d486324b01691, 0x002397ffe555c115, 0x0001adaf0843c136,
  0x001eeb0537a004b2, 0x001eeb0537ac984a, 0x0025cd387efda133, 0x0001c877001bf1d3,
  0x0020aeed4779804e, 0x0020aeed478613e6, 0x0027f97928b3b724, 0x0001e27bcac03011,
  0x002295ed414ebc54, 0x002295ed415b4fec, 0x002a173c959c5db2, 0x0001fb8956b67ec2,
  0x0024a1abad21cf05, 0x0024a1abad2e629e, 0x002c210e6b3a8cd4, 0x00021373fbeedc92,
  0x0026d398518f19ec, 0x0026d398519bad84, 0x002e11adf5e5a393, 0x00022a1a11a9fc90,
  0x00292ce125862a9e, 0x00292ce12592be36, 0x002fe430770de32e, 0x00023f651ff1b374,
  0x002bae67fd9df8b4, 0x002bae67fdaa8c4c, 0x00319421b7fe49a3, 0x0002534a9b3f59c7,
  0x002e58b96f443a0f, 0x002e58b96f50cda7, 0x00331da19842c530, 0x000265cc1f4427ca,
  0x00312c0566e9aadc, 0x00312c0566f63e74, 0x00347d7d6d7a6999, 0x000276f724f3e2c4,
  0x00342819e3d82ed6, 0x00342819e3e4c26e, 0x0035b144396a3956, 0x000286e4376e7800,
  0x00374c603326fab5, 0x00374c6033338e4d, 0x0036b754f7ae2faf, 0x000295b5b2a4c355,
  0x003a97dcdcab1d06, 0x003a97dcdcb7b09e, 0x00378ee68a8583fe, 0x0002a3961d102826,
  0x003e093245159b85, 0x003e093245222f1d, 0x0038380919655e52, 0x0002b0b63315bba8,
  0x00419ea5d628531a, 0x00419ea5d634e6b2, 0x0038b3a0ff73abb1, 0x0002bd4abe5a829e,
  0x00455627507a8496, 0x004556275087182e, 0x0039035baf295bc2, 0x0002c98a553054b7,
  0x00492d59c8829468, 0x00492d59c88f2800, 0x0039299f2f026d6f, 0x0002d5ab1e4b4de9,
  0x004d219dbf367f20, 0x004d219dbf4312b8, 0x003929750605a8d4, 0x0002e1e0b3364577,
  0x0051301bc70dca12, 0x0051301bc71a5daa, 0x0039067193c74285, 0x0002ee5a38bc2987,
  0x005555cf367d70aa, 0x005555cf368a0442, 0x0038c498e53365ac, 0x0002fb40c00a32a1,
  0x00598f9084230b8a, 0x00598f90842f9f22, 0x003868421de26e73, 0x000308b5fe130332,
  0x005dda1f0804b3a4, 0x005dda1f0811473c, 0x0037f5fa85f8cb63, 0x000316d361234417]

/-- The node `a = 7040` passes its test. -/
theorem periodNodeOk_node7040 : periodNodeOk periodBounds220 7040 = true := by
  cega

/-- The node `a = 7041` passes its test. -/
theorem periodNodeOk_node7041 : periodNodeOk periodBounds220 7041 = true := by
  cega

/-- The node `a = 7042` passes its test. -/
theorem periodNodeOk_node7042 : periodNodeOk periodBounds220 7042 = true := by
  cega

/-- The node `a = 7043` passes its test. -/
theorem periodNodeOk_node7043 : periodNodeOk periodBounds220 7043 = true := by
  cega

/-- The node `a = 7044` passes its test. -/
theorem periodNodeOk_node7044 : periodNodeOk periodBounds220 7044 = true := by
  cega

/-- The node `a = 7045` passes its test. -/
theorem periodNodeOk_node7045 : periodNodeOk periodBounds220 7045 = true := by
  cega

/-- The node `a = 7046` passes its test. -/
theorem periodNodeOk_node7046 : periodNodeOk periodBounds220 7046 = true := by
  cega

/-- The node `a = 7047` passes its test. -/
theorem periodNodeOk_node7047 : periodNodeOk periodBounds220 7047 = true := by
  cega

/-- The node `a = 7048` passes its test. -/
theorem periodNodeOk_node7048 : periodNodeOk periodBounds220 7048 = true := by
  cega

/-- The node `a = 7049` passes its test. -/
theorem periodNodeOk_node7049 : periodNodeOk periodBounds220 7049 = true := by
  cega

/-- The node `a = 7050` passes its test. -/
theorem periodNodeOk_node7050 : periodNodeOk periodBounds220 7050 = true := by
  cega

/-- The node `a = 7051` passes its test. -/
theorem periodNodeOk_node7051 : periodNodeOk periodBounds220 7051 = true := by
  cega

/-- The node `a = 7052` passes its test. -/
theorem periodNodeOk_node7052 : periodNodeOk periodBounds220 7052 = true := by
  cega

/-- The node `a = 7053` passes its test. -/
theorem periodNodeOk_node7053 : periodNodeOk periodBounds220 7053 = true := by
  cega

/-- The node `a = 7054` passes its test. -/
theorem periodNodeOk_node7054 : periodNodeOk periodBounds220 7054 = true := by
  cega

/-- The node `a = 7055` passes its test. -/
theorem periodNodeOk_node7055 : periodNodeOk periodBounds220 7055 = true := by
  cega

/-- The node `a = 7056` passes its test. -/
theorem periodNodeOk_node7056 : periodNodeOk periodBounds220 7056 = true := by
  cega

/-- The node `a = 7057` passes its test. -/
theorem periodNodeOk_node7057 : periodNodeOk periodBounds220 7057 = true := by
  cega

/-- The node `a = 7058` passes its test. -/
theorem periodNodeOk_node7058 : periodNodeOk periodBounds220 7058 = true := by
  cega

/-- The node `a = 7059` passes its test. -/
theorem periodNodeOk_node7059 : periodNodeOk periodBounds220 7059 = true := by
  cega

/-- The node `a = 7060` passes its test. -/
theorem periodNodeOk_node7060 : periodNodeOk periodBounds220 7060 = true := by
  cega

/-- The node `a = 7061` passes its test. -/
theorem periodNodeOk_node7061 : periodNodeOk periodBounds220 7061 = true := by
  cega

/-- The node `a = 7062` passes its test. -/
theorem periodNodeOk_node7062 : periodNodeOk periodBounds220 7062 = true := by
  cega

/-- The node `a = 7063` passes its test. -/
theorem periodNodeOk_node7063 : periodNodeOk periodBounds220 7063 = true := by
  cega

/-- The node `a = 7064` passes its test. -/
theorem periodNodeOk_node7064 : periodNodeOk periodBounds220 7064 = true := by
  cega

/-- The node `a = 7065` passes its test. -/
theorem periodNodeOk_node7065 : periodNodeOk periodBounds220 7065 = true := by
  cega

/-- The node `a = 7066` passes its test. -/
theorem periodNodeOk_node7066 : periodNodeOk periodBounds220 7066 = true := by
  cega

/-- The node `a = 7067` passes its test. -/
theorem periodNodeOk_node7067 : periodNodeOk periodBounds220 7067 = true := by
  cega

/-- The node `a = 7068` passes its test. -/
theorem periodNodeOk_node7068 : periodNodeOk periodBounds220 7068 = true := by
  cega

/-- The node `a = 7069` passes its test. -/
theorem periodNodeOk_node7069 : periodNodeOk periodBounds220 7069 = true := by
  cega

/-- The node `a = 7070` passes its test. -/
theorem periodNodeOk_node7070 : periodNodeOk periodBounds220 7070 = true := by
  cega

/-- The node `a = 7071` passes its test. -/
theorem periodNodeOk_node7071 : periodNodeOk periodBounds220 7071 = true := by
  cega

/-- The nodes `7040 ≤ a ≤ 7071` pass their tests. -/
theorem periodNodeOk_block220 (a : ℕ) (h₁ : 7040 ≤ a) (h₂ : a < 7072) :
    periodNodeOk periodBounds220 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7040, periodNodeOk_node7041, periodNodeOk_node7042, periodNodeOk_node7043,
    periodNodeOk_node7044, periodNodeOk_node7045, periodNodeOk_node7046, periodNodeOk_node7047,
    periodNodeOk_node7048, periodNodeOk_node7049, periodNodeOk_node7050, periodNodeOk_node7051,
    periodNodeOk_node7052, periodNodeOk_node7053, periodNodeOk_node7054, periodNodeOk_node7055,
    periodNodeOk_node7056, periodNodeOk_node7057, periodNodeOk_node7058, periodNodeOk_node7059,
    periodNodeOk_node7060, periodNodeOk_node7061, periodNodeOk_node7062, periodNodeOk_node7063,
    periodNodeOk_node7064, periodNodeOk_node7065, periodNodeOk_node7066, periodNodeOk_node7067,
    periodNodeOk_node7068, periodNodeOk_node7069, periodNodeOk_node7070, periodNodeOk_node7071]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
