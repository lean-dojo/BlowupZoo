/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes20
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1024 to 1055 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1024 ≤ a ≤ 1055`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `20` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds32`: the stored words of the 32 nodes.
* `periodNodeOk_node1024` to `periodNodeOk_node1055`: one node each.
* `periodNodeOk_block32`: the 32 nodes together.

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

/-- The stored words of the nodes `1024` to `1055`: four words of 64 bits a node, a node a line. -/
def periodBounds32 : List ℕ := [
  0x00006eaa1d175e01, 0x00006eaa1d23f199, 0x0000a28ec463a4bb, 0x0000001f497c364e,
  0x00006bf1134bc0bb, 0x00006bf113585453, 0x000096711f5791dc, 0x00000015c3eab348,
  0x00006941f09fafab, 0x00006941f0ac4343, 0x00008b7934f24e15, 0x0000000ef33012bf,
  0x0000669d6d68f6ea, 0x0000669d6d758a82, 0x0000818586abafcd, 0x0000000a23467910,
  0x0000640430ac4167, 0x0000640430b8d4ff, 0x00007878d2a0c589, 0x00000006cad9f12d,
  0x00006176cfae22d6, 0x00006176cfbab66e, 0x0000703988b96d29, 0x000000048221a271,
  0x00005ef5cb133510, 0x00005ef5cb1fc8a8, 0x000068b14fcefcba, 0x00000002fb71e644,
  0x00005c818ae93b5b, 0x00005c818af5cef3, 0x000061cc9999f29a, 0x00000001fd43cde9,
  0x00005a1a5b16deed, 0x00005a1a5b237285, 0x00005b7a441598eb, 0x000000015d74dcc0,
  0x000057c0697cfb80, 0x000057c069898f18, 0x000055ab47036902, 0x00000000fd8896e4,
  0x00005573c69d031d, 0x00005573c6a996b5, 0x000050526c3fba40, 0x00000000c7bc864f,
  0x0000533468fad2e1, 0x0000533469076679, 0x00004b6411a9c6d2, 0x00000000acc6252c,
  0x0000510232d0d481, 0x0000510232dd6819, 0x000046d5f3770f75, 0x00000000a21875b3,
  0x00004edcf92b7dcb, 0x00004edcf9381163, 0x0000429efde3246d, 0x00000000a094d229,
  0x00004cc48b352033, 0x00004cc48b41b3cb, 0x00003eb72546fb87, 0x00000000a38f9872,
  0x00004ab8b872050e, 0x00004ab8b87e98a6, 0x00003b1743bcf109, 0x00000000a815c00b,
  0x000048b954e8424f, 0x000048b954f4d5e7, 0x000037b8fb8f7c88, 0x00000000ac642cd9,
  0x000046c63aa22282, 0x000046c63aaeb61a, 0x000034969dc7fa29, 0x00000000af84b8aa,
  0x000044df488c0de3, 0x000044df4898a17b, 0x000031ab144862f8, 0x00000000b10787bc,
  0x000043045f3ddd42, 0x000043045f4a70da, 0x00002ef1ceee4fa0, 0x00000000b0d15b87,
  0x000041355ca9c199, 0x000041355cb65531, 0x00002c66b34f25b3, 0x00000000aef94af8,
  0x00003f7217d89cf9, 0x00003f7217e53091, 0x00002a060eacea34, 0x00000000abb1a18a,
  0x00003dba5dc56c89, 0x00003dba5dd20021, 0x000027cc89d0fd53, 0x00000000a738b5e1,
  0x00003c0df0191fe4, 0x00003c0df025b37c, 0x000025b71e861a21, 0x00000000a1cf5ae3,
  0x00003a6c861439fa, 0x00003a6c8620cd92, 0x000023c30e757813, 0x000000009bb32f76,
  0x000038d5cf76f410, 0x000038d5cf8387a8, 0x000021eddb33fc73, 0x00000000951b8b15,
  0x0000374978cc9e70, 0x0000374978d93208, 0x000020353f5426e8, 0x000000008e382140,
  0x000035c7303752cd, 0x000035c73043e665, 0x00001e972857f1c7, 0x000000008730b9af,
  0x0000344ea9c22fd2, 0x0000344ea9cec36a, 0x00001d11b1636098, 0x0000000080258d42,
  0x000032dfa25e5d3f, 0x000032dfa26af0d7, 0x00001ba31e9513c4, 0x00000000792ffc13,
  0x00003179e0fc40a0, 0x00003179e108d438, 0x00001a49d8ee14de, 0x0000000072636af8,
  0x0000301d359e40c3, 0x0000301d35aad45b, 0x000019046ab54e79, 0x000000006bce2964]

/-- The node `a = 1024` passes its test. -/
theorem periodNodeOk_node1024 : periodNodeOk periodBounds32 1024 = true := by
  cega

/-- The node `a = 1025` passes its test. -/
theorem periodNodeOk_node1025 : periodNodeOk periodBounds32 1025 = true := by
  cega

/-- The node `a = 1026` passes its test. -/
theorem periodNodeOk_node1026 : periodNodeOk periodBounds32 1026 = true := by
  cega

/-- The node `a = 1027` passes its test. -/
theorem periodNodeOk_node1027 : periodNodeOk periodBounds32 1027 = true := by
  cega

/-- The node `a = 1028` passes its test. -/
theorem periodNodeOk_node1028 : periodNodeOk periodBounds32 1028 = true := by
  cega

/-- The node `a = 1029` passes its test. -/
theorem periodNodeOk_node1029 : periodNodeOk periodBounds32 1029 = true := by
  cega

/-- The node `a = 1030` passes its test. -/
theorem periodNodeOk_node1030 : periodNodeOk periodBounds32 1030 = true := by
  cega

/-- The node `a = 1031` passes its test. -/
theorem periodNodeOk_node1031 : periodNodeOk periodBounds32 1031 = true := by
  cega

/-- The node `a = 1032` passes its test. -/
theorem periodNodeOk_node1032 : periodNodeOk periodBounds32 1032 = true := by
  cega

/-- The node `a = 1033` passes its test. -/
theorem periodNodeOk_node1033 : periodNodeOk periodBounds32 1033 = true := by
  cega

/-- The node `a = 1034` passes its test. -/
theorem periodNodeOk_node1034 : periodNodeOk periodBounds32 1034 = true := by
  cega

/-- The node `a = 1035` passes its test. -/
theorem periodNodeOk_node1035 : periodNodeOk periodBounds32 1035 = true := by
  cega

/-- The node `a = 1036` passes its test. -/
theorem periodNodeOk_node1036 : periodNodeOk periodBounds32 1036 = true := by
  cega

/-- The node `a = 1037` passes its test. -/
theorem periodNodeOk_node1037 : periodNodeOk periodBounds32 1037 = true := by
  cega

/-- The node `a = 1038` passes its test. -/
theorem periodNodeOk_node1038 : periodNodeOk periodBounds32 1038 = true := by
  cega

/-- The node `a = 1039` passes its test. -/
theorem periodNodeOk_node1039 : periodNodeOk periodBounds32 1039 = true := by
  cega

/-- The node `a = 1040` passes its test. -/
theorem periodNodeOk_node1040 : periodNodeOk periodBounds32 1040 = true := by
  cega

/-- The node `a = 1041` passes its test. -/
theorem periodNodeOk_node1041 : periodNodeOk periodBounds32 1041 = true := by
  cega

/-- The node `a = 1042` passes its test. -/
theorem periodNodeOk_node1042 : periodNodeOk periodBounds32 1042 = true := by
  cega

/-- The node `a = 1043` passes its test. -/
theorem periodNodeOk_node1043 : periodNodeOk periodBounds32 1043 = true := by
  cega

/-- The node `a = 1044` passes its test. -/
theorem periodNodeOk_node1044 : periodNodeOk periodBounds32 1044 = true := by
  cega

/-- The node `a = 1045` passes its test. -/
theorem periodNodeOk_node1045 : periodNodeOk periodBounds32 1045 = true := by
  cega

/-- The node `a = 1046` passes its test. -/
theorem periodNodeOk_node1046 : periodNodeOk periodBounds32 1046 = true := by
  cega

/-- The node `a = 1047` passes its test. -/
theorem periodNodeOk_node1047 : periodNodeOk periodBounds32 1047 = true := by
  cega

/-- The node `a = 1048` passes its test. -/
theorem periodNodeOk_node1048 : periodNodeOk periodBounds32 1048 = true := by
  cega

/-- The node `a = 1049` passes its test. -/
theorem periodNodeOk_node1049 : periodNodeOk periodBounds32 1049 = true := by
  cega

/-- The node `a = 1050` passes its test. -/
theorem periodNodeOk_node1050 : periodNodeOk periodBounds32 1050 = true := by
  cega

/-- The node `a = 1051` passes its test. -/
theorem periodNodeOk_node1051 : periodNodeOk periodBounds32 1051 = true := by
  cega

/-- The node `a = 1052` passes its test. -/
theorem periodNodeOk_node1052 : periodNodeOk periodBounds32 1052 = true := by
  cega

/-- The node `a = 1053` passes its test. -/
theorem periodNodeOk_node1053 : periodNodeOk periodBounds32 1053 = true := by
  cega

/-- The node `a = 1054` passes its test. -/
theorem periodNodeOk_node1054 : periodNodeOk periodBounds32 1054 = true := by
  cega

/-- The node `a = 1055` passes its test. -/
theorem periodNodeOk_node1055 : periodNodeOk periodBounds32 1055 = true := by
  cega

/-- The nodes `1024 ≤ a ≤ 1055` pass their tests. -/
theorem periodNodeOk_block32 (a : ℕ) (h₁ : 1024 ≤ a) (h₂ : a < 1056) :
    periodNodeOk periodBounds32 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1024, periodNodeOk_node1025, periodNodeOk_node1026, periodNodeOk_node1027,
    periodNodeOk_node1028, periodNodeOk_node1029, periodNodeOk_node1030, periodNodeOk_node1031,
    periodNodeOk_node1032, periodNodeOk_node1033, periodNodeOk_node1034, periodNodeOk_node1035,
    periodNodeOk_node1036, periodNodeOk_node1037, periodNodeOk_node1038, periodNodeOk_node1039,
    periodNodeOk_node1040, periodNodeOk_node1041, periodNodeOk_node1042, periodNodeOk_node1043,
    periodNodeOk_node1044, periodNodeOk_node1045, periodNodeOk_node1046, periodNodeOk_node1047,
    periodNodeOk_node1048, periodNodeOk_node1049, periodNodeOk_node1050, periodNodeOk_node1051,
    periodNodeOk_node1052, periodNodeOk_node1053, periodNodeOk_node1054, periodNodeOk_node1055]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
