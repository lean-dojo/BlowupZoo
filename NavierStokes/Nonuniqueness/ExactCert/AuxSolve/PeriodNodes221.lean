/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes209
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7072 to 7103 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7072 ≤ a ≤ 7103`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `209` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds221`: the stored words of the 32 nodes.
* `periodNodeOk_node7072` to `periodNodeOk_node7103`: one node each.
* `periodNodeOk_block221`: the 32 nodes together.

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

/-- The stored words of the nodes `7072` to `7103`: four words of 64 bits a node, a node a line. -/
def periodBounds221 : List ℕ := [
  0x00623229f9cc46f9, 0x00623229f9d8da91, 0x0037726938779a05, 0x000325a98710108e,
  0x006694589892312c, 0x00669458989ec4c4, 0x0036e2344fdc733a, 0x00033540114d1229,
  0x006afd51734bf2ec, 0x006afd5173588684, 0x003649e849cb4f7e, 0x00034595cfd6e4e3,
  0x006f69c0ca1f12d6, 0x006f69c0ca2ba66e, 0x0035ade23122d25f, 0x000356a1386a4895,
  0x0073d65dfc4bf4f6, 0x0073d65dfc58888e, 0x0035123cf30e41ca, 0x000368511d151fe6,
  0x00783feff14dd7fc, 0x00783feff15a6b94, 0x00347ac219de156e, 0x00037a8d93cf0e9e,
  0x007ca3506b647a2a, 0x007ca3506b710dc2, 0x0033eade01ad6721, 0x00038d3900641b22,
  0x0080fd6e39b184c2, 0x0080fd6e39be185a, 0x0033659778a2bd7c, 0x0003a0313273a748,
  0x00854b4e51729f5f, 0x00854b4e517f32f7, 0x0032ed8a9feaa57a, 0x0003b3508a6e809d,
  0x00898a0beea70ee1, 0x00898a0beeb3a279, 0x003284e6cbe08519, 0x0003c66f1a2799f4,
  0x008db6d7f7fb01e2, 0x008db6d7f807957a, 0x00322d6f11451481, 0x0003d963b783c205,
  0x0091cef7fa099b5f, 0x0091cef7fa162ef7, 0x0031e87d2297751b, 0x0003ec04f9f07090,
  0x0095cfc51ceb2cbe, 0x0095cfc51cf7c056, 0x0031b7061b197090, 0x0003fe2a1d61f8a0,
  0x0099b6ab78483f80, 0x0099b6ab7854d318, 0x003199a0d4021e93, 0x00040fabc78f87f1,
  0x009d812a1c554e0a, 0x009d812a1c61e1a2, 0x0031908d6317e082, 0x00042064ade16b07,
  0x00a12cd40afeda5d, 0x00a12cd40b0b6df5, 0x00319bbd678b4c33, 0x000430321bfe884f,
  0x00a4b75238de53dc, 0x00a4b75238eae774, 0x0031badcd1b1bd2b, 0x00043ef45c12d408,
  0x00a81e6687cea68f, 0x00a81e6687db3a27, 0x0031ed5adb73c9c5, 0x00044c8f02c9ba43,
  0x00ab5fef8bef9aed, 0x00ab5fef8bfc2e85, 0x00323272f14dbcfd, 0x000458e92191eb74,
  0x00ae79ecd5295846, 0x00ae79ecd535ebde, 0x00328935561c3c31, 0x000463ed621b9c71,
  0x00b16a836df1247c, 0x00b16a836dfdb814, 0x0032f08f563534bf, 0x00046d8a0e290797,
  0x00b43002444fea47, 0x00b43002445c7ddf, 0x00336752e82c48df, 0x000475b106c576d6,
  0x00b6c8e64140ddcd, 0x00b6c8e6414d7165, 0x0033ec3da2dec1fd, 0x00047c57add3d643,
  0x00b933dde7a397af, 0x00b933dde7b02b47, 0x00347dfef8d3d861, 0x00048176c4ac8189,
  0x00bb6fcc699e8256, 0x00bb6fcc69ab15ee, 0x00351b3db0887514, 0x0004850a423b327e,
  0x00bd7bcc346d2099, 0x00bd7bcc3479b431, 0x0035c29c97d33406, 0x0004871122c0c7f4,
  0x00bf5730fbed6f9b, 0x00bf5730fbfa0333, 0x003672be7629f54a, 0x0004878d330ea0af,
  0x00c101894feb05fb, 0x00c101894ff79993, 0x00372a494638d2c1, 0x00048682d8c69d9f,
  0x00c27a9fbe9f4bfd, 0x00c27a9fbeabdf95, 0x0037e7e8c2f3be4a, 0x000483f8d8e64ef6,
  0x00c3c27b7d606f10, 0x00c3c27b7d6d02a8, 0x0038aa5057256511, 0x00047ff81da6f221,
  0x00c4d9608601084a, 0x00c4d960860d9be2, 0x0039703c80879bb5, 0x00047a8b7c87644e,
  0x00c5bfcf108e663c, 0x00c5bfcf109af9d4, 0x003a3873b8bd8b84, 0x000473bf7d28f132]

/-- The node `a = 7072` passes its test. -/
theorem periodNodeOk_node7072 : periodNodeOk periodBounds221 7072 = true := by
  cega

/-- The node `a = 7073` passes its test. -/
theorem periodNodeOk_node7073 : periodNodeOk periodBounds221 7073 = true := by
  cega

/-- The node `a = 7074` passes its test. -/
theorem periodNodeOk_node7074 : periodNodeOk periodBounds221 7074 = true := by
  cega

/-- The node `a = 7075` passes its test. -/
theorem periodNodeOk_node7075 : periodNodeOk periodBounds221 7075 = true := by
  cega

/-- The node `a = 7076` passes its test. -/
theorem periodNodeOk_node7076 : periodNodeOk periodBounds221 7076 = true := by
  cega

/-- The node `a = 7077` passes its test. -/
theorem periodNodeOk_node7077 : periodNodeOk periodBounds221 7077 = true := by
  cega

/-- The node `a = 7078` passes its test. -/
theorem periodNodeOk_node7078 : periodNodeOk periodBounds221 7078 = true := by
  cega

/-- The node `a = 7079` passes its test. -/
theorem periodNodeOk_node7079 : periodNodeOk periodBounds221 7079 = true := by
  cega

/-- The node `a = 7080` passes its test. -/
theorem periodNodeOk_node7080 : periodNodeOk periodBounds221 7080 = true := by
  cega

/-- The node `a = 7081` passes its test. -/
theorem periodNodeOk_node7081 : periodNodeOk periodBounds221 7081 = true := by
  cega

/-- The node `a = 7082` passes its test. -/
theorem periodNodeOk_node7082 : periodNodeOk periodBounds221 7082 = true := by
  cega

/-- The node `a = 7083` passes its test. -/
theorem periodNodeOk_node7083 : periodNodeOk periodBounds221 7083 = true := by
  cega

/-- The node `a = 7084` passes its test. -/
theorem periodNodeOk_node7084 : periodNodeOk periodBounds221 7084 = true := by
  cega

/-- The node `a = 7085` passes its test. -/
theorem periodNodeOk_node7085 : periodNodeOk periodBounds221 7085 = true := by
  cega

/-- The node `a = 7086` passes its test. -/
theorem periodNodeOk_node7086 : periodNodeOk periodBounds221 7086 = true := by
  cega

/-- The node `a = 7087` passes its test. -/
theorem periodNodeOk_node7087 : periodNodeOk periodBounds221 7087 = true := by
  cega

/-- The node `a = 7088` passes its test. -/
theorem periodNodeOk_node7088 : periodNodeOk periodBounds221 7088 = true := by
  cega

/-- The node `a = 7089` passes its test. -/
theorem periodNodeOk_node7089 : periodNodeOk periodBounds221 7089 = true := by
  cega

/-- The node `a = 7090` passes its test. -/
theorem periodNodeOk_node7090 : periodNodeOk periodBounds221 7090 = true := by
  cega

/-- The node `a = 7091` passes its test. -/
theorem periodNodeOk_node7091 : periodNodeOk periodBounds221 7091 = true := by
  cega

/-- The node `a = 7092` passes its test. -/
theorem periodNodeOk_node7092 : periodNodeOk periodBounds221 7092 = true := by
  cega

/-- The node `a = 7093` passes its test. -/
theorem periodNodeOk_node7093 : periodNodeOk periodBounds221 7093 = true := by
  cega

/-- The node `a = 7094` passes its test. -/
theorem periodNodeOk_node7094 : periodNodeOk periodBounds221 7094 = true := by
  cega

/-- The node `a = 7095` passes its test. -/
theorem periodNodeOk_node7095 : periodNodeOk periodBounds221 7095 = true := by
  cega

/-- The node `a = 7096` passes its test. -/
theorem periodNodeOk_node7096 : periodNodeOk periodBounds221 7096 = true := by
  cega

/-- The node `a = 7097` passes its test. -/
theorem periodNodeOk_node7097 : periodNodeOk periodBounds221 7097 = true := by
  cega

/-- The node `a = 7098` passes its test. -/
theorem periodNodeOk_node7098 : periodNodeOk periodBounds221 7098 = true := by
  cega

/-- The node `a = 7099` passes its test. -/
theorem periodNodeOk_node7099 : periodNodeOk periodBounds221 7099 = true := by
  cega

/-- The node `a = 7100` passes its test. -/
theorem periodNodeOk_node7100 : periodNodeOk periodBounds221 7100 = true := by
  cega

/-- The node `a = 7101` passes its test. -/
theorem periodNodeOk_node7101 : periodNodeOk periodBounds221 7101 = true := by
  cega

/-- The node `a = 7102` passes its test. -/
theorem periodNodeOk_node7102 : periodNodeOk periodBounds221 7102 = true := by
  cega

/-- The node `a = 7103` passes its test. -/
theorem periodNodeOk_node7103 : periodNodeOk periodBounds221 7103 = true := by
  cega

/-- The nodes `7072 ≤ a ≤ 7103` pass their tests. -/
theorem periodNodeOk_block221 (a : ℕ) (h₁ : 7072 ≤ a) (h₂ : a < 7104) :
    periodNodeOk periodBounds221 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7072, periodNodeOk_node7073, periodNodeOk_node7074, periodNodeOk_node7075,
    periodNodeOk_node7076, periodNodeOk_node7077, periodNodeOk_node7078, periodNodeOk_node7079,
    periodNodeOk_node7080, periodNodeOk_node7081, periodNodeOk_node7082, periodNodeOk_node7083,
    periodNodeOk_node7084, periodNodeOk_node7085, periodNodeOk_node7086, periodNodeOk_node7087,
    periodNodeOk_node7088, periodNodeOk_node7089, periodNodeOk_node7090, periodNodeOk_node7091,
    periodNodeOk_node7092, periodNodeOk_node7093, periodNodeOk_node7094, periodNodeOk_node7095,
    periodNodeOk_node7096, periodNodeOk_node7097, periodNodeOk_node7098, periodNodeOk_node7099,
    periodNodeOk_node7100, periodNodeOk_node7101, periodNodeOk_node7102, periodNodeOk_node7103]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
