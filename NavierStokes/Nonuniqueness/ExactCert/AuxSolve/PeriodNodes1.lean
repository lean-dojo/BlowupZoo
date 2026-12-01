/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 32 to 63 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `32 ≤ a ≤ 63`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds1`: the stored words of the 32 nodes.
* `periodNodeOk_node32` to `periodNodeOk_node63`: one node each.
* `periodNodeOk_block1`: the 32 nodes together.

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

/-- The stored words of the nodes `32` to `63`: four words of 64 bits a node, a node a line. -/
def periodBounds1 : List ℕ := [
  0x004128d53c2f999f, 0x004128d53c3c2d37, 0x00000000023f2b34, 0x0000000000f11125,
  0x004450b59cbca0ce, 0x004450b59cc93466, 0x000000000276ecfa, 0x0000000000fbdb4e,
  0x004776925fffff1d, 0x00477692600c92b5, 0x0000000002b3b675, 0x0000000001071b02,
  0x004a98c0551a7ccb, 0x004a98c055271063, 0x0000000002f669cb, 0x0000000001131098,
  0x004db59e25f6378a, 0x004db59e2602cb22, 0x00000000033fe0cf, 0x00000000011ff8bc,
  0x0050cb936fadbe73, 0x0050cb936fba520b, 0x000000000390cbe9, 0x00000000012e010f,
  0x0053d90fec5c43ab, 0x0053d90fec68d743, 0x0000000003e99727, 0x00000000013d3e74,
  0x0056dc8b2123e6f8, 0x0056dc8b21307a90, 0x00000000044a5c06, 0x00000000014da717,
  0x0059d48516286809, 0x0059d4851634fba1, 0x0000000004b2e522, 0x00000000015f129d,
  0x005cbf88709c7f65, 0x005cbf8870a912fd, 0x000000000522c560, 0x0000000001714237,
  0x005f9c2dd81a306b, 0x005f9c2dd826c403, 0x0000000005997ee3, 0x000000000183efc5,
  0x006269200e9a8ca2, 0x006269200ea7203a, 0x000000000616b0e8, 0x000000000196e082,
  0x0065251fce0cd866, 0x0065251fce196bfe, 0x00000000069a40d8, 0x0000000001a9f5d2,
  0x0067cf068129a21b, 0x0067cf06813635b3, 0x000000000724737a, 0x0000000001bd372a,
  0x006a65c7411152bb, 0x006a65c7411de653, 0x0000000007b5ef83, 0x0000000001d0d24e,
  0x006ce86dfaee52c3, 0x006ce86dfafae65b, 0x00000000084fa894, 0x0000000001e51239,
  0x006f561d0e3b7261, 0x006f561d0e4805f9, 0x0000000008f2b781, 0x0000000001fa4f58,
  0x0071ae09fa3bf629, 0x0071ae09fa4889c1, 0x0000000009a028b9, 0x000000000210dd15,
  0x0073ef79d16a383f, 0x0073ef79d176cbd7, 0x000000000a58cb9e, 0x000000000228f86c,
  0x007619be324d9806, 0x007619be325a2b9e, 0x000000000b1d0d41, 0x000000000242bae4,
  0x00782c337b0e3879, 0x00782c337b1acc11, 0x000000000bece721, 0x00000000025e146f,
  0x007a2640c49be218, 0x007a2640c4a875b0, 0x000000000cc7e6d0, 0x00000000027acdf0,
  0x007c0759dcbe2347, 0x007c0759dccab6df, 0x000000000dad4e4d, 0x00000000029894ac,
  0x007dcf02f7f88b75, 0x007dcf02f8051f0d, 0x000000000e9c4712, 0x0000000002b70cdf,
  0x007f7cd54ddd897a, 0x007f7cd54dea1d12, 0x000000000f941cd8, 0x0000000002d5e77f,
  0x00811083769658a0, 0x0081108376a2ec38, 0x000000001094723a, 0x0000000002f4f5cc,
  0x008289dc58047ada, 0x008289dc58110e72, 0x00000000119d6274, 0x000000000314357c,
  0x0083e8cbc4154e9b, 0x0083e8cbc421e233, 0x0000000012af87af, 0x000000000333d254,
  0x00852d587be09206, 0x00852d587bed259e, 0x0000000013cbe416, 0x0000000003541cdc,
  0x0086579feafab600, 0x0086579feb074998, 0x0000000014f3b2cd, 0x00000000037578be,
  0x008767d06f8194d3, 0x008767d06f8e286b, 0x0000000016282b6e, 0x000000000398472a,
  0x00885e234dc684c1, 0x00885e234dd31859, 0x00000000176a4555, 0x0000000003bcd215]

/-- The node `a = 32` passes its test. -/
theorem periodNodeOk_node32 : periodNodeOk periodBounds1 32 = true := by
  cega

/-- The node `a = 33` passes its test. -/
theorem periodNodeOk_node33 : periodNodeOk periodBounds1 33 = true := by
  cega

/-- The node `a = 34` passes its test. -/
theorem periodNodeOk_node34 : periodNodeOk periodBounds1 34 = true := by
  cega

/-- The node `a = 35` passes its test. -/
theorem periodNodeOk_node35 : periodNodeOk periodBounds1 35 = true := by
  cega

/-- The node `a = 36` passes its test. -/
theorem periodNodeOk_node36 : periodNodeOk periodBounds1 36 = true := by
  cega

/-- The node `a = 37` passes its test. -/
theorem periodNodeOk_node37 : periodNodeOk periodBounds1 37 = true := by
  cega

/-- The node `a = 38` passes its test. -/
theorem periodNodeOk_node38 : periodNodeOk periodBounds1 38 = true := by
  cega

/-- The node `a = 39` passes its test. -/
theorem periodNodeOk_node39 : periodNodeOk periodBounds1 39 = true := by
  cega

/-- The node `a = 40` passes its test. -/
theorem periodNodeOk_node40 : periodNodeOk periodBounds1 40 = true := by
  cega

/-- The node `a = 41` passes its test. -/
theorem periodNodeOk_node41 : periodNodeOk periodBounds1 41 = true := by
  cega

/-- The node `a = 42` passes its test. -/
theorem periodNodeOk_node42 : periodNodeOk periodBounds1 42 = true := by
  cega

/-- The node `a = 43` passes its test. -/
theorem periodNodeOk_node43 : periodNodeOk periodBounds1 43 = true := by
  cega

/-- The node `a = 44` passes its test. -/
theorem periodNodeOk_node44 : periodNodeOk periodBounds1 44 = true := by
  cega

/-- The node `a = 45` passes its test. -/
theorem periodNodeOk_node45 : periodNodeOk periodBounds1 45 = true := by
  cega

/-- The node `a = 46` passes its test. -/
theorem periodNodeOk_node46 : periodNodeOk periodBounds1 46 = true := by
  cega

/-- The node `a = 47` passes its test. -/
theorem periodNodeOk_node47 : periodNodeOk periodBounds1 47 = true := by
  cega

/-- The node `a = 48` passes its test. -/
theorem periodNodeOk_node48 : periodNodeOk periodBounds1 48 = true := by
  cega

/-- The node `a = 49` passes its test. -/
theorem periodNodeOk_node49 : periodNodeOk periodBounds1 49 = true := by
  cega

/-- The node `a = 50` passes its test. -/
theorem periodNodeOk_node50 : periodNodeOk periodBounds1 50 = true := by
  cega

/-- The node `a = 51` passes its test. -/
theorem periodNodeOk_node51 : periodNodeOk periodBounds1 51 = true := by
  cega

/-- The node `a = 52` passes its test. -/
theorem periodNodeOk_node52 : periodNodeOk periodBounds1 52 = true := by
  cega

/-- The node `a = 53` passes its test. -/
theorem periodNodeOk_node53 : periodNodeOk periodBounds1 53 = true := by
  cega

/-- The node `a = 54` passes its test. -/
theorem periodNodeOk_node54 : periodNodeOk periodBounds1 54 = true := by
  cega

/-- The node `a = 55` passes its test. -/
theorem periodNodeOk_node55 : periodNodeOk periodBounds1 55 = true := by
  cega

/-- The node `a = 56` passes its test. -/
theorem periodNodeOk_node56 : periodNodeOk periodBounds1 56 = true := by
  cega

/-- The node `a = 57` passes its test. -/
theorem periodNodeOk_node57 : periodNodeOk periodBounds1 57 = true := by
  cega

/-- The node `a = 58` passes its test. -/
theorem periodNodeOk_node58 : periodNodeOk periodBounds1 58 = true := by
  cega

/-- The node `a = 59` passes its test. -/
theorem periodNodeOk_node59 : periodNodeOk periodBounds1 59 = true := by
  cega

/-- The node `a = 60` passes its test. -/
theorem periodNodeOk_node60 : periodNodeOk periodBounds1 60 = true := by
  cega

/-- The node `a = 61` passes its test. -/
theorem periodNodeOk_node61 : periodNodeOk periodBounds1 61 = true := by
  cega

/-- The node `a = 62` passes its test. -/
theorem periodNodeOk_node62 : periodNodeOk periodBounds1 62 = true := by
  cega

/-- The node `a = 63` passes its test. -/
theorem periodNodeOk_node63 : periodNodeOk periodBounds1 63 = true := by
  cega

/-- The nodes `32 ≤ a ≤ 63` pass their tests. -/
theorem periodNodeOk_block1 (a : ℕ) (h₁ : 32 ≤ a) (h₂ : a < 64) :
    periodNodeOk periodBounds1 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node32, periodNodeOk_node33, periodNodeOk_node34, periodNodeOk_node35,
    periodNodeOk_node36, periodNodeOk_node37, periodNodeOk_node38, periodNodeOk_node39,
    periodNodeOk_node40, periodNodeOk_node41, periodNodeOk_node42, periodNodeOk_node43,
    periodNodeOk_node44, periodNodeOk_node45, periodNodeOk_node46, periodNodeOk_node47,
    periodNodeOk_node48, periodNodeOk_node49, periodNodeOk_node50, periodNodeOk_node51,
    periodNodeOk_node52, periodNodeOk_node53, periodNodeOk_node54, periodNodeOk_node55,
    periodNodeOk_node56, periodNodeOk_node57, periodNodeOk_node58, periodNodeOk_node59,
    periodNodeOk_node60, periodNodeOk_node61, periodNodeOk_node62, periodNodeOk_node63]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
