/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes157
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5408 to 5439 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5408 ≤ a ≤ 5439`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `157` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds169`: the stored words of the 32 nodes.
* `periodNodeOk_node5408` to `periodNodeOk_node5439`: one node each.
* `periodNodeOk_block169`: the 32 nodes together.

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

/-- The stored words of the nodes `5408` to `5439`: four words of 64 bits a node, a node a line. -/
def periodBounds169 : List ℕ := [
  0x000001c0ff4b733c, 0x000001c0ff5806d4, 0x00000000b9dc4581, 0x00000000003eed26,
  0x000001bed153fa6e, 0x000001bed1608e06, 0x00000000b6b0854b, 0x00000000003eecca,
  0x000001bca2c233b0, 0x000001bca2cec748, 0x00000000b393f09b, 0x00000000003eec72,
  0x000001ba73eb2af0, 0x000001ba73f7be88, 0x00000000b0864983, 0x00000000003eec20,
  0x000001b845c69374, 0x000001b845d3270c, 0x00000000ad87503c, 0x00000000003eebd3,
  0x000001b619b67fac, 0x000001b619c31344, 0x00000000aa96bfdd, 0x00000000003eeb8a,
  0x000001b3f138f19a, 0x000001b3f1458532, 0x00000000a7b44ca9, 0x00000000003eeb43,
  0x000001b1cd941ba7, 0x000001b1cda0af3f, 0x00000000a4dfa43e, 0x00000000003eeafe,
  0x000001afaf8f08d1, 0x000001afaf9b9c69, 0x00000000a2186f94, 0x00000000003eeaba,
  0x000001ad9745e076, 0x000001ad9752740e, 0x000000009f5e565a, 0x00000000003eea76,
  0x000001ab842361fc, 0x000001ab842ff594, 0x000000009cb102e3, 0x00000000003eea32,
  0x000001a975015396, 0x000001a9750de72e, 0x000000009a1025ce, 0x00000000003ee9ee,
  0x000001a76868f121, 0x000001a7687584b9, 0x00000000977b7892, 0x00000000003ee9ac,
  0x000001a55ce4f907, 0x000001a55cf18c9f, 0x0000000094f2be62, 0x00000000003ee96b,
  0x000001a35152cd65, 0x000001a3515f60fd, 0x000000009275c34d, 0x00000000003ee92c,
  0x000001a1452078bc, 0x000001a1452d0c54, 0x00000000900459b2, 0x00000000003ee8f1,
  0x0000019f386a1f72, 0x0000019f3876b30a, 0x000000008d9e56bc, 0x00000000003ee8ba,
  0x0000019d2bf116d2, 0x0000019d2bfdaa6a, 0x000000008b438e8e, 0x00000000003ee886,
  0x0000019b20ef669f, 0x0000019b20fbfa38, 0x0000000088f3d10c, 0x00000000003ee855,
  0x0000019918d1e800, 0x0000019918de7b98, 0x0000000086aee7e3, 0x00000000003ee826,
  0x0000019714e829ef, 0x0000019714f4bd87, 0x0000000084749639, 0x00000000003ee7f9,
  0x00000195161b1b6a, 0x000001951627af02, 0x0000000082449a0f, 0x00000000003ee7cc,
  0x000001931cba0e33, 0x000001931cc6a1cb, 0x00000000801eaf0a, 0x00000000003ee7a0,
  0x0000019128692257, 0x000001912875b5ef, 0x000000007e0291eb, 0x00000000003ee773,
  0x0000018f38352eee, 0x0000018f3841c286, 0x000000007bf00402, 0x00000000003ee746,
  0x0000018d4ac901e3, 0x0000018d4ad5957b, 0x0000000079e6cdd5, 0x00000000003ee71a,
  0x0000018b5eb82b34, 0x0000018b5ec4becc, 0x0000000077e6c065, 0x00000000003ee6ee,
  0x0000018972ce785e, 0x0000018972db0bf6, 0x0000000075efb4d1, 0x00000000003ee6c4,
  0x0000018786523f50, 0x00000187865ed2e8, 0x0000000074018a6c, 0x00000000003ee69c,
  0x00000185992ae682, 0x0000018599377a1a, 0x00000000721c23c0, 0x00000000003ee676,
  0x00000183abe3b8ff, 0x00000183abf04c97, 0x00000000703f631e, 0x00000000003ee653,
  0x00000181bf8b2d2b, 0x00000181bf97c0c3, 0x000000006e6b277c, 0x00000000003ee632]

/-- The node `a = 5408` passes its test. -/
theorem periodNodeOk_node5408 : periodNodeOk periodBounds169 5408 = true := by
  cega

/-- The node `a = 5409` passes its test. -/
theorem periodNodeOk_node5409 : periodNodeOk periodBounds169 5409 = true := by
  cega

/-- The node `a = 5410` passes its test. -/
theorem periodNodeOk_node5410 : periodNodeOk periodBounds169 5410 = true := by
  cega

/-- The node `a = 5411` passes its test. -/
theorem periodNodeOk_node5411 : periodNodeOk periodBounds169 5411 = true := by
  cega

/-- The node `a = 5412` passes its test. -/
theorem periodNodeOk_node5412 : periodNodeOk periodBounds169 5412 = true := by
  cega

/-- The node `a = 5413` passes its test. -/
theorem periodNodeOk_node5413 : periodNodeOk periodBounds169 5413 = true := by
  cega

/-- The node `a = 5414` passes its test. -/
theorem periodNodeOk_node5414 : periodNodeOk periodBounds169 5414 = true := by
  cega

/-- The node `a = 5415` passes its test. -/
theorem periodNodeOk_node5415 : periodNodeOk periodBounds169 5415 = true := by
  cega

/-- The node `a = 5416` passes its test. -/
theorem periodNodeOk_node5416 : periodNodeOk periodBounds169 5416 = true := by
  cega

/-- The node `a = 5417` passes its test. -/
theorem periodNodeOk_node5417 : periodNodeOk periodBounds169 5417 = true := by
  cega

/-- The node `a = 5418` passes its test. -/
theorem periodNodeOk_node5418 : periodNodeOk periodBounds169 5418 = true := by
  cega

/-- The node `a = 5419` passes its test. -/
theorem periodNodeOk_node5419 : periodNodeOk periodBounds169 5419 = true := by
  cega

/-- The node `a = 5420` passes its test. -/
theorem periodNodeOk_node5420 : periodNodeOk periodBounds169 5420 = true := by
  cega

/-- The node `a = 5421` passes its test. -/
theorem periodNodeOk_node5421 : periodNodeOk periodBounds169 5421 = true := by
  cega

/-- The node `a = 5422` passes its test. -/
theorem periodNodeOk_node5422 : periodNodeOk periodBounds169 5422 = true := by
  cega

/-- The node `a = 5423` passes its test. -/
theorem periodNodeOk_node5423 : periodNodeOk periodBounds169 5423 = true := by
  cega

/-- The node `a = 5424` passes its test. -/
theorem periodNodeOk_node5424 : periodNodeOk periodBounds169 5424 = true := by
  cega

/-- The node `a = 5425` passes its test. -/
theorem periodNodeOk_node5425 : periodNodeOk periodBounds169 5425 = true := by
  cega

/-- The node `a = 5426` passes its test. -/
theorem periodNodeOk_node5426 : periodNodeOk periodBounds169 5426 = true := by
  cega

/-- The node `a = 5427` passes its test. -/
theorem periodNodeOk_node5427 : periodNodeOk periodBounds169 5427 = true := by
  cega

/-- The node `a = 5428` passes its test. -/
theorem periodNodeOk_node5428 : periodNodeOk periodBounds169 5428 = true := by
  cega

/-- The node `a = 5429` passes its test. -/
theorem periodNodeOk_node5429 : periodNodeOk periodBounds169 5429 = true := by
  cega

/-- The node `a = 5430` passes its test. -/
theorem periodNodeOk_node5430 : periodNodeOk periodBounds169 5430 = true := by
  cega

/-- The node `a = 5431` passes its test. -/
theorem periodNodeOk_node5431 : periodNodeOk periodBounds169 5431 = true := by
  cega

/-- The node `a = 5432` passes its test. -/
theorem periodNodeOk_node5432 : periodNodeOk periodBounds169 5432 = true := by
  cega

/-- The node `a = 5433` passes its test. -/
theorem periodNodeOk_node5433 : periodNodeOk periodBounds169 5433 = true := by
  cega

/-- The node `a = 5434` passes its test. -/
theorem periodNodeOk_node5434 : periodNodeOk periodBounds169 5434 = true := by
  cega

/-- The node `a = 5435` passes its test. -/
theorem periodNodeOk_node5435 : periodNodeOk periodBounds169 5435 = true := by
  cega

/-- The node `a = 5436` passes its test. -/
theorem periodNodeOk_node5436 : periodNodeOk periodBounds169 5436 = true := by
  cega

/-- The node `a = 5437` passes its test. -/
theorem periodNodeOk_node5437 : periodNodeOk periodBounds169 5437 = true := by
  cega

/-- The node `a = 5438` passes its test. -/
theorem periodNodeOk_node5438 : periodNodeOk periodBounds169 5438 = true := by
  cega

/-- The node `a = 5439` passes its test. -/
theorem periodNodeOk_node5439 : periodNodeOk periodBounds169 5439 = true := by
  cega

/-- The nodes `5408 ≤ a ≤ 5439` pass their tests. -/
theorem periodNodeOk_block169 (a : ℕ) (h₁ : 5408 ≤ a) (h₂ : a < 5440) :
    periodNodeOk periodBounds169 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5408, periodNodeOk_node5409, periodNodeOk_node5410, periodNodeOk_node5411,
    periodNodeOk_node5412, periodNodeOk_node5413, periodNodeOk_node5414, periodNodeOk_node5415,
    periodNodeOk_node5416, periodNodeOk_node5417, periodNodeOk_node5418, periodNodeOk_node5419,
    periodNodeOk_node5420, periodNodeOk_node5421, periodNodeOk_node5422, periodNodeOk_node5423,
    periodNodeOk_node5424, periodNodeOk_node5425, periodNodeOk_node5426, periodNodeOk_node5427,
    periodNodeOk_node5428, periodNodeOk_node5429, periodNodeOk_node5430, periodNodeOk_node5431,
    periodNodeOk_node5432, periodNodeOk_node5433, periodNodeOk_node5434, periodNodeOk_node5435,
    periodNodeOk_node5436, periodNodeOk_node5437, periodNodeOk_node5438, periodNodeOk_node5439]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
