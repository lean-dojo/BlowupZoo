/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes55
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2144 to 2175 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2144 ≤ a ≤ 2175`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `55` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds67`: the stored words of the 32 nodes.
* `periodNodeOk_node2144` to `periodNodeOk_node2175`: one node each.
* `periodNodeOk_block67`: the 32 nodes together.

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

/-- The stored words of the nodes `2144` to `2175`: four words of 64 bits a node, a node a line. -/
def periodBounds67 : List ℕ := [
  0x0000000e99f9f689, 0x0000000e9a068a21, 0x000000000040afaf, 0x00000000003ee1f4,
  0x0000000ed31c83f3, 0x0000000ed329178b, 0x000000000040c56f, 0x00000000003ee1f4,
  0x0000000f0c924961, 0x0000000f0c9edcf9, 0x000000000040dbe9, 0x00000000003ee1f4,
  0x0000000f467594e2, 0x0000000f4682287a, 0x000000000040f304, 0x00000000003ee1f4,
  0x0000000f80e60083, 0x0000000f80f2941b, 0x0000000000410ab0, 0x00000000003ee1f4,
  0x0000000fbc01d2bf, 0x0000000fbc0e6657, 0x00000000004122ef, 0x00000000003ee1f4,
  0x0000000ff7df7d99, 0x0000000ff7ec1131, 0x0000000000413bd4, 0x00000000003ee1f4,
  0x000000103488aac7, 0x0000001034953e5f, 0x000000000041557f, 0x00000000003ee1f4,
  0x0000001071f7f446, 0x00000010720487de, 0x000000000041701d, 0x00000000003ee1f4,
  0x00000010b019d9cb, 0x00000010b0266d64, 0x0000000000418bdc, 0x00000000003ee1f4,
  0x00000010eed0d259, 0x00000010eedd65f1, 0x000000000041a8e1, 0x00000000003ee1f4,
  0x000000112dfbabb1, 0x000000112e083f49, 0x000000000041c748, 0x00000000003ee1f4,
  0x000000116d7ce360, 0x000000116d8976f8, 0x000000000041e715, 0x00000000003ee1f4,
  0x00000011ad4164dd, 0x00000011ad4df875, 0x000000000042083d, 0x00000000003ee1f4,
  0x00000011ed452da1, 0x00000011ed51c139, 0x0000000000422aa7, 0x00000000003ee1f4,
  0x000000122d94c2f7, 0x000000122da15690, 0x0000000000424e2d, 0x00000000003ee1f4,
  0x000000126e4b10d1, 0x000000126e57a469, 0x00000000004272ad, 0x00000000003ee1f4,
  0x00000012af8c11b4, 0x00000012af98a54d, 0x000000000042980f, 0x00000000003ee1f4,
  0x00000012f17d58d8, 0x00000012f189ec70, 0x000000000042be4d, 0x00000000003ee1f4,
  0x00000013343e15d6, 0x00000013344aa96e, 0x000000000042e57a, 0x00000000003ee1f4,
  0x0000001377e04fd5, 0x0000001377ece36d, 0x0000000000430dbc, 0x00000000003ee1f4,
  0x00000013bc64da83, 0x00000013bc716e1b, 0x000000000043374a, 0x00000000003ee1f4,
  0x0000001401baf69a, 0x0000001401c78a32, 0x0000000000436260, 0x00000000003ee1f4,
  0x0000001447c3c847, 0x0000001447d05bdf, 0x0000000000438f35, 0x00000000003ee1f4,
  0x000000148e58f95f, 0x000000148e658cf7, 0x000000000043bdef, 0x00000000003ee1f4,
  0x00000014d55528ed, 0x00000014d561bc85, 0x000000000043eea0, 0x00000000003ee1f4,
  0x000000151c9c5bb3, 0x000000151ca8ef4c, 0x000000000044213d, 0x00000000003ee1f4,
  0x000000156422943f, 0x00000015642f27d7, 0x00000000004455ab, 0x00000000003ee1f4,
  0x00000015abef136e, 0x00000015abfba706, 0x0000000000448bbc, 0x00000000003ee1f4,
  0x00000015f41b7492, 0x00000015f428082a, 0x000000000044c342, 0x00000000003ee1f4,
  0x000000163ccebd72, 0x000000163cdb510a, 0x000000000044fc19, 0x00000000003ee1f4,
  0x00000016863560b5, 0x000000168641f44d, 0x0000000000453634, 0x00000000003ee1f4]

/-- The node `a = 2144` passes its test. -/
theorem periodNodeOk_node2144 : periodNodeOk periodBounds67 2144 = true := by
  cega

/-- The node `a = 2145` passes its test. -/
theorem periodNodeOk_node2145 : periodNodeOk periodBounds67 2145 = true := by
  cega

/-- The node `a = 2146` passes its test. -/
theorem periodNodeOk_node2146 : periodNodeOk periodBounds67 2146 = true := by
  cega

/-- The node `a = 2147` passes its test. -/
theorem periodNodeOk_node2147 : periodNodeOk periodBounds67 2147 = true := by
  cega

/-- The node `a = 2148` passes its test. -/
theorem periodNodeOk_node2148 : periodNodeOk periodBounds67 2148 = true := by
  cega

/-- The node `a = 2149` passes its test. -/
theorem periodNodeOk_node2149 : periodNodeOk periodBounds67 2149 = true := by
  cega

/-- The node `a = 2150` passes its test. -/
theorem periodNodeOk_node2150 : periodNodeOk periodBounds67 2150 = true := by
  cega

/-- The node `a = 2151` passes its test. -/
theorem periodNodeOk_node2151 : periodNodeOk periodBounds67 2151 = true := by
  cega

/-- The node `a = 2152` passes its test. -/
theorem periodNodeOk_node2152 : periodNodeOk periodBounds67 2152 = true := by
  cega

/-- The node `a = 2153` passes its test. -/
theorem periodNodeOk_node2153 : periodNodeOk periodBounds67 2153 = true := by
  cega

/-- The node `a = 2154` passes its test. -/
theorem periodNodeOk_node2154 : periodNodeOk periodBounds67 2154 = true := by
  cega

/-- The node `a = 2155` passes its test. -/
theorem periodNodeOk_node2155 : periodNodeOk periodBounds67 2155 = true := by
  cega

/-- The node `a = 2156` passes its test. -/
theorem periodNodeOk_node2156 : periodNodeOk periodBounds67 2156 = true := by
  cega

/-- The node `a = 2157` passes its test. -/
theorem periodNodeOk_node2157 : periodNodeOk periodBounds67 2157 = true := by
  cega

/-- The node `a = 2158` passes its test. -/
theorem periodNodeOk_node2158 : periodNodeOk periodBounds67 2158 = true := by
  cega

/-- The node `a = 2159` passes its test. -/
theorem periodNodeOk_node2159 : periodNodeOk periodBounds67 2159 = true := by
  cega

/-- The node `a = 2160` passes its test. -/
theorem periodNodeOk_node2160 : periodNodeOk periodBounds67 2160 = true := by
  cega

/-- The node `a = 2161` passes its test. -/
theorem periodNodeOk_node2161 : periodNodeOk periodBounds67 2161 = true := by
  cega

/-- The node `a = 2162` passes its test. -/
theorem periodNodeOk_node2162 : periodNodeOk periodBounds67 2162 = true := by
  cega

/-- The node `a = 2163` passes its test. -/
theorem periodNodeOk_node2163 : periodNodeOk periodBounds67 2163 = true := by
  cega

/-- The node `a = 2164` passes its test. -/
theorem periodNodeOk_node2164 : periodNodeOk periodBounds67 2164 = true := by
  cega

/-- The node `a = 2165` passes its test. -/
theorem periodNodeOk_node2165 : periodNodeOk periodBounds67 2165 = true := by
  cega

/-- The node `a = 2166` passes its test. -/
theorem periodNodeOk_node2166 : periodNodeOk periodBounds67 2166 = true := by
  cega

/-- The node `a = 2167` passes its test. -/
theorem periodNodeOk_node2167 : periodNodeOk periodBounds67 2167 = true := by
  cega

/-- The node `a = 2168` passes its test. -/
theorem periodNodeOk_node2168 : periodNodeOk periodBounds67 2168 = true := by
  cega

/-- The node `a = 2169` passes its test. -/
theorem periodNodeOk_node2169 : periodNodeOk periodBounds67 2169 = true := by
  cega

/-- The node `a = 2170` passes its test. -/
theorem periodNodeOk_node2170 : periodNodeOk periodBounds67 2170 = true := by
  cega

/-- The node `a = 2171` passes its test. -/
theorem periodNodeOk_node2171 : periodNodeOk periodBounds67 2171 = true := by
  cega

/-- The node `a = 2172` passes its test. -/
theorem periodNodeOk_node2172 : periodNodeOk periodBounds67 2172 = true := by
  cega

/-- The node `a = 2173` passes its test. -/
theorem periodNodeOk_node2173 : periodNodeOk periodBounds67 2173 = true := by
  cega

/-- The node `a = 2174` passes its test. -/
theorem periodNodeOk_node2174 : periodNodeOk periodBounds67 2174 = true := by
  cega

/-- The node `a = 2175` passes its test. -/
theorem periodNodeOk_node2175 : periodNodeOk periodBounds67 2175 = true := by
  cega

/-- The nodes `2144 ≤ a ≤ 2175` pass their tests. -/
theorem periodNodeOk_block67 (a : ℕ) (h₁ : 2144 ≤ a) (h₂ : a < 2176) :
    periodNodeOk periodBounds67 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2144, periodNodeOk_node2145, periodNodeOk_node2146, periodNodeOk_node2147,
    periodNodeOk_node2148, periodNodeOk_node2149, periodNodeOk_node2150, periodNodeOk_node2151,
    periodNodeOk_node2152, periodNodeOk_node2153, periodNodeOk_node2154, periodNodeOk_node2155,
    periodNodeOk_node2156, periodNodeOk_node2157, periodNodeOk_node2158, periodNodeOk_node2159,
    periodNodeOk_node2160, periodNodeOk_node2161, periodNodeOk_node2162, periodNodeOk_node2163,
    periodNodeOk_node2164, periodNodeOk_node2165, periodNodeOk_node2166, periodNodeOk_node2167,
    periodNodeOk_node2168, periodNodeOk_node2169, periodNodeOk_node2170, periodNodeOk_node2171,
    periodNodeOk_node2172, periodNodeOk_node2173, periodNodeOk_node2174, periodNodeOk_node2175]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
