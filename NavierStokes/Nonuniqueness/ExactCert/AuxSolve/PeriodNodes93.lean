/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes81
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2976 to 3007 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2976 ≤ a ≤ 3007`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `81` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds93`: the stored words of the 32 nodes.
* `periodNodeOk_node2976` to `periodNodeOk_node3007`: one node each.
* `periodNodeOk_block93`: the 32 nodes together.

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

/-- The stored words of the nodes `2976` to `3007`: four words of 64 bits a node, a node a line. -/
def periodBounds93 : List ℕ := [
  0x000533da78a5e8b2, 0x000533da78b27c4a, 0x000037b8fb8f7c88, 0x00000000ac642cd9,
  0x0005471e32cdcb54, 0x0005471e32da5eec, 0x00003b1743bcf109, 0x00000000a815c00b,
  0x00055ab8d32bfe33, 0x00055ab8d33891cb, 0x00003eb72546fb87, 0x00000000a38f9872,
  0x00056eacd5dea22a, 0x00056eacd5eb35c2, 0x0000429efde3246d, 0x00000000a094d229,
  0x000582fcab009f30, 0x000582fcab0d32c8, 0x000046d5f3770f75, 0x00000000a21875b3,
  0x000597aadb579e65, 0x000597aadb6431fd, 0x00004b6411a9c6d2, 0x00000000acc6252c,
  0x0005acba367a0790, 0x0005acba36869b28, 0x000050526c3fba40, 0x00000000c7bc864f,
  0x0005c22e01d6e77f, 0x0005c22e01e37b17, 0x000055ab47036902, 0x00000000fd8896e4,
  0x0005d80a1fe8f7e3, 0x0005d80a1ff58b7b, 0x00005b7a441598eb, 0x000000015d74dcc0,
  0x0005ee5328b0bd4e, 0x0005ee5328bd50e6, 0x000061cc9999f29a, 0x00000001fd43cde9,
  0x0006050e6ff6ef5d, 0x0006050e700382f5, 0x000068b14fcefcba, 0x00000002fb71e644,
  0x00061c41fa1260c0, 0x00061c41fa1ef458, 0x0000703988b96d29, 0x000000048221a271,
  0x000633f4640ad755, 0x000633f464176aed, 0x00007878d2a0c589, 0x00000006cad9f12d,
  0x00064c2cc708cafc, 0x00064c2cc7155e94, 0x0000818586abafcd, 0x0000000a23467910,
  0x000664f2a0604054, 0x000664f2a06cd3ec, 0x00008b7934f24e15, 0x0000000ef33012bf,
  0x00067e4dc6dd8382, 0x00067e4dc6ea171a, 0x000096711f5791dc, 0x00000015c3eab348,
  0x000698467373221f, 0x00069846737fb5b7, 0x0000a28ec463a4bb, 0x0000001f497c364e,
  0x0006b2e55f8ff7c5, 0x0006b2e55f9c8b5d, 0x0000aff87b2a6fce, 0x0000002c6dc457ea,
  0x0006ce33f71288a4, 0x0006ce33f71f1c3c, 0x0000beda20fb5b4b, 0x0000003e5df0dea9,
  0x0006ea3c97f7b949, 0x0006ea3c98044ce1, 0x0000cf65d9228faf, 0x000000569a8869e7,
  0x0007070ad761f19f, 0x0007070ad76e8537, 0x0000e1d4de5fb5a0, 0x000000770a51523e,
  0x000724abc2ffa503, 0x000724abc30c389b, 0x0000f66864d96721, 0x000000a2104f20d6,
  0x0007432e1758931b, 0x0007432e176526b3, 0x00010d6a8a364cc6, 0x000000daa4fed140,
  0x000762a266d52e44, 0x000762a266e1c1dc, 0x0001272f501d1aa2, 0x0000012472dec897,
  0x0007831b31b81c5f, 0x0007831b31c4aff7, 0x000144159ba4e0ec, 0x00000183f629add2,
  0x0007a4acf3c9e6c1, 0x0007a4acf3d67a59, 0x000164883233ee3a, 0x000001fe9f79d6a0,
  0x0007c76e302472bb, 0x0007c76e30310654, 0x000188fea9edafe0, 0x0000029af8cceca6,
  0x0007eb778592415e, 0x0007eb77859ed4f6, 0x0001b1fe41266cab, 0x00000360cc148e95,
  0x000810e3d5e85cc0, 0x000810e3d5f4f058, 0x0001e01a8d6d0efb, 0x000004594a29a50d,
  0x000837d088abe0bb, 0x000837d088b87453, 0x000213f5efafc4bc, 0x0000058f3096b851,
  0x0008605dedb1f3a7, 0x0008605dedbe873f, 0x00024e41b7f3b093, 0x0000070eec44fa1c,
  0x00088aafc00c74b3, 0x00088aafc019084b, 0x00028fbde03aa576, 0x000008e6b6acbe14]

/-- The node `a = 2976` passes its test. -/
theorem periodNodeOk_node2976 : periodNodeOk periodBounds93 2976 = true := by
  cega

/-- The node `a = 2977` passes its test. -/
theorem periodNodeOk_node2977 : periodNodeOk periodBounds93 2977 = true := by
  cega

/-- The node `a = 2978` passes its test. -/
theorem periodNodeOk_node2978 : periodNodeOk periodBounds93 2978 = true := by
  cega

/-- The node `a = 2979` passes its test. -/
theorem periodNodeOk_node2979 : periodNodeOk periodBounds93 2979 = true := by
  cega

/-- The node `a = 2980` passes its test. -/
theorem periodNodeOk_node2980 : periodNodeOk periodBounds93 2980 = true := by
  cega

/-- The node `a = 2981` passes its test. -/
theorem periodNodeOk_node2981 : periodNodeOk periodBounds93 2981 = true := by
  cega

/-- The node `a = 2982` passes its test. -/
theorem periodNodeOk_node2982 : periodNodeOk periodBounds93 2982 = true := by
  cega

/-- The node `a = 2983` passes its test. -/
theorem periodNodeOk_node2983 : periodNodeOk periodBounds93 2983 = true := by
  cega

/-- The node `a = 2984` passes its test. -/
theorem periodNodeOk_node2984 : periodNodeOk periodBounds93 2984 = true := by
  cega

/-- The node `a = 2985` passes its test. -/
theorem periodNodeOk_node2985 : periodNodeOk periodBounds93 2985 = true := by
  cega

/-- The node `a = 2986` passes its test. -/
theorem periodNodeOk_node2986 : periodNodeOk periodBounds93 2986 = true := by
  cega

/-- The node `a = 2987` passes its test. -/
theorem periodNodeOk_node2987 : periodNodeOk periodBounds93 2987 = true := by
  cega

/-- The node `a = 2988` passes its test. -/
theorem periodNodeOk_node2988 : periodNodeOk periodBounds93 2988 = true := by
  cega

/-- The node `a = 2989` passes its test. -/
theorem periodNodeOk_node2989 : periodNodeOk periodBounds93 2989 = true := by
  cega

/-- The node `a = 2990` passes its test. -/
theorem periodNodeOk_node2990 : periodNodeOk periodBounds93 2990 = true := by
  cega

/-- The node `a = 2991` passes its test. -/
theorem periodNodeOk_node2991 : periodNodeOk periodBounds93 2991 = true := by
  cega

/-- The node `a = 2992` passes its test. -/
theorem periodNodeOk_node2992 : periodNodeOk periodBounds93 2992 = true := by
  cega

/-- The node `a = 2993` passes its test. -/
theorem periodNodeOk_node2993 : periodNodeOk periodBounds93 2993 = true := by
  cega

/-- The node `a = 2994` passes its test. -/
theorem periodNodeOk_node2994 : periodNodeOk periodBounds93 2994 = true := by
  cega

/-- The node `a = 2995` passes its test. -/
theorem periodNodeOk_node2995 : periodNodeOk periodBounds93 2995 = true := by
  cega

/-- The node `a = 2996` passes its test. -/
theorem periodNodeOk_node2996 : periodNodeOk periodBounds93 2996 = true := by
  cega

/-- The node `a = 2997` passes its test. -/
theorem periodNodeOk_node2997 : periodNodeOk periodBounds93 2997 = true := by
  cega

/-- The node `a = 2998` passes its test. -/
theorem periodNodeOk_node2998 : periodNodeOk periodBounds93 2998 = true := by
  cega

/-- The node `a = 2999` passes its test. -/
theorem periodNodeOk_node2999 : periodNodeOk periodBounds93 2999 = true := by
  cega

/-- The node `a = 3000` passes its test. -/
theorem periodNodeOk_node3000 : periodNodeOk periodBounds93 3000 = true := by
  cega

/-- The node `a = 3001` passes its test. -/
theorem periodNodeOk_node3001 : periodNodeOk periodBounds93 3001 = true := by
  cega

/-- The node `a = 3002` passes its test. -/
theorem periodNodeOk_node3002 : periodNodeOk periodBounds93 3002 = true := by
  cega

/-- The node `a = 3003` passes its test. -/
theorem periodNodeOk_node3003 : periodNodeOk periodBounds93 3003 = true := by
  cega

/-- The node `a = 3004` passes its test. -/
theorem periodNodeOk_node3004 : periodNodeOk periodBounds93 3004 = true := by
  cega

/-- The node `a = 3005` passes its test. -/
theorem periodNodeOk_node3005 : periodNodeOk periodBounds93 3005 = true := by
  cega

/-- The node `a = 3006` passes its test. -/
theorem periodNodeOk_node3006 : periodNodeOk periodBounds93 3006 = true := by
  cega

/-- The node `a = 3007` passes its test. -/
theorem periodNodeOk_node3007 : periodNodeOk periodBounds93 3007 = true := by
  cega

/-- The nodes `2976 ≤ a ≤ 3007` pass their tests. -/
theorem periodNodeOk_block93 (a : ℕ) (h₁ : 2976 ≤ a) (h₂ : a < 3008) :
    periodNodeOk periodBounds93 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2976, periodNodeOk_node2977, periodNodeOk_node2978, periodNodeOk_node2979,
    periodNodeOk_node2980, periodNodeOk_node2981, periodNodeOk_node2982, periodNodeOk_node2983,
    periodNodeOk_node2984, periodNodeOk_node2985, periodNodeOk_node2986, periodNodeOk_node2987,
    periodNodeOk_node2988, periodNodeOk_node2989, periodNodeOk_node2990, periodNodeOk_node2991,
    periodNodeOk_node2992, periodNodeOk_node2993, periodNodeOk_node2994, periodNodeOk_node2995,
    periodNodeOk_node2996, periodNodeOk_node2997, periodNodeOk_node2998, periodNodeOk_node2999,
    periodNodeOk_node3000, periodNodeOk_node3001, periodNodeOk_node3002, periodNodeOk_node3003,
    periodNodeOk_node3004, periodNodeOk_node3005, periodNodeOk_node3006, periodNodeOk_node3007]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
