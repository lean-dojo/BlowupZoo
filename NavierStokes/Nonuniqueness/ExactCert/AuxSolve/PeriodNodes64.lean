/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes52
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2048 to 2079 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2048 ≤ a ≤ 2079`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `52` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds64`: the stored words of the 32 nodes.
* `periodNodeOk_node2048` to `periodNodeOk_node2079`: one node each.
* `periodNodeOk_block64`: the 32 nodes together.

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

/-- The stored words of the nodes `2048` to `2079`: four words of 64 bits a node, a node a line. -/
def periodBounds64 : List ℕ := [
  0x000000013a480938, 0x000000013a549cd0, 0x00000000003ee23f, 0x00000000003ee1f4,
  0x000000014a1cf4bf, 0x000000014a298857, 0x00000000003ee247, 0x00000000003ee1f4,
  0x000000015a527713, 0x000000015a5f0aab, 0x00000000003ee253, 0x00000000003ee1f4,
  0x000000016aeecab4, 0x000000016afb5e4c, 0x00000000003ee261, 0x00000000003ee1f4,
  0x000000017bf7c538, 0x000000017c0458d0, 0x00000000003ee272, 0x00000000003ee1f4,
  0x000000018d71dcae, 0x000000018d7e7046, 0x00000000003ee283, 0x00000000003ee1f4,
  0x000000019f5f6cc1, 0x000000019f6c0059, 0x00000000003ee295, 0x00000000003ee1f4,
  0x00000001b1c057bc, 0x00000001b1cceb54, 0x00000000003ee2a6, 0x00000000003ee1f4,
  0x00000001c49215bb, 0x00000001c49ea953, 0x00000000003ee2b6, 0x00000000003ee1f4,
  0x00000001d7d032fb, 0x00000001d7dcc693, 0x00000000003ee2c6, 0x00000000003ee1f4,
  0x00000001eb752763, 0x00000001eb81bafb, 0x00000000003ee2d9, 0x00000000003ee1f4,
  0x00000001ff7b5d21, 0x00000001ff87f0b9, 0x00000000003ee2f0, 0x00000000003ee1f4,
  0x0000000213de330e, 0x0000000213eac6a6, 0x00000000003ee30c, 0x00000000003ee1f4,
  0x00000002289acc37, 0x0000000228a75fcf, 0x00000000003ee32f, 0x00000000003ee1f4,
  0x000000023db08d3f, 0x000000023dbd20d7, 0x00000000003ee359, 0x00000000003ee1f4,
  0x00000002532139ad, 0x00000002532dcd45, 0x00000000003ee38b, 0x00000000003ee1f4,
  0x0000000268f0b127, 0x0000000268fd44bf, 0x00000000003ee3c5, 0x00000000003ee1f4,
  0x000000027f2455e6, 0x000000027f30e97e, 0x00000000003ee406, 0x00000000003ee1f4,
  0x0000000295c22e28, 0x0000000295cec1c0, 0x00000000003ee44c, 0x00000000003ee1f4,
  0x00000002accfdd13, 0x00000002acdc70ab, 0x00000000003ee494, 0x00000000003ee1f4,
  0x00000002c4519bda, 0x00000002c45e2f72, 0x00000000003ee4dd, 0x00000000003ee1f4,
  0x00000002dc496423, 0x00000002dc55f7bb, 0x00000000003ee527, 0x00000000003ee1f4,
  0x00000002f4b67a4e, 0x00000002f4c30de6, 0x00000000003ee573, 0x00000000003ee1f4,
  0x000000030d9576c0, 0x000000030da20a58, 0x00000000003ee5c3, 0x00000000003ee1f4,
  0x0000000326e0d39c, 0x0000000326ed6734, 0x00000000003ee61c, 0x00000000003ee1f4,
  0x000000034091e8e4, 0x00000003409e7c7c, 0x00000000003ee680, 0x00000000003ee1f4,
  0x000000035aa22ab5, 0x000000035aaebe4d, 0x00000000003ee6f4, 0x00000000003ee1f4,
  0x00000003750c7125, 0x00000003751904bd, 0x00000000003ee779, 0x00000000003ee1f4,
  0x000000038fce0eb3, 0x000000038fdaa24b, 0x00000000003ee810, 0x00000000003ee1f4,
  0x00000003aae77fb3, 0x00000003aaf4134b, 0x00000000003ee8ba, 0x00000000003ee1f4,
  0x00000003c65c8a4d, 0x00000003c6691de5, 0x00000000003ee975, 0x00000000003ee1f4,
  0x00000003e233bbb9, 0x00000003e2404f51, 0x00000000003eea3d, 0x00000000003ee1f4]

/-- The node `a = 2048` passes its test. -/
theorem periodNodeOk_node2048 : periodNodeOk periodBounds64 2048 = true := by
  cega

/-- The node `a = 2049` passes its test. -/
theorem periodNodeOk_node2049 : periodNodeOk periodBounds64 2049 = true := by
  cega

/-- The node `a = 2050` passes its test. -/
theorem periodNodeOk_node2050 : periodNodeOk periodBounds64 2050 = true := by
  cega

/-- The node `a = 2051` passes its test. -/
theorem periodNodeOk_node2051 : periodNodeOk periodBounds64 2051 = true := by
  cega

/-- The node `a = 2052` passes its test. -/
theorem periodNodeOk_node2052 : periodNodeOk periodBounds64 2052 = true := by
  cega

/-- The node `a = 2053` passes its test. -/
theorem periodNodeOk_node2053 : periodNodeOk periodBounds64 2053 = true := by
  cega

/-- The node `a = 2054` passes its test. -/
theorem periodNodeOk_node2054 : periodNodeOk periodBounds64 2054 = true := by
  cega

/-- The node `a = 2055` passes its test. -/
theorem periodNodeOk_node2055 : periodNodeOk periodBounds64 2055 = true := by
  cega

/-- The node `a = 2056` passes its test. -/
theorem periodNodeOk_node2056 : periodNodeOk periodBounds64 2056 = true := by
  cega

/-- The node `a = 2057` passes its test. -/
theorem periodNodeOk_node2057 : periodNodeOk periodBounds64 2057 = true := by
  cega

/-- The node `a = 2058` passes its test. -/
theorem periodNodeOk_node2058 : periodNodeOk periodBounds64 2058 = true := by
  cega

/-- The node `a = 2059` passes its test. -/
theorem periodNodeOk_node2059 : periodNodeOk periodBounds64 2059 = true := by
  cega

/-- The node `a = 2060` passes its test. -/
theorem periodNodeOk_node2060 : periodNodeOk periodBounds64 2060 = true := by
  cega

/-- The node `a = 2061` passes its test. -/
theorem periodNodeOk_node2061 : periodNodeOk periodBounds64 2061 = true := by
  cega

/-- The node `a = 2062` passes its test. -/
theorem periodNodeOk_node2062 : periodNodeOk periodBounds64 2062 = true := by
  cega

/-- The node `a = 2063` passes its test. -/
theorem periodNodeOk_node2063 : periodNodeOk periodBounds64 2063 = true := by
  cega

/-- The node `a = 2064` passes its test. -/
theorem periodNodeOk_node2064 : periodNodeOk periodBounds64 2064 = true := by
  cega

/-- The node `a = 2065` passes its test. -/
theorem periodNodeOk_node2065 : periodNodeOk periodBounds64 2065 = true := by
  cega

/-- The node `a = 2066` passes its test. -/
theorem periodNodeOk_node2066 : periodNodeOk periodBounds64 2066 = true := by
  cega

/-- The node `a = 2067` passes its test. -/
theorem periodNodeOk_node2067 : periodNodeOk periodBounds64 2067 = true := by
  cega

/-- The node `a = 2068` passes its test. -/
theorem periodNodeOk_node2068 : periodNodeOk periodBounds64 2068 = true := by
  cega

/-- The node `a = 2069` passes its test. -/
theorem periodNodeOk_node2069 : periodNodeOk periodBounds64 2069 = true := by
  cega

/-- The node `a = 2070` passes its test. -/
theorem periodNodeOk_node2070 : periodNodeOk periodBounds64 2070 = true := by
  cega

/-- The node `a = 2071` passes its test. -/
theorem periodNodeOk_node2071 : periodNodeOk periodBounds64 2071 = true := by
  cega

/-- The node `a = 2072` passes its test. -/
theorem periodNodeOk_node2072 : periodNodeOk periodBounds64 2072 = true := by
  cega

/-- The node `a = 2073` passes its test. -/
theorem periodNodeOk_node2073 : periodNodeOk periodBounds64 2073 = true := by
  cega

/-- The node `a = 2074` passes its test. -/
theorem periodNodeOk_node2074 : periodNodeOk periodBounds64 2074 = true := by
  cega

/-- The node `a = 2075` passes its test. -/
theorem periodNodeOk_node2075 : periodNodeOk periodBounds64 2075 = true := by
  cega

/-- The node `a = 2076` passes its test. -/
theorem periodNodeOk_node2076 : periodNodeOk periodBounds64 2076 = true := by
  cega

/-- The node `a = 2077` passes its test. -/
theorem periodNodeOk_node2077 : periodNodeOk periodBounds64 2077 = true := by
  cega

/-- The node `a = 2078` passes its test. -/
theorem periodNodeOk_node2078 : periodNodeOk periodBounds64 2078 = true := by
  cega

/-- The node `a = 2079` passes its test. -/
theorem periodNodeOk_node2079 : periodNodeOk periodBounds64 2079 = true := by
  cega

/-- The nodes `2048 ≤ a ≤ 2079` pass their tests. -/
theorem periodNodeOk_block64 (a : ℕ) (h₁ : 2048 ≤ a) (h₂ : a < 2080) :
    periodNodeOk periodBounds64 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2048, periodNodeOk_node2049, periodNodeOk_node2050, periodNodeOk_node2051,
    periodNodeOk_node2052, periodNodeOk_node2053, periodNodeOk_node2054, periodNodeOk_node2055,
    periodNodeOk_node2056, periodNodeOk_node2057, periodNodeOk_node2058, periodNodeOk_node2059,
    periodNodeOk_node2060, periodNodeOk_node2061, periodNodeOk_node2062, periodNodeOk_node2063,
    periodNodeOk_node2064, periodNodeOk_node2065, periodNodeOk_node2066, periodNodeOk_node2067,
    periodNodeOk_node2068, periodNodeOk_node2069, periodNodeOk_node2070, periodNodeOk_node2071,
    periodNodeOk_node2072, periodNodeOk_node2073, periodNodeOk_node2074, periodNodeOk_node2075,
    periodNodeOk_node2076, periodNodeOk_node2077, periodNodeOk_node2078, periodNodeOk_node2079]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
