/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes174
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5952 to 5983 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5952 ≤ a ≤ 5983`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `174` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds186`: the stored words of the 32 nodes.
* `periodNodeOk_node5952` to `periodNodeOk_node5983`: one node each.
* `periodNodeOk_block186`: the 32 nodes together.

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

/-- The stored words of the nodes `5952` to `5983`: four words of 64 bits a node, a node a line. -/
def periodBounds186 : List ℕ := [
  0x00000003fd928ccc, 0x00000003fd9f2064, 0x00000000003eeb0d, 0x00000000003ee1f4,
  0x00000003e161cd2b, 0x00000003e16e60c3, 0x00000000003eea3c, 0x00000000003ee1f4,
  0x00000003c59a54ec, 0x00000003c5a6e884, 0x00000000003ee974, 0x00000000003ee1f4,
  0x00000003aa34306e, 0x00000003aa40c406, 0x00000000003ee8ba, 0x00000000003ee1f4,
  0x000000038f2901b4, 0x000000038f35954c, 0x00000000003ee810, 0x00000000003ee1f4,
  0x0000000374751752, 0x000000037481aaea, 0x00000000003ee779, 0x00000000003ee1f4,
  0x000000035a17f05f, 0x000000035a2483f8, 0x00000000003ee6f4, 0x00000000003ee1f4,
  0x00000003401422a4, 0x000000034020b63c, 0x00000000003ee680, 0x00000000003ee1f4,
  0x00000003266eb4ae, 0x00000003267b4846, 0x00000000003ee61b, 0x00000000003ee1f4,
  0x000000030d2e11f4, 0x000000030d3aa58c, 0x00000000003ee5c3, 0x00000000003ee1f4,
  0x00000002f458cc4a, 0x00000002f4655fe2, 0x00000000003ee572, 0x00000000003ee1f4,
  0x00000002dbf463d8, 0x00000002dc00f771, 0x00000000003ee527, 0x00000000003ee1f4,
  0x00000002c4044d1f, 0x00000002c410e0b7, 0x00000000003ee4dd, 0x00000000003ee1f4,
  0x00000002ac896122, 0x00000002ac95f4ba, 0x00000000003ee494, 0x00000000003ee1f4,
  0x000000029581ceb0, 0x00000002958e6248, 0x00000000003ee44b, 0x00000000003ee1f4,
  0x000000027ee988b8, 0x000000027ef61c50, 0x00000000003ee405, 0x00000000003ee1f4,
  0x0000000268bb144c, 0x0000000268c7a7e4, 0x00000000003ee3c4, 0x00000000003ee1f4,
  0x0000000252f08963, 0x0000000252fd1cfb, 0x00000000003ee38a, 0x00000000003ee1f4,
  0x000000023d849667, 0x000000023d9129ff, 0x00000000003ee359, 0x00000000003ee1f4,
  0x0000000228735e61, 0x00000002287ff1f9, 0x00000000003ee32f, 0x00000000003ee1f4,
  0x0000000213bb1500, 0x0000000213c7a898, 0x00000000003ee30c, 0x00000000003ee1f4,
  0x00000001ff5c45f1, 0x00000001ff68d98a, 0x00000000003ee2f0, 0x00000000003ee1f4,
  0x00000001eb59bd04, 0x00000001eb66509c, 0x00000000003ee2d9, 0x00000000003ee1f4,
  0x00000001d7b80de1, 0x00000001d7c4a179, 0x00000000003ee2c6, 0x00000000003ee1f4,
  0x00000001c47cc82c, 0x00000001c4895bc4, 0x00000000003ee2b6, 0x00000000003ee1f4,
  0x00000001b1ad76d8, 0x00000001b1ba0a70, 0x00000000003ee2a6, 0x00000000003ee1f4,
  0x000000019f4e9906, 0x000000019f5b2c9e, 0x00000000003ee295, 0x00000000003ee1f4,
  0x000000018d62c833, 0x000000018d6f5bcb, 0x00000000003ee283, 0x00000000003ee1f4,
  0x000000017bea367b, 0x000000017bf6ca13, 0x00000000003ee271, 0x00000000003ee1f4,
  0x000000016ae29bb7, 0x000000016aef2f4f, 0x00000000003ee261, 0x00000000003ee1f4,
  0x000000015a479152, 0x000000015a5424ea, 0x00000000003ee253, 0x00000000003ee1f4,
  0x000000014a134b2f, 0x000000014a1fdec7, 0x00000000003ee247, 0x00000000003ee1f4]

/-- The node `a = 5952` passes its test. -/
theorem periodNodeOk_node5952 : periodNodeOk periodBounds186 5952 = true := by
  cega

/-- The node `a = 5953` passes its test. -/
theorem periodNodeOk_node5953 : periodNodeOk periodBounds186 5953 = true := by
  cega

/-- The node `a = 5954` passes its test. -/
theorem periodNodeOk_node5954 : periodNodeOk periodBounds186 5954 = true := by
  cega

/-- The node `a = 5955` passes its test. -/
theorem periodNodeOk_node5955 : periodNodeOk periodBounds186 5955 = true := by
  cega

/-- The node `a = 5956` passes its test. -/
theorem periodNodeOk_node5956 : periodNodeOk periodBounds186 5956 = true := by
  cega

/-- The node `a = 5957` passes its test. -/
theorem periodNodeOk_node5957 : periodNodeOk periodBounds186 5957 = true := by
  cega

/-- The node `a = 5958` passes its test. -/
theorem periodNodeOk_node5958 : periodNodeOk periodBounds186 5958 = true := by
  cega

/-- The node `a = 5959` passes its test. -/
theorem periodNodeOk_node5959 : periodNodeOk periodBounds186 5959 = true := by
  cega

/-- The node `a = 5960` passes its test. -/
theorem periodNodeOk_node5960 : periodNodeOk periodBounds186 5960 = true := by
  cega

/-- The node `a = 5961` passes its test. -/
theorem periodNodeOk_node5961 : periodNodeOk periodBounds186 5961 = true := by
  cega

/-- The node `a = 5962` passes its test. -/
theorem periodNodeOk_node5962 : periodNodeOk periodBounds186 5962 = true := by
  cega

/-- The node `a = 5963` passes its test. -/
theorem periodNodeOk_node5963 : periodNodeOk periodBounds186 5963 = true := by
  cega

/-- The node `a = 5964` passes its test. -/
theorem periodNodeOk_node5964 : periodNodeOk periodBounds186 5964 = true := by
  cega

/-- The node `a = 5965` passes its test. -/
theorem periodNodeOk_node5965 : periodNodeOk periodBounds186 5965 = true := by
  cega

/-- The node `a = 5966` passes its test. -/
theorem periodNodeOk_node5966 : periodNodeOk periodBounds186 5966 = true := by
  cega

/-- The node `a = 5967` passes its test. -/
theorem periodNodeOk_node5967 : periodNodeOk periodBounds186 5967 = true := by
  cega

/-- The node `a = 5968` passes its test. -/
theorem periodNodeOk_node5968 : periodNodeOk periodBounds186 5968 = true := by
  cega

/-- The node `a = 5969` passes its test. -/
theorem periodNodeOk_node5969 : periodNodeOk periodBounds186 5969 = true := by
  cega

/-- The node `a = 5970` passes its test. -/
theorem periodNodeOk_node5970 : periodNodeOk periodBounds186 5970 = true := by
  cega

/-- The node `a = 5971` passes its test. -/
theorem periodNodeOk_node5971 : periodNodeOk periodBounds186 5971 = true := by
  cega

/-- The node `a = 5972` passes its test. -/
theorem periodNodeOk_node5972 : periodNodeOk periodBounds186 5972 = true := by
  cega

/-- The node `a = 5973` passes its test. -/
theorem periodNodeOk_node5973 : periodNodeOk periodBounds186 5973 = true := by
  cega

/-- The node `a = 5974` passes its test. -/
theorem periodNodeOk_node5974 : periodNodeOk periodBounds186 5974 = true := by
  cega

/-- The node `a = 5975` passes its test. -/
theorem periodNodeOk_node5975 : periodNodeOk periodBounds186 5975 = true := by
  cega

/-- The node `a = 5976` passes its test. -/
theorem periodNodeOk_node5976 : periodNodeOk periodBounds186 5976 = true := by
  cega

/-- The node `a = 5977` passes its test. -/
theorem periodNodeOk_node5977 : periodNodeOk periodBounds186 5977 = true := by
  cega

/-- The node `a = 5978` passes its test. -/
theorem periodNodeOk_node5978 : periodNodeOk periodBounds186 5978 = true := by
  cega

/-- The node `a = 5979` passes its test. -/
theorem periodNodeOk_node5979 : periodNodeOk periodBounds186 5979 = true := by
  cega

/-- The node `a = 5980` passes its test. -/
theorem periodNodeOk_node5980 : periodNodeOk periodBounds186 5980 = true := by
  cega

/-- The node `a = 5981` passes its test. -/
theorem periodNodeOk_node5981 : periodNodeOk periodBounds186 5981 = true := by
  cega

/-- The node `a = 5982` passes its test. -/
theorem periodNodeOk_node5982 : periodNodeOk periodBounds186 5982 = true := by
  cega

/-- The node `a = 5983` passes its test. -/
theorem periodNodeOk_node5983 : periodNodeOk periodBounds186 5983 = true := by
  cega

/-- The nodes `5952 ≤ a ≤ 5983` pass their tests. -/
theorem periodNodeOk_block186 (a : ℕ) (h₁ : 5952 ≤ a) (h₂ : a < 5984) :
    periodNodeOk periodBounds186 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5952, periodNodeOk_node5953, periodNodeOk_node5954, periodNodeOk_node5955,
    periodNodeOk_node5956, periodNodeOk_node5957, periodNodeOk_node5958, periodNodeOk_node5959,
    periodNodeOk_node5960, periodNodeOk_node5961, periodNodeOk_node5962, periodNodeOk_node5963,
    periodNodeOk_node5964, periodNodeOk_node5965, periodNodeOk_node5966, periodNodeOk_node5967,
    periodNodeOk_node5968, periodNodeOk_node5969, periodNodeOk_node5970, periodNodeOk_node5971,
    periodNodeOk_node5972, periodNodeOk_node5973, periodNodeOk_node5974, periodNodeOk_node5975,
    periodNodeOk_node5976, periodNodeOk_node5977, periodNodeOk_node5978, periodNodeOk_node5979,
    periodNodeOk_node5980, periodNodeOk_node5981, periodNodeOk_node5982, periodNodeOk_node5983]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
