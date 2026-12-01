/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes51
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2016 to 2047 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2016 ≤ a ≤ 2047`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `51` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds63`: the stored words of the 32 nodes.
* `periodNodeOk_node2016` to `periodNodeOk_node2047`: one node each.
* `periodNodeOk_block63`: the 32 nodes together.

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

/-- The stored words of the nodes `2016` to `2047`: four words of 64 bits a node, a node a line. -/
def periodBounds63 : List ℕ := [
  0x000000000c86ac48, 0x000000000c933fe0, 0x00000000003ee212, 0x00000000003ee1f4,
  0x00000000100eb164, 0x00000000101b44fc, 0x00000000003ee217, 0x00000000003ee1f4,
  0x0000000013eb697c, 0x0000000013f7fd14, 0x00000000003ee21b, 0x00000000003ee1f4,
  0x0000000018146c43, 0x000000001820ffdb, 0x00000000003ee21f, 0x00000000003ee1f4,
  0x000000001c87c9e4, 0x000000001c945d7c, 0x00000000003ee222, 0x00000000003ee1f4,
  0x000000002149b04c, 0x00000000215643e4, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000002662d2d7, 0x00000000266f666f, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000002bde32ed, 0x000000002beac685, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000031c6c7a4, 0x0000000031d35b3c, 0x00000000003ee223, 0x00000000003ee1f4,
  0x00000000382559df, 0x000000003831ed77, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000003efed824, 0x000000003f0b6bbc, 0x00000000003ee223, 0x00000000003ee1f4,
  0x000000004653653b, 0x00000000465ff8d3, 0x00000000003ee222, 0x00000000003ee1f4,
  0x000000004e1e5d10, 0x000000004e2af0a8, 0x00000000003ee221, 0x00000000003ee1f4,
  0x000000005657648a, 0x000000005663f822, 0x00000000003ee220, 0x00000000003ee1f4,
  0x000000005ef45530, 0x000000005f00e8c8, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000067eb8f56, 0x0000000067f822ee, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000071361950, 0x000000007142ace8, 0x00000000003ee222, 0x00000000003ee1f4,
  0x000000007ad10354, 0x000000007add96ec, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000084bdc761, 0x0000000084ca5af9, 0x00000000003ee224, 0x00000000003ee1f4,
  0x000000008f01abd1, 0x000000008f0e3f69, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000099a46dcb, 0x0000000099b10163, 0x00000000003ee224, 0x00000000003ee1f4,
  0x00000000a4ae9390, 0x00000000a4bb2728, 0x00000000003ee226, 0x00000000003ee1f4,
  0x00000000b027c193, 0x00000000b034552b, 0x00000000003ee227, 0x00000000003ee1f4,
  0x00000000bc15586d, 0x00000000bc21ec05, 0x00000000003ee22a, 0x00000000003ee1f4,
  0x00000000c8798cf7, 0x00000000c886208f, 0x00000000003ee22c, 0x00000000003ee1f4,
  0x00000000d5531af7, 0x00000000d55fae8f, 0x00000000003ee22d, 0x00000000003ee1f4,
  0x00000000e29da00e, 0x00000000e2aa33a6, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x00000000f052917c, 0x00000000f05f2514, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x00000000fe6a9d26, 0x00000000fe7730be, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x000000010cdf296b, 0x000000010cebbd03, 0x00000000003ee230, 0x00000000003ee1f4,
  0x000000011bab9d9b, 0x000000011bb83133, 0x00000000003ee233, 0x00000000003ee1f4,
  0x000000012ace2dc2, 0x000000012adac15a, 0x00000000003ee238, 0x00000000003ee1f4]

/-- The node `a = 2016` passes its test. -/
theorem periodNodeOk_node2016 : periodNodeOk periodBounds63 2016 = true := by
  cega

/-- The node `a = 2017` passes its test. -/
theorem periodNodeOk_node2017 : periodNodeOk periodBounds63 2017 = true := by
  cega

/-- The node `a = 2018` passes its test. -/
theorem periodNodeOk_node2018 : periodNodeOk periodBounds63 2018 = true := by
  cega

/-- The node `a = 2019` passes its test. -/
theorem periodNodeOk_node2019 : periodNodeOk periodBounds63 2019 = true := by
  cega

/-- The node `a = 2020` passes its test. -/
theorem periodNodeOk_node2020 : periodNodeOk periodBounds63 2020 = true := by
  cega

/-- The node `a = 2021` passes its test. -/
theorem periodNodeOk_node2021 : periodNodeOk periodBounds63 2021 = true := by
  cega

/-- The node `a = 2022` passes its test. -/
theorem periodNodeOk_node2022 : periodNodeOk periodBounds63 2022 = true := by
  cega

/-- The node `a = 2023` passes its test. -/
theorem periodNodeOk_node2023 : periodNodeOk periodBounds63 2023 = true := by
  cega

/-- The node `a = 2024` passes its test. -/
theorem periodNodeOk_node2024 : periodNodeOk periodBounds63 2024 = true := by
  cega

/-- The node `a = 2025` passes its test. -/
theorem periodNodeOk_node2025 : periodNodeOk periodBounds63 2025 = true := by
  cega

/-- The node `a = 2026` passes its test. -/
theorem periodNodeOk_node2026 : periodNodeOk periodBounds63 2026 = true := by
  cega

/-- The node `a = 2027` passes its test. -/
theorem periodNodeOk_node2027 : periodNodeOk periodBounds63 2027 = true := by
  cega

/-- The node `a = 2028` passes its test. -/
theorem periodNodeOk_node2028 : periodNodeOk periodBounds63 2028 = true := by
  cega

/-- The node `a = 2029` passes its test. -/
theorem periodNodeOk_node2029 : periodNodeOk periodBounds63 2029 = true := by
  cega

/-- The node `a = 2030` passes its test. -/
theorem periodNodeOk_node2030 : periodNodeOk periodBounds63 2030 = true := by
  cega

/-- The node `a = 2031` passes its test. -/
theorem periodNodeOk_node2031 : periodNodeOk periodBounds63 2031 = true := by
  cega

/-- The node `a = 2032` passes its test. -/
theorem periodNodeOk_node2032 : periodNodeOk periodBounds63 2032 = true := by
  cega

/-- The node `a = 2033` passes its test. -/
theorem periodNodeOk_node2033 : periodNodeOk periodBounds63 2033 = true := by
  cega

/-- The node `a = 2034` passes its test. -/
theorem periodNodeOk_node2034 : periodNodeOk periodBounds63 2034 = true := by
  cega

/-- The node `a = 2035` passes its test. -/
theorem periodNodeOk_node2035 : periodNodeOk periodBounds63 2035 = true := by
  cega

/-- The node `a = 2036` passes its test. -/
theorem periodNodeOk_node2036 : periodNodeOk periodBounds63 2036 = true := by
  cega

/-- The node `a = 2037` passes its test. -/
theorem periodNodeOk_node2037 : periodNodeOk periodBounds63 2037 = true := by
  cega

/-- The node `a = 2038` passes its test. -/
theorem periodNodeOk_node2038 : periodNodeOk periodBounds63 2038 = true := by
  cega

/-- The node `a = 2039` passes its test. -/
theorem periodNodeOk_node2039 : periodNodeOk periodBounds63 2039 = true := by
  cega

/-- The node `a = 2040` passes its test. -/
theorem periodNodeOk_node2040 : periodNodeOk periodBounds63 2040 = true := by
  cega

/-- The node `a = 2041` passes its test. -/
theorem periodNodeOk_node2041 : periodNodeOk periodBounds63 2041 = true := by
  cega

/-- The node `a = 2042` passes its test. -/
theorem periodNodeOk_node2042 : periodNodeOk periodBounds63 2042 = true := by
  cega

/-- The node `a = 2043` passes its test. -/
theorem periodNodeOk_node2043 : periodNodeOk periodBounds63 2043 = true := by
  cega

/-- The node `a = 2044` passes its test. -/
theorem periodNodeOk_node2044 : periodNodeOk periodBounds63 2044 = true := by
  cega

/-- The node `a = 2045` passes its test. -/
theorem periodNodeOk_node2045 : periodNodeOk periodBounds63 2045 = true := by
  cega

/-- The node `a = 2046` passes its test. -/
theorem periodNodeOk_node2046 : periodNodeOk periodBounds63 2046 = true := by
  cega

/-- The node `a = 2047` passes its test. -/
theorem periodNodeOk_node2047 : periodNodeOk periodBounds63 2047 = true := by
  cega

/-- The nodes `2016 ≤ a ≤ 2047` pass their tests. -/
theorem periodNodeOk_block63 (a : ℕ) (h₁ : 2016 ≤ a) (h₂ : a < 2048) :
    periodNodeOk periodBounds63 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2016, periodNodeOk_node2017, periodNodeOk_node2018, periodNodeOk_node2019,
    periodNodeOk_node2020, periodNodeOk_node2021, periodNodeOk_node2022, periodNodeOk_node2023,
    periodNodeOk_node2024, periodNodeOk_node2025, periodNodeOk_node2026, periodNodeOk_node2027,
    periodNodeOk_node2028, periodNodeOk_node2029, periodNodeOk_node2030, periodNodeOk_node2031,
    periodNodeOk_node2032, periodNodeOk_node2033, periodNodeOk_node2034, periodNodeOk_node2035,
    periodNodeOk_node2036, periodNodeOk_node2037, periodNodeOk_node2038, periodNodeOk_node2039,
    periodNodeOk_node2040, periodNodeOk_node2041, periodNodeOk_node2042, periodNodeOk_node2043,
    periodNodeOk_node2044, periodNodeOk_node2045, periodNodeOk_node2046, periodNodeOk_node2047]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
