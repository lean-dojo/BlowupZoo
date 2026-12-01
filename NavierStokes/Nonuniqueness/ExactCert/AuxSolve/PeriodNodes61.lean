/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes49
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1952 to 1983 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1952 ≤ a ≤ 1983`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `49` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds61`: the stored words of the 32 nodes.
* `periodNodeOk_node1952` to `periodNodeOk_node1983`: one node each.
* `periodNodeOk_block61`: the 32 nodes together.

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

/-- The stored words of the nodes `1952` to `1983`: four words of 64 bits a node, a node a line. -/
def periodBounds61 : List ℕ := [
  0x0000000000000000, 0x000000000006ca50, 0x00000000003ee3c5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b3f1, 0x00000000003ee38b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a1ca, 0x00000000003ee359, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069c8a, 0x00000000003ee32f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a14e, 0x00000000003ee30c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a510, 0x00000000003ee2f0, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069f0c, 0x00000000003ee2d9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006917d, 0x00000000003ee2c6, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000068905, 0x00000000003ee2b6, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069279, 0x00000000003ee2a6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006aef5, 0x00000000003ee295, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d067, 0x00000000003ee283, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e25f, 0x00000000003ee272, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d92f, 0x00000000003ee261, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bb7a, 0x00000000003ee253, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069e01, 0x00000000003ee247, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006940e, 0x00000000003ee23f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a079, 0x00000000003ee238, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b385, 0x00000000003ee233, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b827, 0x00000000003ee230, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a69d, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000068cf1, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006852f, 0x00000000003ee22e, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069fbe, 0x00000000003ee22d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d2f9, 0x00000000003ee22c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006feb7, 0x00000000003ee22a, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070357, 0x00000000003ee227, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006db91, 0x00000000003ee226, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a3f2, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000687a4, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069f13, 0x00000000003ee224, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006da56, 0x00000000003ee223, 0x00000000003ee1f4]

/-- The node `a = 1952` passes its test. -/
theorem periodNodeOk_node1952 : periodNodeOk periodBounds61 1952 = true := by
  cega

/-- The node `a = 1953` passes its test. -/
theorem periodNodeOk_node1953 : periodNodeOk periodBounds61 1953 = true := by
  cega

/-- The node `a = 1954` passes its test. -/
theorem periodNodeOk_node1954 : periodNodeOk periodBounds61 1954 = true := by
  cega

/-- The node `a = 1955` passes its test. -/
theorem periodNodeOk_node1955 : periodNodeOk periodBounds61 1955 = true := by
  cega

/-- The node `a = 1956` passes its test. -/
theorem periodNodeOk_node1956 : periodNodeOk periodBounds61 1956 = true := by
  cega

/-- The node `a = 1957` passes its test. -/
theorem periodNodeOk_node1957 : periodNodeOk periodBounds61 1957 = true := by
  cega

/-- The node `a = 1958` passes its test. -/
theorem periodNodeOk_node1958 : periodNodeOk periodBounds61 1958 = true := by
  cega

/-- The node `a = 1959` passes its test. -/
theorem periodNodeOk_node1959 : periodNodeOk periodBounds61 1959 = true := by
  cega

/-- The node `a = 1960` passes its test. -/
theorem periodNodeOk_node1960 : periodNodeOk periodBounds61 1960 = true := by
  cega

/-- The node `a = 1961` passes its test. -/
theorem periodNodeOk_node1961 : periodNodeOk periodBounds61 1961 = true := by
  cega

/-- The node `a = 1962` passes its test. -/
theorem periodNodeOk_node1962 : periodNodeOk periodBounds61 1962 = true := by
  cega

/-- The node `a = 1963` passes its test. -/
theorem periodNodeOk_node1963 : periodNodeOk periodBounds61 1963 = true := by
  cega

/-- The node `a = 1964` passes its test. -/
theorem periodNodeOk_node1964 : periodNodeOk periodBounds61 1964 = true := by
  cega

/-- The node `a = 1965` passes its test. -/
theorem periodNodeOk_node1965 : periodNodeOk periodBounds61 1965 = true := by
  cega

/-- The node `a = 1966` passes its test. -/
theorem periodNodeOk_node1966 : periodNodeOk periodBounds61 1966 = true := by
  cega

/-- The node `a = 1967` passes its test. -/
theorem periodNodeOk_node1967 : periodNodeOk periodBounds61 1967 = true := by
  cega

/-- The node `a = 1968` passes its test. -/
theorem periodNodeOk_node1968 : periodNodeOk periodBounds61 1968 = true := by
  cega

/-- The node `a = 1969` passes its test. -/
theorem periodNodeOk_node1969 : periodNodeOk periodBounds61 1969 = true := by
  cega

/-- The node `a = 1970` passes its test. -/
theorem periodNodeOk_node1970 : periodNodeOk periodBounds61 1970 = true := by
  cega

/-- The node `a = 1971` passes its test. -/
theorem periodNodeOk_node1971 : periodNodeOk periodBounds61 1971 = true := by
  cega

/-- The node `a = 1972` passes its test. -/
theorem periodNodeOk_node1972 : periodNodeOk periodBounds61 1972 = true := by
  cega

/-- The node `a = 1973` passes its test. -/
theorem periodNodeOk_node1973 : periodNodeOk periodBounds61 1973 = true := by
  cega

/-- The node `a = 1974` passes its test. -/
theorem periodNodeOk_node1974 : periodNodeOk periodBounds61 1974 = true := by
  cega

/-- The node `a = 1975` passes its test. -/
theorem periodNodeOk_node1975 : periodNodeOk periodBounds61 1975 = true := by
  cega

/-- The node `a = 1976` passes its test. -/
theorem periodNodeOk_node1976 : periodNodeOk periodBounds61 1976 = true := by
  cega

/-- The node `a = 1977` passes its test. -/
theorem periodNodeOk_node1977 : periodNodeOk periodBounds61 1977 = true := by
  cega

/-- The node `a = 1978` passes its test. -/
theorem periodNodeOk_node1978 : periodNodeOk periodBounds61 1978 = true := by
  cega

/-- The node `a = 1979` passes its test. -/
theorem periodNodeOk_node1979 : periodNodeOk periodBounds61 1979 = true := by
  cega

/-- The node `a = 1980` passes its test. -/
theorem periodNodeOk_node1980 : periodNodeOk periodBounds61 1980 = true := by
  cega

/-- The node `a = 1981` passes its test. -/
theorem periodNodeOk_node1981 : periodNodeOk periodBounds61 1981 = true := by
  cega

/-- The node `a = 1982` passes its test. -/
theorem periodNodeOk_node1982 : periodNodeOk periodBounds61 1982 = true := by
  cega

/-- The node `a = 1983` passes its test. -/
theorem periodNodeOk_node1983 : periodNodeOk periodBounds61 1983 = true := by
  cega

/-- The nodes `1952 ≤ a ≤ 1983` pass their tests. -/
theorem periodNodeOk_block61 (a : ℕ) (h₁ : 1952 ≤ a) (h₂ : a < 1984) :
    periodNodeOk periodBounds61 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1952, periodNodeOk_node1953, periodNodeOk_node1954, periodNodeOk_node1955,
    periodNodeOk_node1956, periodNodeOk_node1957, periodNodeOk_node1958, periodNodeOk_node1959,
    periodNodeOk_node1960, periodNodeOk_node1961, periodNodeOk_node1962, periodNodeOk_node1963,
    periodNodeOk_node1964, periodNodeOk_node1965, periodNodeOk_node1966, periodNodeOk_node1967,
    periodNodeOk_node1968, periodNodeOk_node1969, periodNodeOk_node1970, periodNodeOk_node1971,
    periodNodeOk_node1972, periodNodeOk_node1973, periodNodeOk_node1974, periodNodeOk_node1975,
    periodNodeOk_node1976, periodNodeOk_node1977, periodNodeOk_node1978, periodNodeOk_node1979,
    periodNodeOk_node1980, periodNodeOk_node1981, periodNodeOk_node1982, periodNodeOk_node1983]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
