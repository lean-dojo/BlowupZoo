/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes53
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2080 to 2111 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2080 ≤ a ≤ 2111`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `53` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds65`: the stored words of the 32 nodes.
* `periodNodeOk_node2080` to `periodNodeOk_node2111`: one node each.
* `periodNodeOk_block65`: the 32 nodes together.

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

/-- The stored words of the nodes `2080` to `2111`: four words of 64 bits a node, a node a line. -/
def periodBounds65 : List ℕ := [
  0x00000003fe754ca4, 0x00000003fe81e03c, 0x00000000003eeb0d, 0x00000000003ee1f4,
  0x000000041b299844, 0x000000041b362bdc, 0x00000000003eebe4, 0x00000000003ee1f4,
  0x0000000438576f5f, 0x00000004386402f7, 0x00000000003eecbe, 0x00000000003ee1f4,
  0x000000045602a0bf, 0x00000004560f3457, 0x00000000003eed9f, 0x00000000003ee1f4,
  0x00000004742b0c0a, 0x0000000474379fa2, 0x00000000003eee89, 0x00000000003ee1f4,
  0x0000000492cc7a78, 0x0000000492d90e10, 0x00000000003eef83, 0x00000000003ee1f4,
  0x00000004b1df5052, 0x00000004b1ebe3ea, 0x00000000003ef094, 0x00000000003ee1f4,
  0x00000004d159fcb9, 0x00000004d1669051, 0x00000000003ef1c2, 0x00000000003ee1f4,
  0x00000004f132e527, 0x00000004f13f78bf, 0x00000000003ef311, 0x00000000003ee1f4,
  0x0000000511626e35, 0x00000005116f01ce, 0x00000000003ef485, 0x00000000003ee1f4,
  0x0000000531e4b880, 0x0000000531f14c18, 0x00000000003ef61d, 0x00000000003ee1f4,
  0x0000000552bab098, 0x0000000552c74430, 0x00000000003ef7d7, 0x00000000003ee1f4,
  0x0000000573ea2cfb, 0x0000000573f6c093, 0x00000000003ef9ae, 0x00000000003ee1f4,
  0x00000005957d0270, 0x0000000595899608, 0x00000000003efb9b, 0x00000000003ee1f4,
  0x00000005b77f2f05, 0x00000005b78bc29d, 0x00000000003efd98, 0x00000000003ee1f4,
  0x00000005d9fc729d, 0x00000005da090635, 0x00000000003effa1, 0x00000000003ee1f4,
  0x00000005fcfdd362, 0x00000005fd0a66fa, 0x00000000003f01b9, 0x00000000003ee1f4,
  0x00000006208798b9, 0x0000000620942c51, 0x00000000003f03e3, 0x00000000003ee1f4,
  0x00000006449833fb, 0x0000000644a4c793, 0x00000000003f0629, 0x00000000003ee1f4,
  0x0000000669285e79, 0x000000066934f211, 0x00000000003f0897, 0x00000000003ee1f4,
  0x000000068e2c73ad, 0x000000068e390745, 0x00000000003f0b36, 0x00000000003ee1f4,
  0x00000006b396cb08, 0x00000006b3a35ea0, 0x00000000003f0e0f, 0x00000000003ee1f4,
  0x00000006d95a9c3a, 0x00000006d9672fd2, 0x00000000003f1129, 0x00000000003ee1f4,
  0x00000006ff6ed68e, 0x00000006ff7b6a26, 0x00000000003f1484, 0x00000000003ee1f4,
  0x0000000725d04efa, 0x0000000725dce292, 0x00000000003f181c, 0x00000000003ee1f4,
  0x000000074c82c3c0, 0x000000074c8f5758, 0x00000000003f1beb, 0x00000000003ee1f4,
  0x0000000773906d54, 0x00000007739d00ec, 0x00000000003f1fe7, 0x00000000003ee1f4,
  0x000000079b08214b, 0x000000079b14b4e3, 0x00000000003f2406, 0x00000000003ee1f4,
  0x00000007c2fa5dca, 0x00000007c306f162, 0x00000000003f2841, 0x00000000003ee1f4,
  0x00000007eb75d719, 0x00000007eb826ab1, 0x00000000003f2c99, 0x00000000003ee1f4,
  0x000000081484449e, 0x000000081490d836, 0x00000000003f3113, 0x00000000003ee1f4,
  0x000000083e2823fa, 0x000000083e34b792, 0x00000000003f35bb, 0x00000000003ee1f4]

/-- The node `a = 2080` passes its test. -/
theorem periodNodeOk_node2080 : periodNodeOk periodBounds65 2080 = true := by
  cega

/-- The node `a = 2081` passes its test. -/
theorem periodNodeOk_node2081 : periodNodeOk periodBounds65 2081 = true := by
  cega

/-- The node `a = 2082` passes its test. -/
theorem periodNodeOk_node2082 : periodNodeOk periodBounds65 2082 = true := by
  cega

/-- The node `a = 2083` passes its test. -/
theorem periodNodeOk_node2083 : periodNodeOk periodBounds65 2083 = true := by
  cega

/-- The node `a = 2084` passes its test. -/
theorem periodNodeOk_node2084 : periodNodeOk periodBounds65 2084 = true := by
  cega

/-- The node `a = 2085` passes its test. -/
theorem periodNodeOk_node2085 : periodNodeOk periodBounds65 2085 = true := by
  cega

/-- The node `a = 2086` passes its test. -/
theorem periodNodeOk_node2086 : periodNodeOk periodBounds65 2086 = true := by
  cega

/-- The node `a = 2087` passes its test. -/
theorem periodNodeOk_node2087 : periodNodeOk periodBounds65 2087 = true := by
  cega

/-- The node `a = 2088` passes its test. -/
theorem periodNodeOk_node2088 : periodNodeOk periodBounds65 2088 = true := by
  cega

/-- The node `a = 2089` passes its test. -/
theorem periodNodeOk_node2089 : periodNodeOk periodBounds65 2089 = true := by
  cega

/-- The node `a = 2090` passes its test. -/
theorem periodNodeOk_node2090 : periodNodeOk periodBounds65 2090 = true := by
  cega

/-- The node `a = 2091` passes its test. -/
theorem periodNodeOk_node2091 : periodNodeOk periodBounds65 2091 = true := by
  cega

/-- The node `a = 2092` passes its test. -/
theorem periodNodeOk_node2092 : periodNodeOk periodBounds65 2092 = true := by
  cega

/-- The node `a = 2093` passes its test. -/
theorem periodNodeOk_node2093 : periodNodeOk periodBounds65 2093 = true := by
  cega

/-- The node `a = 2094` passes its test. -/
theorem periodNodeOk_node2094 : periodNodeOk periodBounds65 2094 = true := by
  cega

/-- The node `a = 2095` passes its test. -/
theorem periodNodeOk_node2095 : periodNodeOk periodBounds65 2095 = true := by
  cega

/-- The node `a = 2096` passes its test. -/
theorem periodNodeOk_node2096 : periodNodeOk periodBounds65 2096 = true := by
  cega

/-- The node `a = 2097` passes its test. -/
theorem periodNodeOk_node2097 : periodNodeOk periodBounds65 2097 = true := by
  cega

/-- The node `a = 2098` passes its test. -/
theorem periodNodeOk_node2098 : periodNodeOk periodBounds65 2098 = true := by
  cega

/-- The node `a = 2099` passes its test. -/
theorem periodNodeOk_node2099 : periodNodeOk periodBounds65 2099 = true := by
  cega

/-- The node `a = 2100` passes its test. -/
theorem periodNodeOk_node2100 : periodNodeOk periodBounds65 2100 = true := by
  cega

/-- The node `a = 2101` passes its test. -/
theorem periodNodeOk_node2101 : periodNodeOk periodBounds65 2101 = true := by
  cega

/-- The node `a = 2102` passes its test. -/
theorem periodNodeOk_node2102 : periodNodeOk periodBounds65 2102 = true := by
  cega

/-- The node `a = 2103` passes its test. -/
theorem periodNodeOk_node2103 : periodNodeOk periodBounds65 2103 = true := by
  cega

/-- The node `a = 2104` passes its test. -/
theorem periodNodeOk_node2104 : periodNodeOk periodBounds65 2104 = true := by
  cega

/-- The node `a = 2105` passes its test. -/
theorem periodNodeOk_node2105 : periodNodeOk periodBounds65 2105 = true := by
  cega

/-- The node `a = 2106` passes its test. -/
theorem periodNodeOk_node2106 : periodNodeOk periodBounds65 2106 = true := by
  cega

/-- The node `a = 2107` passes its test. -/
theorem periodNodeOk_node2107 : periodNodeOk periodBounds65 2107 = true := by
  cega

/-- The node `a = 2108` passes its test. -/
theorem periodNodeOk_node2108 : periodNodeOk periodBounds65 2108 = true := by
  cega

/-- The node `a = 2109` passes its test. -/
theorem periodNodeOk_node2109 : periodNodeOk periodBounds65 2109 = true := by
  cega

/-- The node `a = 2110` passes its test. -/
theorem periodNodeOk_node2110 : periodNodeOk periodBounds65 2110 = true := by
  cega

/-- The node `a = 2111` passes its test. -/
theorem periodNodeOk_node2111 : periodNodeOk periodBounds65 2111 = true := by
  cega

/-- The nodes `2080 ≤ a ≤ 2111` pass their tests. -/
theorem periodNodeOk_block65 (a : ℕ) (h₁ : 2080 ≤ a) (h₂ : a < 2112) :
    periodNodeOk periodBounds65 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2080, periodNodeOk_node2081, periodNodeOk_node2082, periodNodeOk_node2083,
    periodNodeOk_node2084, periodNodeOk_node2085, periodNodeOk_node2086, periodNodeOk_node2087,
    periodNodeOk_node2088, periodNodeOk_node2089, periodNodeOk_node2090, periodNodeOk_node2091,
    periodNodeOk_node2092, periodNodeOk_node2093, periodNodeOk_node2094, periodNodeOk_node2095,
    periodNodeOk_node2096, periodNodeOk_node2097, periodNodeOk_node2098, periodNodeOk_node2099,
    periodNodeOk_node2100, periodNodeOk_node2101, periodNodeOk_node2102, periodNodeOk_node2103,
    periodNodeOk_node2104, periodNodeOk_node2105, periodNodeOk_node2106, periodNodeOk_node2107,
    periodNodeOk_node2108, periodNodeOk_node2109, periodNodeOk_node2110, periodNodeOk_node2111]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
