/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes64
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2432 to 2463 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2432 ≤ a ≤ 2463`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `64` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds76`: the stored words of the 32 nodes.
* `periodNodeOk_node2432` to `periodNodeOk_node2463`: one node each.
* `periodNodeOk_block76`: the 32 nodes together.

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

/-- The stored words of the nodes `2432` to `2463`: four words of 64 bits a node, a node a line. -/
def periodBounds76 : List ℕ := [
  0x00000169febcd88a, 0x00000169fec96c22, 0x0000000008e6084b, 0x00000000003ee1f9,
  0x0000016e1cab12ad, 0x0000016e1cb7a645, 0x00000000090a4ab7, 0x00000000003ee1f9,
  0x000001724a51041c, 0x000001724a5d97b4, 0x00000000092f2394, 0x00000000003ee1f9,
  0x0000017685f1840f, 0x0000017685fe17a7, 0x000000000954952a, 0x00000000003ee1fa,
  0x0000017acd818d3a, 0x0000017acd8e20d2, 0x00000000097a9fb6, 0x00000000003ee1fa,
  0x0000017f1f222b22, 0x0000017f1f2ebeba, 0x0000000009a141d2, 0x00000000003ee1fa,
  0x000001837993863a, 0x0000018379a019d2, 0x0000000009c87930, 0x00000000003ee1fa,
  0x00000187dc8797bc, 0x00000187dc942b54, 0x0000000009f0439f, 0x00000000003ee1fb,
  0x0000018c48c18ca0, 0x0000018c48ce2038, 0x000000000a18a000, 0x00000000003ee1fb,
  0x00000190bff9c92f, 0x00000190c0065cc7, 0x000000000a418f0f, 0x00000000003ee1fb,
  0x00000195448b7dfa, 0x0000019544981192, 0x000000000a6b13c4, 0x00000000003ee1fb,
  0x00000199d8fce8b7, 0x00000199d9097c4f, 0x000000000a953339, 0x00000000003ee1fc,
  0x0000019e7f7be83a, 0x0000019e7f887bd2, 0x000000000abff41a, 0x00000000003ee1fc,
  0x000001a3396b8674, 0x000001a339781a0c, 0x000000000aeb5dbc, 0x00000000003ee1fc,
  0x000001a8071bd89c, 0x000001a807286c34, 0x000000000b177708, 0x00000000003ee1fc,
  0x000001ace7bcc602, 0x000001ace7c9599a, 0x000000000b444584, 0x00000000003ee1fd,
  0x000001b1d98fc4d1, 0x000001b1d99c5869, 0x000000000b71cca3, 0x00000000003ee1fd,
  0x000001b6da4f026e, 0x000001b6da5b9606, 0x000000000ba00d8d, 0x00000000003ee1fd,
  0x000001bbe7b49381, 0x000001bbe7c12719, 0x000000000bcf076a, 0x00000000003ee1fe,
  0x000001c10004c057, 0x000001c1001153ef, 0x000000000bfeb820, 0x00000000003ee1fe,
  0x000001c6227d152c, 0x000001c62289a8c4, 0x000000000c2f1d63, 0x00000000003ee1ff,
  0x000001cb4f8f19f7, 0x000001cb4f9bad8f, 0x000000000c6035cc, 0x00000000003ee1ff,
  0x000001d088d89120, 0x000001d088e524b8, 0x000000000c9201d5, 0x00000000003ee200,
  0x000001d5d0d98c70, 0x000001d5d0e62008, 0x000000000cc48461, 0x00000000003ee200,
  0x000001db2a775824, 0x000001db2a83ebbc, 0x000000000cf7c2ca, 0x00000000003ee200,
  0x000001e09866d4c1, 0x000001e098736859, 0x000000000d2bc463, 0x00000000003ee201,
  0x000001e61c9eb32f, 0x000001e61cab46c7, 0x000000000d60918e, 0x00000000003ee201,
  0x000001ebb7f0cec3, 0x000001ebb7fd625b, 0x000000000d96328b, 0x00000000003ee201,
  0x000001f169e1d6ba, 0x000001f169ee6a52, 0x000000000dccae5c, 0x00000000003ee202,
  0x000001f730c94f94, 0x000001f730d5e32d, 0x000000000e0409df, 0x00000000003ee202,
  0x000001fd0a346b03, 0x000001fd0a40fe9b, 0x000000000e3c476e, 0x00000000003ee203,
  0x00000202f37787d1, 0x00000202f3841b69, 0x000000000e756702, 0x00000000003ee204]

/-- The node `a = 2432` passes its test. -/
theorem periodNodeOk_node2432 : periodNodeOk periodBounds76 2432 = true := by
  cega

/-- The node `a = 2433` passes its test. -/
theorem periodNodeOk_node2433 : periodNodeOk periodBounds76 2433 = true := by
  cega

/-- The node `a = 2434` passes its test. -/
theorem periodNodeOk_node2434 : periodNodeOk periodBounds76 2434 = true := by
  cega

/-- The node `a = 2435` passes its test. -/
theorem periodNodeOk_node2435 : periodNodeOk periodBounds76 2435 = true := by
  cega

/-- The node `a = 2436` passes its test. -/
theorem periodNodeOk_node2436 : periodNodeOk periodBounds76 2436 = true := by
  cega

/-- The node `a = 2437` passes its test. -/
theorem periodNodeOk_node2437 : periodNodeOk periodBounds76 2437 = true := by
  cega

/-- The node `a = 2438` passes its test. -/
theorem periodNodeOk_node2438 : periodNodeOk periodBounds76 2438 = true := by
  cega

/-- The node `a = 2439` passes its test. -/
theorem periodNodeOk_node2439 : periodNodeOk periodBounds76 2439 = true := by
  cega

/-- The node `a = 2440` passes its test. -/
theorem periodNodeOk_node2440 : periodNodeOk periodBounds76 2440 = true := by
  cega

/-- The node `a = 2441` passes its test. -/
theorem periodNodeOk_node2441 : periodNodeOk periodBounds76 2441 = true := by
  cega

/-- The node `a = 2442` passes its test. -/
theorem periodNodeOk_node2442 : periodNodeOk periodBounds76 2442 = true := by
  cega

/-- The node `a = 2443` passes its test. -/
theorem periodNodeOk_node2443 : periodNodeOk periodBounds76 2443 = true := by
  cega

/-- The node `a = 2444` passes its test. -/
theorem periodNodeOk_node2444 : periodNodeOk periodBounds76 2444 = true := by
  cega

/-- The node `a = 2445` passes its test. -/
theorem periodNodeOk_node2445 : periodNodeOk periodBounds76 2445 = true := by
  cega

/-- The node `a = 2446` passes its test. -/
theorem periodNodeOk_node2446 : periodNodeOk periodBounds76 2446 = true := by
  cega

/-- The node `a = 2447` passes its test. -/
theorem periodNodeOk_node2447 : periodNodeOk periodBounds76 2447 = true := by
  cega

/-- The node `a = 2448` passes its test. -/
theorem periodNodeOk_node2448 : periodNodeOk periodBounds76 2448 = true := by
  cega

/-- The node `a = 2449` passes its test. -/
theorem periodNodeOk_node2449 : periodNodeOk periodBounds76 2449 = true := by
  cega

/-- The node `a = 2450` passes its test. -/
theorem periodNodeOk_node2450 : periodNodeOk periodBounds76 2450 = true := by
  cega

/-- The node `a = 2451` passes its test. -/
theorem periodNodeOk_node2451 : periodNodeOk periodBounds76 2451 = true := by
  cega

/-- The node `a = 2452` passes its test. -/
theorem periodNodeOk_node2452 : periodNodeOk periodBounds76 2452 = true := by
  cega

/-- The node `a = 2453` passes its test. -/
theorem periodNodeOk_node2453 : periodNodeOk periodBounds76 2453 = true := by
  cega

/-- The node `a = 2454` passes its test. -/
theorem periodNodeOk_node2454 : periodNodeOk periodBounds76 2454 = true := by
  cega

/-- The node `a = 2455` passes its test. -/
theorem periodNodeOk_node2455 : periodNodeOk periodBounds76 2455 = true := by
  cega

/-- The node `a = 2456` passes its test. -/
theorem periodNodeOk_node2456 : periodNodeOk periodBounds76 2456 = true := by
  cega

/-- The node `a = 2457` passes its test. -/
theorem periodNodeOk_node2457 : periodNodeOk periodBounds76 2457 = true := by
  cega

/-- The node `a = 2458` passes its test. -/
theorem periodNodeOk_node2458 : periodNodeOk periodBounds76 2458 = true := by
  cega

/-- The node `a = 2459` passes its test. -/
theorem periodNodeOk_node2459 : periodNodeOk periodBounds76 2459 = true := by
  cega

/-- The node `a = 2460` passes its test. -/
theorem periodNodeOk_node2460 : periodNodeOk periodBounds76 2460 = true := by
  cega

/-- The node `a = 2461` passes its test. -/
theorem periodNodeOk_node2461 : periodNodeOk periodBounds76 2461 = true := by
  cega

/-- The node `a = 2462` passes its test. -/
theorem periodNodeOk_node2462 : periodNodeOk periodBounds76 2462 = true := by
  cega

/-- The node `a = 2463` passes its test. -/
theorem periodNodeOk_node2463 : periodNodeOk periodBounds76 2463 = true := by
  cega

/-- The nodes `2432 ≤ a ≤ 2463` pass their tests. -/
theorem periodNodeOk_block76 (a : ℕ) (h₁ : 2432 ≤ a) (h₂ : a < 2464) :
    periodNodeOk periodBounds76 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2432, periodNodeOk_node2433, periodNodeOk_node2434, periodNodeOk_node2435,
    periodNodeOk_node2436, periodNodeOk_node2437, periodNodeOk_node2438, periodNodeOk_node2439,
    periodNodeOk_node2440, periodNodeOk_node2441, periodNodeOk_node2442, periodNodeOk_node2443,
    periodNodeOk_node2444, periodNodeOk_node2445, periodNodeOk_node2446, periodNodeOk_node2447,
    periodNodeOk_node2448, periodNodeOk_node2449, periodNodeOk_node2450, periodNodeOk_node2451,
    periodNodeOk_node2452, periodNodeOk_node2453, periodNodeOk_node2454, periodNodeOk_node2455,
    periodNodeOk_node2456, periodNodeOk_node2457, periodNodeOk_node2458, periodNodeOk_node2459,
    periodNodeOk_node2460, periodNodeOk_node2461, periodNodeOk_node2462, periodNodeOk_node2463]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
