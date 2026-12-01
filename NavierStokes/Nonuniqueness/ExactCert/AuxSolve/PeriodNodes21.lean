/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes9
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 672 to 703 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `672 ≤ a ≤ 703`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `9` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds21`: the stored words of the 32 nodes.
* `periodNodeOk_node672` to `periodNodeOk_node703`: one node each.
* `periodNodeOk_block21`: the 32 nodes together.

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

/-- The stored words of the nodes `672` to `703`: four words of 64 bits a node, a node a line. -/
def periodBounds21 : List ℕ := [
  0x000063e8298ed83e, 0x000063e8299b6bd6, 0x00000f0f3fea81ed, 0x000000d8bd920d85,
  0x00005f73ce877fc8, 0x00005f73ce941360, 0x00000f5e16276f27, 0x000000de7c66a32b,
  0x00005b213c270d19, 0x00005b213c33a0b1, 0x00000fae90b04ddf, 0x000000e462824b5f,
  0x000056f03e6a7275, 0x000056f03e77060d, 0x00001000b8dc5ccb, 0x000000ea70e339ce,
  0x000052e0cc627c41, 0x000052e0cc6f0fd9, 0x000010549849ad03, 0x000000f0a88c32d4,
  0x00004ef2fb8cdad3, 0x00004ef2fb996e6c, 0x000010aa38e0d0b5, 0x000000f70a848d24,
  0x00004b26eaa30990, 0x00004b26eaaf9d28, 0x00001101a4d9191c, 0x000000fd97d83e52,
  0x0000477ca942d27f, 0x0000477ca94f6617, 0x0000115ae6bd5455, 0x000001045197ed20,
  0x000043f4222ef740, 0x000043f4223b8ad8, 0x000011b60970ef30, 0x0000010b38d9025e,
  0x0000408d0ceac881, 0x0000408d0cf75c19, 0x00001213183559f5, 0x000001124eb5b087,
  0x00003d46e97c2031, 0x00003d46e988b3c9, 0x000012721eaf928d, 0x00000119944ceb76,
  0x00003a2106b89d0b, 0x00003a2106c530a3, 0x000012d328edc15e, 0x000001210ac24c07,
  0x0000371a913cfd7a, 0x0000371a91499112, 0x00001336436ce616, 0x00000128b33ddf24,
  0x00003432a77a15fd, 0x00003432a786a995, 0x0000139b7b1ea2be, 0x000001308eebe359,
  0x000031686e6927e4, 0x000031686e75bb7c, 0x00001402dd6f4266, 0x000001389efc7b28,
  0x00002ebb229563b0, 0x00002ebb22a1f748, 0x0000146c784c2211, 0x00000140e4a35bee,
  0x00002c2a222cbf14, 0x00002c2a223952ac, 0x000014d85a2aa529, 0x0000014961178125,
  0x000029b4ee7e7be3, 0x000029b4ee8b0f7b, 0x00001546920fd9c9, 0x000001521592e9b6,
  0x0000275b25501523, 0x0000275b255ca8bb, 0x000015b72f98e666, 0x0000015b035261e9,
  0x0000251c7446a5a8, 0x0000251c74533940, 0x0000162a43044c29, 0x000001642b955848,
  0x000022f889d7238c, 0x000022f889e3b724, 0x0000169fdd3bfb59, 0x0000016d8f9db819,
  0x000020ef077bbaa3, 0x000020ef07884e3b, 0x000017180fe02c7a, 0x0000017730afc133,
  0x00001eff784df107, 0x00001eff785a849f, 0x00001792ed52ec17, 0x000001811011d413,
  0x00001d294ddbc5d2, 0x00001d294de8596a, 0x0000181088c448c2, 0x0000018b2f0c29dd,
  0x00001b6be37e9b79, 0x00001b6be38b2f11, 0x00001890f63f1aa5, 0x000001958ee872ee,
  0x000019c6870a18a1, 0x000019c68716ac3a, 0x000019144ab66786, 0x000001a030f15a94,
  0x0000183884a03403, 0x0000183884acc79b, 0x0000199a9c137369, 0x000001ab1671f2f4,
  0x000016c132fbe382, 0x000016c13308771a, 0x00001a24014499db, 0x000001b640b50fe4,
  0x0000155ffd9dd60a, 0x0000155ffdaa69a2, 0x00001ab0924d1462, 0x000001c1b10499d2,
  0x000014146ae935f0, 0x000014146af5c988, 0x00001b406855d5c0, 0x000001cd68a8e1f7,
  0x000012de1d480f16, 0x000012de1d54a2ae, 0x00001bd39dbf9f82, 0x000001d968e7ff50,
  0x000011bccfa6bcbf, 0x000011bccfb35057, 0x00001c6a4e3670e7, 0x000001e5b305380d]

/-- The node `a = 672` passes its test. -/
theorem periodNodeOk_node672 : periodNodeOk periodBounds21 672 = true := by
  cega

/-- The node `a = 673` passes its test. -/
theorem periodNodeOk_node673 : periodNodeOk periodBounds21 673 = true := by
  cega

/-- The node `a = 674` passes its test. -/
theorem periodNodeOk_node674 : periodNodeOk periodBounds21 674 = true := by
  cega

/-- The node `a = 675` passes its test. -/
theorem periodNodeOk_node675 : periodNodeOk periodBounds21 675 = true := by
  cega

/-- The node `a = 676` passes its test. -/
theorem periodNodeOk_node676 : periodNodeOk periodBounds21 676 = true := by
  cega

/-- The node `a = 677` passes its test. -/
theorem periodNodeOk_node677 : periodNodeOk periodBounds21 677 = true := by
  cega

/-- The node `a = 678` passes its test. -/
theorem periodNodeOk_node678 : periodNodeOk periodBounds21 678 = true := by
  cega

/-- The node `a = 679` passes its test. -/
theorem periodNodeOk_node679 : periodNodeOk periodBounds21 679 = true := by
  cega

/-- The node `a = 680` passes its test. -/
theorem periodNodeOk_node680 : periodNodeOk periodBounds21 680 = true := by
  cega

/-- The node `a = 681` passes its test. -/
theorem periodNodeOk_node681 : periodNodeOk periodBounds21 681 = true := by
  cega

/-- The node `a = 682` passes its test. -/
theorem periodNodeOk_node682 : periodNodeOk periodBounds21 682 = true := by
  cega

/-- The node `a = 683` passes its test. -/
theorem periodNodeOk_node683 : periodNodeOk periodBounds21 683 = true := by
  cega

/-- The node `a = 684` passes its test. -/
theorem periodNodeOk_node684 : periodNodeOk periodBounds21 684 = true := by
  cega

/-- The node `a = 685` passes its test. -/
theorem periodNodeOk_node685 : periodNodeOk periodBounds21 685 = true := by
  cega

/-- The node `a = 686` passes its test. -/
theorem periodNodeOk_node686 : periodNodeOk periodBounds21 686 = true := by
  cega

/-- The node `a = 687` passes its test. -/
theorem periodNodeOk_node687 : periodNodeOk periodBounds21 687 = true := by
  cega

/-- The node `a = 688` passes its test. -/
theorem periodNodeOk_node688 : periodNodeOk periodBounds21 688 = true := by
  cega

/-- The node `a = 689` passes its test. -/
theorem periodNodeOk_node689 : periodNodeOk periodBounds21 689 = true := by
  cega

/-- The node `a = 690` passes its test. -/
theorem periodNodeOk_node690 : periodNodeOk periodBounds21 690 = true := by
  cega

/-- The node `a = 691` passes its test. -/
theorem periodNodeOk_node691 : periodNodeOk periodBounds21 691 = true := by
  cega

/-- The node `a = 692` passes its test. -/
theorem periodNodeOk_node692 : periodNodeOk periodBounds21 692 = true := by
  cega

/-- The node `a = 693` passes its test. -/
theorem periodNodeOk_node693 : periodNodeOk periodBounds21 693 = true := by
  cega

/-- The node `a = 694` passes its test. -/
theorem periodNodeOk_node694 : periodNodeOk periodBounds21 694 = true := by
  cega

/-- The node `a = 695` passes its test. -/
theorem periodNodeOk_node695 : periodNodeOk periodBounds21 695 = true := by
  cega

/-- The node `a = 696` passes its test. -/
theorem periodNodeOk_node696 : periodNodeOk periodBounds21 696 = true := by
  cega

/-- The node `a = 697` passes its test. -/
theorem periodNodeOk_node697 : periodNodeOk periodBounds21 697 = true := by
  cega

/-- The node `a = 698` passes its test. -/
theorem periodNodeOk_node698 : periodNodeOk periodBounds21 698 = true := by
  cega

/-- The node `a = 699` passes its test. -/
theorem periodNodeOk_node699 : periodNodeOk periodBounds21 699 = true := by
  cega

/-- The node `a = 700` passes its test. -/
theorem periodNodeOk_node700 : periodNodeOk periodBounds21 700 = true := by
  cega

/-- The node `a = 701` passes its test. -/
theorem periodNodeOk_node701 : periodNodeOk periodBounds21 701 = true := by
  cega

/-- The node `a = 702` passes its test. -/
theorem periodNodeOk_node702 : periodNodeOk periodBounds21 702 = true := by
  cega

/-- The node `a = 703` passes its test. -/
theorem periodNodeOk_node703 : periodNodeOk periodBounds21 703 = true := by
  cega

/-- The nodes `672 ≤ a ≤ 703` pass their tests. -/
theorem periodNodeOk_block21 (a : ℕ) (h₁ : 672 ≤ a) (h₂ : a < 704) :
    periodNodeOk periodBounds21 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node672, periodNodeOk_node673, periodNodeOk_node674, periodNodeOk_node675,
    periodNodeOk_node676, periodNodeOk_node677, periodNodeOk_node678, periodNodeOk_node679,
    periodNodeOk_node680, periodNodeOk_node681, periodNodeOk_node682, periodNodeOk_node683,
    periodNodeOk_node684, periodNodeOk_node685, periodNodeOk_node686, periodNodeOk_node687,
    periodNodeOk_node688, periodNodeOk_node689, periodNodeOk_node690, periodNodeOk_node691,
    periodNodeOk_node692, periodNodeOk_node693, periodNodeOk_node694, periodNodeOk_node695,
    periodNodeOk_node696, periodNodeOk_node697, periodNodeOk_node698, periodNodeOk_node699,
    periodNodeOk_node700, periodNodeOk_node701, periodNodeOk_node702, periodNodeOk_node703]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
