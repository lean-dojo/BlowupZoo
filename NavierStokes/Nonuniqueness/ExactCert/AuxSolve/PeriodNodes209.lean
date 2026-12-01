/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes197
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6688 to 6719 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6688 ≤ a ≤ 6719`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `197` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds209`: the stored words of the 32 nodes.
* `periodNodeOk_node6688` to `periodNodeOk_node6719`: one node each.
* `periodNodeOk_block209`: the 32 nodes together.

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

/-- The stored words of the nodes `6688` to `6719`: four words of 64 bits a node, a node a line. -/
def periodBounds209 : List ℕ := [
  0x0000163dbf103938, 0x0000163dbf1cccd0, 0x00000001b9255588, 0x00000000003f148c,
  0x00001689435e2784, 0x00001689436abb1c, 0x00000001c1905d66, 0x00000000003f161c,
  0x000016d5e4bf4e20, 0x000016d5e4cbe1b8, 0x00000001ca296eb3, 0x00000000003f17bb,
  0x00001723953c8e2c, 0x00001723954921c4, 0x00000001d2f191bf, 0x00000000003f196e,
  0x0000177244345c42, 0x000017724440efda, 0x00000001dbe9cae9, 0x00000000003f1b37,
  0x000017c1e2cc2a33, 0x000017c1e2d8bdcb, 0x00000001e5131f94, 0x00000000003f1d17,
  0x000018126815e145, 0x00001812682274dd, 0x00000001ee6e9c90, 0x00000000003f1f0d,
  0x00001863d3fc81fc, 0x00001863d4091594, 0x00000001f7fd5c9e, 0x00000000003f2117,
  0x000018b6304bcf0d, 0x000018b6305862a5, 0x0000000201c08daf, 0x00000000003f2333,
  0x000019098f8fac56, 0x000019098f9c3fee, 0x000000020bb973b3, 0x00000000003f255c,
  0x0000195e0a01a4a7, 0x0000195e0a0e383f, 0x0000000215e96863, 0x00000000003f278f,
  0x000019b3b92a8ddd, 0x000019b3b9372175, 0x000000022051d809, 0x00000000003f29cc,
  0x00001a0ab32a55de, 0x00001a0ab336e976, 0x000000022af43c02, 0x00000000003f2c13,
  0x00001a6306af7755, 0x00001a6306bc0aed, 0x0000000235d21433, 0x00000000003f2e66,
  0x00001abcb884ef39, 0x00001abcb89182d1, 0x0000000240ece0ef, 0x00000000003f30ca,
  0x00001b17c347e5b5, 0x00001b17c354794d, 0x000000024c461ebb, 0x00000000003f3343,
  0x00001b74195f8330, 0x00001b74196c16c8, 0x0000000257df44f1, 0x00000000003f35d7,
  0x00001bd1a8d2afb5, 0x00001bd1a8df434d, 0x0000000263b9c7b2, 0x00000000003f388a,
  0x00001c30602c0b2d, 0x00001c3060389ec5, 0x000000026fd71cd5, 0x00000000003f3b5e,
  0x00001c90335c4d73, 0x00001c903368e10b, 0x000000027c38c2d7, 0x00000000003f3e55,
  0x00001cf11f85e519, 0x00001cf11f9278b1, 0x0000000288e04854, 0x00000000003f416c,
  0x00001d532cd50690, 0x00001d532ce19a28, 0x0000000295cf528b, 0x00000000003f449f,
  0x00001db66df25b34, 0x00001db66dfeeecc, 0x00000002a307a16a, 0x00000000003f47ea,
  0x00001e1afd250591, 0x00001e1afd319929, 0x00000002b08b105b, 0x00000000003f4b49,
  0x00001e80f7bcc33a, 0x00001e80f7c956d2, 0x00000002be5b939e, 0x00000000003f4eb9,
  0x00001ee878c0d2ed, 0x00001ee878cd6685, 0x00000002cc7b32cb, 0x00000000003f5239,
  0x00001f51940d66bc, 0x00001f519419fa54, 0x00000002daec01c1, 0x00000000003f55cd,
  0x00001fbc52f57f8e, 0x00001fbc53021326, 0x00000002e9b01996, 0x00000000003f5979,
  0x00002028b32dfcee, 0x00002028b33a9086, 0x00000002f8c99338, 0x00000000003f5d43,
  0x00002096a84960ec, 0x00002096a855f484, 0x00000003083a850c, 0x00000000003f6133,
  0x000021061f7ca956, 0x000021061f893cee, 0x0000000318050430, 0x00000000003f654f,
  0x0000217704e34c80, 0x0000217704efe018, 0x00000003282b294c, 0x00000000003f699d]

/-- The node `a = 6688` passes its test. -/
theorem periodNodeOk_node6688 : periodNodeOk periodBounds209 6688 = true := by
  cega

/-- The node `a = 6689` passes its test. -/
theorem periodNodeOk_node6689 : periodNodeOk periodBounds209 6689 = true := by
  cega

/-- The node `a = 6690` passes its test. -/
theorem periodNodeOk_node6690 : periodNodeOk periodBounds209 6690 = true := by
  cega

/-- The node `a = 6691` passes its test. -/
theorem periodNodeOk_node6691 : periodNodeOk periodBounds209 6691 = true := by
  cega

/-- The node `a = 6692` passes its test. -/
theorem periodNodeOk_node6692 : periodNodeOk periodBounds209 6692 = true := by
  cega

/-- The node `a = 6693` passes its test. -/
theorem periodNodeOk_node6693 : periodNodeOk periodBounds209 6693 = true := by
  cega

/-- The node `a = 6694` passes its test. -/
theorem periodNodeOk_node6694 : periodNodeOk periodBounds209 6694 = true := by
  cega

/-- The node `a = 6695` passes its test. -/
theorem periodNodeOk_node6695 : periodNodeOk periodBounds209 6695 = true := by
  cega

/-- The node `a = 6696` passes its test. -/
theorem periodNodeOk_node6696 : periodNodeOk periodBounds209 6696 = true := by
  cega

/-- The node `a = 6697` passes its test. -/
theorem periodNodeOk_node6697 : periodNodeOk periodBounds209 6697 = true := by
  cega

/-- The node `a = 6698` passes its test. -/
theorem periodNodeOk_node6698 : periodNodeOk periodBounds209 6698 = true := by
  cega

/-- The node `a = 6699` passes its test. -/
theorem periodNodeOk_node6699 : periodNodeOk periodBounds209 6699 = true := by
  cega

/-- The node `a = 6700` passes its test. -/
theorem periodNodeOk_node6700 : periodNodeOk periodBounds209 6700 = true := by
  cega

/-- The node `a = 6701` passes its test. -/
theorem periodNodeOk_node6701 : periodNodeOk periodBounds209 6701 = true := by
  cega

/-- The node `a = 6702` passes its test. -/
theorem periodNodeOk_node6702 : periodNodeOk periodBounds209 6702 = true := by
  cega

/-- The node `a = 6703` passes its test. -/
theorem periodNodeOk_node6703 : periodNodeOk periodBounds209 6703 = true := by
  cega

/-- The node `a = 6704` passes its test. -/
theorem periodNodeOk_node6704 : periodNodeOk periodBounds209 6704 = true := by
  cega

/-- The node `a = 6705` passes its test. -/
theorem periodNodeOk_node6705 : periodNodeOk periodBounds209 6705 = true := by
  cega

/-- The node `a = 6706` passes its test. -/
theorem periodNodeOk_node6706 : periodNodeOk periodBounds209 6706 = true := by
  cega

/-- The node `a = 6707` passes its test. -/
theorem periodNodeOk_node6707 : periodNodeOk periodBounds209 6707 = true := by
  cega

/-- The node `a = 6708` passes its test. -/
theorem periodNodeOk_node6708 : periodNodeOk periodBounds209 6708 = true := by
  cega

/-- The node `a = 6709` passes its test. -/
theorem periodNodeOk_node6709 : periodNodeOk periodBounds209 6709 = true := by
  cega

/-- The node `a = 6710` passes its test. -/
theorem periodNodeOk_node6710 : periodNodeOk periodBounds209 6710 = true := by
  cega

/-- The node `a = 6711` passes its test. -/
theorem periodNodeOk_node6711 : periodNodeOk periodBounds209 6711 = true := by
  cega

/-- The node `a = 6712` passes its test. -/
theorem periodNodeOk_node6712 : periodNodeOk periodBounds209 6712 = true := by
  cega

/-- The node `a = 6713` passes its test. -/
theorem periodNodeOk_node6713 : periodNodeOk periodBounds209 6713 = true := by
  cega

/-- The node `a = 6714` passes its test. -/
theorem periodNodeOk_node6714 : periodNodeOk periodBounds209 6714 = true := by
  cega

/-- The node `a = 6715` passes its test. -/
theorem periodNodeOk_node6715 : periodNodeOk periodBounds209 6715 = true := by
  cega

/-- The node `a = 6716` passes its test. -/
theorem periodNodeOk_node6716 : periodNodeOk periodBounds209 6716 = true := by
  cega

/-- The node `a = 6717` passes its test. -/
theorem periodNodeOk_node6717 : periodNodeOk periodBounds209 6717 = true := by
  cega

/-- The node `a = 6718` passes its test. -/
theorem periodNodeOk_node6718 : periodNodeOk periodBounds209 6718 = true := by
  cega

/-- The node `a = 6719` passes its test. -/
theorem periodNodeOk_node6719 : periodNodeOk periodBounds209 6719 = true := by
  cega

/-- The nodes `6688 ≤ a ≤ 6719` pass their tests. -/
theorem periodNodeOk_block209 (a : ℕ) (h₁ : 6688 ≤ a) (h₂ : a < 6720) :
    periodNodeOk periodBounds209 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6688, periodNodeOk_node6689, periodNodeOk_node6690, periodNodeOk_node6691,
    periodNodeOk_node6692, periodNodeOk_node6693, periodNodeOk_node6694, periodNodeOk_node6695,
    periodNodeOk_node6696, periodNodeOk_node6697, periodNodeOk_node6698, periodNodeOk_node6699,
    periodNodeOk_node6700, periodNodeOk_node6701, periodNodeOk_node6702, periodNodeOk_node6703,
    periodNodeOk_node6704, periodNodeOk_node6705, periodNodeOk_node6706, periodNodeOk_node6707,
    periodNodeOk_node6708, periodNodeOk_node6709, periodNodeOk_node6710, periodNodeOk_node6711,
    periodNodeOk_node6712, periodNodeOk_node6713, periodNodeOk_node6714, periodNodeOk_node6715,
    periodNodeOk_node6716, periodNodeOk_node6717, periodNodeOk_node6718, periodNodeOk_node6719]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
