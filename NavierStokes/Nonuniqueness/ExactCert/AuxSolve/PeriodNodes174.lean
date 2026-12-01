/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes162
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5568 to 5599 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5568 ≤ a ≤ 5599`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `162` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds174`: the stored words of the 32 nodes.
* `periodNodeOk_node5568` to `periodNodeOk_node5599`: one node each.
* `periodNodeOk_block174`: the 32 nodes together.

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

/-- The stored words of the nodes `5568` to `5599`: four words of 64 bits a node, a node a line. -/
def periodBounds174 : List ℕ := [
  0x000000c764d7b87f, 0x000000c764e44c17, 0x000000000eaad5c3, 0x00000000003ee204,
  0x000000c650ca5162, 0x000000c650d6e4fa, 0x000000000e70eeb8, 0x00000000003ee204,
  0x000000c53c1c22ac, 0x000000c53c28b644, 0x000000000e37e7cf, 0x00000000003ee203,
  0x000000c42718c487, 0x000000c42725581f, 0x000000000dffc2ae, 0x00000000003ee202,
  0x000000c3125dd04c, 0x000000c3126a63e4, 0x000000000dc87f47, 0x00000000003ee202,
  0x000000c1feb7a267, 0x000000c1fec435ff, 0x000000000d921b27, 0x00000000003ee201,
  0x000000c0ecf460cf, 0x000000c0ed00f467, 0x000000000d5c9152, 0x00000000003ee201,
  0x000000bfddb6fdd4, 0x000000bfddc3916c, 0x000000000d27dab2, 0x00000000003ee201,
  0x000000bed153da86, 0x000000bed1606e1e, 0x000000000cf3eef7, 0x00000000003ee200,
  0x000000bdc7bea05b, 0x000000bdc7cb33f3, 0x000000000cc0c5c1, 0x00000000003ee200,
  0x000000bcc08d40b8, 0x000000bcc099d450, 0x000000000c8e57ca, 0x00000000003ee200,
  0x000000bbbb0f7309, 0x000000bbbb1c06a1, 0x000000000c5c9fce, 0x00000000003ee1ff,
  0x000000bab6757d92, 0x000000bab682112a, 0x000000000c2b9b08, 0x00000000003ee1ff,
  0x000000b9b1fda39d, 0x000000b9b20a3735, 0x000000000bfb491d, 0x00000000003ee1fe,
  0x000000b8ad1e1ba4, 0x000000b8ad2aaf3c, 0x000000000bcbab87, 0x00000000003ee1fe,
  0x000000b7a7a25231, 0x000000b7a7aee5c9, 0x000000000b9cc4a0, 0x00000000003ee1fd,
  0x000000b6a1b53a65, 0x000000b6a1c1cdfd, 0x000000000b6e9681, 0x00000000003ee1fd,
  0x000000b59bd6ba23, 0x000000b59be34dbb, 0x000000000b4121f7, 0x00000000003ee1fd,
  0x000000b496bed143, 0x000000b496cb64db, 0x000000000b1465c6, 0x00000000003ee1fc,
  0x000000b39334f20b, 0x000000b3934185a3, 0x000000000ae85e63, 0x00000000003ee1fc,
  0x000000b291e46238, 0x000000b291f0f5d0, 0x000000000abd0631, 0x00000000003ee1fc,
  0x000000b193370277, 0x000000b19343960f, 0x000000000a925639, 0x00000000003ee1fc,
  0x000000b0973e76e5, 0x000000b0974b0a7d, 0x000000000a684722, 0x00000000003ee1fb,
  0x000000af9db09cb5, 0x000000af9dbd304d, 0x000000000a3ed246, 0x00000000003ee1fb,
  0x000000aea5f81035, 0x000000aea604a3cd, 0x000000000a15f29b, 0x00000000003ee1fb,
  0x000000adaf551b68, 0x000000adaf61af00, 0x0000000009eda541, 0x00000000003ee1fb,
  0x000000acb907b8ee, 0x000000acb9144c86, 0x0000000009c5e995, 0x00000000003ee1fa,
  0x000000abc2794fd1, 0x000000abc285e369, 0x00000000099ec0c9, 0x00000000003ee1fa,
  0x000000aacb5cf022, 0x000000aacb6983ba, 0x0000000009782d20, 0x00000000003ee1fa,
  0x000000a9d3bf1918, 0x000000a9d3cbacb0, 0x00000000095230e8, 0x00000000003ee1fa,
  0x000000a8dc01d6cd, 0x000000a8dc0e6a65, 0x00000000092ccd85, 0x00000000003ee1f9,
  0x000000a7e4c65f1b, 0x000000a7e4d2f2b3, 0x00000000090802a8, 0x00000000003ee1f9]

/-- The node `a = 5568` passes its test. -/
theorem periodNodeOk_node5568 : periodNodeOk periodBounds174 5568 = true := by
  cega

/-- The node `a = 5569` passes its test. -/
theorem periodNodeOk_node5569 : periodNodeOk periodBounds174 5569 = true := by
  cega

/-- The node `a = 5570` passes its test. -/
theorem periodNodeOk_node5570 : periodNodeOk periodBounds174 5570 = true := by
  cega

/-- The node `a = 5571` passes its test. -/
theorem periodNodeOk_node5571 : periodNodeOk periodBounds174 5571 = true := by
  cega

/-- The node `a = 5572` passes its test. -/
theorem periodNodeOk_node5572 : periodNodeOk periodBounds174 5572 = true := by
  cega

/-- The node `a = 5573` passes its test. -/
theorem periodNodeOk_node5573 : periodNodeOk periodBounds174 5573 = true := by
  cega

/-- The node `a = 5574` passes its test. -/
theorem periodNodeOk_node5574 : periodNodeOk periodBounds174 5574 = true := by
  cega

/-- The node `a = 5575` passes its test. -/
theorem periodNodeOk_node5575 : periodNodeOk periodBounds174 5575 = true := by
  cega

/-- The node `a = 5576` passes its test. -/
theorem periodNodeOk_node5576 : periodNodeOk periodBounds174 5576 = true := by
  cega

/-- The node `a = 5577` passes its test. -/
theorem periodNodeOk_node5577 : periodNodeOk periodBounds174 5577 = true := by
  cega

/-- The node `a = 5578` passes its test. -/
theorem periodNodeOk_node5578 : periodNodeOk periodBounds174 5578 = true := by
  cega

/-- The node `a = 5579` passes its test. -/
theorem periodNodeOk_node5579 : periodNodeOk periodBounds174 5579 = true := by
  cega

/-- The node `a = 5580` passes its test. -/
theorem periodNodeOk_node5580 : periodNodeOk periodBounds174 5580 = true := by
  cega

/-- The node `a = 5581` passes its test. -/
theorem periodNodeOk_node5581 : periodNodeOk periodBounds174 5581 = true := by
  cega

/-- The node `a = 5582` passes its test. -/
theorem periodNodeOk_node5582 : periodNodeOk periodBounds174 5582 = true := by
  cega

/-- The node `a = 5583` passes its test. -/
theorem periodNodeOk_node5583 : periodNodeOk periodBounds174 5583 = true := by
  cega

/-- The node `a = 5584` passes its test. -/
theorem periodNodeOk_node5584 : periodNodeOk periodBounds174 5584 = true := by
  cega

/-- The node `a = 5585` passes its test. -/
theorem periodNodeOk_node5585 : periodNodeOk periodBounds174 5585 = true := by
  cega

/-- The node `a = 5586` passes its test. -/
theorem periodNodeOk_node5586 : periodNodeOk periodBounds174 5586 = true := by
  cega

/-- The node `a = 5587` passes its test. -/
theorem periodNodeOk_node5587 : periodNodeOk periodBounds174 5587 = true := by
  cega

/-- The node `a = 5588` passes its test. -/
theorem periodNodeOk_node5588 : periodNodeOk periodBounds174 5588 = true := by
  cega

/-- The node `a = 5589` passes its test. -/
theorem periodNodeOk_node5589 : periodNodeOk periodBounds174 5589 = true := by
  cega

/-- The node `a = 5590` passes its test. -/
theorem periodNodeOk_node5590 : periodNodeOk periodBounds174 5590 = true := by
  cega

/-- The node `a = 5591` passes its test. -/
theorem periodNodeOk_node5591 : periodNodeOk periodBounds174 5591 = true := by
  cega

/-- The node `a = 5592` passes its test. -/
theorem periodNodeOk_node5592 : periodNodeOk periodBounds174 5592 = true := by
  cega

/-- The node `a = 5593` passes its test. -/
theorem periodNodeOk_node5593 : periodNodeOk periodBounds174 5593 = true := by
  cega

/-- The node `a = 5594` passes its test. -/
theorem periodNodeOk_node5594 : periodNodeOk periodBounds174 5594 = true := by
  cega

/-- The node `a = 5595` passes its test. -/
theorem periodNodeOk_node5595 : periodNodeOk periodBounds174 5595 = true := by
  cega

/-- The node `a = 5596` passes its test. -/
theorem periodNodeOk_node5596 : periodNodeOk periodBounds174 5596 = true := by
  cega

/-- The node `a = 5597` passes its test. -/
theorem periodNodeOk_node5597 : periodNodeOk periodBounds174 5597 = true := by
  cega

/-- The node `a = 5598` passes its test. -/
theorem periodNodeOk_node5598 : periodNodeOk periodBounds174 5598 = true := by
  cega

/-- The node `a = 5599` passes its test. -/
theorem periodNodeOk_node5599 : periodNodeOk periodBounds174 5599 = true := by
  cega

/-- The nodes `5568 ≤ a ≤ 5599` pass their tests. -/
theorem periodNodeOk_block174 (a : ℕ) (h₁ : 5568 ≤ a) (h₂ : a < 5600) :
    periodNodeOk periodBounds174 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5568, periodNodeOk_node5569, periodNodeOk_node5570, periodNodeOk_node5571,
    periodNodeOk_node5572, periodNodeOk_node5573, periodNodeOk_node5574, periodNodeOk_node5575,
    periodNodeOk_node5576, periodNodeOk_node5577, periodNodeOk_node5578, periodNodeOk_node5579,
    periodNodeOk_node5580, periodNodeOk_node5581, periodNodeOk_node5582, periodNodeOk_node5583,
    periodNodeOk_node5584, periodNodeOk_node5585, periodNodeOk_node5586, periodNodeOk_node5587,
    periodNodeOk_node5588, periodNodeOk_node5589, periodNodeOk_node5590, periodNodeOk_node5591,
    periodNodeOk_node5592, periodNodeOk_node5593, periodNodeOk_node5594, periodNodeOk_node5595,
    periodNodeOk_node5596, periodNodeOk_node5597, periodNodeOk_node5598, periodNodeOk_node5599]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
