/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes167
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5728 to 5759 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5728 ≤ a ≤ 5759`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `167` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds179`: the stored words of the 32 nodes.
* `periodNodeOk_node5728` to `periodNodeOk_node5759`: one node each.
* `periodNodeOk_block179`: the 32 nodes together.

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

/-- The stored words of the nodes `5728` to `5759`: four words of 64 bits a node, a node a line. -/
def periodBounds179 : List ℕ := [
  0x00000049942ad0e1, 0x0000004994376479, 0x000000000114b00e, 0x00000000003ee1f4,
  0x00000049096c249d, 0x000000490978b835, 0x0000000001102d51, 0x00000000003ee1f4,
  0x000000487e7cc712, 0x000000487e895aaa, 0x00000000010bc0b0, 0x00000000003ee1f4,
  0x00000047f3890abc, 0x00000047f3959e54, 0x0000000001076adf, 0x00000000003ee1f4,
  0x0000004768e11d55, 0x0000004768edb0ed, 0x0000000001032c0b, 0x00000000003ee1f4,
  0x00000046dee71a85, 0x00000046def3ae1d, 0x0000000000ff03bf, 0x00000000003ee1f4,
  0x0000004655f97767, 0x0000004656060aff, 0x0000000000faf0f5, 0x00000000003ee1f4,
  0x00000045ce5e7a4c, 0x00000045ce6b0de4, 0x0000000000f6f239, 0x00000000003ee1f4,
  0x000000454835285e, 0x000000454841bbf6, 0x0000000000f305f2, 0x00000000003ee1f4,
  0x00000044c36edb89, 0x00000044c37b6f21, 0x0000000000ef2aa7, 0x00000000003ee1f4,
  0x000000443fd2d06d, 0x000000443fdf6405, 0x0000000000eb5f40, 0x00000000003ee1f4,
  0x00000043bd0ad25f, 0x00000043bd1765f7, 0x0000000000e7a331, 0x00000000003ee1f4,
  0x000000433ab62ffb, 0x000000433ac2c393, 0x0000000000e3f689, 0x00000000003ee1f4,
  0x00000042b87ec666, 0x00000042b88b59fe, 0x0000000000e059d5, 0x00000000003ee1f4,
  0x00000042362b835c, 0x00000042363816f4, 0x0000000000dccdf3, 0x00000000003ee1f4,
  0x00000041b3ac596c, 0x00000041b3b8ed04, 0x0000000000d953d0, 0x00000000003ee1f4,
  0x00000041311d2047, 0x000000413129b3df, 0x0000000000d5ec25, 0x00000000003ee1f4,
  0x00000040aebee27e, 0x00000040aecb7616, 0x0000000000d29740, 0x00000000003ee1f4,
  0x000000402ce9319d, 0x000000402cf5c535, 0x0000000000cf54e9, 0x00000000003ee1f4,
  0x0000003fabf6cbae, 0x0000003fac035f46, 0x0000000000cc2461, 0x00000000003ee1f4,
  0x0000003f2c31d031, 0x0000003f2c3e63c9, 0x0000000000c90482, 0x00000000003ee1f4,
  0x0000003eadc3c9fc, 0x0000003eadd05d94, 0x0000000000c5f3ee, 0x00000000003ee1f4,
  0x0000003e30acf3e5, 0x0000003e30b9877d, 0x0000000000c2f153, 0x00000000003ee1f4,
  0x0000003db4c4889f, 0x0000003db4d11c37, 0x0000000000bffba4, 0x00000000003ee1f4,
  0x0000003d39c1f79c, 0x0000003d39ce8b34, 0x0000000000bd1246, 0x00000000003ee1f4,
  0x0000003cbf4ceafb, 0x0000003cbf597e93, 0x0000000000ba3520, 0x00000000003ee1f4,
  0x0000003c45109066, 0x0000003c451d23fe, 0x0000000000b76493, 0x00000000003ee1f4,
  0x0000003bcacde631, 0x0000003bcada79c9, 0x0000000000b4a150, 0x00000000003ee1f4,
  0x0000003b50690f76, 0x0000003b5075a30e, 0x0000000000b1ec29, 0x00000000003ee1f4,
  0x0000003ad5eed69f, 0x0000003ad5fb6a37, 0x0000000000af45d0, 0x00000000003ee1f4,
  0x0000003a5b9147a1, 0x0000003a5b9ddb39, 0x0000000000acaeab, 0x00000000003ee1f4,
  0x00000039e19c418f, 0x00000039e1a8d527, 0x0000000000aa26ae, 0x00000000003ee1f4]

/-- The node `a = 5728` passes its test. -/
theorem periodNodeOk_node5728 : periodNodeOk periodBounds179 5728 = true := by
  cega

/-- The node `a = 5729` passes its test. -/
theorem periodNodeOk_node5729 : periodNodeOk periodBounds179 5729 = true := by
  cega

/-- The node `a = 5730` passes its test. -/
theorem periodNodeOk_node5730 : periodNodeOk periodBounds179 5730 = true := by
  cega

/-- The node `a = 5731` passes its test. -/
theorem periodNodeOk_node5731 : periodNodeOk periodBounds179 5731 = true := by
  cega

/-- The node `a = 5732` passes its test. -/
theorem periodNodeOk_node5732 : periodNodeOk periodBounds179 5732 = true := by
  cega

/-- The node `a = 5733` passes its test. -/
theorem periodNodeOk_node5733 : periodNodeOk periodBounds179 5733 = true := by
  cega

/-- The node `a = 5734` passes its test. -/
theorem periodNodeOk_node5734 : periodNodeOk periodBounds179 5734 = true := by
  cega

/-- The node `a = 5735` passes its test. -/
theorem periodNodeOk_node5735 : periodNodeOk periodBounds179 5735 = true := by
  cega

/-- The node `a = 5736` passes its test. -/
theorem periodNodeOk_node5736 : periodNodeOk periodBounds179 5736 = true := by
  cega

/-- The node `a = 5737` passes its test. -/
theorem periodNodeOk_node5737 : periodNodeOk periodBounds179 5737 = true := by
  cega

/-- The node `a = 5738` passes its test. -/
theorem periodNodeOk_node5738 : periodNodeOk periodBounds179 5738 = true := by
  cega

/-- The node `a = 5739` passes its test. -/
theorem periodNodeOk_node5739 : periodNodeOk periodBounds179 5739 = true := by
  cega

/-- The node `a = 5740` passes its test. -/
theorem periodNodeOk_node5740 : periodNodeOk periodBounds179 5740 = true := by
  cega

/-- The node `a = 5741` passes its test. -/
theorem periodNodeOk_node5741 : periodNodeOk periodBounds179 5741 = true := by
  cega

/-- The node `a = 5742` passes its test. -/
theorem periodNodeOk_node5742 : periodNodeOk periodBounds179 5742 = true := by
  cega

/-- The node `a = 5743` passes its test. -/
theorem periodNodeOk_node5743 : periodNodeOk periodBounds179 5743 = true := by
  cega

/-- The node `a = 5744` passes its test. -/
theorem periodNodeOk_node5744 : periodNodeOk periodBounds179 5744 = true := by
  cega

/-- The node `a = 5745` passes its test. -/
theorem periodNodeOk_node5745 : periodNodeOk periodBounds179 5745 = true := by
  cega

/-- The node `a = 5746` passes its test. -/
theorem periodNodeOk_node5746 : periodNodeOk periodBounds179 5746 = true := by
  cega

/-- The node `a = 5747` passes its test. -/
theorem periodNodeOk_node5747 : periodNodeOk periodBounds179 5747 = true := by
  cega

/-- The node `a = 5748` passes its test. -/
theorem periodNodeOk_node5748 : periodNodeOk periodBounds179 5748 = true := by
  cega

/-- The node `a = 5749` passes its test. -/
theorem periodNodeOk_node5749 : periodNodeOk periodBounds179 5749 = true := by
  cega

/-- The node `a = 5750` passes its test. -/
theorem periodNodeOk_node5750 : periodNodeOk periodBounds179 5750 = true := by
  cega

/-- The node `a = 5751` passes its test. -/
theorem periodNodeOk_node5751 : periodNodeOk periodBounds179 5751 = true := by
  cega

/-- The node `a = 5752` passes its test. -/
theorem periodNodeOk_node5752 : periodNodeOk periodBounds179 5752 = true := by
  cega

/-- The node `a = 5753` passes its test. -/
theorem periodNodeOk_node5753 : periodNodeOk periodBounds179 5753 = true := by
  cega

/-- The node `a = 5754` passes its test. -/
theorem periodNodeOk_node5754 : periodNodeOk periodBounds179 5754 = true := by
  cega

/-- The node `a = 5755` passes its test. -/
theorem periodNodeOk_node5755 : periodNodeOk periodBounds179 5755 = true := by
  cega

/-- The node `a = 5756` passes its test. -/
theorem periodNodeOk_node5756 : periodNodeOk periodBounds179 5756 = true := by
  cega

/-- The node `a = 5757` passes its test. -/
theorem periodNodeOk_node5757 : periodNodeOk periodBounds179 5757 = true := by
  cega

/-- The node `a = 5758` passes its test. -/
theorem periodNodeOk_node5758 : periodNodeOk periodBounds179 5758 = true := by
  cega

/-- The node `a = 5759` passes its test. -/
theorem periodNodeOk_node5759 : periodNodeOk periodBounds179 5759 = true := by
  cega

/-- The nodes `5728 ≤ a ≤ 5759` pass their tests. -/
theorem periodNodeOk_block179 (a : ℕ) (h₁ : 5728 ≤ a) (h₂ : a < 5760) :
    periodNodeOk periodBounds179 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5728, periodNodeOk_node5729, periodNodeOk_node5730, periodNodeOk_node5731,
    periodNodeOk_node5732, periodNodeOk_node5733, periodNodeOk_node5734, periodNodeOk_node5735,
    periodNodeOk_node5736, periodNodeOk_node5737, periodNodeOk_node5738, periodNodeOk_node5739,
    periodNodeOk_node5740, periodNodeOk_node5741, periodNodeOk_node5742, periodNodeOk_node5743,
    periodNodeOk_node5744, periodNodeOk_node5745, periodNodeOk_node5746, periodNodeOk_node5747,
    periodNodeOk_node5748, periodNodeOk_node5749, periodNodeOk_node5750, periodNodeOk_node5751,
    periodNodeOk_node5752, periodNodeOk_node5753, periodNodeOk_node5754, periodNodeOk_node5755,
    periodNodeOk_node5756, periodNodeOk_node5757, periodNodeOk_node5758, periodNodeOk_node5759]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
