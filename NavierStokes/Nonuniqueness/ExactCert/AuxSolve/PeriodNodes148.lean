/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes136
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4736 to 4767 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4736 ≤ a ≤ 4767`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `136` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds148`: the stored words of the 32 nodes.
* `periodNodeOk_node4736` to `periodNodeOk_node4767`: one node each.
* `periodNodeOk_block148`: the 32 nodes together.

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

/-- The stored words of the nodes `4736` to `4767`: four words of 64 bits a node, a node a line. -/
def periodBounds148 : List ℕ := [
  0x0008d1687cdcebcc, 0x0008d1687ce97f64, 0x00007e111c98797a, 0x000002e724d79a64,
  0x0008ccae3b81ee17, 0x0008ccae3b8e81af, 0x000081b99faf79f1, 0x000002f95c3ed773,
  0x0008c81061eb3006, 0x0008c81061f7c39e, 0x0000857b03ed367d, 0x0000030befa73ee4,
  0x0008c38eed3525b0, 0x0008c38eed41b948, 0x00008955bf9eda3b, 0x0000031edf767780,
  0x0008bf2996bada52, 0x0008bf2996c76dea, 0x00008d4a47e68a11, 0x000003322bfd1b20,
  0x0008bae0034e5e67, 0x0008bae0035af1ff, 0x000091591081698b, 0x00000345d57590b7,
  0x0008b6b1f953e65e, 0x0008b6b1f96079f6, 0x000095828b8a2bec, 0x00000359dc02ec33,
  0x0008b29f91f7f7fa, 0x0008b29f92048b92, 0x000099c72936ad7e, 0x0000036e3fafe23e,
  0x0008aea95ad600e3, 0x0008aea95ae2947b, 0x00009e27578f73a9, 0x00000383006ddc40,
  0x0008aad060e5592d, 0x0008aad060f1ecc5, 0x0000a2a382209aa9, 0x000003981e1434e7,
  0x0008a71622a2888a, 0x0008a71622af1c22, 0x0000a73c11a482f2, 0x000003ad985fa05f,
  0x0008a37c6cfd582a, 0x0008a37c6d09ebc2, 0x0000abf16ba95328, 0x000003c36ef1bddd,
  0x0008a0052b4e61f4, 0x0008a0052b5af58c, 0x0000b0c3f232f41d, 0x000003d9a150cbfb,
  0x00089cb235631dda, 0x00089cb2356fb172, 0x0000b5b4035b6b0d, 0x000003f02ee7777d,
  0x0008998526f43f0e, 0x000899852700d2a6, 0x0000bac1f8f354f0, 0x000004071704bcce,
  0x0008967f499910e4, 0x0008967f49a5a47c, 0x0000bfee2823ca8e, 0x0000041e58dbd7f5,
  0x000893a1961515ef, 0x000893a19621a988, 0x0000c538e1123aa4, 0x00000435f3844415,
  0x000890eccca9e50b, 0x000890ecccb678a3, 0x0000caa26e85f77a, 0x0000044de5f9d17f,
  0x00088e619f084efb, 0x00088e619f14e293, 0x0000d02b158e80e8, 0x000004662f1cdeea,
  0x00088c00e2a59f38, 0x00088c00e2b232d0, 0x0000d5d315292642, 0x0000047ecdb2c5d1,
  0x000889cbc06fab44, 0x000889cbc07c3edc, 0x0000db9aa5e4928c, 0x00000497c0668b10,
  0x000887c3d7841b20, 0x000887c3d790aeb8, 0x0000e181f98136ff, 0x000004b105c9e2f9,
  0x000885eb4b8d2418, 0x000885eb4b99b7b0, 0x0000e7893a8e43ec, 0x000004ca9c5693e2,
  0x00088444bc0e244b, 0x00088444bc1ab7e3, 0x0000edb08c03d227, 0x000004e482703ce3,
  0x000882d32729d48d, 0x000882d327366825, 0x0000f3f808dbd6e8, 0x000004feb66680e4,
  0x00088199bf06818c, 0x00088199bf131524, 0x0000fa5fc3ac4615, 0x0000051936779239,
  0x0008809bbbd885a0, 0x0008809bbbe51938, 0x000100e7c6453997, 0x0000053400d31949,
  0x00087fdc3525b69d, 0x00087fdc35324a35, 0x000107901155f62b, 0x0000054f139d71da,
  0x00087f5e0af812e3, 0x00087f5e0b04a67b, 0x00010e589c1b38c8, 0x0000056a6cf33e53,
  0x00087f23e3f375b9, 0x00087f23e4000951, 0x0001154154187510, 0x000005860aed55a0,
  0x00087f30407fa384, 0x00087f30408c371c, 0x00011c4a1cdcc464, 0x000005a1eba5164f,
  0x00087f859e8761df, 0x00087f859e93f577, 0x00012372cfd36eab, 0x000005be0d392e43]

/-- The node `a = 4736` passes its test. -/
theorem periodNodeOk_node4736 : periodNodeOk periodBounds148 4736 = true := by
  cega

/-- The node `a = 4737` passes its test. -/
theorem periodNodeOk_node4737 : periodNodeOk periodBounds148 4737 = true := by
  cega

/-- The node `a = 4738` passes its test. -/
theorem periodNodeOk_node4738 : periodNodeOk periodBounds148 4738 = true := by
  cega

/-- The node `a = 4739` passes its test. -/
theorem periodNodeOk_node4739 : periodNodeOk periodBounds148 4739 = true := by
  cega

/-- The node `a = 4740` passes its test. -/
theorem periodNodeOk_node4740 : periodNodeOk periodBounds148 4740 = true := by
  cega

/-- The node `a = 4741` passes its test. -/
theorem periodNodeOk_node4741 : periodNodeOk periodBounds148 4741 = true := by
  cega

/-- The node `a = 4742` passes its test. -/
theorem periodNodeOk_node4742 : periodNodeOk periodBounds148 4742 = true := by
  cega

/-- The node `a = 4743` passes its test. -/
theorem periodNodeOk_node4743 : periodNodeOk periodBounds148 4743 = true := by
  cega

/-- The node `a = 4744` passes its test. -/
theorem periodNodeOk_node4744 : periodNodeOk periodBounds148 4744 = true := by
  cega

/-- The node `a = 4745` passes its test. -/
theorem periodNodeOk_node4745 : periodNodeOk periodBounds148 4745 = true := by
  cega

/-- The node `a = 4746` passes its test. -/
theorem periodNodeOk_node4746 : periodNodeOk periodBounds148 4746 = true := by
  cega

/-- The node `a = 4747` passes its test. -/
theorem periodNodeOk_node4747 : periodNodeOk periodBounds148 4747 = true := by
  cega

/-- The node `a = 4748` passes its test. -/
theorem periodNodeOk_node4748 : periodNodeOk periodBounds148 4748 = true := by
  cega

/-- The node `a = 4749` passes its test. -/
theorem periodNodeOk_node4749 : periodNodeOk periodBounds148 4749 = true := by
  cega

/-- The node `a = 4750` passes its test. -/
theorem periodNodeOk_node4750 : periodNodeOk periodBounds148 4750 = true := by
  cega

/-- The node `a = 4751` passes its test. -/
theorem periodNodeOk_node4751 : periodNodeOk periodBounds148 4751 = true := by
  cega

/-- The node `a = 4752` passes its test. -/
theorem periodNodeOk_node4752 : periodNodeOk periodBounds148 4752 = true := by
  cega

/-- The node `a = 4753` passes its test. -/
theorem periodNodeOk_node4753 : periodNodeOk periodBounds148 4753 = true := by
  cega

/-- The node `a = 4754` passes its test. -/
theorem periodNodeOk_node4754 : periodNodeOk periodBounds148 4754 = true := by
  cega

/-- The node `a = 4755` passes its test. -/
theorem periodNodeOk_node4755 : periodNodeOk periodBounds148 4755 = true := by
  cega

/-- The node `a = 4756` passes its test. -/
theorem periodNodeOk_node4756 : periodNodeOk periodBounds148 4756 = true := by
  cega

/-- The node `a = 4757` passes its test. -/
theorem periodNodeOk_node4757 : periodNodeOk periodBounds148 4757 = true := by
  cega

/-- The node `a = 4758` passes its test. -/
theorem periodNodeOk_node4758 : periodNodeOk periodBounds148 4758 = true := by
  cega

/-- The node `a = 4759` passes its test. -/
theorem periodNodeOk_node4759 : periodNodeOk periodBounds148 4759 = true := by
  cega

/-- The node `a = 4760` passes its test. -/
theorem periodNodeOk_node4760 : periodNodeOk periodBounds148 4760 = true := by
  cega

/-- The node `a = 4761` passes its test. -/
theorem periodNodeOk_node4761 : periodNodeOk periodBounds148 4761 = true := by
  cega

/-- The node `a = 4762` passes its test. -/
theorem periodNodeOk_node4762 : periodNodeOk periodBounds148 4762 = true := by
  cega

/-- The node `a = 4763` passes its test. -/
theorem periodNodeOk_node4763 : periodNodeOk periodBounds148 4763 = true := by
  cega

/-- The node `a = 4764` passes its test. -/
theorem periodNodeOk_node4764 : periodNodeOk periodBounds148 4764 = true := by
  cega

/-- The node `a = 4765` passes its test. -/
theorem periodNodeOk_node4765 : periodNodeOk periodBounds148 4765 = true := by
  cega

/-- The node `a = 4766` passes its test. -/
theorem periodNodeOk_node4766 : periodNodeOk periodBounds148 4766 = true := by
  cega

/-- The node `a = 4767` passes its test. -/
theorem periodNodeOk_node4767 : periodNodeOk periodBounds148 4767 = true := by
  cega

/-- The nodes `4736 ≤ a ≤ 4767` pass their tests. -/
theorem periodNodeOk_block148 (a : ℕ) (h₁ : 4736 ≤ a) (h₂ : a < 4768) :
    periodNodeOk periodBounds148 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4736, periodNodeOk_node4737, periodNodeOk_node4738, periodNodeOk_node4739,
    periodNodeOk_node4740, periodNodeOk_node4741, periodNodeOk_node4742, periodNodeOk_node4743,
    periodNodeOk_node4744, periodNodeOk_node4745, periodNodeOk_node4746, periodNodeOk_node4747,
    periodNodeOk_node4748, periodNodeOk_node4749, periodNodeOk_node4750, periodNodeOk_node4751,
    periodNodeOk_node4752, periodNodeOk_node4753, periodNodeOk_node4754, periodNodeOk_node4755,
    periodNodeOk_node4756, periodNodeOk_node4757, periodNodeOk_node4758, periodNodeOk_node4759,
    periodNodeOk_node4760, periodNodeOk_node4761, periodNodeOk_node4762, periodNodeOk_node4763,
    periodNodeOk_node4764, periodNodeOk_node4765, periodNodeOk_node4766, periodNodeOk_node4767]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
