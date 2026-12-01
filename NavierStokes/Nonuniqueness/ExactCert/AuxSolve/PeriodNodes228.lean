/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes216
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7296 to 7327 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7296 ≤ a ≤ 7327`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `216` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds228`: the stored words of the 32 nodes.
* `periodNodeOk_node7296` to `periodNodeOk_node7327`: one node each.
* `periodNodeOk_block228`: the 32 nodes together.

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

/-- The stored words of the nodes `7296` to `7327`: four words of 64 bits a node, a node a line. -/
def periodBounds228 : List ℕ := [
  0x000542c39d6578da, 0x000542c39d720c72, 0x0000c538e1123aa4, 0x00000435f3844415,
  0x0005333abc2773c3, 0x0005333abc34075b, 0x0000bfee2823ca8e, 0x0000041e58dbd7f5,
  0x00052419fe98244c, 0x00052419fea4b7e4, 0x0000bac1f8f354f0, 0x000004071704bcce,
  0x0005156016c7088d, 0x0005156016d39c25, 0x0000b5b4035b6b0d, 0x000003f02ee7777d,
  0x0005070b5c02b25e, 0x0005070b5c0f45f6, 0x0000b0c3f232f41d, 0x000003d9a150cbfb,
  0x0004f919d5eb4604, 0x0004f919d5f7d99c, 0x0000abf16ba95328, 0x000003c36ef1bddd,
  0x0004eb895824516c, 0x0004eb895830e504, 0x0000a73c11a482f2, 0x000003ad985fa05f,
  0x0004de57a7ded7d9, 0x0004de57a7eb6b71, 0x0000a2a382209aa9, 0x000003981e1434e7,
  0x0004d182a27e1b71, 0x0004d182a28aaf09, 0x00009e27578f73a9, 0x00000383006ddc40,
  0x0004c5085c9e93aa, 0x0004c5085cab2742, 0x000099c72936ad7e, 0x0000036e3fafe23e,
  0x0004b8e732bfe6a1, 0x0004b8e732cc7a39, 0x000095828b8a2bec, 0x00000359dc02ec33,
  0x0004ad1dc8497d5c, 0x0004ad1dc85610f4, 0x000091591081698b, 0x00000345d57590b7,
  0x0004a1aaf5c283f9, 0x0004a1aaf5cf1791, 0x00008d4a47e68a11, 0x000003322bfd1b20,
  0x0004968daae3d6a0, 0x0004968daaf06a38, 0x00008955bf9eda3b, 0x0000031edf767780,
  0x00048bc4cbbe0279, 0x00048bc4cbca9611, 0x0000857b03ed367d, 0x0000030befa73ee4,
  0x0004814f10f6fa35, 0x0004814f11038dcd, 0x000081b99faf79f1, 0x000002f95c3ed773,
  0x0004772af20c22d7, 0x0004772af218b66f, 0x00007e111c98797a, 0x000002e724d79a64,
  0x00046d569dedc88d, 0x00046d569dfa5c25, 0x00007a810368191d, 0x000002d548f7f2ce,
  0x000463d002e182b2, 0x000463d002ee164a, 0x00007708dc22bc78, 0x000002c3c8136bb9,
  0x00045a94e32f071f, 0x00045a94e33b9ab7, 0x000073a82e48c382, 0x000002b2a18ba902,
  0x000451a2f1698352, 0x000451a2f17616ea, 0x0000705e810e141c, 0x000002a1d4b14c55,
  0x000448f7edb70a40, 0x000448f7edc39dd8, 0x00006d2b5b910730, 0x0000029160c4cc87,
  0x00044091bd8a9065, 0x00044091bd9723fd, 0x00006a0e450f9192, 0x0000028144f748a3,
  0x0004386e78ce1b70, 0x0004386e78daaf08, 0x00006706c51948f0, 0x00000271806b60f0,
  0x0004308c6a1c1a66, 0x0004308c6a28adfe, 0x0000641463bcfdb1, 0x0000026212361e21,
  0x000428ea02bf327c, 0x000428ea02cbc614, 0x00006136a9b10613, 0x00000252f95feb2d,
  0x00042185c5fdb4cd, 0x00042185c60a4865, 0x00005e6d2075ecb9, 0x0000024434e5a118,
  0x00041a5e310ab7ed, 0x00041a5e31174b85, 0x00005bb75273dc0a, 0x00000235c3b99f03,
  0x00041371a5698876, 0x00041371a5761c0e, 0x00005914cb13b30f, 0x00000227a4c4e4f7,
  0x00040cbe5a9b2e73, 0x00040cbe5aa7c20b, 0x0000568516d510fb, 0x00000219d6e82623,
  0x0004064259e9d61e, 0x0004064259f669b6, 0x00005407c362bf0a, 0x0000020c58fcc7d8,
  0x0003fffb84a65bd2, 0x0003fffb84b2ef6a, 0x0000519c5fa6b1ca, 0x000001ff29d5c58f]

/-- The node `a = 7296` passes its test. -/
theorem periodNodeOk_node7296 : periodNodeOk periodBounds228 7296 = true := by
  cega

/-- The node `a = 7297` passes its test. -/
theorem periodNodeOk_node7297 : periodNodeOk periodBounds228 7297 = true := by
  cega

/-- The node `a = 7298` passes its test. -/
theorem periodNodeOk_node7298 : periodNodeOk periodBounds228 7298 = true := by
  cega

/-- The node `a = 7299` passes its test. -/
theorem periodNodeOk_node7299 : periodNodeOk periodBounds228 7299 = true := by
  cega

/-- The node `a = 7300` passes its test. -/
theorem periodNodeOk_node7300 : periodNodeOk periodBounds228 7300 = true := by
  cega

/-- The node `a = 7301` passes its test. -/
theorem periodNodeOk_node7301 : periodNodeOk periodBounds228 7301 = true := by
  cega

/-- The node `a = 7302` passes its test. -/
theorem periodNodeOk_node7302 : periodNodeOk periodBounds228 7302 = true := by
  cega

/-- The node `a = 7303` passes its test. -/
theorem periodNodeOk_node7303 : periodNodeOk periodBounds228 7303 = true := by
  cega

/-- The node `a = 7304` passes its test. -/
theorem periodNodeOk_node7304 : periodNodeOk periodBounds228 7304 = true := by
  cega

/-- The node `a = 7305` passes its test. -/
theorem periodNodeOk_node7305 : periodNodeOk periodBounds228 7305 = true := by
  cega

/-- The node `a = 7306` passes its test. -/
theorem periodNodeOk_node7306 : periodNodeOk periodBounds228 7306 = true := by
  cega

/-- The node `a = 7307` passes its test. -/
theorem periodNodeOk_node7307 : periodNodeOk periodBounds228 7307 = true := by
  cega

/-- The node `a = 7308` passes its test. -/
theorem periodNodeOk_node7308 : periodNodeOk periodBounds228 7308 = true := by
  cega

/-- The node `a = 7309` passes its test. -/
theorem periodNodeOk_node7309 : periodNodeOk periodBounds228 7309 = true := by
  cega

/-- The node `a = 7310` passes its test. -/
theorem periodNodeOk_node7310 : periodNodeOk periodBounds228 7310 = true := by
  cega

/-- The node `a = 7311` passes its test. -/
theorem periodNodeOk_node7311 : periodNodeOk periodBounds228 7311 = true := by
  cega

/-- The node `a = 7312` passes its test. -/
theorem periodNodeOk_node7312 : periodNodeOk periodBounds228 7312 = true := by
  cega

/-- The node `a = 7313` passes its test. -/
theorem periodNodeOk_node7313 : periodNodeOk periodBounds228 7313 = true := by
  cega

/-- The node `a = 7314` passes its test. -/
theorem periodNodeOk_node7314 : periodNodeOk periodBounds228 7314 = true := by
  cega

/-- The node `a = 7315` passes its test. -/
theorem periodNodeOk_node7315 : periodNodeOk periodBounds228 7315 = true := by
  cega

/-- The node `a = 7316` passes its test. -/
theorem periodNodeOk_node7316 : periodNodeOk periodBounds228 7316 = true := by
  cega

/-- The node `a = 7317` passes its test. -/
theorem periodNodeOk_node7317 : periodNodeOk periodBounds228 7317 = true := by
  cega

/-- The node `a = 7318` passes its test. -/
theorem periodNodeOk_node7318 : periodNodeOk periodBounds228 7318 = true := by
  cega

/-- The node `a = 7319` passes its test. -/
theorem periodNodeOk_node7319 : periodNodeOk periodBounds228 7319 = true := by
  cega

/-- The node `a = 7320` passes its test. -/
theorem periodNodeOk_node7320 : periodNodeOk periodBounds228 7320 = true := by
  cega

/-- The node `a = 7321` passes its test. -/
theorem periodNodeOk_node7321 : periodNodeOk periodBounds228 7321 = true := by
  cega

/-- The node `a = 7322` passes its test. -/
theorem periodNodeOk_node7322 : periodNodeOk periodBounds228 7322 = true := by
  cega

/-- The node `a = 7323` passes its test. -/
theorem periodNodeOk_node7323 : periodNodeOk periodBounds228 7323 = true := by
  cega

/-- The node `a = 7324` passes its test. -/
theorem periodNodeOk_node7324 : periodNodeOk periodBounds228 7324 = true := by
  cega

/-- The node `a = 7325` passes its test. -/
theorem periodNodeOk_node7325 : periodNodeOk periodBounds228 7325 = true := by
  cega

/-- The node `a = 7326` passes its test. -/
theorem periodNodeOk_node7326 : periodNodeOk periodBounds228 7326 = true := by
  cega

/-- The node `a = 7327` passes its test. -/
theorem periodNodeOk_node7327 : periodNodeOk periodBounds228 7327 = true := by
  cega

/-- The nodes `7296 ≤ a ≤ 7327` pass their tests. -/
theorem periodNodeOk_block228 (a : ℕ) (h₁ : 7296 ≤ a) (h₂ : a < 7328) :
    periodNodeOk periodBounds228 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7296, periodNodeOk_node7297, periodNodeOk_node7298, periodNodeOk_node7299,
    periodNodeOk_node7300, periodNodeOk_node7301, periodNodeOk_node7302, periodNodeOk_node7303,
    periodNodeOk_node7304, periodNodeOk_node7305, periodNodeOk_node7306, periodNodeOk_node7307,
    periodNodeOk_node7308, periodNodeOk_node7309, periodNodeOk_node7310, periodNodeOk_node7311,
    periodNodeOk_node7312, periodNodeOk_node7313, periodNodeOk_node7314, periodNodeOk_node7315,
    periodNodeOk_node7316, periodNodeOk_node7317, periodNodeOk_node7318, periodNodeOk_node7319,
    periodNodeOk_node7320, periodNodeOk_node7321, periodNodeOk_node7322, periodNodeOk_node7323,
    periodNodeOk_node7324, periodNodeOk_node7325, periodNodeOk_node7326, periodNodeOk_node7327]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
