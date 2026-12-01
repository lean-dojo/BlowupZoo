/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes227
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7648 to 7679 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7648 ≤ a ≤ 7679`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `227` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds239`: the stored words of the 32 nodes.
* `periodNodeOk_node7648` to `periodNodeOk_node7679`: one node each.
* `periodNodeOk_block239`: the 32 nodes together.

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

/-- The stored words of the nodes `7648` to `7679`: four words of 64 bits a node, a node a line. -/
def periodBounds239 : List ℕ := [
  0x00074997b20c9afd, 0x00074997b2192e95, 0x00000013640a8486, 0x000000002e7632d3,
  0x00075e810d8f0ff0, 0x00075e810d9ba388, 0x000000134cb54d0e, 0x000000002f2fba6c,
  0x0007738968dfc84d, 0x0007738968ec5be5, 0x0000001335eadec6, 0x000000002fec1e8d,
  0x000788ac065bd416, 0x000788ac066867ae, 0x000000131fa3f86e, 0x0000000030ab27de,
  0x00079de4cb619e6c, 0x00079de4cb6e3204, 0x0000001309d998de, 0x00000000316c9640,
  0x0007b33069ddaaac, 0x0007b33069ea3e44, 0x00000012f48529a1, 0x0000000032302331,
  0x0007c88c55aa6b80, 0x0007c88c55b6ff18, 0x00000012dfa09b54, 0x0000000032f585f0,
  0x0007ddf68612a87a, 0x0007ddf6861f3c12, 0x00000012cb266ddd, 0x0000000033bc7867,
  0x0007f36d10109518, 0x0007f36d101d28b0, 0x00000012b711a2d0, 0x000000003484bbda,
  0x000808edaf938c26, 0x000808edafa01fbe, 0x00000012a35d9d22, 0x00000000354e1c49,
  0x00081e755b05c282, 0x00081e755b12561a, 0x000000129005f509, 0x00000000361871b7,
  0x000833fffb570968, 0x000833fffb639d00, 0x000000127d064971, 0x0000000036e39f24,
  0x000849885bed8788, 0x000849885bfa1b21, 0x000000126a5a18b0, 0x0000000037af8f4d,
  0x00085f085a1cf239, 0x00085f085a2985d1, 0x0000001257fca88f, 0x00000000387c3007,
  0x000874794d5ecd9f, 0x000874794d6b6137, 0x0000001245e90254, 0x0000000039496d24,
  0x000889d493a21d9d, 0x000889d493aeb135, 0x00000012341a032d, 0x000000003a172c08,
  0x00089f1423270d55, 0x00089f142333a0ed, 0x00000012228a7d1b, 0x000000003ae548e3,
  0x0008b433005c9762, 0x0008b43300692afa, 0x00000012113560f8, 0x000000003bb39625,
  0x0008c92d7b5ba5eb, 0x0008c92d7b683983, 0x000000120015e86a, 0x000000003c81de55,
  0x0008de0124f4212b, 0x0008de012500b4c3, 0x00000011ef27b6d6, 0x000000003d4fe7d6,
  0x0008f2ac7bde24e6, 0x0008f2ac7beab87e, 0x00000011de66ea54, 0x000000003e1d79e0,
  0x0009072e637a2e47, 0x0009072e6386c1df, 0x00000011cdd01927, 0x000000003eea618a,
  0x00091b8582a4d768, 0x00091b8582b16b00, 0x00000011bd603c7a, 0x000000003fb675ca,
  0x00092fafaf8bdcc4, 0x00092fafaf98705c, 0x00000011ad148cef, 0x0000000040819989,
  0x000943a98bc1e4d4, 0x000943a98bce786c, 0x000000119cea5884, 0x00000000414bbb4c,
  0x0009576e6a3ca54c, 0x0009576e6a4938e4, 0x000000118cdedab2, 0x000000004214d288,
  0x00096af88932539f, 0x00096af8893ee737, 0x000000117cef1ef9, 0x0000000042dcdb25,
  0x00097e419700d787, 0x00097e41970d6b1f, 0x000000116d17f3c8, 0x0000000043a3d045,
  0x0009914367738d95, 0x000991436780212d, 0x000000115d55f03d, 0x000000004469a756,
  0x0009a3f8b22587b3, 0x0009a3f8b2321b4b, 0x000000114da58b14, 0x00000000452e4c99,
  0x0009b65daede6b1d, 0x0009b65daeeafeb5, 0x000000113e033da9, 0x0000000045f1a1d6,
  0x0009c8706b233846, 0x0009c8706b2fcbde, 0x000000112e6bab55, 0x0000000046b37f7d]

/-- The node `a = 7648` passes its test. -/
theorem periodNodeOk_node7648 : periodNodeOk periodBounds239 7648 = true := by
  cega

/-- The node `a = 7649` passes its test. -/
theorem periodNodeOk_node7649 : periodNodeOk periodBounds239 7649 = true := by
  cega

/-- The node `a = 7650` passes its test. -/
theorem periodNodeOk_node7650 : periodNodeOk periodBounds239 7650 = true := by
  cega

/-- The node `a = 7651` passes its test. -/
theorem periodNodeOk_node7651 : periodNodeOk periodBounds239 7651 = true := by
  cega

/-- The node `a = 7652` passes its test. -/
theorem periodNodeOk_node7652 : periodNodeOk periodBounds239 7652 = true := by
  cega

/-- The node `a = 7653` passes its test. -/
theorem periodNodeOk_node7653 : periodNodeOk periodBounds239 7653 = true := by
  cega

/-- The node `a = 7654` passes its test. -/
theorem periodNodeOk_node7654 : periodNodeOk periodBounds239 7654 = true := by
  cega

/-- The node `a = 7655` passes its test. -/
theorem periodNodeOk_node7655 : periodNodeOk periodBounds239 7655 = true := by
  cega

/-- The node `a = 7656` passes its test. -/
theorem periodNodeOk_node7656 : periodNodeOk periodBounds239 7656 = true := by
  cega

/-- The node `a = 7657` passes its test. -/
theorem periodNodeOk_node7657 : periodNodeOk periodBounds239 7657 = true := by
  cega

/-- The node `a = 7658` passes its test. -/
theorem periodNodeOk_node7658 : periodNodeOk periodBounds239 7658 = true := by
  cega

/-- The node `a = 7659` passes its test. -/
theorem periodNodeOk_node7659 : periodNodeOk periodBounds239 7659 = true := by
  cega

/-- The node `a = 7660` passes its test. -/
theorem periodNodeOk_node7660 : periodNodeOk periodBounds239 7660 = true := by
  cega

/-- The node `a = 7661` passes its test. -/
theorem periodNodeOk_node7661 : periodNodeOk periodBounds239 7661 = true := by
  cega

/-- The node `a = 7662` passes its test. -/
theorem periodNodeOk_node7662 : periodNodeOk periodBounds239 7662 = true := by
  cega

/-- The node `a = 7663` passes its test. -/
theorem periodNodeOk_node7663 : periodNodeOk periodBounds239 7663 = true := by
  cega

/-- The node `a = 7664` passes its test. -/
theorem periodNodeOk_node7664 : periodNodeOk periodBounds239 7664 = true := by
  cega

/-- The node `a = 7665` passes its test. -/
theorem periodNodeOk_node7665 : periodNodeOk periodBounds239 7665 = true := by
  cega

/-- The node `a = 7666` passes its test. -/
theorem periodNodeOk_node7666 : periodNodeOk periodBounds239 7666 = true := by
  cega

/-- The node `a = 7667` passes its test. -/
theorem periodNodeOk_node7667 : periodNodeOk periodBounds239 7667 = true := by
  cega

/-- The node `a = 7668` passes its test. -/
theorem periodNodeOk_node7668 : periodNodeOk periodBounds239 7668 = true := by
  cega

/-- The node `a = 7669` passes its test. -/
theorem periodNodeOk_node7669 : periodNodeOk periodBounds239 7669 = true := by
  cega

/-- The node `a = 7670` passes its test. -/
theorem periodNodeOk_node7670 : periodNodeOk periodBounds239 7670 = true := by
  cega

/-- The node `a = 7671` passes its test. -/
theorem periodNodeOk_node7671 : periodNodeOk periodBounds239 7671 = true := by
  cega

/-- The node `a = 7672` passes its test. -/
theorem periodNodeOk_node7672 : periodNodeOk periodBounds239 7672 = true := by
  cega

/-- The node `a = 7673` passes its test. -/
theorem periodNodeOk_node7673 : periodNodeOk periodBounds239 7673 = true := by
  cega

/-- The node `a = 7674` passes its test. -/
theorem periodNodeOk_node7674 : periodNodeOk periodBounds239 7674 = true := by
  cega

/-- The node `a = 7675` passes its test. -/
theorem periodNodeOk_node7675 : periodNodeOk periodBounds239 7675 = true := by
  cega

/-- The node `a = 7676` passes its test. -/
theorem periodNodeOk_node7676 : periodNodeOk periodBounds239 7676 = true := by
  cega

/-- The node `a = 7677` passes its test. -/
theorem periodNodeOk_node7677 : periodNodeOk periodBounds239 7677 = true := by
  cega

/-- The node `a = 7678` passes its test. -/
theorem periodNodeOk_node7678 : periodNodeOk periodBounds239 7678 = true := by
  cega

/-- The node `a = 7679` passes its test. -/
theorem periodNodeOk_node7679 : periodNodeOk periodBounds239 7679 = true := by
  cega

/-- The nodes `7648 ≤ a ≤ 7679` pass their tests. -/
theorem periodNodeOk_block239 (a : ℕ) (h₁ : 7648 ≤ a) (h₂ : a < 7680) :
    periodNodeOk periodBounds239 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7648, periodNodeOk_node7649, periodNodeOk_node7650, periodNodeOk_node7651,
    periodNodeOk_node7652, periodNodeOk_node7653, periodNodeOk_node7654, periodNodeOk_node7655,
    periodNodeOk_node7656, periodNodeOk_node7657, periodNodeOk_node7658, periodNodeOk_node7659,
    periodNodeOk_node7660, periodNodeOk_node7661, periodNodeOk_node7662, periodNodeOk_node7663,
    periodNodeOk_node7664, periodNodeOk_node7665, periodNodeOk_node7666, periodNodeOk_node7667,
    periodNodeOk_node7668, periodNodeOk_node7669, periodNodeOk_node7670, periodNodeOk_node7671,
    periodNodeOk_node7672, periodNodeOk_node7673, periodNodeOk_node7674, periodNodeOk_node7675,
    periodNodeOk_node7676, periodNodeOk_node7677, periodNodeOk_node7678, periodNodeOk_node7679]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
