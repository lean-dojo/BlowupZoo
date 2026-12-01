/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes138
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4800 to 4831 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4800 ≤ a ≤ 4831`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `138` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds150`: the stored words of the 32 nodes.
* `periodNodeOk_node4800` to `periodNodeOk_node4831`: one node each.
* `periodNodeOk_block150`: the 32 nodes together.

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

/-- The stored words of the nodes `4800` to `4831`: four words of 64 bits a node, a node a line. -/
def periodBounds150 : List ℕ := [
  0x0009a7811b1fa2ad, 0x0009a7811b2c3645, 0x00024a425b72b85e, 0x000009fdb48663fa,
  0x0009be8b21c90217, 0x0009be8b21d595af, 0x00025498cf8965fd, 0x00000a28d6865ba7,
  0x0009d6da51d00d43, 0x0009d6da51dca0db, 0x00025f04fc487ebf, 0x00000a5566b2d2e1,
  0x0009f07bc92bac59, 0x0009f07bc9383ff1, 0x000269886eee0af8, 0x00000a838947f85f,
  0x000a0b7d19fbd0f3, 0x000a0b7d1a08648b, 0x000274250a2db8c2, 0x00000ab36564795a,
  0x000a27ec60f31776, 0x000a27ec60ffab0e, 0x00027edd0e7573b9, 0x00000ae5252c0d64,
  0x000a45d85c1da328, 0x000a45d85c2a36c0, 0x000289b322a76209, 0x00000b18f5ea6b47,
  0x000a65507cb58488, 0x000a65507cc21820, 0x000294aa5d47eb14, 0x00000b4f083697ca,
  0x000a8664f01ecd0b, 0x000a8664f02b60a3, 0x00029fc64e1d1c31, 0x00000b87901672dc,
  0x000aa9269ead6c7c, 0x000aa9269eba0014, 0x0002ab0b083bf41d, 0x00000bc2c5225a7a,
  0x000acda721d2f1a4, 0x000acda721df853c, 0x0002b67d2c7fdeb3, 0x00000c00e2a8af8d,
  0x000af3f8b5f84af4, 0x000af3f8b604de8d, 0x0002c221f468dfeb, 0x00000c4227d102a2,
  0x000b1c2e2ddb6665, 0x000b1c2e2de7f9fd, 0x0002cdff3d5d6367, 0x00000c86d7beae06,
  0x000b465aed4936d6, 0x000b465aed55ca6e, 0x0002da1b944d13ca, 0x00000ccf39b2a925,
  0x000b7292ef5b6d6d, 0x000b7292ef680105, 0x0002e67e41b2351a, 0x00000d1b992c6bb1,
  0x000ba0ead9554e3c, 0x000ba0ead961e1d4, 0x0002f32f55ee80fd, 0x00000d6c4609c446,
  0x000bd1781796a293, 0x000bd17817a3362b, 0x00030037b5ff51c7, 0x00000dc194a59177,
  0x000c0450fede1371, 0x000c0450feeaa709, 0x00030da12883095b, 0x00000e1bddf552d9,
  0x000c398cea31e240, 0x000c398cea3e75d8, 0x00031b7663073907, 0x00000e7b7fa586c8,
  0x000c71444ddf5d65, 0x000c71444debf0fd, 0x000329c317945f13, 0x00000ee0dc34c10a,
  0x000cab90ba2fc8fb, 0x000cab90ba3c5c93, 0x00033894026959a2, 0x00000f4c5b0d56e6,
  0x000ce88ccc3c617d, 0x000ce88ccc48f515, 0x000347f6f7d63728, 0x00000fbe689d6a53,
  0x000d28540fc79209, 0x000d28540fd425a1, 0x000357faf22404b7, 0x00001037766d0b6c,
  0x000d6b02d90d9deb, 0x000d6b02d91a3183, 0x000368b01f75b788, 0x000010b7fb3219eb,
  0x000db0b620088cde, 0x000db0b620152076, 0x00037a27ef8d447d, 0x0000114072e18bab,
  0x000df98b66e89e44, 0x000df98b66f531dc, 0x00038c75215f380d, 0x000011d15ebdc2c8,
  0x000e45a0b344075d, 0x000e45a0b3509af5, 0x00039fabd05e6488, 0x0000126b4561ad7b,
  0x000e95149d18d675, 0x000e95149d256a0d, 0x0003b3e181683fd9, 0x0000130eb2c88008,
  0x000ee80671189e9a, 0x000ee80671253232, 0x0003c92d2f391508, 0x000013bc3851f1ad,
  0x000f3e965e2d0b5e, 0x000f3e965e399ef6, 0x0003dfa7564d25b7, 0x000014746cc2fae7,
  0x000f98e5a226c70f, 0x000f98e5a2335aa7, 0x0003f76a00113b18, 0x00001537ec432069,
  0x000ff716a83f58d4, 0x000ff716a84bec6c, 0x00041090cd421069, 0x0000160758565862]

/-- The node `a = 4800` passes its test. -/
theorem periodNodeOk_node4800 : periodNodeOk periodBounds150 4800 = true := by
  cega

/-- The node `a = 4801` passes its test. -/
theorem periodNodeOk_node4801 : periodNodeOk periodBounds150 4801 = true := by
  cega

/-- The node `a = 4802` passes its test. -/
theorem periodNodeOk_node4802 : periodNodeOk periodBounds150 4802 = true := by
  cega

/-- The node `a = 4803` passes its test. -/
theorem periodNodeOk_node4803 : periodNodeOk periodBounds150 4803 = true := by
  cega

/-- The node `a = 4804` passes its test. -/
theorem periodNodeOk_node4804 : periodNodeOk periodBounds150 4804 = true := by
  cega

/-- The node `a = 4805` passes its test. -/
theorem periodNodeOk_node4805 : periodNodeOk periodBounds150 4805 = true := by
  cega

/-- The node `a = 4806` passes its test. -/
theorem periodNodeOk_node4806 : periodNodeOk periodBounds150 4806 = true := by
  cega

/-- The node `a = 4807` passes its test. -/
theorem periodNodeOk_node4807 : periodNodeOk periodBounds150 4807 = true := by
  cega

/-- The node `a = 4808` passes its test. -/
theorem periodNodeOk_node4808 : periodNodeOk periodBounds150 4808 = true := by
  cega

/-- The node `a = 4809` passes its test. -/
theorem periodNodeOk_node4809 : periodNodeOk periodBounds150 4809 = true := by
  cega

/-- The node `a = 4810` passes its test. -/
theorem periodNodeOk_node4810 : periodNodeOk periodBounds150 4810 = true := by
  cega

/-- The node `a = 4811` passes its test. -/
theorem periodNodeOk_node4811 : periodNodeOk periodBounds150 4811 = true := by
  cega

/-- The node `a = 4812` passes its test. -/
theorem periodNodeOk_node4812 : periodNodeOk periodBounds150 4812 = true := by
  cega

/-- The node `a = 4813` passes its test. -/
theorem periodNodeOk_node4813 : periodNodeOk periodBounds150 4813 = true := by
  cega

/-- The node `a = 4814` passes its test. -/
theorem periodNodeOk_node4814 : periodNodeOk periodBounds150 4814 = true := by
  cega

/-- The node `a = 4815` passes its test. -/
theorem periodNodeOk_node4815 : periodNodeOk periodBounds150 4815 = true := by
  cega

/-- The node `a = 4816` passes its test. -/
theorem periodNodeOk_node4816 : periodNodeOk periodBounds150 4816 = true := by
  cega

/-- The node `a = 4817` passes its test. -/
theorem periodNodeOk_node4817 : periodNodeOk periodBounds150 4817 = true := by
  cega

/-- The node `a = 4818` passes its test. -/
theorem periodNodeOk_node4818 : periodNodeOk periodBounds150 4818 = true := by
  cega

/-- The node `a = 4819` passes its test. -/
theorem periodNodeOk_node4819 : periodNodeOk periodBounds150 4819 = true := by
  cega

/-- The node `a = 4820` passes its test. -/
theorem periodNodeOk_node4820 : periodNodeOk periodBounds150 4820 = true := by
  cega

/-- The node `a = 4821` passes its test. -/
theorem periodNodeOk_node4821 : periodNodeOk periodBounds150 4821 = true := by
  cega

/-- The node `a = 4822` passes its test. -/
theorem periodNodeOk_node4822 : periodNodeOk periodBounds150 4822 = true := by
  cega

/-- The node `a = 4823` passes its test. -/
theorem periodNodeOk_node4823 : periodNodeOk periodBounds150 4823 = true := by
  cega

/-- The node `a = 4824` passes its test. -/
theorem periodNodeOk_node4824 : periodNodeOk periodBounds150 4824 = true := by
  cega

/-- The node `a = 4825` passes its test. -/
theorem periodNodeOk_node4825 : periodNodeOk periodBounds150 4825 = true := by
  cega

/-- The node `a = 4826` passes its test. -/
theorem periodNodeOk_node4826 : periodNodeOk periodBounds150 4826 = true := by
  cega

/-- The node `a = 4827` passes its test. -/
theorem periodNodeOk_node4827 : periodNodeOk periodBounds150 4827 = true := by
  cega

/-- The node `a = 4828` passes its test. -/
theorem periodNodeOk_node4828 : periodNodeOk periodBounds150 4828 = true := by
  cega

/-- The node `a = 4829` passes its test. -/
theorem periodNodeOk_node4829 : periodNodeOk periodBounds150 4829 = true := by
  cega

/-- The node `a = 4830` passes its test. -/
theorem periodNodeOk_node4830 : periodNodeOk periodBounds150 4830 = true := by
  cega

/-- The node `a = 4831` passes its test. -/
theorem periodNodeOk_node4831 : periodNodeOk periodBounds150 4831 = true := by
  cega

/-- The nodes `4800 ≤ a ≤ 4831` pass their tests. -/
theorem periodNodeOk_block150 (a : ℕ) (h₁ : 4800 ≤ a) (h₂ : a < 4832) :
    periodNodeOk periodBounds150 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4800, periodNodeOk_node4801, periodNodeOk_node4802, periodNodeOk_node4803,
    periodNodeOk_node4804, periodNodeOk_node4805, periodNodeOk_node4806, periodNodeOk_node4807,
    periodNodeOk_node4808, periodNodeOk_node4809, periodNodeOk_node4810, periodNodeOk_node4811,
    periodNodeOk_node4812, periodNodeOk_node4813, periodNodeOk_node4814, periodNodeOk_node4815,
    periodNodeOk_node4816, periodNodeOk_node4817, periodNodeOk_node4818, periodNodeOk_node4819,
    periodNodeOk_node4820, periodNodeOk_node4821, periodNodeOk_node4822, periodNodeOk_node4823,
    periodNodeOk_node4824, periodNodeOk_node4825, periodNodeOk_node4826, periodNodeOk_node4827,
    periodNodeOk_node4828, periodNodeOk_node4829, periodNodeOk_node4830, periodNodeOk_node4831]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
