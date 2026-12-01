/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes143
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4960 to 4991 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4960 ≤ a ≤ 4991`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `143` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds155`: the stored words of the 32 nodes.
* `periodNodeOk_node4960` to `periodNodeOk_node4991`: one node each.
* `periodNodeOk_block155`: the 32 nodes together.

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

/-- The stored words of the nodes `4960` to `4991`: four words of 64 bits a node, a node a line. -/
def periodBounds155 : List ℕ := [
  0x00064471e0d227f7, 0x00064471e0debb8f, 0x0031badcd1b1bd2b, 0x00043ef45c12d408,
  0x0006afa75baac78d, 0x0006afa75bb75b25, 0x00319bbd678b4c35, 0x000430321bfe8850,
  0x00071a7bc3b59ce3, 0x00071a7bc3c2307b, 0x0031908d6317e082, 0x00042064ade16b07,
  0x0007829c29838adb, 0x0007829c29901e73, 0x003199a0d4021e93, 0x00040fabc78f87f1,
  0x0007e5dcb3db7b40, 0x0007e5dcb3e80ed8, 0x0031b7061b197090, 0x0003fe2a1d61f8a0,
  0x0008423fda24d999, 0x0008423fda316d31, 0x0031e87d2297751b, 0x0003ec04f9f07090,
  0x000895fd42b1d3e8, 0x000895fd42be6780, 0x00322d6f11451481, 0x0003d963b783c205,
  0x0008df881d26c6f7, 0x0008df881d335a8f, 0x003284e6cbe08519, 0x0003c66f1a2799f4,
  0x00091d94bff9774c, 0x00091d94c0060ae4, 0x0032ed8a9feaa57a, 0x0003b3508a6e809d,
  0x00094f1d450cc253, 0x00094f1d451955eb, 0x0033659778a2bd7c, 0x0003a0313273a748,
  0x00097364e053c459, 0x00097364e06057f1, 0x0033eade01ad6721, 0x00038d3900641b22,
  0x000989f9b576bef3, 0x000989f9b583528b, 0x00347ac219de156e, 0x00037a8d93cf0e9e,
  0x000992b50554cb3e, 0x000992b505615ed6, 0x0035123cf30e41ca, 0x000368511d151fe6,
  0x00098db9a6446cd0, 0x00098db9a6510068, 0x0035ade23122d25f, 0x000356a1386a4895,
  0x00097b70d513dcce, 0x00097b70d5207066, 0x003649e849cb4f7e, 0x00034595cfd6e4e3,
  0x00095c8583ddf82f, 0x00095c8583ea8bc7, 0x0036e2344fdc733a, 0x00033540114d1229,
  0x000931de5aee8ba9, 0x000931de5afb1f41, 0x0037726938779a05, 0x000325a98710108e,
  0x0008fc96a57d8862, 0x0008fc96a58a1bfa, 0x0037f5fa85f8cb63, 0x000316d361234417,
  0x0008bdf660e889d1, 0x0008bdf660f51d69, 0x003868421de26e73, 0x000308b5fe130332,
  0x000877699c72bb19, 0x000877699c7f4eb1, 0x0038c498e53365ac, 0x0002fb40c00a32a1,
  0x00082a774df4290c, 0x00082a774e00bca4, 0x0039067193c74285, 0x0002ee5a38bc2987,
  0x0007d8b7b9ca87fd, 0x0007d8b7b9d71b95, 0x003929750605a8d4, 0x0002e1e0b3364577,
  0x000783ca8d123a04, 0x000783ca8d1ecd9c, 0x0039299f2f026d6f, 0x0002d5ab1e4b4de9,
  0x00072d4cd1b9f3b3, 0x00072d4cd1c6874b, 0x0039035baf295bc2, 0x0002c98a553054b7,
  0x0006d6cef2dc90b9, 0x0006d6cef2e92451, 0x0038b3a0ff73abb1, 0x0002bd4abe5a829e,
  0x000681cb19308a48, 0x000681cb193d1de0, 0x0038380919655e52, 0x0002b0b63315bba8,
  0x00062f9c3647af0d, 0x00062f9c365442a5, 0x00378ee68a8583fe, 0x0002a3961d102826,
  0x0005e1761cdea498, 0x0005e1761ceb3830, 0x0036b754f7ae2faf, 0x000295b5b2a4c355,
  0x0005985f0116d81c, 0x0005985f01236bb4, 0x0035b144396a3956, 0x000286e4376e7800,
  0x0005552aac018597, 0x0005552aac0e192f, 0x00347d7d6d7a6999, 0x000276f724f3e2c4,
  0x0005187793ea871f, 0x0005187793f71ab7, 0x00331da19842c530, 0x000265cc1f4427ca,
  0x0004e2adea2f1363, 0x0004e2adea3ba6fb, 0x00319421b7fe49a3, 0x0002534a9b3f59c7]

/-- The node `a = 4960` passes its test. -/
theorem periodNodeOk_node4960 : periodNodeOk periodBounds155 4960 = true := by
  cega

/-- The node `a = 4961` passes its test. -/
theorem periodNodeOk_node4961 : periodNodeOk periodBounds155 4961 = true := by
  cega

/-- The node `a = 4962` passes its test. -/
theorem periodNodeOk_node4962 : periodNodeOk periodBounds155 4962 = true := by
  cega

/-- The node `a = 4963` passes its test. -/
theorem periodNodeOk_node4963 : periodNodeOk periodBounds155 4963 = true := by
  cega

/-- The node `a = 4964` passes its test. -/
theorem periodNodeOk_node4964 : periodNodeOk periodBounds155 4964 = true := by
  cega

/-- The node `a = 4965` passes its test. -/
theorem periodNodeOk_node4965 : periodNodeOk periodBounds155 4965 = true := by
  cega

/-- The node `a = 4966` passes its test. -/
theorem periodNodeOk_node4966 : periodNodeOk periodBounds155 4966 = true := by
  cega

/-- The node `a = 4967` passes its test. -/
theorem periodNodeOk_node4967 : periodNodeOk periodBounds155 4967 = true := by
  cega

/-- The node `a = 4968` passes its test. -/
theorem periodNodeOk_node4968 : periodNodeOk periodBounds155 4968 = true := by
  cega

/-- The node `a = 4969` passes its test. -/
theorem periodNodeOk_node4969 : periodNodeOk periodBounds155 4969 = true := by
  cega

/-- The node `a = 4970` passes its test. -/
theorem periodNodeOk_node4970 : periodNodeOk periodBounds155 4970 = true := by
  cega

/-- The node `a = 4971` passes its test. -/
theorem periodNodeOk_node4971 : periodNodeOk periodBounds155 4971 = true := by
  cega

/-- The node `a = 4972` passes its test. -/
theorem periodNodeOk_node4972 : periodNodeOk periodBounds155 4972 = true := by
  cega

/-- The node `a = 4973` passes its test. -/
theorem periodNodeOk_node4973 : periodNodeOk periodBounds155 4973 = true := by
  cega

/-- The node `a = 4974` passes its test. -/
theorem periodNodeOk_node4974 : periodNodeOk periodBounds155 4974 = true := by
  cega

/-- The node `a = 4975` passes its test. -/
theorem periodNodeOk_node4975 : periodNodeOk periodBounds155 4975 = true := by
  cega

/-- The node `a = 4976` passes its test. -/
theorem periodNodeOk_node4976 : periodNodeOk periodBounds155 4976 = true := by
  cega

/-- The node `a = 4977` passes its test. -/
theorem periodNodeOk_node4977 : periodNodeOk periodBounds155 4977 = true := by
  cega

/-- The node `a = 4978` passes its test. -/
theorem periodNodeOk_node4978 : periodNodeOk periodBounds155 4978 = true := by
  cega

/-- The node `a = 4979` passes its test. -/
theorem periodNodeOk_node4979 : periodNodeOk periodBounds155 4979 = true := by
  cega

/-- The node `a = 4980` passes its test. -/
theorem periodNodeOk_node4980 : periodNodeOk periodBounds155 4980 = true := by
  cega

/-- The node `a = 4981` passes its test. -/
theorem periodNodeOk_node4981 : periodNodeOk periodBounds155 4981 = true := by
  cega

/-- The node `a = 4982` passes its test. -/
theorem periodNodeOk_node4982 : periodNodeOk periodBounds155 4982 = true := by
  cega

/-- The node `a = 4983` passes its test. -/
theorem periodNodeOk_node4983 : periodNodeOk periodBounds155 4983 = true := by
  cega

/-- The node `a = 4984` passes its test. -/
theorem periodNodeOk_node4984 : periodNodeOk periodBounds155 4984 = true := by
  cega

/-- The node `a = 4985` passes its test. -/
theorem periodNodeOk_node4985 : periodNodeOk periodBounds155 4985 = true := by
  cega

/-- The node `a = 4986` passes its test. -/
theorem periodNodeOk_node4986 : periodNodeOk periodBounds155 4986 = true := by
  cega

/-- The node `a = 4987` passes its test. -/
theorem periodNodeOk_node4987 : periodNodeOk periodBounds155 4987 = true := by
  cega

/-- The node `a = 4988` passes its test. -/
theorem periodNodeOk_node4988 : periodNodeOk periodBounds155 4988 = true := by
  cega

/-- The node `a = 4989` passes its test. -/
theorem periodNodeOk_node4989 : periodNodeOk periodBounds155 4989 = true := by
  cega

/-- The node `a = 4990` passes its test. -/
theorem periodNodeOk_node4990 : periodNodeOk periodBounds155 4990 = true := by
  cega

/-- The node `a = 4991` passes its test. -/
theorem periodNodeOk_node4991 : periodNodeOk periodBounds155 4991 = true := by
  cega

/-- The nodes `4960 ≤ a ≤ 4991` pass their tests. -/
theorem periodNodeOk_block155 (a : ℕ) (h₁ : 4960 ≤ a) (h₂ : a < 4992) :
    periodNodeOk periodBounds155 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4960, periodNodeOk_node4961, periodNodeOk_node4962, periodNodeOk_node4963,
    periodNodeOk_node4964, periodNodeOk_node4965, periodNodeOk_node4966, periodNodeOk_node4967,
    periodNodeOk_node4968, periodNodeOk_node4969, periodNodeOk_node4970, periodNodeOk_node4971,
    periodNodeOk_node4972, periodNodeOk_node4973, periodNodeOk_node4974, periodNodeOk_node4975,
    periodNodeOk_node4976, periodNodeOk_node4977, periodNodeOk_node4978, periodNodeOk_node4979,
    periodNodeOk_node4980, periodNodeOk_node4981, periodNodeOk_node4982, periodNodeOk_node4983,
    periodNodeOk_node4984, periodNodeOk_node4985, periodNodeOk_node4986, periodNodeOk_node4987,
    periodNodeOk_node4988, periodNodeOk_node4989, periodNodeOk_node4990, periodNodeOk_node4991]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
