/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes126
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4416 to 4447 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4416 ≤ a ≤ 4447`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `126` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds138`: the stored words of the 32 nodes.
* `periodNodeOk_node4416` to `periodNodeOk_node4447`: one node each.
* `periodNodeOk_block138`: the 32 nodes together.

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

/-- The stored words of the nodes `4416` to `4447`: four words of 64 bits a node, a node a line. -/
def periodBounds138 : List ℕ := [
  0x00175bd5fb0242a0, 0x00175bd5fb0ed638, 0x000000153a18db4e, 0x00000000250b9bc1,
  0x0017544abaa8668f, 0x0017544abab4fa27, 0x000000155f26e71d, 0x0000000024a5f4f8,
  0x00174c9cc88f0ffb, 0x00174c9cc89ba393, 0x0000001585548f7e, 0x000000002447b953,
  0x001744c9fadf04f8, 0x001744c9faeb9890, 0x00000015acab4228, 0x0000000023f13505,
  0x00173ccf0b55a385, 0x00173ccf0b62371d, 0x00000015d5348be4, 0x0000000023a2c039,
  0x001734a8006041b8, 0x001734a8006cd550, 0x00000015fefa52c2, 0x00000000235cbf37,
  0x00172c50e27b5d69, 0x00172c50e287f101, 0x000000162a070c3a, 0x00000000231fa058,
  0x001723c69477bf5b, 0x001723c6948452f3, 0x000000165665e3bd, 0x0000000022ebd83c,
  0x00171b079c1418a4, 0x00171b079c20ac3c, 0x000000168422c951, 0x0000000022c1dd23,
  0x00171214aa6fa363, 0x00171214aa7c36fb, 0x00000016b34a6511, 0x0000000022a2226d,
  0x001708f0c114c942, 0x001708f0c1215cda, 0x00000016e3e9f1fb, 0x00000000228d1541,
  0x0016ffa0e5ffb0cd, 0x0016ffa0e60c4465, 0x00000017160f0829, 0x0000000022831b14,
  0x0016f62b72399354, 0x0016f62b724626ec, 0x0000001749c7620b, 0x0000000022849264,
  0x0016ec971d8f05fd, 0x0016ec971d9b9995, 0x000000177f20a9c7, 0x000000002291d579,
  0x0016e2e9f9399ba7, 0x0016e2e9f9462f3f, 0x00000017b6285a18, 0x0000000022ab3ea5,
  0x0016d9288f9ae332, 0x0016d9288fa776ca, 0x00000017eeebba39, 0x0000000022d12d0a,
  0x0016cf5557944169, 0x0016cf5557a0d501, 0x000000182977f677, 0x00000000230408e0,
  0x0016c57098754060, 0x0016c5709881d3f8, 0x0000001865da50ea, 0x0000000023444653,
  0x0016bb78c3c70d4d, 0x0016bb78c3d3a0e5, 0x00000018a4206085, 0x0000000023926653,
  0x0016b16b316148af, 0x0016b16b316ddc47, 0x00000018e458515e, 0x0000000023eef52f,
  0x0016a74515522762, 0x0016a745155ebafa, 0x00000019269118a1, 0x00000000245a8751,
  0x00169d047a9d807a, 0x00169d047aaa1412, 0x000000196ada9105, 0x0000000024d5b4cf,
  0x001692a90c7f6da9, 0x001692a90c8c0141, 0x00000019b14579a1, 0x00000000256114de,
  0x00168834824c321a, 0x001688348258c5b2, 0x00000019f9e3573f, 0x0000000025fd3a1a,
  0x00167daa9635ec54, 0x00167daa96427fec, 0x0000001a44c63ec6, 0x0000000026aab07d,
  0x0016731088d84e48, 0x0016731088e4e1e0, 0x0000001a92009477, 0x000000002769fd74,
  0x0016686c4cac008c, 0x0016686c4cb89424, 0x0000001ae1a4ce4c, 0x00000000283ba212,
  0x00165dc387b4f900, 0x00165dc387c18c98, 0x0000001b33c54772, 0x0000000029201eea,
  0x0016531aa29fe76f, 0x0016531aa2ac7b07, 0x0000001b88742f52, 0x000000002a17f8bd,
  0x0016487419489fd4, 0x001648741955336c, 0x0000001bdfc398bc, 0x000000002b23bcfa,
  0x00163dd0323eb929, 0x00163dd0324b4cc1, 0x0000001c39c5a6f0, 0x000000002c440517,
  0x0016332d2c913386, 0x0016332d2c9dc71e, 0x0000001c968ccfac, 0x000000002d797801]

/-- The node `a = 4416` passes its test. -/
theorem periodNodeOk_node4416 : periodNodeOk periodBounds138 4416 = true := by
  cega

/-- The node `a = 4417` passes its test. -/
theorem periodNodeOk_node4417 : periodNodeOk periodBounds138 4417 = true := by
  cega

/-- The node `a = 4418` passes its test. -/
theorem periodNodeOk_node4418 : periodNodeOk periodBounds138 4418 = true := by
  cega

/-- The node `a = 4419` passes its test. -/
theorem periodNodeOk_node4419 : periodNodeOk periodBounds138 4419 = true := by
  cega

/-- The node `a = 4420` passes its test. -/
theorem periodNodeOk_node4420 : periodNodeOk periodBounds138 4420 = true := by
  cega

/-- The node `a = 4421` passes its test. -/
theorem periodNodeOk_node4421 : periodNodeOk periodBounds138 4421 = true := by
  cega

/-- The node `a = 4422` passes its test. -/
theorem periodNodeOk_node4422 : periodNodeOk periodBounds138 4422 = true := by
  cega

/-- The node `a = 4423` passes its test. -/
theorem periodNodeOk_node4423 : periodNodeOk periodBounds138 4423 = true := by
  cega

/-- The node `a = 4424` passes its test. -/
theorem periodNodeOk_node4424 : periodNodeOk periodBounds138 4424 = true := by
  cega

/-- The node `a = 4425` passes its test. -/
theorem periodNodeOk_node4425 : periodNodeOk periodBounds138 4425 = true := by
  cega

/-- The node `a = 4426` passes its test. -/
theorem periodNodeOk_node4426 : periodNodeOk periodBounds138 4426 = true := by
  cega

/-- The node `a = 4427` passes its test. -/
theorem periodNodeOk_node4427 : periodNodeOk periodBounds138 4427 = true := by
  cega

/-- The node `a = 4428` passes its test. -/
theorem periodNodeOk_node4428 : periodNodeOk periodBounds138 4428 = true := by
  cega

/-- The node `a = 4429` passes its test. -/
theorem periodNodeOk_node4429 : periodNodeOk periodBounds138 4429 = true := by
  cega

/-- The node `a = 4430` passes its test. -/
theorem periodNodeOk_node4430 : periodNodeOk periodBounds138 4430 = true := by
  cega

/-- The node `a = 4431` passes its test. -/
theorem periodNodeOk_node4431 : periodNodeOk periodBounds138 4431 = true := by
  cega

/-- The node `a = 4432` passes its test. -/
theorem periodNodeOk_node4432 : periodNodeOk periodBounds138 4432 = true := by
  cega

/-- The node `a = 4433` passes its test. -/
theorem periodNodeOk_node4433 : periodNodeOk periodBounds138 4433 = true := by
  cega

/-- The node `a = 4434` passes its test. -/
theorem periodNodeOk_node4434 : periodNodeOk periodBounds138 4434 = true := by
  cega

/-- The node `a = 4435` passes its test. -/
theorem periodNodeOk_node4435 : periodNodeOk periodBounds138 4435 = true := by
  cega

/-- The node `a = 4436` passes its test. -/
theorem periodNodeOk_node4436 : periodNodeOk periodBounds138 4436 = true := by
  cega

/-- The node `a = 4437` passes its test. -/
theorem periodNodeOk_node4437 : periodNodeOk periodBounds138 4437 = true := by
  cega

/-- The node `a = 4438` passes its test. -/
theorem periodNodeOk_node4438 : periodNodeOk periodBounds138 4438 = true := by
  cega

/-- The node `a = 4439` passes its test. -/
theorem periodNodeOk_node4439 : periodNodeOk periodBounds138 4439 = true := by
  cega

/-- The node `a = 4440` passes its test. -/
theorem periodNodeOk_node4440 : periodNodeOk periodBounds138 4440 = true := by
  cega

/-- The node `a = 4441` passes its test. -/
theorem periodNodeOk_node4441 : periodNodeOk periodBounds138 4441 = true := by
  cega

/-- The node `a = 4442` passes its test. -/
theorem periodNodeOk_node4442 : periodNodeOk periodBounds138 4442 = true := by
  cega

/-- The node `a = 4443` passes its test. -/
theorem periodNodeOk_node4443 : periodNodeOk periodBounds138 4443 = true := by
  cega

/-- The node `a = 4444` passes its test. -/
theorem periodNodeOk_node4444 : periodNodeOk periodBounds138 4444 = true := by
  cega

/-- The node `a = 4445` passes its test. -/
theorem periodNodeOk_node4445 : periodNodeOk periodBounds138 4445 = true := by
  cega

/-- The node `a = 4446` passes its test. -/
theorem periodNodeOk_node4446 : periodNodeOk periodBounds138 4446 = true := by
  cega

/-- The node `a = 4447` passes its test. -/
theorem periodNodeOk_node4447 : periodNodeOk periodBounds138 4447 = true := by
  cega

/-- The nodes `4416 ≤ a ≤ 4447` pass their tests. -/
theorem periodNodeOk_block138 (a : ℕ) (h₁ : 4416 ≤ a) (h₂ : a < 4448) :
    periodNodeOk periodBounds138 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4416, periodNodeOk_node4417, periodNodeOk_node4418, periodNodeOk_node4419,
    periodNodeOk_node4420, periodNodeOk_node4421, periodNodeOk_node4422, periodNodeOk_node4423,
    periodNodeOk_node4424, periodNodeOk_node4425, periodNodeOk_node4426, periodNodeOk_node4427,
    periodNodeOk_node4428, periodNodeOk_node4429, periodNodeOk_node4430, periodNodeOk_node4431,
    periodNodeOk_node4432, periodNodeOk_node4433, periodNodeOk_node4434, periodNodeOk_node4435,
    periodNodeOk_node4436, periodNodeOk_node4437, periodNodeOk_node4438, periodNodeOk_node4439,
    periodNodeOk_node4440, periodNodeOk_node4441, periodNodeOk_node4442, periodNodeOk_node4443,
    periodNodeOk_node4444, periodNodeOk_node4445, periodNodeOk_node4446, periodNodeOk_node4447]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
