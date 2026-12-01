/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes221
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7456 to 7487 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7456 ≤ a ≤ 7487`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `221` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds233`: the stored words of the 32 nodes.
* `periodNodeOk_node7456` to `periodNodeOk_node7487`: one node each.
* `periodNodeOk_block233`: the 32 nodes together.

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

/-- The stored words of the nodes `7456` to `7487`: four words of 64 bits a node, a node a line. -/
def periodBounds233 : List ℕ := [
  0x000304a7a36bf121, 0x000304a7a37884b9, 0x0000028befefec9e, 0x0000001284c029fc,
  0x000306668229dd87, 0x000306668236711f, 0x0000027c4aeac934, 0x000000120c1b12f4,
  0x000308345f7196f8, 0x000308345f7e2a90, 0x0000026d08b0b14f, 0x0000001196624f36,
  0x00030a10dbda4d17, 0x00030a10dbe6e0af, 0x0000025e26af3cae, 0x0000001123835cbe,
  0x00030bfbe8dd3153, 0x00030bfbe8e9c4eb, 0x0000024fa26573bb, 0x00000010b36c4933,
  0x00030df5bd5cf2f9, 0x00030df5bd698691, 0x000002417962e98a, 0x00000010460ba8f6,
  0x00030ffeb92655e3, 0x00030ffeb932e97b, 0x00000233a9474da5, 0x0000000fdb508be6,
  0x000312173da1251a, 0x000312173dadb8b2, 0x000002262fc26a24, 0x0000000f732a71a0,
  0x0003143f8470aa34, 0x0003143f847d3dcc, 0x000002190a946c71, 0x0000000f0d893f08,
  0x000316777d50c274, 0x000316777d5d560c, 0x0000020c378e48cd, 0x0000000eaa5d36a5,
  0x000318bebaff117e, 0x000318bebb0ba516, 0x000001ffb49204e1, 0x0000000e4996f4c3,
  0x00031b1473cee1c5, 0x00031b1473db755d, 0x000001f37f92bd16, 0x0000000deb276f5c,
  0x00031d7796468322, 0x00031d77965316ba, 0x000001e796944929, 0x0000000d8efff925,
  0x00031fe6edad5702, 0x00031fe6edb9ea9a, 0x000001dbf7aa7adc, 0x0000000d35124650,
  0x000322614eb2ef23, 0x000322614ebf82bb, 0x000001d0a0f8088c, 0x0000000cdd507149,
  0x000324e5c236bb2c, 0x000324e5c2434ec4, 0x000001c590ad484b, 0x0000000c87acfdd4,
  0x00032773a4554e03, 0x00032773a461e19b, 0x000001bac506ea62, 0x0000000c341ad93d,
  0x00032a0ab05bc9ac, 0x00032a0ab0685d44, 0x000001b03c4ce236, 0x0000000be28d570d,
  0x00032caaf6999e7e, 0x00032caaf6a63216, 0x000001a5f4d1a273, 0x0000000b92f82a7f,
  0x00032f54be3003d1, 0x00032f54be3c9769, 0x0000019becf1bf5e, 0x0000000b454f5db0,
  0x0003320859ab9d5c, 0x0003320859b830f4, 0x000001922313f489, 0x0000000af98747f0,
  0x000334c5f844caf3, 0x000334c5f8515e8b, 0x0000018895a9767f, 0x0000000aaf9484e2,
  0x0003378d7e69c504, 0x0003378d7e76589c, 0x0000017f432e699b, 0x0000000a676bedd3,
  0x00033a5e6e9b0102, 0x00033a5e6ea7949a, 0x000001762a2a50b5, 0x0000000a2102963e,
  0x00033d37e8115ac5, 0x00033d37e81dee5d, 0x0000016d4930496d, 0x00000009dc4dcbb5,
  0x00034018bbe31757, 0x00034018bbefaaef, 0x000001649edef843, 0x00000009994318b6,
  0x000342ff9460178b, 0x000342ff946cab23, 0x0000015c29e0190f, 0x0000000957d8494e,
  0x000345eb262ede0d, 0x000345eb263b71a5, 0x00000153e8e7bd0e, 0x000000091803700f,
  0x000348da60476c02, 0x000348da6053ff9a, 0x0000014bdab351f5, 0x00000008d9bae9d5,
  0x00034bcc8fe909ff, 0x00034bcc8ff59d97, 0x00000143fe08994b, 0x000000089cf55f2d,
  0x00034ec1703a8b20, 0x00034ec170471eb8, 0x0000013c51b4ba8b, 0x0000000861a9c29d,
  0x000351b921e5dc0d, 0x000351b921f26fa5, 0x00000134d48b9476, 0x0000000827cf4bf3]

/-- The node `a = 7456` passes its test. -/
theorem periodNodeOk_node7456 : periodNodeOk periodBounds233 7456 = true := by
  cega

/-- The node `a = 7457` passes its test. -/
theorem periodNodeOk_node7457 : periodNodeOk periodBounds233 7457 = true := by
  cega

/-- The node `a = 7458` passes its test. -/
theorem periodNodeOk_node7458 : periodNodeOk periodBounds233 7458 = true := by
  cega

/-- The node `a = 7459` passes its test. -/
theorem periodNodeOk_node7459 : periodNodeOk periodBounds233 7459 = true := by
  cega

/-- The node `a = 7460` passes its test. -/
theorem periodNodeOk_node7460 : periodNodeOk periodBounds233 7460 = true := by
  cega

/-- The node `a = 7461` passes its test. -/
theorem periodNodeOk_node7461 : periodNodeOk periodBounds233 7461 = true := by
  cega

/-- The node `a = 7462` passes its test. -/
theorem periodNodeOk_node7462 : periodNodeOk periodBounds233 7462 = true := by
  cega

/-- The node `a = 7463` passes its test. -/
theorem periodNodeOk_node7463 : periodNodeOk periodBounds233 7463 = true := by
  cega

/-- The node `a = 7464` passes its test. -/
theorem periodNodeOk_node7464 : periodNodeOk periodBounds233 7464 = true := by
  cega

/-- The node `a = 7465` passes its test. -/
theorem periodNodeOk_node7465 : periodNodeOk periodBounds233 7465 = true := by
  cega

/-- The node `a = 7466` passes its test. -/
theorem periodNodeOk_node7466 : periodNodeOk periodBounds233 7466 = true := by
  cega

/-- The node `a = 7467` passes its test. -/
theorem periodNodeOk_node7467 : periodNodeOk periodBounds233 7467 = true := by
  cega

/-- The node `a = 7468` passes its test. -/
theorem periodNodeOk_node7468 : periodNodeOk periodBounds233 7468 = true := by
  cega

/-- The node `a = 7469` passes its test. -/
theorem periodNodeOk_node7469 : periodNodeOk periodBounds233 7469 = true := by
  cega

/-- The node `a = 7470` passes its test. -/
theorem periodNodeOk_node7470 : periodNodeOk periodBounds233 7470 = true := by
  cega

/-- The node `a = 7471` passes its test. -/
theorem periodNodeOk_node7471 : periodNodeOk periodBounds233 7471 = true := by
  cega

/-- The node `a = 7472` passes its test. -/
theorem periodNodeOk_node7472 : periodNodeOk periodBounds233 7472 = true := by
  cega

/-- The node `a = 7473` passes its test. -/
theorem periodNodeOk_node7473 : periodNodeOk periodBounds233 7473 = true := by
  cega

/-- The node `a = 7474` passes its test. -/
theorem periodNodeOk_node7474 : periodNodeOk periodBounds233 7474 = true := by
  cega

/-- The node `a = 7475` passes its test. -/
theorem periodNodeOk_node7475 : periodNodeOk periodBounds233 7475 = true := by
  cega

/-- The node `a = 7476` passes its test. -/
theorem periodNodeOk_node7476 : periodNodeOk periodBounds233 7476 = true := by
  cega

/-- The node `a = 7477` passes its test. -/
theorem periodNodeOk_node7477 : periodNodeOk periodBounds233 7477 = true := by
  cega

/-- The node `a = 7478` passes its test. -/
theorem periodNodeOk_node7478 : periodNodeOk periodBounds233 7478 = true := by
  cega

/-- The node `a = 7479` passes its test. -/
theorem periodNodeOk_node7479 : periodNodeOk periodBounds233 7479 = true := by
  cega

/-- The node `a = 7480` passes its test. -/
theorem periodNodeOk_node7480 : periodNodeOk periodBounds233 7480 = true := by
  cega

/-- The node `a = 7481` passes its test. -/
theorem periodNodeOk_node7481 : periodNodeOk periodBounds233 7481 = true := by
  cega

/-- The node `a = 7482` passes its test. -/
theorem periodNodeOk_node7482 : periodNodeOk periodBounds233 7482 = true := by
  cega

/-- The node `a = 7483` passes its test. -/
theorem periodNodeOk_node7483 : periodNodeOk periodBounds233 7483 = true := by
  cega

/-- The node `a = 7484` passes its test. -/
theorem periodNodeOk_node7484 : periodNodeOk periodBounds233 7484 = true := by
  cega

/-- The node `a = 7485` passes its test. -/
theorem periodNodeOk_node7485 : periodNodeOk periodBounds233 7485 = true := by
  cega

/-- The node `a = 7486` passes its test. -/
theorem periodNodeOk_node7486 : periodNodeOk periodBounds233 7486 = true := by
  cega

/-- The node `a = 7487` passes its test. -/
theorem periodNodeOk_node7487 : periodNodeOk periodBounds233 7487 = true := by
  cega

/-- The nodes `7456 ≤ a ≤ 7487` pass their tests. -/
theorem periodNodeOk_block233 (a : ℕ) (h₁ : 7456 ≤ a) (h₂ : a < 7488) :
    periodNodeOk periodBounds233 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7456, periodNodeOk_node7457, periodNodeOk_node7458, periodNodeOk_node7459,
    periodNodeOk_node7460, periodNodeOk_node7461, periodNodeOk_node7462, periodNodeOk_node7463,
    periodNodeOk_node7464, periodNodeOk_node7465, periodNodeOk_node7466, periodNodeOk_node7467,
    periodNodeOk_node7468, periodNodeOk_node7469, periodNodeOk_node7470, periodNodeOk_node7471,
    periodNodeOk_node7472, periodNodeOk_node7473, periodNodeOk_node7474, periodNodeOk_node7475,
    periodNodeOk_node7476, periodNodeOk_node7477, periodNodeOk_node7478, periodNodeOk_node7479,
    periodNodeOk_node7480, periodNodeOk_node7481, periodNodeOk_node7482, periodNodeOk_node7483,
    periodNodeOk_node7484, periodNodeOk_node7485, periodNodeOk_node7486, periodNodeOk_node7487]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
