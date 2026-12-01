/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes83
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3040 to 3071 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3040 ≤ a ≤ 3071`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `83` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds95`: the stored words of the 32 nodes.
* `periodNodeOk_node3040` to `periodNodeOk_node3071`: one node each.
* `periodNodeOk_block95`: the 32 nodes together.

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

/-- The stored words of the nodes `3040` to `3071`: four words of 64 bits a node, a node a line. -/
def periodBounds95 : List ℕ := [
  0x001e1c5171e95f1c, 0x001e1c5171f5f2b4, 0x001e6e680f488b05, 0x00023f651ff1b374,
  0x0020058442f0e1f8, 0x0020058442fd7590, 0x001eb6b8cbfc3e84, 0x0002534a9b3f59c6,
  0x0022115a9fa85840, 0x0022115a9fb4ebd8, 0x001ee12d10395f23, 0x000265cc1f4427c9,
  0x002440c3174010e7, 0x002440c3174ca47f, 0x001eefd5fe6a390a, 0x000276f724f3e2c4,
  0x0026947e3b9cebbc, 0x0026947e3ba97f54, 0x001ee597ac2f5556, 0x000286e4376e7800,
  0x00290d1be78b0920, 0x00290d1be7979cb8, 0x001ec617f435c9a8, 0x000295b5b2a4c354,
  0x002baaf992ccb6ec, 0x002baaf992d94a84, 0x001e95a6003dbeaf, 0x0002a3961d102826,
  0x002e6e41aa10f445, 0x002e6e41aa1d87dd, 0x001e591b72b00029, 0x0002b0b63315bba7,
  0x003156ebcc7c56ab, 0x003156ebcc88ea43, 0x001e15b86454a493, 0x0002bd4abe5a829e,
  0x003464bdbf1bc14b, 0x003464bdbf2854e3, 0x001dd0fba6566e33, 0x0002c98a553054b6,
  0x0037974cda5a5331, 0x0037974cda66e6c9, 0x001d9078df6f4ffd, 0x0002d5ab1e4b4de8,
  0x003aedffafb8ed90, 0x003aedffafc58128, 0x001d59ae2b2d5b72, 0x0002e1e0b3364576,
  0x003e680fa6edfc72, 0x003e680fa6fa900a, 0x001d31dadbaaf201, 0x0002ee5a38bc2987,
  0x0042048a58ac0c2b, 0x0042048a58b89fc3, 0x001d1dd8e2657deb, 0x0002fb40c00a32a1,
  0x0045c252793702bd, 0x0045c25279439655, 0x001d21fa36fb65b7, 0x000308b5fe130332,
  0x0049a02033d1eb63, 0x0049a02033de7efb, 0x001d41eb5673ef37, 0x000316d361234417,
  0x004d9c80e7f9b666, 0x004d9c80e80649fe, 0x001d809bafdc808e, 0x000325a98710108e,
  0x0051b5d648a880b3, 0x0051b5d648b5144b, 0x001de02c884916da, 0x00033540114d1229,
  0x0055ea54eb5b0259, 0x0055ea54eb6795f1, 0x001e61e69541ea3f, 0x00034595cfd6e4e3,
  0x005a38025fc0b477, 0x005a38025fcd480f, 0x001f0636457ebe81, 0x000356a1386a4895,
  0x005e9cb2f1eabe47, 0x005e9cb2f1f751df, 0x001fccae6fe36035, 0x000368511d151fe6,
  0x006316073fe5bdfc, 0x006316073ff25194, 0x0020b410ea7d8bec, 0x00037a8d93cf0e9e,
  0x0067a169d182dea6, 0x0067a169d18f723e, 0x0021ba5c60561b76, 0x00038d3900641b22,
  0x006c3c0ce62105cb, 0x006c3c0ce62d9963, 0x0022dcde9ddfe6b8, 0x0003a0313273a747,
  0x0070e2e8b0a2669f, 0x0070e2e8b0aefa37, 0x0024184a78823a67, 0x0003b3508a6e809d,
  0x007592ba3d09c458, 0x007592ba3d1657f0, 0x002568d06d57f0a7, 0x0003c66f1a2799f4,
  0x007a48033cb0c3bc, 0x007a48033cbd5754, 0x0026ca3914720afc, 0x0003d963b783c205,
  0x007eff0af4952550, 0x007eff0af4a1b8e8, 0x002838008f249724, 0x0003ec04f9f0708f,
  0x0083b3e083d1e774, 0x0083b3e083de7b0c, 0x0029ad7227654d18, 0x0003fe2a1d61f8a0,
  0x0088625eae47296c, 0x0088625eae53bd04, 0x002b25c36a56c9e7, 0x00040fabc78f87f0,
  0x008d063148a0b6a4, 0x008d063148ad4a3c, 0x002c9c2e1f2a9b29, 0x00042064ade16b08,
  0x00919adc50002e5f, 0x00919adc500cc1f7, 0x002e0c08942a1406, 0x000430321bfe884f]

/-- The node `a = 3040` passes its test. -/
theorem periodNodeOk_node3040 : periodNodeOk periodBounds95 3040 = true := by
  cega

/-- The node `a = 3041` passes its test. -/
theorem periodNodeOk_node3041 : periodNodeOk periodBounds95 3041 = true := by
  cega

/-- The node `a = 3042` passes its test. -/
theorem periodNodeOk_node3042 : periodNodeOk periodBounds95 3042 = true := by
  cega

/-- The node `a = 3043` passes its test. -/
theorem periodNodeOk_node3043 : periodNodeOk periodBounds95 3043 = true := by
  cega

/-- The node `a = 3044` passes its test. -/
theorem periodNodeOk_node3044 : periodNodeOk periodBounds95 3044 = true := by
  cega

/-- The node `a = 3045` passes its test. -/
theorem periodNodeOk_node3045 : periodNodeOk periodBounds95 3045 = true := by
  cega

/-- The node `a = 3046` passes its test. -/
theorem periodNodeOk_node3046 : periodNodeOk periodBounds95 3046 = true := by
  cega

/-- The node `a = 3047` passes its test. -/
theorem periodNodeOk_node3047 : periodNodeOk periodBounds95 3047 = true := by
  cega

/-- The node `a = 3048` passes its test. -/
theorem periodNodeOk_node3048 : periodNodeOk periodBounds95 3048 = true := by
  cega

/-- The node `a = 3049` passes its test. -/
theorem periodNodeOk_node3049 : periodNodeOk periodBounds95 3049 = true := by
  cega

/-- The node `a = 3050` passes its test. -/
theorem periodNodeOk_node3050 : periodNodeOk periodBounds95 3050 = true := by
  cega

/-- The node `a = 3051` passes its test. -/
theorem periodNodeOk_node3051 : periodNodeOk periodBounds95 3051 = true := by
  cega

/-- The node `a = 3052` passes its test. -/
theorem periodNodeOk_node3052 : periodNodeOk periodBounds95 3052 = true := by
  cega

/-- The node `a = 3053` passes its test. -/
theorem periodNodeOk_node3053 : periodNodeOk periodBounds95 3053 = true := by
  cega

/-- The node `a = 3054` passes its test. -/
theorem periodNodeOk_node3054 : periodNodeOk periodBounds95 3054 = true := by
  cega

/-- The node `a = 3055` passes its test. -/
theorem periodNodeOk_node3055 : periodNodeOk periodBounds95 3055 = true := by
  cega

/-- The node `a = 3056` passes its test. -/
theorem periodNodeOk_node3056 : periodNodeOk periodBounds95 3056 = true := by
  cega

/-- The node `a = 3057` passes its test. -/
theorem periodNodeOk_node3057 : periodNodeOk periodBounds95 3057 = true := by
  cega

/-- The node `a = 3058` passes its test. -/
theorem periodNodeOk_node3058 : periodNodeOk periodBounds95 3058 = true := by
  cega

/-- The node `a = 3059` passes its test. -/
theorem periodNodeOk_node3059 : periodNodeOk periodBounds95 3059 = true := by
  cega

/-- The node `a = 3060` passes its test. -/
theorem periodNodeOk_node3060 : periodNodeOk periodBounds95 3060 = true := by
  cega

/-- The node `a = 3061` passes its test. -/
theorem periodNodeOk_node3061 : periodNodeOk periodBounds95 3061 = true := by
  cega

/-- The node `a = 3062` passes its test. -/
theorem periodNodeOk_node3062 : periodNodeOk periodBounds95 3062 = true := by
  cega

/-- The node `a = 3063` passes its test. -/
theorem periodNodeOk_node3063 : periodNodeOk periodBounds95 3063 = true := by
  cega

/-- The node `a = 3064` passes its test. -/
theorem periodNodeOk_node3064 : periodNodeOk periodBounds95 3064 = true := by
  cega

/-- The node `a = 3065` passes its test. -/
theorem periodNodeOk_node3065 : periodNodeOk periodBounds95 3065 = true := by
  cega

/-- The node `a = 3066` passes its test. -/
theorem periodNodeOk_node3066 : periodNodeOk periodBounds95 3066 = true := by
  cega

/-- The node `a = 3067` passes its test. -/
theorem periodNodeOk_node3067 : periodNodeOk periodBounds95 3067 = true := by
  cega

/-- The node `a = 3068` passes its test. -/
theorem periodNodeOk_node3068 : periodNodeOk periodBounds95 3068 = true := by
  cega

/-- The node `a = 3069` passes its test. -/
theorem periodNodeOk_node3069 : periodNodeOk periodBounds95 3069 = true := by
  cega

/-- The node `a = 3070` passes its test. -/
theorem periodNodeOk_node3070 : periodNodeOk periodBounds95 3070 = true := by
  cega

/-- The node `a = 3071` passes its test. -/
theorem periodNodeOk_node3071 : periodNodeOk periodBounds95 3071 = true := by
  cega

/-- The nodes `3040 ≤ a ≤ 3071` pass their tests. -/
theorem periodNodeOk_block95 (a : ℕ) (h₁ : 3040 ≤ a) (h₂ : a < 3072) :
    periodNodeOk periodBounds95 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3040, periodNodeOk_node3041, periodNodeOk_node3042, periodNodeOk_node3043,
    periodNodeOk_node3044, periodNodeOk_node3045, periodNodeOk_node3046, periodNodeOk_node3047,
    periodNodeOk_node3048, periodNodeOk_node3049, periodNodeOk_node3050, periodNodeOk_node3051,
    periodNodeOk_node3052, periodNodeOk_node3053, periodNodeOk_node3054, periodNodeOk_node3055,
    periodNodeOk_node3056, periodNodeOk_node3057, periodNodeOk_node3058, periodNodeOk_node3059,
    periodNodeOk_node3060, periodNodeOk_node3061, periodNodeOk_node3062, periodNodeOk_node3063,
    periodNodeOk_node3064, periodNodeOk_node3065, periodNodeOk_node3066, periodNodeOk_node3067,
    periodNodeOk_node3068, periodNodeOk_node3069, periodNodeOk_node3070, periodNodeOk_node3071]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
