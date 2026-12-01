/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes86
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3136 to 3167 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3136 ≤ a ≤ 3167`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `86` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds98`: the stored words of the 32 nodes.
* `periodNodeOk_node3136` to `periodNodeOk_node3167`: one node each.
* `periodNodeOk_block98`: the 32 nodes together.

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

/-- The stored words of the nodes `3136` to `3167`: four words of 64 bits a node, a node a line. -/
def periodBounds98 : List ℕ := [
  0x00646d222cd29c3f, 0x00646d222cdf2fd7, 0x0029299d1d6f68ea, 0x000150f2d1defe84,
  0x00625e902e7a11a9, 0x00625e902e86a541, 0x0028dcfbe5c0edf3, 0x00014560e60b228c,
  0x00605811dcdecff4, 0x00605811dceb638c, 0x002887483d699ac6, 0x00013a20290d7137,
  0x005e5966bfbf7d75, 0x005e5966bfcc110d, 0x002828952d131bb1, 0x00012f2ef189a482,
  0x005c6254584263d2, 0x005c6254584ef76a, 0x0027c106c2fab63d, 0x0001248b945e95df,
  0x005a72a6fb6d6ada, 0x005a72a6fb79fe72, 0x002750d0bdcc0ac9, 0x00011a346788c318,
  0x00588a327a7d372c, 0x00588a327a89cac4, 0x0026d83529137e2d, 0x00011027c49388dd,
  0x0056a8d288f9bd90, 0x0056a8d289065128, 0x00265782f08e96f5, 0x000106640aa00845,
  0x0054ce6ad54ccd16, 0x0054ce6ad55960ae, 0x0025cf146f3926f3, 0x0000fce7a0090271,
  0x0052fae6d11efa9f, 0x0052fae6d12b8e37, 0x00253f4dfe89d18e, 0x0000f3b0f3ab421b,
  0x00512e3930e1a106, 0x00512e3930ee349e, 0x0024a89c89e144a2, 0x0000eabe7dda7023,
  0x004f685b33566ce6, 0x004f685b3363007e, 0x00240b7429bec283, 0x0000e20ec10a698f,
  0x004da94bc86809d3, 0x004da94bc8749d6b, 0x0023684ec9db9898, 0x0000d9a04a35526f,
  0x004bf10eb0c88afa, 0x004bf10eb0d51e92, 0x0022bfaadcdef431, 0x0000d171b106a6e2,
  0x004a3fabad179eb6, 0x004a3fabad24324e, 0x0022120a1fed574a, 0x0000c98197d36a12,
  0x0048952dcc7835ad, 0x0048952dcc84c945, 0x00215ff06fec0059, 0x0000c1ceab6745dc,
  0x0046f1a2e11198ed, 0x0046f1a2e11e2c85, 0x0020a9e2b1ea3200, 0x0000ba57a2adf78f,
  0x0045551b1717279d, 0x0045551b1723bb35, 0x001ff065cfc1b20b, 0x0000b31b3e3fcfa3,
  0x0043bfa8a2c11de0, 0x0043bfa8a2cdb178, 0x001f33fdc9a6427a, 0x0000ac1847d760e4,
  0x0042315f74d65f87, 0x0042315f74e2f31f, 0x001e752cdd0a40ef, 0x0000a54d91b5cfa5,
  0x0040aa54e4ef6aa8, 0x0040aa54e4fbfe41, 0x001db472c0f5b2f1, 0x00009eb9f5fa91a0,
  0x003f2a9f44675065, 0x003f2a9f4473e3fd, 0x001cf24bf7ad11f6, 0x0000985c55f2e64f,
  0x003db25553fdb056, 0x003db255540a43ee, 0x001c2f31354df8a2, 0x000092339964e193,
  0x003c418d9ebf527a, 0x003c418d9ecbe613, 0x001b6b96dad8c859, 0x00008c3eadd98db8,
  0x003ad85dc4d32545, 0x003ad85dc4dfb8dd, 0x001aa7ec84f6ab88, 0x0000867c85e96567,
  0x003976d9c66394b7, 0x003976d9c670284f, 0x0019e49cadaa1dec, 0x000080ec188e2672,
  0x00381d1360c30732, 0x00381d1360cf9aca, 0x0019220c5ffc8d2e, 0x00007b8c607cb797,
  0x0036cb198dc07485, 0x0036cb198dcd081d, 0x0018609afca51355, 0x0000765c5b898406,
  0x003580f82f7dcbdb, 0x003580f82f8a5f73, 0x0017a0a20e923821, 0x0000715b0a1943a4,
  0x00343eb7eb59e0f4, 0x00343eb7eb66748c, 0x0016e2752e32e640, 0x00006c876e9fa920,
  0x0033045e2e69aece, 0x0033045e2e764266, 0x00162661f2514185, 0x000067e08d2ce6ba,
  0x0031d1ed4f57433c, 0x0031d1ed4f63d6d4, 0x00156cafed4cf1bb, 0x000063656b0a74a4]

/-- The node `a = 3136` passes its test. -/
theorem periodNodeOk_node3136 : periodNodeOk periodBounds98 3136 = true := by
  cega

/-- The node `a = 3137` passes its test. -/
theorem periodNodeOk_node3137 : periodNodeOk periodBounds98 3137 = true := by
  cega

/-- The node `a = 3138` passes its test. -/
theorem periodNodeOk_node3138 : periodNodeOk periodBounds98 3138 = true := by
  cega

/-- The node `a = 3139` passes its test. -/
theorem periodNodeOk_node3139 : periodNodeOk periodBounds98 3139 = true := by
  cega

/-- The node `a = 3140` passes its test. -/
theorem periodNodeOk_node3140 : periodNodeOk periodBounds98 3140 = true := by
  cega

/-- The node `a = 3141` passes its test. -/
theorem periodNodeOk_node3141 : periodNodeOk periodBounds98 3141 = true := by
  cega

/-- The node `a = 3142` passes its test. -/
theorem periodNodeOk_node3142 : periodNodeOk periodBounds98 3142 = true := by
  cega

/-- The node `a = 3143` passes its test. -/
theorem periodNodeOk_node3143 : periodNodeOk periodBounds98 3143 = true := by
  cega

/-- The node `a = 3144` passes its test. -/
theorem periodNodeOk_node3144 : periodNodeOk periodBounds98 3144 = true := by
  cega

/-- The node `a = 3145` passes its test. -/
theorem periodNodeOk_node3145 : periodNodeOk periodBounds98 3145 = true := by
  cega

/-- The node `a = 3146` passes its test. -/
theorem periodNodeOk_node3146 : periodNodeOk periodBounds98 3146 = true := by
  cega

/-- The node `a = 3147` passes its test. -/
theorem periodNodeOk_node3147 : periodNodeOk periodBounds98 3147 = true := by
  cega

/-- The node `a = 3148` passes its test. -/
theorem periodNodeOk_node3148 : periodNodeOk periodBounds98 3148 = true := by
  cega

/-- The node `a = 3149` passes its test. -/
theorem periodNodeOk_node3149 : periodNodeOk periodBounds98 3149 = true := by
  cega

/-- The node `a = 3150` passes its test. -/
theorem periodNodeOk_node3150 : periodNodeOk periodBounds98 3150 = true := by
  cega

/-- The node `a = 3151` passes its test. -/
theorem periodNodeOk_node3151 : periodNodeOk periodBounds98 3151 = true := by
  cega

/-- The node `a = 3152` passes its test. -/
theorem periodNodeOk_node3152 : periodNodeOk periodBounds98 3152 = true := by
  cega

/-- The node `a = 3153` passes its test. -/
theorem periodNodeOk_node3153 : periodNodeOk periodBounds98 3153 = true := by
  cega

/-- The node `a = 3154` passes its test. -/
theorem periodNodeOk_node3154 : periodNodeOk periodBounds98 3154 = true := by
  cega

/-- The node `a = 3155` passes its test. -/
theorem periodNodeOk_node3155 : periodNodeOk periodBounds98 3155 = true := by
  cega

/-- The node `a = 3156` passes its test. -/
theorem periodNodeOk_node3156 : periodNodeOk periodBounds98 3156 = true := by
  cega

/-- The node `a = 3157` passes its test. -/
theorem periodNodeOk_node3157 : periodNodeOk periodBounds98 3157 = true := by
  cega

/-- The node `a = 3158` passes its test. -/
theorem periodNodeOk_node3158 : periodNodeOk periodBounds98 3158 = true := by
  cega

/-- The node `a = 3159` passes its test. -/
theorem periodNodeOk_node3159 : periodNodeOk periodBounds98 3159 = true := by
  cega

/-- The node `a = 3160` passes its test. -/
theorem periodNodeOk_node3160 : periodNodeOk periodBounds98 3160 = true := by
  cega

/-- The node `a = 3161` passes its test. -/
theorem periodNodeOk_node3161 : periodNodeOk periodBounds98 3161 = true := by
  cega

/-- The node `a = 3162` passes its test. -/
theorem periodNodeOk_node3162 : periodNodeOk periodBounds98 3162 = true := by
  cega

/-- The node `a = 3163` passes its test. -/
theorem periodNodeOk_node3163 : periodNodeOk periodBounds98 3163 = true := by
  cega

/-- The node `a = 3164` passes its test. -/
theorem periodNodeOk_node3164 : periodNodeOk periodBounds98 3164 = true := by
  cega

/-- The node `a = 3165` passes its test. -/
theorem periodNodeOk_node3165 : periodNodeOk periodBounds98 3165 = true := by
  cega

/-- The node `a = 3166` passes its test. -/
theorem periodNodeOk_node3166 : periodNodeOk periodBounds98 3166 = true := by
  cega

/-- The node `a = 3167` passes its test. -/
theorem periodNodeOk_node3167 : periodNodeOk periodBounds98 3167 = true := by
  cega

/-- The nodes `3136 ≤ a ≤ 3167` pass their tests. -/
theorem periodNodeOk_block98 (a : ℕ) (h₁ : 3136 ≤ a) (h₂ : a < 3168) :
    periodNodeOk periodBounds98 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3136, periodNodeOk_node3137, periodNodeOk_node3138, periodNodeOk_node3139,
    periodNodeOk_node3140, periodNodeOk_node3141, periodNodeOk_node3142, periodNodeOk_node3143,
    periodNodeOk_node3144, periodNodeOk_node3145, periodNodeOk_node3146, periodNodeOk_node3147,
    periodNodeOk_node3148, periodNodeOk_node3149, periodNodeOk_node3150, periodNodeOk_node3151,
    periodNodeOk_node3152, periodNodeOk_node3153, periodNodeOk_node3154, periodNodeOk_node3155,
    periodNodeOk_node3156, periodNodeOk_node3157, periodNodeOk_node3158, periodNodeOk_node3159,
    periodNodeOk_node3160, periodNodeOk_node3161, periodNodeOk_node3162, periodNodeOk_node3163,
    periodNodeOk_node3164, periodNodeOk_node3165, periodNodeOk_node3166, periodNodeOk_node3167]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
