/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes85
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3104 to 3135 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3104 ≤ a ≤ 3135`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `85` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds97`: the stored words of the 32 nodes.
* `periodNodeOk_node3104` to `periodNodeOk_node3135`: one node each.
* `periodNodeOk_block97`: the 32 nodes together.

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

/-- The stored words of the nodes `3104` to `3135`: four words of 64 bits a node, a node a line. -/
def periodBounds97 : List ℕ := [
  0x00b68822b594c0e7, 0x00b68822b5a1547f, 0x002d2aa6ee2ff035, 0x00036e3738ed7a61,
  0x00b40f1785ba8b10, 0x00b40f1785c71ea8, 0x002ca4f839113afa, 0x00035a3d7ba8f791,
  0x00b17e8bb640f5ba, 0x00b17e8bb64d8952, 0x002c2bc9c8ebcdba, 0x00034629587dfb46,
  0x00aeda1533419b4b, 0x00aeda15334e2ee3, 0x002bbf715e960333, 0x000332080d40df2b,
  0x00ac252382540b34, 0x00ac252382609ecc, 0x002b600cddb85646, 0x00031de603032491,
  0x00a962f9f9332de6, 0x00a962f9f93fc17e, 0x002b0d856acc8f2f, 0x000309cecaf4a4ea,
  0x00a696aafe97dc31, 0x00a696aafea46fc9, 0x002ac79310698e13, 0x0002f5cd1d2b76c2,
  0x00a3c3145b2c5f96, 0x00a3c3145b38f32e, 0x002a8dc0d3b13938, 0x0002e1ead92e0fbd,
  0x00a0eadc977cc5d2, 0x00a0eadc9789596a, 0x002a5f711ff891ec, 0x0002ce31081a4353,
  0x009e107159fe4f12, 0x009e10715a0ae2aa, 0x002a3be272639ac6, 0x0002baa7e0432c9b,
  0x009b3606af2b7b45, 0x009b3606af380edd, 0x002a22342f23d280, 0x0002a756ca1fc78e,
  0x00985d971ec9601a, 0x00985d971ed5f3b3, 0x002a116b8b44a762, 0x000294446663ef98,
  0x009588e46df395e2, 0x009588e46e00297a, 0x002a087877697dfa, 0x00028176951da340,
  0x0092b978ee2940f3, 0x0092b978ee35d48b, 0x002a063a7988f2cd, 0x00026ef27db0d35a,
  0x008ff0a93e1663e6, 0x008ff0a93e22f77e, 0x002a0985657d32cb, 0x00025cbc978cb096,
  0x008d2f96682ae8e2, 0x008d2f9668377c7a, 0x002a1125e62675e0, 0x00024ad8b3766772,
  0x008a773053802596, 0x008a7730538cb92e, 0x002a1be5cad00152, 0x0002394a05468fa1,
  0x0087c838830c2a7b, 0x0087c8388318be13, 0x002a28900e7f81d0, 0x000228132df84189,
  0x0085234523d554de, 0x0085234523e1e876, 0x002a35f490c8b468, 0x0002173645eac2a9,
  0x008288c46b89c27e, 0x008288c46b965616, 0x002a42eb79a3ed58, 0x000206b4e738f91f,
  0x007ff900454942e1, 0x007ff9004555d679, 0x002a4e584395fa3f, 0x0001f690380c4159,
  0x007d74224356a1e6, 0x007d74224363357e, 0x002a572c692d35c3, 0x0001e6c8f4d2c08b,
  0x007afa37c3652422, 0x007afa37c371b7ba, 0x002a5c69b46dfadd, 0x0001d75f7a43ce47,
  0x00788b362a71bae1, 0x00788b362a7e4e79, 0x002a5d24303c96b7, 0x0001c853cf1f801b,
  0x007626ff16bba62f, 0x007626ff16c839c7, 0x002a5883bd226d47, 0x0001b9a5ad98bc8d,
  0x0073cd64643dda15, 0x0073cd64644a6dad, 0x002a4dc54bf5e0a4, 0x0001ab548c5b7e79,
  0x00717e2be2eb91d9, 0x00717e2be2f82571, 0x002a3c3bc1f05833, 0x00019d5fa72323a0,
  0x006f3912a5bb1128, 0x006f3912a5c7a4c0, 0x002a23508a9b7782, 0x00018fc606d6c855,
  0x006cfdcfdcf4116c, 0x006cfdcfdd00a504, 0x002a0283dcb6b2a7, 0x000182868923d37e,
  0x006acc173b23f401, 0x006acc173b308799, 0x0029d96cb7c9b5a3, 0x0001759fe790f2a1,
  0x0068a39af005f678, 0x0068a39af0128a10, 0x0029a7b8a087ba88, 0x00016910be05d84c,
  0x0066840d4d48e2b1, 0x0066840d4d557649, 0x00296d2b2275572f, 0x00015cd790c60d08]

/-- The node `a = 3104` passes its test. -/
theorem periodNodeOk_node3104 : periodNodeOk periodBounds97 3104 = true := by
  cega

/-- The node `a = 3105` passes its test. -/
theorem periodNodeOk_node3105 : periodNodeOk periodBounds97 3105 = true := by
  cega

/-- The node `a = 3106` passes its test. -/
theorem periodNodeOk_node3106 : periodNodeOk periodBounds97 3106 = true := by
  cega

/-- The node `a = 3107` passes its test. -/
theorem periodNodeOk_node3107 : periodNodeOk periodBounds97 3107 = true := by
  cega

/-- The node `a = 3108` passes its test. -/
theorem periodNodeOk_node3108 : periodNodeOk periodBounds97 3108 = true := by
  cega

/-- The node `a = 3109` passes its test. -/
theorem periodNodeOk_node3109 : periodNodeOk periodBounds97 3109 = true := by
  cega

/-- The node `a = 3110` passes its test. -/
theorem periodNodeOk_node3110 : periodNodeOk periodBounds97 3110 = true := by
  cega

/-- The node `a = 3111` passes its test. -/
theorem periodNodeOk_node3111 : periodNodeOk periodBounds97 3111 = true := by
  cega

/-- The node `a = 3112` passes its test. -/
theorem periodNodeOk_node3112 : periodNodeOk periodBounds97 3112 = true := by
  cega

/-- The node `a = 3113` passes its test. -/
theorem periodNodeOk_node3113 : periodNodeOk periodBounds97 3113 = true := by
  cega

/-- The node `a = 3114` passes its test. -/
theorem periodNodeOk_node3114 : periodNodeOk periodBounds97 3114 = true := by
  cega

/-- The node `a = 3115` passes its test. -/
theorem periodNodeOk_node3115 : periodNodeOk periodBounds97 3115 = true := by
  cega

/-- The node `a = 3116` passes its test. -/
theorem periodNodeOk_node3116 : periodNodeOk periodBounds97 3116 = true := by
  cega

/-- The node `a = 3117` passes its test. -/
theorem periodNodeOk_node3117 : periodNodeOk periodBounds97 3117 = true := by
  cega

/-- The node `a = 3118` passes its test. -/
theorem periodNodeOk_node3118 : periodNodeOk periodBounds97 3118 = true := by
  cega

/-- The node `a = 3119` passes its test. -/
theorem periodNodeOk_node3119 : periodNodeOk periodBounds97 3119 = true := by
  cega

/-- The node `a = 3120` passes its test. -/
theorem periodNodeOk_node3120 : periodNodeOk periodBounds97 3120 = true := by
  cega

/-- The node `a = 3121` passes its test. -/
theorem periodNodeOk_node3121 : periodNodeOk periodBounds97 3121 = true := by
  cega

/-- The node `a = 3122` passes its test. -/
theorem periodNodeOk_node3122 : periodNodeOk periodBounds97 3122 = true := by
  cega

/-- The node `a = 3123` passes its test. -/
theorem periodNodeOk_node3123 : periodNodeOk periodBounds97 3123 = true := by
  cega

/-- The node `a = 3124` passes its test. -/
theorem periodNodeOk_node3124 : periodNodeOk periodBounds97 3124 = true := by
  cega

/-- The node `a = 3125` passes its test. -/
theorem periodNodeOk_node3125 : periodNodeOk periodBounds97 3125 = true := by
  cega

/-- The node `a = 3126` passes its test. -/
theorem periodNodeOk_node3126 : periodNodeOk periodBounds97 3126 = true := by
  cega

/-- The node `a = 3127` passes its test. -/
theorem periodNodeOk_node3127 : periodNodeOk periodBounds97 3127 = true := by
  cega

/-- The node `a = 3128` passes its test. -/
theorem periodNodeOk_node3128 : periodNodeOk periodBounds97 3128 = true := by
  cega

/-- The node `a = 3129` passes its test. -/
theorem periodNodeOk_node3129 : periodNodeOk periodBounds97 3129 = true := by
  cega

/-- The node `a = 3130` passes its test. -/
theorem periodNodeOk_node3130 : periodNodeOk periodBounds97 3130 = true := by
  cega

/-- The node `a = 3131` passes its test. -/
theorem periodNodeOk_node3131 : periodNodeOk periodBounds97 3131 = true := by
  cega

/-- The node `a = 3132` passes its test. -/
theorem periodNodeOk_node3132 : periodNodeOk periodBounds97 3132 = true := by
  cega

/-- The node `a = 3133` passes its test. -/
theorem periodNodeOk_node3133 : periodNodeOk periodBounds97 3133 = true := by
  cega

/-- The node `a = 3134` passes its test. -/
theorem periodNodeOk_node3134 : periodNodeOk periodBounds97 3134 = true := by
  cega

/-- The node `a = 3135` passes its test. -/
theorem periodNodeOk_node3135 : periodNodeOk periodBounds97 3135 = true := by
  cega

/-- The nodes `3104 ≤ a ≤ 3135` pass their tests. -/
theorem periodNodeOk_block97 (a : ℕ) (h₁ : 3104 ≤ a) (h₂ : a < 3136) :
    periodNodeOk periodBounds97 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3104, periodNodeOk_node3105, periodNodeOk_node3106, periodNodeOk_node3107,
    periodNodeOk_node3108, periodNodeOk_node3109, periodNodeOk_node3110, periodNodeOk_node3111,
    periodNodeOk_node3112, periodNodeOk_node3113, periodNodeOk_node3114, periodNodeOk_node3115,
    periodNodeOk_node3116, periodNodeOk_node3117, periodNodeOk_node3118, periodNodeOk_node3119,
    periodNodeOk_node3120, periodNodeOk_node3121, periodNodeOk_node3122, periodNodeOk_node3123,
    periodNodeOk_node3124, periodNodeOk_node3125, periodNodeOk_node3126, periodNodeOk_node3127,
    periodNodeOk_node3128, periodNodeOk_node3129, periodNodeOk_node3130, periodNodeOk_node3131,
    periodNodeOk_node3132, periodNodeOk_node3133, periodNodeOk_node3134, periodNodeOk_node3135]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
