/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes228
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7680 to 7711 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7680 ≤ a ≤ 7711`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `228` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds240`: the stored words of the 32 nodes.
* `periodNodeOk_node7680` to `periodNodeOk_node7711`: one node each.
* `periodNodeOk_block240`: the 32 nodes together.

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

/-- The stored words of the nodes `7680` to `7711`: four words of 64 bits a node, a node a line. -/
def periodBounds240 : List ℕ := [
  0x0009da30c3aa1fbc, 0x0009da30c3b6b354, 0x000000111edbc4c6, 0x000000004773b80b,
  0x0009eba00155db5f, 0x0009eba001626ef7, 0x000000110f50dfcd, 0x0000000048321cea,
  0x0009fcc02ec0796f, 0x0009fcc02ecd0d07, 0x00000010ffc8beb8, 0x0000000048ee83c7,
  0x000a0d934c1bdb50, 0x000a0d934c286ee8, 0x00000010f04185c0, 0x0000000049a8cb2c,
  0x000a1e1a8f7ee91e, 0x000a1e1a8f8b7cb6, 0x00000010e0b9a0ec, 0x000000004a60dd5e,
  0x000a2e55ddd815cf, 0x000a2e55dde4a967, 0x00000010d12f9feb, 0x000000004b16b0d2,
  0x000a3e439d16dea5, 0x000a3e439d23723d, 0x00000010c1a20f8a, 0x000000004bca461d,
  0x000a4de0ecfe0bbb, 0x000a4de0ed0a9f53, 0x00000010b20f58c0, 0x000000004c7ba3cb,
  0x000a5d2a3d4a845f, 0x000a5d2a3d5717f7, 0x00000010a275ac16, 0x000000004d2ad10e,
  0x000a6c1c223d2474, 0x000a6c1c2249b80c, 0x0000001092d2fd84, 0x000000004dd7d065,
  0x000a7ab4391d8c37, 0x000a7ab4392a1fcf, 0x0000001083251158, 0x000000004e829b73,
  0x000a88f1e900220c, 0x000a88f1e90cb5a4, 0x0000001073699728, 0x000000004f2b20dc,
  0x000a96d6d2d3f411, 0x000a96d6d2e087a9, 0x00000010639e4ce2, 0x000000004fd144af,
  0x000aa466d55a3c4e, 0x000aa466d566cfe6, 0x0000001053c12280, 0x000000005074e340,
  0x000ab1a7a21d23c3, 0x000ab1a7a229b75b, 0x0000001043d056c1, 0x000000005115d5da,
  0x000abe9ff9e472cd, 0x000abe9ff9f10665, 0x0000001033ca86f3, 0x0000000051b3f84a,
  0x000acb56bb79fb3a, 0x000acb56bb868ed2, 0x0000001023aeae88, 0x00000000524f2e0b,
  0x000ad7d1fa3219e1, 0x000ad7d1fa3ead79, 0x00000010137c169d, 0x0000000052e765ee,
  0x000ae416506ed616, 0x000ae416507b69ae, 0x0000001003323901, 0x00000000537c9b68,
  0x000af02695a4038f, 0x000af02695b09727, 0x0000000ff2d09cc5, 0x00000000540ed537,
  0x000afc0409f17a1e, 0x000afc0409fe0db6, 0x0000000fe256b3c7, 0x00000000549e21ac,
  0x000b07aeef947b8e, 0x000b07aeefa10f26, 0x0000000fd1c3c048, 0x00000000552a915c,
  0x000b132771999940, 0x000b132771a62cd8, 0x0000000fc116c804, 0x0000000055b4316f,
  0x000b1e6ea4e13d5c, 0x000b1e6ea4edd0f4, 0x0000000fb04e9740, 0x00000000563b06c7,
  0x000b298769393fc2, 0x000b29876945d35a, 0x0000000f9f69d2fc, 0x0000000056bf0b06,
  0x000b3476f64aedf4, 0x000b3476f657818c, 0x0000000f8e671644, 0x0000000057402c26,
  0x000b3f44f27d9509, 0x000b3f44f28a28a1, 0x0000000f7d45144e, 0x0000000057be4eaf,
  0x000b49fb0c8ba8c4, 0x000b49fb0c983c5c, 0x0000000f6c02b835, 0x000000005839521f,
  0x000b54a42d07576a, 0x000b54a42d13eb02, 0x0000000f5a9f3ba1, 0x0000000058b11691,
  0x000b5f4b6ca17460, 0x000b5f4b6cae07f8, 0x0000000f491a2fa4, 0x0000000059258269,
  0x000b69fb0956a1bd, 0x000b69fb09633555, 0x0000000f377375f8, 0x00000000599686c1,
  0x000b74bb94fbd434, 0x000b74bb950867cc, 0x0000000f25ab2c18, 0x000000005a0421a4]

/-- The node `a = 7680` passes its test. -/
theorem periodNodeOk_node7680 : periodNodeOk periodBounds240 7680 = true := by
  cega

/-- The node `a = 7681` passes its test. -/
theorem periodNodeOk_node7681 : periodNodeOk periodBounds240 7681 = true := by
  cega

/-- The node `a = 7682` passes its test. -/
theorem periodNodeOk_node7682 : periodNodeOk periodBounds240 7682 = true := by
  cega

/-- The node `a = 7683` passes its test. -/
theorem periodNodeOk_node7683 : periodNodeOk periodBounds240 7683 = true := by
  cega

/-- The node `a = 7684` passes its test. -/
theorem periodNodeOk_node7684 : periodNodeOk periodBounds240 7684 = true := by
  cega

/-- The node `a = 7685` passes its test. -/
theorem periodNodeOk_node7685 : periodNodeOk periodBounds240 7685 = true := by
  cega

/-- The node `a = 7686` passes its test. -/
theorem periodNodeOk_node7686 : periodNodeOk periodBounds240 7686 = true := by
  cega

/-- The node `a = 7687` passes its test. -/
theorem periodNodeOk_node7687 : periodNodeOk periodBounds240 7687 = true := by
  cega

/-- The node `a = 7688` passes its test. -/
theorem periodNodeOk_node7688 : periodNodeOk periodBounds240 7688 = true := by
  cega

/-- The node `a = 7689` passes its test. -/
theorem periodNodeOk_node7689 : periodNodeOk periodBounds240 7689 = true := by
  cega

/-- The node `a = 7690` passes its test. -/
theorem periodNodeOk_node7690 : periodNodeOk periodBounds240 7690 = true := by
  cega

/-- The node `a = 7691` passes its test. -/
theorem periodNodeOk_node7691 : periodNodeOk periodBounds240 7691 = true := by
  cega

/-- The node `a = 7692` passes its test. -/
theorem periodNodeOk_node7692 : periodNodeOk periodBounds240 7692 = true := by
  cega

/-- The node `a = 7693` passes its test. -/
theorem periodNodeOk_node7693 : periodNodeOk periodBounds240 7693 = true := by
  cega

/-- The node `a = 7694` passes its test. -/
theorem periodNodeOk_node7694 : periodNodeOk periodBounds240 7694 = true := by
  cega

/-- The node `a = 7695` passes its test. -/
theorem periodNodeOk_node7695 : periodNodeOk periodBounds240 7695 = true := by
  cega

/-- The node `a = 7696` passes its test. -/
theorem periodNodeOk_node7696 : periodNodeOk periodBounds240 7696 = true := by
  cega

/-- The node `a = 7697` passes its test. -/
theorem periodNodeOk_node7697 : periodNodeOk periodBounds240 7697 = true := by
  cega

/-- The node `a = 7698` passes its test. -/
theorem periodNodeOk_node7698 : periodNodeOk periodBounds240 7698 = true := by
  cega

/-- The node `a = 7699` passes its test. -/
theorem periodNodeOk_node7699 : periodNodeOk periodBounds240 7699 = true := by
  cega

/-- The node `a = 7700` passes its test. -/
theorem periodNodeOk_node7700 : periodNodeOk periodBounds240 7700 = true := by
  cega

/-- The node `a = 7701` passes its test. -/
theorem periodNodeOk_node7701 : periodNodeOk periodBounds240 7701 = true := by
  cega

/-- The node `a = 7702` passes its test. -/
theorem periodNodeOk_node7702 : periodNodeOk periodBounds240 7702 = true := by
  cega

/-- The node `a = 7703` passes its test. -/
theorem periodNodeOk_node7703 : periodNodeOk periodBounds240 7703 = true := by
  cega

/-- The node `a = 7704` passes its test. -/
theorem periodNodeOk_node7704 : periodNodeOk periodBounds240 7704 = true := by
  cega

/-- The node `a = 7705` passes its test. -/
theorem periodNodeOk_node7705 : periodNodeOk periodBounds240 7705 = true := by
  cega

/-- The node `a = 7706` passes its test. -/
theorem periodNodeOk_node7706 : periodNodeOk periodBounds240 7706 = true := by
  cega

/-- The node `a = 7707` passes its test. -/
theorem periodNodeOk_node7707 : periodNodeOk periodBounds240 7707 = true := by
  cega

/-- The node `a = 7708` passes its test. -/
theorem periodNodeOk_node7708 : periodNodeOk periodBounds240 7708 = true := by
  cega

/-- The node `a = 7709` passes its test. -/
theorem periodNodeOk_node7709 : periodNodeOk periodBounds240 7709 = true := by
  cega

/-- The node `a = 7710` passes its test. -/
theorem periodNodeOk_node7710 : periodNodeOk periodBounds240 7710 = true := by
  cega

/-- The node `a = 7711` passes its test. -/
theorem periodNodeOk_node7711 : periodNodeOk periodBounds240 7711 = true := by
  cega

/-- The nodes `7680 ≤ a ≤ 7711` pass their tests. -/
theorem periodNodeOk_block240 (a : ℕ) (h₁ : 7680 ≤ a) (h₂ : a < 7712) :
    periodNodeOk periodBounds240 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7680, periodNodeOk_node7681, periodNodeOk_node7682, periodNodeOk_node7683,
    periodNodeOk_node7684, periodNodeOk_node7685, periodNodeOk_node7686, periodNodeOk_node7687,
    periodNodeOk_node7688, periodNodeOk_node7689, periodNodeOk_node7690, periodNodeOk_node7691,
    periodNodeOk_node7692, periodNodeOk_node7693, periodNodeOk_node7694, periodNodeOk_node7695,
    periodNodeOk_node7696, periodNodeOk_node7697, periodNodeOk_node7698, periodNodeOk_node7699,
    periodNodeOk_node7700, periodNodeOk_node7701, periodNodeOk_node7702, periodNodeOk_node7703,
    periodNodeOk_node7704, periodNodeOk_node7705, periodNodeOk_node7706, periodNodeOk_node7707,
    periodNodeOk_node7708, periodNodeOk_node7709, periodNodeOk_node7710, periodNodeOk_node7711]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
