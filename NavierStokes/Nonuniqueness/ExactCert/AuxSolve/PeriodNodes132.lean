/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes120
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4224 to 4255 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4224 ≤ a ≤ 4255`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `120` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds132`: the stored words of the 32 nodes.
* `periodNodeOk_node4224` to `periodNodeOk_node4255`: one node each.
* `periodNodeOk_block132`: the 32 nodes together.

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

/-- The stored words of the nodes `4224` to `4255`: four words of 64 bits a node, a node a line. -/
def periodBounds132 : List ℕ := [
  0x002511a53cfcb5df, 0x002511a53d094977, 0x000000055ad537f1, 0x00000000442b2233,
  0x002506fe43ebacbf, 0x002506fe43f84057, 0x000000056f91c302, 0x0000000044c17024,
  0x0024fcd9cda74271, 0x0024fcd9cdb3d609, 0x000000058471ba20, 0x0000000045578045,
  0x0024f3307d0116db, 0x0024f3307d0daa73, 0x000000059974bb27, 0x0000000045ed4aed,
  0x0024e9fb0af5ab4a, 0x0024e9fb0b023ee2, 0x00000005ae9a01ce, 0x000000004682b43c,
  0x0024e13235c3169b, 0x0024e13235cfaa33, 0x00000005c3e0730a, 0x0000000047179081,
  0x0024d8ce9fe9af4c, 0x0024d8ce9ff642e4, 0x00000005d946ba60, 0x0000000047abac08,
  0x0024d0c8a81a04e2, 0x0024d0c8a826987a, 0x00000005eecb72b6, 0x00000000483ed493,
  0x0024c918468331c7, 0x0024c918468fc55f, 0x00000006046d51d1, 0x0000000048d0e272,
  0x0024c1b4fbc9dcfa, 0x0024c1b4fbd67092, 0x000000061a2b4d19, 0x000000004961bf40,
  0x0024ba95dacc27cd, 0x0024ba95dad8bb65, 0x000000063004afcb, 0x0000000049f168b9,
  0x0024b3b1b0e71b64, 0x0024b3b1b0f3aefc, 0x0000000645f91def, 0x000000004a7fef26,
  0x0024acff493f8152, 0x0024acff494c14ea, 0x000000065c0883ae, 0x000000004b0d6fb7,
  0x0024a675bf91bf8a, 0x0024a675bf9e5322, 0x000000067232f4c6, 0x000000004b9a0c1d,
  0x0024a00cd03e1725, 0x0024a00cd04aaabd, 0x0000000688788352, 0x000000004c25e14c,
  0x002499bd106324cd, 0x002499bd106fb865, 0x000000069ed916b1, 0x000000004cb0ff60,
  0x0024937ffc10446d, 0x0024937ffc1cd805, 0x00000006b5544b73, 0x000000004d3b6465,
  0x00248d4fd2104541, 0x00248d4fd21cd8d9, 0x00000006cbe962f2, 0x000000004dc4fb10,
  0x0024872741ff7ce9, 0x00248727420c1081, 0x00000006e2974611, 0x000000004e4d9d9f,
  0x00248100fe08cf35, 0x00248100fe1562cd, 0x00000006f95c9a5a, 0x000000004ed51c4a,
  0x00247ad749a6352d, 0x00247ad749b2c8c5, 0x000000071037e4e7, 0x000000004f5b45cb,
  0x002474a39fe898ca, 0x002474a39ff52c62, 0x000000072727b377, 0x000000004fdff036,
  0x00246e5e8665d780, 0x00246e5e86726b18, 0x000000073e2ac2e8, 0x000000005063001f,
  0x002467ff9809bcdb, 0x002467ff98165073, 0x0000000755401ac5, 0x0000000050e46c87,
  0x0024617dc7301312, 0x0024617dc73ca6aa, 0x000000076c671837, 0x0000000051643eb6,
  0x00245acfcac8ea34, 0x00245acfcad57dcc, 0x00000007839f6616, 0x0000000051e28e0e,
  0x002453eca0983900, 0x002453eca0a4cc98, 0x000000079ae8e414, 0x00000000525f78da,
  0x00244ccc08af3b7a, 0x00244ccc08bbcf13, 0x00000007b2438278, 0x0000000052db1bb7,
  0x00244566dddfc17f, 0x00244566ddec5518, 0x00000007c9af1a41, 0x0000000053558972,
  0x00243db7354b4629, 0x00243db73557d9c1, 0x00000007e12b4a3d, 0x0000000053cec52c,
  0x002435b83bbc94de, 0x002435b83bc92876, 0x00000007f8b7606e, 0x000000005446bfde,
  0x00242d65d758d68d, 0x00242d65d7656a25, 0x0000000810525478, 0x0000000054bd59e2]

/-- The node `a = 4224` passes its test. -/
theorem periodNodeOk_node4224 : periodNodeOk periodBounds132 4224 = true := by
  cega

/-- The node `a = 4225` passes its test. -/
theorem periodNodeOk_node4225 : periodNodeOk periodBounds132 4225 = true := by
  cega

/-- The node `a = 4226` passes its test. -/
theorem periodNodeOk_node4226 : periodNodeOk periodBounds132 4226 = true := by
  cega

/-- The node `a = 4227` passes its test. -/
theorem periodNodeOk_node4227 : periodNodeOk periodBounds132 4227 = true := by
  cega

/-- The node `a = 4228` passes its test. -/
theorem periodNodeOk_node4228 : periodNodeOk periodBounds132 4228 = true := by
  cega

/-- The node `a = 4229` passes its test. -/
theorem periodNodeOk_node4229 : periodNodeOk periodBounds132 4229 = true := by
  cega

/-- The node `a = 4230` passes its test. -/
theorem periodNodeOk_node4230 : periodNodeOk periodBounds132 4230 = true := by
  cega

/-- The node `a = 4231` passes its test. -/
theorem periodNodeOk_node4231 : periodNodeOk periodBounds132 4231 = true := by
  cega

/-- The node `a = 4232` passes its test. -/
theorem periodNodeOk_node4232 : periodNodeOk periodBounds132 4232 = true := by
  cega

/-- The node `a = 4233` passes its test. -/
theorem periodNodeOk_node4233 : periodNodeOk periodBounds132 4233 = true := by
  cega

/-- The node `a = 4234` passes its test. -/
theorem periodNodeOk_node4234 : periodNodeOk periodBounds132 4234 = true := by
  cega

/-- The node `a = 4235` passes its test. -/
theorem periodNodeOk_node4235 : periodNodeOk periodBounds132 4235 = true := by
  cega

/-- The node `a = 4236` passes its test. -/
theorem periodNodeOk_node4236 : periodNodeOk periodBounds132 4236 = true := by
  cega

/-- The node `a = 4237` passes its test. -/
theorem periodNodeOk_node4237 : periodNodeOk periodBounds132 4237 = true := by
  cega

/-- The node `a = 4238` passes its test. -/
theorem periodNodeOk_node4238 : periodNodeOk periodBounds132 4238 = true := by
  cega

/-- The node `a = 4239` passes its test. -/
theorem periodNodeOk_node4239 : periodNodeOk periodBounds132 4239 = true := by
  cega

/-- The node `a = 4240` passes its test. -/
theorem periodNodeOk_node4240 : periodNodeOk periodBounds132 4240 = true := by
  cega

/-- The node `a = 4241` passes its test. -/
theorem periodNodeOk_node4241 : periodNodeOk periodBounds132 4241 = true := by
  cega

/-- The node `a = 4242` passes its test. -/
theorem periodNodeOk_node4242 : periodNodeOk periodBounds132 4242 = true := by
  cega

/-- The node `a = 4243` passes its test. -/
theorem periodNodeOk_node4243 : periodNodeOk periodBounds132 4243 = true := by
  cega

/-- The node `a = 4244` passes its test. -/
theorem periodNodeOk_node4244 : periodNodeOk periodBounds132 4244 = true := by
  cega

/-- The node `a = 4245` passes its test. -/
theorem periodNodeOk_node4245 : periodNodeOk periodBounds132 4245 = true := by
  cega

/-- The node `a = 4246` passes its test. -/
theorem periodNodeOk_node4246 : periodNodeOk periodBounds132 4246 = true := by
  cega

/-- The node `a = 4247` passes its test. -/
theorem periodNodeOk_node4247 : periodNodeOk periodBounds132 4247 = true := by
  cega

/-- The node `a = 4248` passes its test. -/
theorem periodNodeOk_node4248 : periodNodeOk periodBounds132 4248 = true := by
  cega

/-- The node `a = 4249` passes its test. -/
theorem periodNodeOk_node4249 : periodNodeOk periodBounds132 4249 = true := by
  cega

/-- The node `a = 4250` passes its test. -/
theorem periodNodeOk_node4250 : periodNodeOk periodBounds132 4250 = true := by
  cega

/-- The node `a = 4251` passes its test. -/
theorem periodNodeOk_node4251 : periodNodeOk periodBounds132 4251 = true := by
  cega

/-- The node `a = 4252` passes its test. -/
theorem periodNodeOk_node4252 : periodNodeOk periodBounds132 4252 = true := by
  cega

/-- The node `a = 4253` passes its test. -/
theorem periodNodeOk_node4253 : periodNodeOk periodBounds132 4253 = true := by
  cega

/-- The node `a = 4254` passes its test. -/
theorem periodNodeOk_node4254 : periodNodeOk periodBounds132 4254 = true := by
  cega

/-- The node `a = 4255` passes its test. -/
theorem periodNodeOk_node4255 : periodNodeOk periodBounds132 4255 = true := by
  cega

/-- The nodes `4224 ≤ a ≤ 4255` pass their tests. -/
theorem periodNodeOk_block132 (a : ℕ) (h₁ : 4224 ≤ a) (h₂ : a < 4256) :
    periodNodeOk periodBounds132 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4224, periodNodeOk_node4225, periodNodeOk_node4226, periodNodeOk_node4227,
    periodNodeOk_node4228, periodNodeOk_node4229, periodNodeOk_node4230, periodNodeOk_node4231,
    periodNodeOk_node4232, periodNodeOk_node4233, periodNodeOk_node4234, periodNodeOk_node4235,
    periodNodeOk_node4236, periodNodeOk_node4237, periodNodeOk_node4238, periodNodeOk_node4239,
    periodNodeOk_node4240, periodNodeOk_node4241, periodNodeOk_node4242, periodNodeOk_node4243,
    periodNodeOk_node4244, periodNodeOk_node4245, periodNodeOk_node4246, periodNodeOk_node4247,
    periodNodeOk_node4248, periodNodeOk_node4249, periodNodeOk_node4250, periodNodeOk_node4251,
    periodNodeOk_node4252, periodNodeOk_node4253, periodNodeOk_node4254, periodNodeOk_node4255]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
