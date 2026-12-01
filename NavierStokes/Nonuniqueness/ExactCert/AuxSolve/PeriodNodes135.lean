/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes123
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4320 to 4351 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4320 ≤ a ≤ 4351`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `123` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds135`: the stored words of the 32 nodes.
* `periodNodeOk_node4320` to `periodNodeOk_node4351`: one node each.
* `periodNodeOk_block135`: the 32 nodes together.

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

/-- The stored words of the nodes `4320` to `4351`: four words of 64 bits a node, a node a line. -/
def periodBounds135 : List ℕ := [
  0x001d7714c1646390, 0x001d7714c170f728, 0x0000000de2d1091f, 0x000000005f5a1409,
  0x001d52ce7a15f340, 0x001d52ce7a2286d8, 0x0000000df6e6653c, 0x000000005f24646e,
  0x001d2eda57695acc, 0x001d2eda5775ee64, 0x0000000e0ada880c, 0x000000005eeb86fb,
  0x001d0b4381438411, 0x001d0b43815017a9, 0x0000000e1eacf63e, 0x000000005eaf5eee,
  0x001ce814387d7430, 0x001ce814388a07c8, 0x0000000e325d0520, 0x000000005e6fcf64,
  0x001cc55503bc1a8d, 0x001cc55503c8ae25, 0x0000000e45e9f519, 0x000000005e2cc17d,
  0x001ca30c26e22435, 0x001ca30c26eeb7cd, 0x0000000e59531239, 0x000000005de62938,
  0x001c813d83ed40a4, 0x001c813d83f9d43c, 0x0000000e6c97d42f, 0x000000005d9c07f4,
  0x001c5feaedecd577, 0x001c5feaedf9690f, 0x0000000e7fb7f6f2, 0x000000005d4e6c14,
  0x001c3f14de3ad103, 0x001c3f14de47649b, 0x0000000e92b386f9, 0x000000005cfd6dd9,
  0x001c1ebb66219479, 0x001c1ebb662e2811, 0x0000000ea58ade88, 0x000000005ca92a29,
  0x001bfedf28747993, 0x001bfedf28810d2b, 0x0000000eb83e949f, 0x000000005c51bc7d,
  0x001bdf822319c2fa, 0x001bdf8223265692, 0x0000000ecacf611f, 0x000000005bf7393b,
  0x001bc0a819b56dd3, 0x001bc0a819c2016b, 0x0000000edd3dfc00, 0x000000005b99a9ba,
  0x001ba256871ac622, 0x001ba256872759ba, 0x0000000eef8afe7a, 0x000000005b390ac8,
  0x001b84941667f4ba, 0x001b849416748852, 0x0000000f01b6ccaa, 0x000000005ad54dfa,
  0x001b6767c03a57d2, 0x001b6767c046eb6a, 0x0000000f13c18c84, 0x000000005a6e5d80,
  0x001b4ad7bda68064, 0x001b4ad7bdb313fc, 0x0000000f25ab2c18, 0x000000005a0421a4,
  0x001b2ee88ca022ac, 0x001b2ee88cacb644, 0x0000000f377375f8, 0x00000000599686c1,
  0x001b139c3e3382fc, 0x001b139c3e401694, 0x0000000f491a2fa4, 0x0000000059258269,
  0x001af8f237524d5a, 0x001af8f2375ee0f2, 0x0000000f5a9f3ba1, 0x0000000058b11691,
  0x001adee77472ca7f, 0x001adee7747f5e17, 0x0000000f6c02b835, 0x000000005839521f,
  0x001ac57743ea5b52, 0x001ac57743f6eeea, 0x0000000f7d45144e, 0x0000000057be4eaf,
  0x001aac9c50932ccc, 0x001aac9c509fc064, 0x0000000f8e671644, 0x0000000057402c26,
  0x001a9451c39d163e, 0x001a9451c3a9a9d6, 0x0000000f9f69d2fc, 0x0000000056bf0b06,
  0x001a7c943ddd155f, 0x001a7c943de9a8f7, 0x0000000fb04e9740, 0x00000000563b06c7,
  0x001a656270a54e0d, 0x001a656270b1e1a5, 0x0000000fc116c804, 0x0000000055b4316f,
  0x001a4ebd3305c039, 0x001a4ebd331253d1, 0x0000000fd1c3c048, 0x00000000552a915c,
  0x001a38a70dcb1f70, 0x001a38a70dd7b308, 0x0000000fe256b3c7, 0x00000000549e21ac,
  0x001a232357c033e7, 0x001a232357ccc780, 0x0000000ff2d09cc5, 0x00000000540ed537,
  0x001a0e3515302c11, 0x001a0e35153cbfa9, 0x0000001003323901, 0x00000000537c9b68,
  0x0019f9dddb7e6e73, 0x0019f9dddb8b020b, 0x00000010137c169d, 0x0000000052e765ee]

/-- The node `a = 4320` passes its test. -/
theorem periodNodeOk_node4320 : periodNodeOk periodBounds135 4320 = true := by
  cega

/-- The node `a = 4321` passes its test. -/
theorem periodNodeOk_node4321 : periodNodeOk periodBounds135 4321 = true := by
  cega

/-- The node `a = 4322` passes its test. -/
theorem periodNodeOk_node4322 : periodNodeOk periodBounds135 4322 = true := by
  cega

/-- The node `a = 4323` passes its test. -/
theorem periodNodeOk_node4323 : periodNodeOk periodBounds135 4323 = true := by
  cega

/-- The node `a = 4324` passes its test. -/
theorem periodNodeOk_node4324 : periodNodeOk periodBounds135 4324 = true := by
  cega

/-- The node `a = 4325` passes its test. -/
theorem periodNodeOk_node4325 : periodNodeOk periodBounds135 4325 = true := by
  cega

/-- The node `a = 4326` passes its test. -/
theorem periodNodeOk_node4326 : periodNodeOk periodBounds135 4326 = true := by
  cega

/-- The node `a = 4327` passes its test. -/
theorem periodNodeOk_node4327 : periodNodeOk periodBounds135 4327 = true := by
  cega

/-- The node `a = 4328` passes its test. -/
theorem periodNodeOk_node4328 : periodNodeOk periodBounds135 4328 = true := by
  cega

/-- The node `a = 4329` passes its test. -/
theorem periodNodeOk_node4329 : periodNodeOk periodBounds135 4329 = true := by
  cega

/-- The node `a = 4330` passes its test. -/
theorem periodNodeOk_node4330 : periodNodeOk periodBounds135 4330 = true := by
  cega

/-- The node `a = 4331` passes its test. -/
theorem periodNodeOk_node4331 : periodNodeOk periodBounds135 4331 = true := by
  cega

/-- The node `a = 4332` passes its test. -/
theorem periodNodeOk_node4332 : periodNodeOk periodBounds135 4332 = true := by
  cega

/-- The node `a = 4333` passes its test. -/
theorem periodNodeOk_node4333 : periodNodeOk periodBounds135 4333 = true := by
  cega

/-- The node `a = 4334` passes its test. -/
theorem periodNodeOk_node4334 : periodNodeOk periodBounds135 4334 = true := by
  cega

/-- The node `a = 4335` passes its test. -/
theorem periodNodeOk_node4335 : periodNodeOk periodBounds135 4335 = true := by
  cega

/-- The node `a = 4336` passes its test. -/
theorem periodNodeOk_node4336 : periodNodeOk periodBounds135 4336 = true := by
  cega

/-- The node `a = 4337` passes its test. -/
theorem periodNodeOk_node4337 : periodNodeOk periodBounds135 4337 = true := by
  cega

/-- The node `a = 4338` passes its test. -/
theorem periodNodeOk_node4338 : periodNodeOk periodBounds135 4338 = true := by
  cega

/-- The node `a = 4339` passes its test. -/
theorem periodNodeOk_node4339 : periodNodeOk periodBounds135 4339 = true := by
  cega

/-- The node `a = 4340` passes its test. -/
theorem periodNodeOk_node4340 : periodNodeOk periodBounds135 4340 = true := by
  cega

/-- The node `a = 4341` passes its test. -/
theorem periodNodeOk_node4341 : periodNodeOk periodBounds135 4341 = true := by
  cega

/-- The node `a = 4342` passes its test. -/
theorem periodNodeOk_node4342 : periodNodeOk periodBounds135 4342 = true := by
  cega

/-- The node `a = 4343` passes its test. -/
theorem periodNodeOk_node4343 : periodNodeOk periodBounds135 4343 = true := by
  cega

/-- The node `a = 4344` passes its test. -/
theorem periodNodeOk_node4344 : periodNodeOk periodBounds135 4344 = true := by
  cega

/-- The node `a = 4345` passes its test. -/
theorem periodNodeOk_node4345 : periodNodeOk periodBounds135 4345 = true := by
  cega

/-- The node `a = 4346` passes its test. -/
theorem periodNodeOk_node4346 : periodNodeOk periodBounds135 4346 = true := by
  cega

/-- The node `a = 4347` passes its test. -/
theorem periodNodeOk_node4347 : periodNodeOk periodBounds135 4347 = true := by
  cega

/-- The node `a = 4348` passes its test. -/
theorem periodNodeOk_node4348 : periodNodeOk periodBounds135 4348 = true := by
  cega

/-- The node `a = 4349` passes its test. -/
theorem periodNodeOk_node4349 : periodNodeOk periodBounds135 4349 = true := by
  cega

/-- The node `a = 4350` passes its test. -/
theorem periodNodeOk_node4350 : periodNodeOk periodBounds135 4350 = true := by
  cega

/-- The node `a = 4351` passes its test. -/
theorem periodNodeOk_node4351 : periodNodeOk periodBounds135 4351 = true := by
  cega

/-- The nodes `4320 ≤ a ≤ 4351` pass their tests. -/
theorem periodNodeOk_block135 (a : ℕ) (h₁ : 4320 ≤ a) (h₂ : a < 4352) :
    periodNodeOk periodBounds135 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4320, periodNodeOk_node4321, periodNodeOk_node4322, periodNodeOk_node4323,
    periodNodeOk_node4324, periodNodeOk_node4325, periodNodeOk_node4326, periodNodeOk_node4327,
    periodNodeOk_node4328, periodNodeOk_node4329, periodNodeOk_node4330, periodNodeOk_node4331,
    periodNodeOk_node4332, periodNodeOk_node4333, periodNodeOk_node4334, periodNodeOk_node4335,
    periodNodeOk_node4336, periodNodeOk_node4337, periodNodeOk_node4338, periodNodeOk_node4339,
    periodNodeOk_node4340, periodNodeOk_node4341, periodNodeOk_node4342, periodNodeOk_node4343,
    periodNodeOk_node4344, periodNodeOk_node4345, periodNodeOk_node4346, periodNodeOk_node4347,
    periodNodeOk_node4348, periodNodeOk_node4349, periodNodeOk_node4350, periodNodeOk_node4351]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
