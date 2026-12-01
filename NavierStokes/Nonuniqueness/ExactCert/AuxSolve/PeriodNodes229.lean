/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes217
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7328 to 7359 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7328 ≤ a ≤ 7359`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `217` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds229`: the stored words of the 32 nodes.
* `periodNodeOk_node7328` to `periodNodeOk_node7359`: one node each.
* `periodNodeOk_block229`: the 32 nodes together.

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

/-- The stored words of the nodes `7328` to `7359`: four words of 64 bits a node, a node a line. -/
def periodBounds229 : List ℕ := [
  0x0003f9e7a2cf0eaf, 0x0003f9e7a2dba247, 0x00004f427bde6f0d, 0x000001f2484076b2,
  0x0003f404765cd73c, 0x0003f40476696ad4, 0x00004cf9a9b015b3, 0x000001e5b305380d,
  0x0003ee4fceac7f3a, 0x0003ee4fceb912d2, 0x00004ac17c3fb015, 0x000001d968e7ff50,
  0x0003e8c797be0ecb, 0x0003e8c797caa263, 0x0000489988440189, 0x000001cd68a8e1f7,
  0x0003e369e239ce1d, 0x0003e369e24661b5, 0x000046816419bcbc, 0x000001c1b10499d2,
  0x0003de34e307955a, 0x0003de34e31428f2, 0x00004478a7d41025, 0x000001b640b50fe4,
  0x0003d926eb588f87, 0x0003d926eb65231f, 0x0000427eed49b625, 0x000001ab1671f2f4,
  0x0003d43e5bc9bb7f, 0x0003d43e5bd64f17, 0x00004093d01e2695, 0x000001a030f15a94,
  0x0003cf79964a5126, 0x0003cf799656e4be, 0x00003eb6edc70e80, 0x000001958ee872ee,
  0x0003cad6f276393d, 0x0003cad6f282ccd5, 0x00003ce7e58eb219, 0x0000018b2f0c29dd,
  0x0003c654b727a26f, 0x0003c654b7343607, 0x00003b26589439f7, 0x000001811011d413,
  0x0003c1f11a77732a, 0x0003c1f11a8406c2, 0x00003971e9cb13ce, 0x0000017730afc133,
  0x0003bdaa47b41d63, 0x0003bdaa47c0b0fb, 0x000037ca3dfa7932, 0x0000016d8f9db819,
  0x0003b97e6973d97a, 0x0003b97e69806d12, 0x0000362efbbde293, 0x000001642b955848,
  0x0003b56bb51d7cd6, 0x0003b56bb52a106e, 0x0000349fcb86bb2f, 0x0000015b035261e9,
  0x0003b170752ad6b4, 0x0003b17075376a4c, 0x0000331c579f2e7e, 0x000001521592e9b6,
  0x0003ad8b0ff0633f, 0x0003ad8b0ffcf6d7, 0x000031a44c2d7aec, 0x0000014961178125,
  0x0003a9ba09b59de2, 0x0003a9ba09c2317a, 0x000030375736f049, 0x00000140e4a35bee,
  0x0003a5fc02243cca, 0x0003a5fc0230d062, 0x00002ed528a1aef3, 0x000001389efc7b28,
  0x0003a24fae442d81, 0x0003a24fae50c119, 0x00002d7d723461d3, 0x000001308eebe359,
  0x00039eb3d1130b07, 0x00039eb3d11f9e9f, 0x00002c2fe7937ea1, 0x00000128b33ddf24,
  0x00039b27350a6c20, 0x00039b273516ffb8, 0x00002aec3e3c0339, 0x000001210ac24c07,
  0x000397a8a8813ccf, 0x000397a8a88dd067, 0x000029b22d7c137a, 0x00000119944ceb76,
  0x00039436fde028e0, 0x00039436fdecbc78, 0x000028816e6a3251, 0x000001124eb5b087,
  0x000390d10f6fa27b, 0x000390d10f7c3613, 0x00002759bbdbfee6, 0x0000010b38d9025e,
  0x00038d75c57a7eb4, 0x00038d75c587124c, 0x0000263ad25d5bfd, 0x000001045197ed20,
  0x00038a241ce9f136, 0x00038a241cf684ce, 0x000025247028b53f, 0x000000fd97d83e52,
  0x000386db2c7e741c, 0x000386db2c8b07b4, 0x000024165520c0b4, 0x000000f70a848d24,
  0x0003839a2749554d, 0x0003839a2755e8e5, 0x0000231042cbb5a4, 0x000000f0a88c32d4,
  0x000380605bd87f69, 0x000380605be51301, 0x00002211fc4f9356, 0x000000ea70e339ce,
  0x00037d2d3067305c, 0x00037d2d3073c3f4, 0x0000211b466ecdf5, 0x000000e462824b5f,
  0x00037a001d2992fd, 0x00037a001d362695, 0x0000202be7849b7e, 0x000000de7c66a32b]

/-- The node `a = 7328` passes its test. -/
theorem periodNodeOk_node7328 : periodNodeOk periodBounds229 7328 = true := by
  cega

/-- The node `a = 7329` passes its test. -/
theorem periodNodeOk_node7329 : periodNodeOk periodBounds229 7329 = true := by
  cega

/-- The node `a = 7330` passes its test. -/
theorem periodNodeOk_node7330 : periodNodeOk periodBounds229 7330 = true := by
  cega

/-- The node `a = 7331` passes its test. -/
theorem periodNodeOk_node7331 : periodNodeOk periodBounds229 7331 = true := by
  cega

/-- The node `a = 7332` passes its test. -/
theorem periodNodeOk_node7332 : periodNodeOk periodBounds229 7332 = true := by
  cega

/-- The node `a = 7333` passes its test. -/
theorem periodNodeOk_node7333 : periodNodeOk periodBounds229 7333 = true := by
  cega

/-- The node `a = 7334` passes its test. -/
theorem periodNodeOk_node7334 : periodNodeOk periodBounds229 7334 = true := by
  cega

/-- The node `a = 7335` passes its test. -/
theorem periodNodeOk_node7335 : periodNodeOk periodBounds229 7335 = true := by
  cega

/-- The node `a = 7336` passes its test. -/
theorem periodNodeOk_node7336 : periodNodeOk periodBounds229 7336 = true := by
  cega

/-- The node `a = 7337` passes its test. -/
theorem periodNodeOk_node7337 : periodNodeOk periodBounds229 7337 = true := by
  cega

/-- The node `a = 7338` passes its test. -/
theorem periodNodeOk_node7338 : periodNodeOk periodBounds229 7338 = true := by
  cega

/-- The node `a = 7339` passes its test. -/
theorem periodNodeOk_node7339 : periodNodeOk periodBounds229 7339 = true := by
  cega

/-- The node `a = 7340` passes its test. -/
theorem periodNodeOk_node7340 : periodNodeOk periodBounds229 7340 = true := by
  cega

/-- The node `a = 7341` passes its test. -/
theorem periodNodeOk_node7341 : periodNodeOk periodBounds229 7341 = true := by
  cega

/-- The node `a = 7342` passes its test. -/
theorem periodNodeOk_node7342 : periodNodeOk periodBounds229 7342 = true := by
  cega

/-- The node `a = 7343` passes its test. -/
theorem periodNodeOk_node7343 : periodNodeOk periodBounds229 7343 = true := by
  cega

/-- The node `a = 7344` passes its test. -/
theorem periodNodeOk_node7344 : periodNodeOk periodBounds229 7344 = true := by
  cega

/-- The node `a = 7345` passes its test. -/
theorem periodNodeOk_node7345 : periodNodeOk periodBounds229 7345 = true := by
  cega

/-- The node `a = 7346` passes its test. -/
theorem periodNodeOk_node7346 : periodNodeOk periodBounds229 7346 = true := by
  cega

/-- The node `a = 7347` passes its test. -/
theorem periodNodeOk_node7347 : periodNodeOk periodBounds229 7347 = true := by
  cega

/-- The node `a = 7348` passes its test. -/
theorem periodNodeOk_node7348 : periodNodeOk periodBounds229 7348 = true := by
  cega

/-- The node `a = 7349` passes its test. -/
theorem periodNodeOk_node7349 : periodNodeOk periodBounds229 7349 = true := by
  cega

/-- The node `a = 7350` passes its test. -/
theorem periodNodeOk_node7350 : periodNodeOk periodBounds229 7350 = true := by
  cega

/-- The node `a = 7351` passes its test. -/
theorem periodNodeOk_node7351 : periodNodeOk periodBounds229 7351 = true := by
  cega

/-- The node `a = 7352` passes its test. -/
theorem periodNodeOk_node7352 : periodNodeOk periodBounds229 7352 = true := by
  cega

/-- The node `a = 7353` passes its test. -/
theorem periodNodeOk_node7353 : periodNodeOk periodBounds229 7353 = true := by
  cega

/-- The node `a = 7354` passes its test. -/
theorem periodNodeOk_node7354 : periodNodeOk periodBounds229 7354 = true := by
  cega

/-- The node `a = 7355` passes its test. -/
theorem periodNodeOk_node7355 : periodNodeOk periodBounds229 7355 = true := by
  cega

/-- The node `a = 7356` passes its test. -/
theorem periodNodeOk_node7356 : periodNodeOk periodBounds229 7356 = true := by
  cega

/-- The node `a = 7357` passes its test. -/
theorem periodNodeOk_node7357 : periodNodeOk periodBounds229 7357 = true := by
  cega

/-- The node `a = 7358` passes its test. -/
theorem periodNodeOk_node7358 : periodNodeOk periodBounds229 7358 = true := by
  cega

/-- The node `a = 7359` passes its test. -/
theorem periodNodeOk_node7359 : periodNodeOk periodBounds229 7359 = true := by
  cega

/-- The nodes `7328 ≤ a ≤ 7359` pass their tests. -/
theorem periodNodeOk_block229 (a : ℕ) (h₁ : 7328 ≤ a) (h₂ : a < 7360) :
    periodNodeOk periodBounds229 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7328, periodNodeOk_node7329, periodNodeOk_node7330, periodNodeOk_node7331,
    periodNodeOk_node7332, periodNodeOk_node7333, periodNodeOk_node7334, periodNodeOk_node7335,
    periodNodeOk_node7336, periodNodeOk_node7337, periodNodeOk_node7338, periodNodeOk_node7339,
    periodNodeOk_node7340, periodNodeOk_node7341, periodNodeOk_node7342, periodNodeOk_node7343,
    periodNodeOk_node7344, periodNodeOk_node7345, periodNodeOk_node7346, periodNodeOk_node7347,
    periodNodeOk_node7348, periodNodeOk_node7349, periodNodeOk_node7350, periodNodeOk_node7351,
    periodNodeOk_node7352, periodNodeOk_node7353, periodNodeOk_node7354, periodNodeOk_node7355,
    periodNodeOk_node7356, periodNodeOk_node7357, periodNodeOk_node7358, periodNodeOk_node7359]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
