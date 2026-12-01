/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes237
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7968 to 7999 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7968 ≤ a ≤ 7999`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `237` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds249`: the stored words of the 32 nodes.
* `periodNodeOk_node7968` to `periodNodeOk_node7999`: one node each.
* `periodNodeOk_block249`: the 32 nodes together.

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

/-- The stored words of the nodes `7968` to `7999`: four words of 64 bits a node, a node a line. -/
def periodBounds249 : List ℕ := [
  0x0088a91fe071a43e, 0x0088a91fe07e37d7, 0x0000000010721526, 0x0000000003e33c94,
  0x0087d779912f13d9, 0x0087d779913ba771, 0x000000000f752ceb, 0x0000000003bcd215,
  0x0086eb878c3b4c27, 0x0086eb878c47dfbf, 0x000000000e85e048, 0x000000000398472a,
  0x0085e511e08b935a, 0x0085e511e09826f2, 0x000000000da38015, 0x00000000037578be,
  0x0084c3ea25058bcb, 0x0084c3ea25121f63, 0x000000000cccfa97, 0x0000000003541cdc,
  0x008387eed93ceee5, 0x008387eed949827d, 0x000000000c0106a5, 0x000000000333d254,
  0x0082310f57618ef3, 0x0082310f576e228b, 0x000000000b3e5aae, 0x000000000314357c,
  0x0080bf4fa18d48a4, 0x0080bf4fa199dc3c, 0x000000000a83e3ad, 0x0000000002f4f5cc,
  0x007f32cb5391ddde, 0x007f32cb539e7176, 0x0000000009d0efd9, 0x0000000002d5e77f,
  0x007d8bb725cf4414, 0x007d8bb725dbd7ac, 0x0000000009254364, 0x0000000002b70cdf,
  0x007bca60bb45be70, 0x007bca60bb525208, 0x0000000008811277, 0x00000000029894ac,
  0x0079ef2ce1205aad, 0x0079ef2ce12cee45, 0x0000000007e4e203, 0x00000000027acdf0,
  0x0077fa94cf77a0ae, 0x0077fa94cf843446, 0x000000000751574c, 0x00000000025e146f,
  0x0075ed233983ab8c, 0x0075ed2339903f24, 0x0000000006c701ee, 0x000000000242bae4,
  0x0073c771f5a554be, 0x0073c771f5b1e856, 0x0000000006462d2d, 0x000000000228f86c,
  0x00718a28c1d827d9, 0x00718a28c1e4bb71, 0x0000000005cec298, 0x000000000210dd15,
  0x006f35fd499da3a4, 0x006f35fd49aa373c, 0x0000000005604393, 0x0000000001fa4f58,
  0x006ccbb440178a53, 0x006ccbb440241deb, 0x0000000004f9d9b5, 0x0000000001e51239,
  0x006a4c2332ac45f0, 0x006a4c2332b8d988, 0x00000000049a797c, 0x0000000001d0d24e,
  0x0067b832a9d25939, 0x0067b832a9deecd1, 0x0000000004410f6f, 0x0000000001bd372a,
  0x006510e02afaffab, 0x006510e02b079343, 0x0000000003ecadef, 0x0000000001a9f5d2,
  0x0062573fabe84e61, 0x0062573fabf4e1f9, 0x00000000039cb1d1, 0x000000000196e082,
  0x005f8c7c0d9239da, 0x005f8c7c0d9ecd72, 0x000000000350d57d, 0x000000000183efc5,
  0x005cb1d65827c33f, 0x005cb1d6583456d7, 0x0000000003092e14, 0x0000000001714237,
  0x0059c8a3bcc18e4c, 0x0059c8a3bcce21e4, 0x0000000002c6135c, 0x00000000015f129d,
  0x0056d24ac0713a9d, 0x0056d24ac07dce35, 0x000000000287f906, 0x00000000014da717,
  0x0053d0403ae8501a, 0x0053d0403af4e3b2, 0x00000000024f43a3, 0x00000000013d3e74,
  0x0050c404d7607cf7, 0x0050c404d76d108f, 0x00000000021c245e, 0x00000000012e010f,
  0x004daf238197fc16, 0x004daf2381a48fae, 0x0000000001ee83d1, 0x00000000011ff8bc,
  0x004a9330bf7a12d1, 0x004a9330bf86a66a, 0x0000000001c5ff30, 0x0000000001131098,
  0x004771caa4c34f15, 0x004771caa4cfe2ad, 0x0000000001a1f625, 0x0000000001071b02,
  0x00444c98f880115a, 0x00444c98f88ca4f2, 0x000000000181a459, 0x0000000000fbdb4e]

/-- The node `a = 7968` passes its test. -/
theorem periodNodeOk_node7968 : periodNodeOk periodBounds249 7968 = true := by
  cega

/-- The node `a = 7969` passes its test. -/
theorem periodNodeOk_node7969 : periodNodeOk periodBounds249 7969 = true := by
  cega

/-- The node `a = 7970` passes its test. -/
theorem periodNodeOk_node7970 : periodNodeOk periodBounds249 7970 = true := by
  cega

/-- The node `a = 7971` passes its test. -/
theorem periodNodeOk_node7971 : periodNodeOk periodBounds249 7971 = true := by
  cega

/-- The node `a = 7972` passes its test. -/
theorem periodNodeOk_node7972 : periodNodeOk periodBounds249 7972 = true := by
  cega

/-- The node `a = 7973` passes its test. -/
theorem periodNodeOk_node7973 : periodNodeOk periodBounds249 7973 = true := by
  cega

/-- The node `a = 7974` passes its test. -/
theorem periodNodeOk_node7974 : periodNodeOk periodBounds249 7974 = true := by
  cega

/-- The node `a = 7975` passes its test. -/
theorem periodNodeOk_node7975 : periodNodeOk periodBounds249 7975 = true := by
  cega

/-- The node `a = 7976` passes its test. -/
theorem periodNodeOk_node7976 : periodNodeOk periodBounds249 7976 = true := by
  cega

/-- The node `a = 7977` passes its test. -/
theorem periodNodeOk_node7977 : periodNodeOk periodBounds249 7977 = true := by
  cega

/-- The node `a = 7978` passes its test. -/
theorem periodNodeOk_node7978 : periodNodeOk periodBounds249 7978 = true := by
  cega

/-- The node `a = 7979` passes its test. -/
theorem periodNodeOk_node7979 : periodNodeOk periodBounds249 7979 = true := by
  cega

/-- The node `a = 7980` passes its test. -/
theorem periodNodeOk_node7980 : periodNodeOk periodBounds249 7980 = true := by
  cega

/-- The node `a = 7981` passes its test. -/
theorem periodNodeOk_node7981 : periodNodeOk periodBounds249 7981 = true := by
  cega

/-- The node `a = 7982` passes its test. -/
theorem periodNodeOk_node7982 : periodNodeOk periodBounds249 7982 = true := by
  cega

/-- The node `a = 7983` passes its test. -/
theorem periodNodeOk_node7983 : periodNodeOk periodBounds249 7983 = true := by
  cega

/-- The node `a = 7984` passes its test. -/
theorem periodNodeOk_node7984 : periodNodeOk periodBounds249 7984 = true := by
  cega

/-- The node `a = 7985` passes its test. -/
theorem periodNodeOk_node7985 : periodNodeOk periodBounds249 7985 = true := by
  cega

/-- The node `a = 7986` passes its test. -/
theorem periodNodeOk_node7986 : periodNodeOk periodBounds249 7986 = true := by
  cega

/-- The node `a = 7987` passes its test. -/
theorem periodNodeOk_node7987 : periodNodeOk periodBounds249 7987 = true := by
  cega

/-- The node `a = 7988` passes its test. -/
theorem periodNodeOk_node7988 : periodNodeOk periodBounds249 7988 = true := by
  cega

/-- The node `a = 7989` passes its test. -/
theorem periodNodeOk_node7989 : periodNodeOk periodBounds249 7989 = true := by
  cega

/-- The node `a = 7990` passes its test. -/
theorem periodNodeOk_node7990 : periodNodeOk periodBounds249 7990 = true := by
  cega

/-- The node `a = 7991` passes its test. -/
theorem periodNodeOk_node7991 : periodNodeOk periodBounds249 7991 = true := by
  cega

/-- The node `a = 7992` passes its test. -/
theorem periodNodeOk_node7992 : periodNodeOk periodBounds249 7992 = true := by
  cega

/-- The node `a = 7993` passes its test. -/
theorem periodNodeOk_node7993 : periodNodeOk periodBounds249 7993 = true := by
  cega

/-- The node `a = 7994` passes its test. -/
theorem periodNodeOk_node7994 : periodNodeOk periodBounds249 7994 = true := by
  cega

/-- The node `a = 7995` passes its test. -/
theorem periodNodeOk_node7995 : periodNodeOk periodBounds249 7995 = true := by
  cega

/-- The node `a = 7996` passes its test. -/
theorem periodNodeOk_node7996 : periodNodeOk periodBounds249 7996 = true := by
  cega

/-- The node `a = 7997` passes its test. -/
theorem periodNodeOk_node7997 : periodNodeOk periodBounds249 7997 = true := by
  cega

/-- The node `a = 7998` passes its test. -/
theorem periodNodeOk_node7998 : periodNodeOk periodBounds249 7998 = true := by
  cega

/-- The node `a = 7999` passes its test. -/
theorem periodNodeOk_node7999 : periodNodeOk periodBounds249 7999 = true := by
  cega

/-- The nodes `7968 ≤ a ≤ 7999` pass their tests. -/
theorem periodNodeOk_block249 (a : ℕ) (h₁ : 7968 ≤ a) (h₂ : a < 8000) :
    periodNodeOk periodBounds249 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7968, periodNodeOk_node7969, periodNodeOk_node7970, periodNodeOk_node7971,
    periodNodeOk_node7972, periodNodeOk_node7973, periodNodeOk_node7974, periodNodeOk_node7975,
    periodNodeOk_node7976, periodNodeOk_node7977, periodNodeOk_node7978, periodNodeOk_node7979,
    periodNodeOk_node7980, periodNodeOk_node7981, periodNodeOk_node7982, periodNodeOk_node7983,
    periodNodeOk_node7984, periodNodeOk_node7985, periodNodeOk_node7986, periodNodeOk_node7987,
    periodNodeOk_node7988, periodNodeOk_node7989, periodNodeOk_node7990, periodNodeOk_node7991,
    periodNodeOk_node7992, periodNodeOk_node7993, periodNodeOk_node7994, periodNodeOk_node7995,
    periodNodeOk_node7996, periodNodeOk_node7997, periodNodeOk_node7998, periodNodeOk_node7999]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
