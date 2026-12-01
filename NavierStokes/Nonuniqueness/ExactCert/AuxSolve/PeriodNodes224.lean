/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes212
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7168 to 7199 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7168 ≤ a ≤ 7199`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `212` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds224`: the stored words of the 32 nodes.
* `periodNodeOk_node7168` to `periodNodeOk_node7199`: one node each.
* `periodNodeOk_block224`: the 32 nodes together.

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

/-- The stored words of the nodes `7168` to `7199`: four words of 64 bits a node, a node a line. -/
def periodBounds224 : List ℕ := [
  0x005a1fa7cf7c0393, 0x005a1fa7cf88972b, 0x001d48c1392b387c, 0x0000ba57a2adf78f,
  0x0057e155f34ac7a1, 0x0057e155f3575b39, 0x001c2305e692532b, 0x0000b31b3e3fcfa3,
  0x0055a861c853c293, 0x0055a861c860562b, 0x001b042b5b8462ea, 0x0000ac1847d760e4,
  0x0053755211af12b9, 0x0053755211bba651, 0x0019ec7ae8180348, 0x0000a54d91b5cfa5,
  0x005148a81c981c95, 0x005148a81ca4b02d, 0x0018dc33e49ca728, 0x00009eb9f5fa91a0,
  0x004f22dedbfe38f1, 0x004f22dedc0acc89, 0x0017d38bf1618e63, 0x0000985c55f2e64f,
  0x004d046a3bd6656d, 0x004d046a3be2f905, 0x0016d2af419edf96, 0x000092339964e193,
  0x004aedb6b58718ef, 0x004aedb6b593ac87, 0x0015d9c0f02f32f8, 0x00008c3eadd98db7,
  0x0048df292396c081, 0x0048df2923a35419, 0x0014e8db5ccb9ec3, 0x0000867c85e96567,
  0x0046d91ec896ecd7, 0x0046d91ec8a3806f, 0x001400109082d005, 0x000080ec188e2672,
  0x0044dbed7644cfe0, 0x0044dbed76516378, 0x00131f6aa82cc093, 0x00007b8c607cb797,
  0x0042e7e3bf5d8f2d, 0x0042e7e3bf6a22c5, 0x001246ec43a80e1f, 0x0000765c5b898406,
  0x0040fd4920f86c25, 0x0040fd492104ffbd, 0x00117690f8bb9b3a, 0x0000715b0a1943a4,
  0x003f1c5e1686857f, 0x003f1c5e16931917, 0x0010ae4dc886ba32, 0x00006c876e9fa920,
  0x003d455c142f0566, 0x003d455c143b98fe, 0x000fee11967b5b5e, 0x000067e08d2ce6ba,
  0x003b78756bff880c, 0x003b78756c0c1ba4, 0x000f35c59ff03a10, 0x000063656b0a74a4,
  0x0039b5d5294d4f06, 0x0039b5d52959e29e, 0x000e854df36c70fb, 0x00005f150e670c84,
  0x0037fd9ef13a8e99, 0x0037fd9ef1472231, 0x000ddc89e6e1cd74, 0x00005aee7e1170e5,
  0x00364feef70bfd32, 0x00364feef71890ca, 0x000d3b548c1f4319, 0x000056f0c1415aff,
  0x0034acda0f36f913, 0x0034acda0f438cab, 0x000ca18522d8afd5, 0x0000531adf6dcebf,
  0x0033146de5f4db6b, 0x0033146de6016f03, 0x000c0eef87b46ff7, 0x00004f6be03015c4,
  0x003186b157471cd0, 0x003186b15753b068, 0x000b83649fe1e9f2, 0x00004be2cb32b506,
  0x003003a4e04e1c84, 0x003003a4e05ab01c, 0x000afeb2c0ce1adb, 0x0000487ea82bc83a,
  0x002e8b431decd407, 0x002e8b431df9679f, 0x000a80a6139c2ede, 0x0000453e7ee23ee1,
  0x002d1d814ba6c525, 0x002d1d814bb358bd, 0x000a0908f4183b5b, 0x00004221573d7746,
  0x002bba4fb77965a9, 0x002bba4fb785f941, 0x000997a44ae93754, 0x00003f26395ea0d9,
  0x002a619a23834b97, 0x002a619a238fdf2f, 0x00092c3fe2d54f0c, 0x00003c4c2dc32a6a,
  0x0029134813793fbb, 0x002913481385d353, 0x0008c6a2b8f8af19, 0x000039923d6f5181,
  0x0027cf3d08e3589a, 0x0027cf3d08efec33, 0x0008669347dae712, 0x000036f7721fb815,
  0x00269558b4b85ad4, 0x00269558b4c4ee6c, 0x00080bd7cd5a12f8, 0x0000347ad680c066,
  0x0025657726734bed, 0x00256577267fdf85, 0x0007b6368b6d14b0, 0x0000321b766a5c75,
  0x00243f71000e8260, 0x00243f71001b15f8, 0x0007657603c75f84, 0x00002fd85f1f041b]

/-- The node `a = 7168` passes its test. -/
theorem periodNodeOk_node7168 : periodNodeOk periodBounds224 7168 = true := by
  cega

/-- The node `a = 7169` passes its test. -/
theorem periodNodeOk_node7169 : periodNodeOk periodBounds224 7169 = true := by
  cega

/-- The node `a = 7170` passes its test. -/
theorem periodNodeOk_node7170 : periodNodeOk periodBounds224 7170 = true := by
  cega

/-- The node `a = 7171` passes its test. -/
theorem periodNodeOk_node7171 : periodNodeOk periodBounds224 7171 = true := by
  cega

/-- The node `a = 7172` passes its test. -/
theorem periodNodeOk_node7172 : periodNodeOk periodBounds224 7172 = true := by
  cega

/-- The node `a = 7173` passes its test. -/
theorem periodNodeOk_node7173 : periodNodeOk periodBounds224 7173 = true := by
  cega

/-- The node `a = 7174` passes its test. -/
theorem periodNodeOk_node7174 : periodNodeOk periodBounds224 7174 = true := by
  cega

/-- The node `a = 7175` passes its test. -/
theorem periodNodeOk_node7175 : periodNodeOk periodBounds224 7175 = true := by
  cega

/-- The node `a = 7176` passes its test. -/
theorem periodNodeOk_node7176 : periodNodeOk periodBounds224 7176 = true := by
  cega

/-- The node `a = 7177` passes its test. -/
theorem periodNodeOk_node7177 : periodNodeOk periodBounds224 7177 = true := by
  cega

/-- The node `a = 7178` passes its test. -/
theorem periodNodeOk_node7178 : periodNodeOk periodBounds224 7178 = true := by
  cega

/-- The node `a = 7179` passes its test. -/
theorem periodNodeOk_node7179 : periodNodeOk periodBounds224 7179 = true := by
  cega

/-- The node `a = 7180` passes its test. -/
theorem periodNodeOk_node7180 : periodNodeOk periodBounds224 7180 = true := by
  cega

/-- The node `a = 7181` passes its test. -/
theorem periodNodeOk_node7181 : periodNodeOk periodBounds224 7181 = true := by
  cega

/-- The node `a = 7182` passes its test. -/
theorem periodNodeOk_node7182 : periodNodeOk periodBounds224 7182 = true := by
  cega

/-- The node `a = 7183` passes its test. -/
theorem periodNodeOk_node7183 : periodNodeOk periodBounds224 7183 = true := by
  cega

/-- The node `a = 7184` passes its test. -/
theorem periodNodeOk_node7184 : periodNodeOk periodBounds224 7184 = true := by
  cega

/-- The node `a = 7185` passes its test. -/
theorem periodNodeOk_node7185 : periodNodeOk periodBounds224 7185 = true := by
  cega

/-- The node `a = 7186` passes its test. -/
theorem periodNodeOk_node7186 : periodNodeOk periodBounds224 7186 = true := by
  cega

/-- The node `a = 7187` passes its test. -/
theorem periodNodeOk_node7187 : periodNodeOk periodBounds224 7187 = true := by
  cega

/-- The node `a = 7188` passes its test. -/
theorem periodNodeOk_node7188 : periodNodeOk periodBounds224 7188 = true := by
  cega

/-- The node `a = 7189` passes its test. -/
theorem periodNodeOk_node7189 : periodNodeOk periodBounds224 7189 = true := by
  cega

/-- The node `a = 7190` passes its test. -/
theorem periodNodeOk_node7190 : periodNodeOk periodBounds224 7190 = true := by
  cega

/-- The node `a = 7191` passes its test. -/
theorem periodNodeOk_node7191 : periodNodeOk periodBounds224 7191 = true := by
  cega

/-- The node `a = 7192` passes its test. -/
theorem periodNodeOk_node7192 : periodNodeOk periodBounds224 7192 = true := by
  cega

/-- The node `a = 7193` passes its test. -/
theorem periodNodeOk_node7193 : periodNodeOk periodBounds224 7193 = true := by
  cega

/-- The node `a = 7194` passes its test. -/
theorem periodNodeOk_node7194 : periodNodeOk periodBounds224 7194 = true := by
  cega

/-- The node `a = 7195` passes its test. -/
theorem periodNodeOk_node7195 : periodNodeOk periodBounds224 7195 = true := by
  cega

/-- The node `a = 7196` passes its test. -/
theorem periodNodeOk_node7196 : periodNodeOk periodBounds224 7196 = true := by
  cega

/-- The node `a = 7197` passes its test. -/
theorem periodNodeOk_node7197 : periodNodeOk periodBounds224 7197 = true := by
  cega

/-- The node `a = 7198` passes its test. -/
theorem periodNodeOk_node7198 : periodNodeOk periodBounds224 7198 = true := by
  cega

/-- The node `a = 7199` passes its test. -/
theorem periodNodeOk_node7199 : periodNodeOk periodBounds224 7199 = true := by
  cega

/-- The nodes `7168 ≤ a ≤ 7199` pass their tests. -/
theorem periodNodeOk_block224 (a : ℕ) (h₁ : 7168 ≤ a) (h₂ : a < 7200) :
    periodNodeOk periodBounds224 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7168, periodNodeOk_node7169, periodNodeOk_node7170, periodNodeOk_node7171,
    periodNodeOk_node7172, periodNodeOk_node7173, periodNodeOk_node7174, periodNodeOk_node7175,
    periodNodeOk_node7176, periodNodeOk_node7177, periodNodeOk_node7178, periodNodeOk_node7179,
    periodNodeOk_node7180, periodNodeOk_node7181, periodNodeOk_node7182, periodNodeOk_node7183,
    periodNodeOk_node7184, periodNodeOk_node7185, periodNodeOk_node7186, periodNodeOk_node7187,
    periodNodeOk_node7188, periodNodeOk_node7189, periodNodeOk_node7190, periodNodeOk_node7191,
    periodNodeOk_node7192, periodNodeOk_node7193, periodNodeOk_node7194, periodNodeOk_node7195,
    periodNodeOk_node7196, periodNodeOk_node7197, periodNodeOk_node7198, periodNodeOk_node7199]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
