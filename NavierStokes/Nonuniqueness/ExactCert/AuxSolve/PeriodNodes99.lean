/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes87
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3168 to 3199 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3168 ≤ a ≤ 3199`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `87` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds99`: the stored words of the 32 nodes.
* `periodNodeOk_node3168` to `periodNodeOk_node3199`: one node each.
* `periodNodeOk_block99`: the 32 nodes together.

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

/-- The stored words of the nodes `3168` to `3199`: four words of 64 bits a node, a node a line. -/
def periodBounds99 : List ℕ := [
  0x0030a764bdaad9cb, 0x0030a764bdb76d63, 0x0014b5a0b581d0a6, 0x00005f150e670c84,
  0x002f84c12e3e93ed, 0x002f84c12e4b2785, 0x0014016ff7ab9f5f, 0x00005aee7e1170e5,
  0x002e69fcb7d5991b, 0x002e69fcb7e22cb3, 0x00135053921f15cc, 0x000056f0c1415aff,
  0x002d570ed8b03df7, 0x002d570ed8bcd18f, 0x0012a27bb7bbb286, 0x0000531adf6dcebf,
  0x002c4bec65196efb, 0x002c4bec65260293, 0x0011f81319875d59, 0x00004f6be03015c4,
  0x002b488765a6d052, 0x002b488765b363ea, 0x0011513f15f46574, 0x00004be2cb32b506,
  0x002a4ccef0b7c195, 0x002a4ccef0c4552d, 0x0010ae1fece2c153, 0x0000487ea82bc83a,
  0x002958af0ca0cd35, 0x002958af0cad60cd, 0x00100ed0f77dfba8, 0x0000453e7ee23ee1,
  0x00286c10a6936e5c, 0x00286c10a6a001f4, 0x000f7368e3294914, 0x00004221573d7746,
  0x002786d9a62bda83, 0x002786d9a6386e1b, 0x000edbf9eeba9789, 0x00003f26395ea0d9,
  0x0026a8ed1fb1f5c7, 0x0026a8ed1fbe895f, 0x000e48922953ff69, 0x00003c4c2dc32a6a,
  0x0025d22ba0ebdb05, 0x0025d22ba0f86e9d, 0x000db93bb23912fd, 0x000039923d6f5181,
  0x002502738f3f9765, 0x002502738f4c2afd, 0x000d2dfcf90b6ab4, 0x000036f7721fb815,
  0x002439a18ae04438, 0x002439a18aecd7d0, 0x000ca6d8fde7c5d7, 0x0000347ad680c066,
  0x00237790ca70afcf, 0x00237790ca7d4367, 0x000c23cf90eb4eb5, 0x0000321b766a5c75,
  0x0022bc1b64dc145c, 0x0022bc1b64e8a7f4, 0x000ba4dd90b716f3, 0x00002fd85f1f041b,
  0x0022071a838c47c3, 0x0022071a8398db5b, 0x000b29fd27968a39, 0x00002db09f8ca23d,
  0x002158667c95eba3, 0x002158667ca27f3b, 0x000ab32606fc206c, 0x00002ba3488e7959,
  0x0020afd6d9b27207, 0x0020afd6d9bf059f, 0x000a404da1158bdd, 0x000029af6d2f38e5,
  0x00200d4254c3d5bd, 0x00200d4254d06955, 0x0009d16760458600, 0x000027d422eab557,
  0x001f707ed455beae, 0x001f707ed4625246, 0x00096664dc5cc73e, 0x0000261081eee22d,
  0x001ed96171d3a710, 0x001ed96171e03aa8, 0x0008ff360d757264, 0x00002463a55bc96c,
  0x001e47be90484391, 0x001e47be9054d729, 0x00089bc97c5c3ff9, 0x000022ccab824430,
  0x001dbb6a06355817, 0x001dbb6a0641ebaf, 0x00083c0c70793b72, 0x0000214ab6212e54,
  0x001d34375871f830, 0x001d3437587e8bc8, 0x0007dfeb1b2f347f, 0x00001fdceaa0ba05,
  0x001cb1fa0005798f, 0x001cb1fa00120d27, 0x00078750c0ad859b, 0x00001e82724b6fee,
  0x001c3485b2759140, 0x001c3485b28224d8, 0x00073227de33e4a6, 0x00001d3a7a8455d5,
  0x001bbbaea36a252d, 0x001bbbaea376b8c5, 0x0006e05a4dcbecfe, 0x00001c0434f9afb3,
  0x001b4749b7ebff4f, 0x001b4749b7f892e7, 0x000691d167802e3c, 0x00001aded7d3d9af,
  0x001ad72ca680e47b, 0x001ad72ca68d7813, 0x00064676201ccabd, 0x000019c99ddfd3c0,
  0x001a6b2e0350523f, 0x001a6b2e035ce5d7, 0x0005fe312589eccb, 0x000018c3c6b53e5d,
  0x001a03253b70b76a, 0x001a03253b7d4b02, 0x0005b8eaf8d44a9b, 0x000017cc96d7b32e]

/-- The node `a = 3168` passes its test. -/
theorem periodNodeOk_node3168 : periodNodeOk periodBounds99 3168 = true := by
  cega

/-- The node `a = 3169` passes its test. -/
theorem periodNodeOk_node3169 : periodNodeOk periodBounds99 3169 = true := by
  cega

/-- The node `a = 3170` passes its test. -/
theorem periodNodeOk_node3170 : periodNodeOk periodBounds99 3170 = true := by
  cega

/-- The node `a = 3171` passes its test. -/
theorem periodNodeOk_node3171 : periodNodeOk periodBounds99 3171 = true := by
  cega

/-- The node `a = 3172` passes its test. -/
theorem periodNodeOk_node3172 : periodNodeOk periodBounds99 3172 = true := by
  cega

/-- The node `a = 3173` passes its test. -/
theorem periodNodeOk_node3173 : periodNodeOk periodBounds99 3173 = true := by
  cega

/-- The node `a = 3174` passes its test. -/
theorem periodNodeOk_node3174 : periodNodeOk periodBounds99 3174 = true := by
  cega

/-- The node `a = 3175` passes its test. -/
theorem periodNodeOk_node3175 : periodNodeOk periodBounds99 3175 = true := by
  cega

/-- The node `a = 3176` passes its test. -/
theorem periodNodeOk_node3176 : periodNodeOk periodBounds99 3176 = true := by
  cega

/-- The node `a = 3177` passes its test. -/
theorem periodNodeOk_node3177 : periodNodeOk periodBounds99 3177 = true := by
  cega

/-- The node `a = 3178` passes its test. -/
theorem periodNodeOk_node3178 : periodNodeOk periodBounds99 3178 = true := by
  cega

/-- The node `a = 3179` passes its test. -/
theorem periodNodeOk_node3179 : periodNodeOk periodBounds99 3179 = true := by
  cega

/-- The node `a = 3180` passes its test. -/
theorem periodNodeOk_node3180 : periodNodeOk periodBounds99 3180 = true := by
  cega

/-- The node `a = 3181` passes its test. -/
theorem periodNodeOk_node3181 : periodNodeOk periodBounds99 3181 = true := by
  cega

/-- The node `a = 3182` passes its test. -/
theorem periodNodeOk_node3182 : periodNodeOk periodBounds99 3182 = true := by
  cega

/-- The node `a = 3183` passes its test. -/
theorem periodNodeOk_node3183 : periodNodeOk periodBounds99 3183 = true := by
  cega

/-- The node `a = 3184` passes its test. -/
theorem periodNodeOk_node3184 : periodNodeOk periodBounds99 3184 = true := by
  cega

/-- The node `a = 3185` passes its test. -/
theorem periodNodeOk_node3185 : periodNodeOk periodBounds99 3185 = true := by
  cega

/-- The node `a = 3186` passes its test. -/
theorem periodNodeOk_node3186 : periodNodeOk periodBounds99 3186 = true := by
  cega

/-- The node `a = 3187` passes its test. -/
theorem periodNodeOk_node3187 : periodNodeOk periodBounds99 3187 = true := by
  cega

/-- The node `a = 3188` passes its test. -/
theorem periodNodeOk_node3188 : periodNodeOk periodBounds99 3188 = true := by
  cega

/-- The node `a = 3189` passes its test. -/
theorem periodNodeOk_node3189 : periodNodeOk periodBounds99 3189 = true := by
  cega

/-- The node `a = 3190` passes its test. -/
theorem periodNodeOk_node3190 : periodNodeOk periodBounds99 3190 = true := by
  cega

/-- The node `a = 3191` passes its test. -/
theorem periodNodeOk_node3191 : periodNodeOk periodBounds99 3191 = true := by
  cega

/-- The node `a = 3192` passes its test. -/
theorem periodNodeOk_node3192 : periodNodeOk periodBounds99 3192 = true := by
  cega

/-- The node `a = 3193` passes its test. -/
theorem periodNodeOk_node3193 : periodNodeOk periodBounds99 3193 = true := by
  cega

/-- The node `a = 3194` passes its test. -/
theorem periodNodeOk_node3194 : periodNodeOk periodBounds99 3194 = true := by
  cega

/-- The node `a = 3195` passes its test. -/
theorem periodNodeOk_node3195 : periodNodeOk periodBounds99 3195 = true := by
  cega

/-- The node `a = 3196` passes its test. -/
theorem periodNodeOk_node3196 : periodNodeOk periodBounds99 3196 = true := by
  cega

/-- The node `a = 3197` passes its test. -/
theorem periodNodeOk_node3197 : periodNodeOk periodBounds99 3197 = true := by
  cega

/-- The node `a = 3198` passes its test. -/
theorem periodNodeOk_node3198 : periodNodeOk periodBounds99 3198 = true := by
  cega

/-- The node `a = 3199` passes its test. -/
theorem periodNodeOk_node3199 : periodNodeOk periodBounds99 3199 = true := by
  cega

/-- The nodes `3168 ≤ a ≤ 3199` pass their tests. -/
theorem periodNodeOk_block99 (a : ℕ) (h₁ : 3168 ≤ a) (h₂ : a < 3200) :
    periodNodeOk periodBounds99 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3168, periodNodeOk_node3169, periodNodeOk_node3170, periodNodeOk_node3171,
    periodNodeOk_node3172, periodNodeOk_node3173, periodNodeOk_node3174, periodNodeOk_node3175,
    periodNodeOk_node3176, periodNodeOk_node3177, periodNodeOk_node3178, periodNodeOk_node3179,
    periodNodeOk_node3180, periodNodeOk_node3181, periodNodeOk_node3182, periodNodeOk_node3183,
    periodNodeOk_node3184, periodNodeOk_node3185, periodNodeOk_node3186, periodNodeOk_node3187,
    periodNodeOk_node3188, periodNodeOk_node3189, periodNodeOk_node3190, periodNodeOk_node3191,
    periodNodeOk_node3192, periodNodeOk_node3193, periodNodeOk_node3194, periodNodeOk_node3195,
    periodNodeOk_node3196, periodNodeOk_node3197, periodNodeOk_node3198, periodNodeOk_node3199]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
