/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes84
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3072 to 3103 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3072 ≤ a ≤ 3103`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `84` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds96`: the stored words of the 32 nodes.
* `periodNodeOk_node3072` to `periodNodeOk_node3103`: one node each.
* `periodNodeOk_block96`: the 32 nodes together.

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

/-- The stored words of the nodes `3072` to `3103`: four words of 64 bits a node, a node a line. -/
def periodBounds96 : List ℕ := [
  0x00961bc4a1efad2e, 0x00961bc4a1fc40c6, 0x002f70dbd4c83bac, 0x00043ef45c12d408,
  0x009a843a32dc0da5, 0x009a843a32e8a13e, 0x0030c6777432c639, 0x00044c8f02c9ba45,
  0x009ecf838c5cd274, 0x009ecf838c69660c, 0x00320902af3dc75a, 0x000458e92191eb75,
  0x00a2f8ea4b212e7a, 0x00a2f8ea4b2dc212, 0x0033350abe443d4a, 0x000463ed621b9c71,
  0x00a6fbc848286c13, 0x00a6fbc84834ffab, 0x0034478e4362a08c, 0x00046d8a0e290796,
  0x00aad39512f8ae24, 0x00aad395130541bc, 0x00353e05d31fe825, 0x000475b106c576d6,
  0x00ae7bf362f5bb71, 0x00ae7bf363024f09, 0x00361669a51f6e91, 0x00047c57add3d642,
  0x00b1f0be2c0d06e3, 0x00b1f0be2c199a7b, 0x0036cf3487d8001d, 0x00048176c4ac818b,
  0x00b52e150d2c286c, 0x00b52e150d38bc05, 0x003767643d9bb619, 0x0004850a423b327c,
  0x00b83067db7a18e2, 0x00b83067db86ac7a, 0x0037de777291ef31, 0x0004871122c0c7f3,
  0x00baf4811a15d0d5, 0x00baf4811a22646d, 0x0038346982bd1c4d, 0x0004878d330ea0ae,
  0x00bd778f397e22a2, 0x00bd778f398ab63a, 0x003869ac4cdec4b8, 0x00048682d8c69d9f,
  0x00bfb72c82a368b1, 0x00bfb72c82affc49, 0x00387f2053229e53, 0x000483f8d8e64ef6,
  0x00c1b165979b74f8, 0x00c1b16597a80890, 0x0038760b6d0ac0dd, 0x00047ff81da6f221,
  0x00c364be775e5b2f, 0x00c364be776aeec7, 0x0038500e4f3fe0e0, 0x00047a8b7c87644c,
  0x00c4d035f3ca41e5, 0x00c4d035f3d6d57d, 0x00380f192dc5f027, 0x000473bf7d28f131,
  0x00c5f3478abc7d70, 0x00c5f3478ac91108, 0x0037b55fbbc549b0, 0x00046ba22183621b,
  0x00c6cdeb95b58cc2, 0x00c6cdeb95c2205a, 0x0037454cc9b8f65b, 0x00046242afd70478,
  0x00c76095c85cc694, 0x00c76095c8695a2c, 0x0036c175bf83723d, 0x000457b17eab8e69,
  0x00c7ac31fdee8a07, 0x00c7ac31fdfb1d9f, 0x00362c8e2bcd8304, 0x00044bffc317d2e6,
  0x00c7b21f601ed9b9, 0x00c7b21f602b6d51, 0x0035895b9d4854a0, 0x00043f3f617f34e0,
  0x00c77429fe825166, 0x00c77429fe8ee4fe, 0x0034daa9f517f866, 0x00043182c0e5efe3,
  0x00c6f482facee2d8, 0x00c6f482fadb7671, 0x003423405bf046a5, 0x000422dca0f3f52b,
  0x00c635b77a9d4a4f, 0x00c635b77aa9dde7, 0x003365d6fd6e0a73, 0x0004135ff2b6b98d,
  0x00c53aa6992cbbeb, 0x00c53aa699394f83, 0x0032a50da7121011, 0x0004031fb42c7225,
  0x00c4067699c7dec0, 0x00c4067699d47258, 0x0031e363621a17d3, 0x0003f22ece9e7de3,
  0x00c29c899d2c4e26, 0x00c29c899d38e1be, 0x0031232f196193bc, 0x0003e09ff7ccc3c5,
  0x00c1007219d52603, 0x00c1007219e1b99b, 0x00306699569379d9, 0x0003ce8595e8538a,
  0x00bf35e75110da90, 0x00bf35e7511d6e28, 0x002faf971c5e578b, 0x0003bbf1a65858fa,
  0x00bd40b9f2acf015, 0x00bd40b9f2b983ad, 0x002effe5de1ffbe7, 0x0003a8f5a7413f06,
  0x00bb24c9184f4098, 0x00bb24c9185bd430, 0x002e590890af0632, 0x000395a283c2982f,
  0x00b8e5f7b9c2cfaa, 0x00b8e5f7b9cf6342, 0x002dbc45cb93a97e, 0x0003820882dcfa2c]

/-- The node `a = 3072` passes its test. -/
theorem periodNodeOk_node3072 : periodNodeOk periodBounds96 3072 = true := by
  cega

/-- The node `a = 3073` passes its test. -/
theorem periodNodeOk_node3073 : periodNodeOk periodBounds96 3073 = true := by
  cega

/-- The node `a = 3074` passes its test. -/
theorem periodNodeOk_node3074 : periodNodeOk periodBounds96 3074 = true := by
  cega

/-- The node `a = 3075` passes its test. -/
theorem periodNodeOk_node3075 : periodNodeOk periodBounds96 3075 = true := by
  cega

/-- The node `a = 3076` passes its test. -/
theorem periodNodeOk_node3076 : periodNodeOk periodBounds96 3076 = true := by
  cega

/-- The node `a = 3077` passes its test. -/
theorem periodNodeOk_node3077 : periodNodeOk periodBounds96 3077 = true := by
  cega

/-- The node `a = 3078` passes its test. -/
theorem periodNodeOk_node3078 : periodNodeOk periodBounds96 3078 = true := by
  cega

/-- The node `a = 3079` passes its test. -/
theorem periodNodeOk_node3079 : periodNodeOk periodBounds96 3079 = true := by
  cega

/-- The node `a = 3080` passes its test. -/
theorem periodNodeOk_node3080 : periodNodeOk periodBounds96 3080 = true := by
  cega

/-- The node `a = 3081` passes its test. -/
theorem periodNodeOk_node3081 : periodNodeOk periodBounds96 3081 = true := by
  cega

/-- The node `a = 3082` passes its test. -/
theorem periodNodeOk_node3082 : periodNodeOk periodBounds96 3082 = true := by
  cega

/-- The node `a = 3083` passes its test. -/
theorem periodNodeOk_node3083 : periodNodeOk periodBounds96 3083 = true := by
  cega

/-- The node `a = 3084` passes its test. -/
theorem periodNodeOk_node3084 : periodNodeOk periodBounds96 3084 = true := by
  cega

/-- The node `a = 3085` passes its test. -/
theorem periodNodeOk_node3085 : periodNodeOk periodBounds96 3085 = true := by
  cega

/-- The node `a = 3086` passes its test. -/
theorem periodNodeOk_node3086 : periodNodeOk periodBounds96 3086 = true := by
  cega

/-- The node `a = 3087` passes its test. -/
theorem periodNodeOk_node3087 : periodNodeOk periodBounds96 3087 = true := by
  cega

/-- The node `a = 3088` passes its test. -/
theorem periodNodeOk_node3088 : periodNodeOk periodBounds96 3088 = true := by
  cega

/-- The node `a = 3089` passes its test. -/
theorem periodNodeOk_node3089 : periodNodeOk periodBounds96 3089 = true := by
  cega

/-- The node `a = 3090` passes its test. -/
theorem periodNodeOk_node3090 : periodNodeOk periodBounds96 3090 = true := by
  cega

/-- The node `a = 3091` passes its test. -/
theorem periodNodeOk_node3091 : periodNodeOk periodBounds96 3091 = true := by
  cega

/-- The node `a = 3092` passes its test. -/
theorem periodNodeOk_node3092 : periodNodeOk periodBounds96 3092 = true := by
  cega

/-- The node `a = 3093` passes its test. -/
theorem periodNodeOk_node3093 : periodNodeOk periodBounds96 3093 = true := by
  cega

/-- The node `a = 3094` passes its test. -/
theorem periodNodeOk_node3094 : periodNodeOk periodBounds96 3094 = true := by
  cega

/-- The node `a = 3095` passes its test. -/
theorem periodNodeOk_node3095 : periodNodeOk periodBounds96 3095 = true := by
  cega

/-- The node `a = 3096` passes its test. -/
theorem periodNodeOk_node3096 : periodNodeOk periodBounds96 3096 = true := by
  cega

/-- The node `a = 3097` passes its test. -/
theorem periodNodeOk_node3097 : periodNodeOk periodBounds96 3097 = true := by
  cega

/-- The node `a = 3098` passes its test. -/
theorem periodNodeOk_node3098 : periodNodeOk periodBounds96 3098 = true := by
  cega

/-- The node `a = 3099` passes its test. -/
theorem periodNodeOk_node3099 : periodNodeOk periodBounds96 3099 = true := by
  cega

/-- The node `a = 3100` passes its test. -/
theorem periodNodeOk_node3100 : periodNodeOk periodBounds96 3100 = true := by
  cega

/-- The node `a = 3101` passes its test. -/
theorem periodNodeOk_node3101 : periodNodeOk periodBounds96 3101 = true := by
  cega

/-- The node `a = 3102` passes its test. -/
theorem periodNodeOk_node3102 : periodNodeOk periodBounds96 3102 = true := by
  cega

/-- The node `a = 3103` passes its test. -/
theorem periodNodeOk_node3103 : periodNodeOk periodBounds96 3103 = true := by
  cega

/-- The nodes `3072 ≤ a ≤ 3103` pass their tests. -/
theorem periodNodeOk_block96 (a : ℕ) (h₁ : 3072 ≤ a) (h₂ : a < 3104) :
    periodNodeOk periodBounds96 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3072, periodNodeOk_node3073, periodNodeOk_node3074, periodNodeOk_node3075,
    periodNodeOk_node3076, periodNodeOk_node3077, periodNodeOk_node3078, periodNodeOk_node3079,
    periodNodeOk_node3080, periodNodeOk_node3081, periodNodeOk_node3082, periodNodeOk_node3083,
    periodNodeOk_node3084, periodNodeOk_node3085, periodNodeOk_node3086, periodNodeOk_node3087,
    periodNodeOk_node3088, periodNodeOk_node3089, periodNodeOk_node3090, periodNodeOk_node3091,
    periodNodeOk_node3092, periodNodeOk_node3093, periodNodeOk_node3094, periodNodeOk_node3095,
    periodNodeOk_node3096, periodNodeOk_node3097, periodNodeOk_node3098, periodNodeOk_node3099,
    periodNodeOk_node3100, periodNodeOk_node3101, periodNodeOk_node3102, periodNodeOk_node3103]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
