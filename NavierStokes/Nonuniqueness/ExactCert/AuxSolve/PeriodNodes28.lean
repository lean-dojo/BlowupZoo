/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes16
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 896 to 927 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `896 ≤ a ≤ 927`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `16` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds28`: the stored words of the 32 nodes.
* `periodNodeOk_node896` to `periodNodeOk_node927`: one node each.
* `periodNodeOk_block28`: the 32 nodes together.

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

/-- The stored words of the nodes `896` to `927`: four words of 64 bits a node, a node a line. -/
def periodBounds28 : List ℕ := [
  0x00003a5d98a95c74, 0x00003a5d98b5f00c, 0x002a1be5cad00152, 0x0002394a05468fa1,
  0x000035a228ed3755, 0x000035a228f9caed, 0x002a1125e62675e0, 0x00024ad8b3766772,
  0x00003165a4ca11e6, 0x00003165a4d6a57e, 0x002a0985657d32cb, 0x00025cbc978cb096,
  0x00002da206a88b27, 0x00002da206b51ebf, 0x002a063a7988f2cd, 0x00026ef27db0d35a,
  0x00002a5140b7d529, 0x00002a5140c468c1, 0x002a087877697dfa, 0x00028176951da340,
  0x0000276d4458da0f, 0x0000276d44656da7, 0x002a116b8b44a762, 0x000294446663ef98,
  0x000024f00c593d3b, 0x000024f00c65d0d3, 0x002a22342f23d280, 0x0002a756ca1fc78e,
  0x000022d3a803687e, 0x000022d3a80ffc16, 0x002a3be272639ac6, 0x0002baa7e0432c9b,
  0x0000211244e546f3, 0x0000211244f1da8b, 0x002a5f711ff891ec, 0x0002ce31081a4353,
  0x00001fa63581dfd9, 0x00001fa6358e7371, 0x002a8dc0d3b13938, 0x0002e1ead92e0fbd,
  0x00001e89f3cab24c, 0x00001e89f3d745e4, 0x002ac79310698e13, 0x0002f5cd1d2b76c2,
  0x00001db81f1503a5, 0x00001db81f21973d, 0x002b0d856acc8f2f, 0x000309cecaf4a4ea,
  0x00001d2b761c0820, 0x00001d2b76289bb8, 0x002b600cddb85646, 0x00031de603032491,
  0x00001cdece58fc7d, 0x00001cdece659015, 0x002bbf715e960333, 0x000332080d40df2b,
  0x00001ccd0a665f6a, 0x00001ccd0a72f302, 0x002c2bc9c8ebcdba, 0x00034629587dfb46,
  0x00001cf11127b5c0, 0x00001cf111344958, 0x002ca4f839113afa, 0x00035a3d7ba8f791,
  0x00001d45c70900bf, 0x00001d45c7159457, 0x002d2aa6ee2ff035, 0x00036e3738ed7a61,
  0x00001dc609f712c2, 0x00001dc60a03a65a, 0x002dbc45cb93a97e, 0x0003820882dcfa2c,
  0x00001e6cafef005c, 0x00001e6caffb93f4, 0x002e590890af0632, 0x000395a283c2982f,
  0x00001f3487713a02, 0x00001f34877dcd9a, 0x002effe5de1ffbe7, 0x0003a8f5a7413f06,
  0x0000201858f2deac, 0x0000201858ff7244, 0x002faf971c5e578b, 0x0003bbf1a65858fa,
  0x00002112e89c7a84, 0x00002112e8a90e1c, 0x00306699569379d9, 0x0003ce8595e8538a,
  0x0000221ef81e1e8b, 0x0000221ef82ab223, 0x0031232f196193bc, 0x0003e09ff7ccc3c5,
  0x0000233748e2add5, 0x0000233748ef416d, 0x0031e363621a17d3, 0x0003f22ece9e7de3,
  0x000024569f3ef647, 0x000024569f4b89df, 0x0032a50da7121011, 0x0004031fb42c7225,
  0x00002577c73dc338, 0x00002577c74a56d0, 0x003365d6fd6e0a73, 0x0004135ff2b6b98d,
  0x000026959b646b97, 0x000026959b70ff2f, 0x003423405bf046a5, 0x000422dca0f3f52b,
  0x000027ab0d5bb83e, 0x000027ab0d684bd6, 0x0034daa9f517f866, 0x00043182c0e5efe3,
  0x000028b32ffbe013, 0x000028b3300873ab, 0x0035895b9d4854a0, 0x00043f3f617f34e0,
  0x000029a941f6c694, 0x000029a942035a2c, 0x00362c8e2bcd8304, 0x00044bffc317d2e6,
  0x00002a88b856cc5c, 0x00002a88b8635ff4, 0x0036c175bf83723d, 0x000457b17eab8e69,
  0x00002b4d4841001f, 0x00002b4d484d93b7, 0x0037454cc9b8f65b, 0x00046242afd70478]

/-- The node `a = 896` passes its test. -/
theorem periodNodeOk_node896 : periodNodeOk periodBounds28 896 = true := by
  cega

/-- The node `a = 897` passes its test. -/
theorem periodNodeOk_node897 : periodNodeOk periodBounds28 897 = true := by
  cega

/-- The node `a = 898` passes its test. -/
theorem periodNodeOk_node898 : periodNodeOk periodBounds28 898 = true := by
  cega

/-- The node `a = 899` passes its test. -/
theorem periodNodeOk_node899 : periodNodeOk periodBounds28 899 = true := by
  cega

/-- The node `a = 900` passes its test. -/
theorem periodNodeOk_node900 : periodNodeOk periodBounds28 900 = true := by
  cega

/-- The node `a = 901` passes its test. -/
theorem periodNodeOk_node901 : periodNodeOk periodBounds28 901 = true := by
  cega

/-- The node `a = 902` passes its test. -/
theorem periodNodeOk_node902 : periodNodeOk periodBounds28 902 = true := by
  cega

/-- The node `a = 903` passes its test. -/
theorem periodNodeOk_node903 : periodNodeOk periodBounds28 903 = true := by
  cega

/-- The node `a = 904` passes its test. -/
theorem periodNodeOk_node904 : periodNodeOk periodBounds28 904 = true := by
  cega

/-- The node `a = 905` passes its test. -/
theorem periodNodeOk_node905 : periodNodeOk periodBounds28 905 = true := by
  cega

/-- The node `a = 906` passes its test. -/
theorem periodNodeOk_node906 : periodNodeOk periodBounds28 906 = true := by
  cega

/-- The node `a = 907` passes its test. -/
theorem periodNodeOk_node907 : periodNodeOk periodBounds28 907 = true := by
  cega

/-- The node `a = 908` passes its test. -/
theorem periodNodeOk_node908 : periodNodeOk periodBounds28 908 = true := by
  cega

/-- The node `a = 909` passes its test. -/
theorem periodNodeOk_node909 : periodNodeOk periodBounds28 909 = true := by
  cega

/-- The node `a = 910` passes its test. -/
theorem periodNodeOk_node910 : periodNodeOk periodBounds28 910 = true := by
  cega

/-- The node `a = 911` passes its test. -/
theorem periodNodeOk_node911 : periodNodeOk periodBounds28 911 = true := by
  cega

/-- The node `a = 912` passes its test. -/
theorem periodNodeOk_node912 : periodNodeOk periodBounds28 912 = true := by
  cega

/-- The node `a = 913` passes its test. -/
theorem periodNodeOk_node913 : periodNodeOk periodBounds28 913 = true := by
  cega

/-- The node `a = 914` passes its test. -/
theorem periodNodeOk_node914 : periodNodeOk periodBounds28 914 = true := by
  cega

/-- The node `a = 915` passes its test. -/
theorem periodNodeOk_node915 : periodNodeOk periodBounds28 915 = true := by
  cega

/-- The node `a = 916` passes its test. -/
theorem periodNodeOk_node916 : periodNodeOk periodBounds28 916 = true := by
  cega

/-- The node `a = 917` passes its test. -/
theorem periodNodeOk_node917 : periodNodeOk periodBounds28 917 = true := by
  cega

/-- The node `a = 918` passes its test. -/
theorem periodNodeOk_node918 : periodNodeOk periodBounds28 918 = true := by
  cega

/-- The node `a = 919` passes its test. -/
theorem periodNodeOk_node919 : periodNodeOk periodBounds28 919 = true := by
  cega

/-- The node `a = 920` passes its test. -/
theorem periodNodeOk_node920 : periodNodeOk periodBounds28 920 = true := by
  cega

/-- The node `a = 921` passes its test. -/
theorem periodNodeOk_node921 : periodNodeOk periodBounds28 921 = true := by
  cega

/-- The node `a = 922` passes its test. -/
theorem periodNodeOk_node922 : periodNodeOk periodBounds28 922 = true := by
  cega

/-- The node `a = 923` passes its test. -/
theorem periodNodeOk_node923 : periodNodeOk periodBounds28 923 = true := by
  cega

/-- The node `a = 924` passes its test. -/
theorem periodNodeOk_node924 : periodNodeOk periodBounds28 924 = true := by
  cega

/-- The node `a = 925` passes its test. -/
theorem periodNodeOk_node925 : periodNodeOk periodBounds28 925 = true := by
  cega

/-- The node `a = 926` passes its test. -/
theorem periodNodeOk_node926 : periodNodeOk periodBounds28 926 = true := by
  cega

/-- The node `a = 927` passes its test. -/
theorem periodNodeOk_node927 : periodNodeOk periodBounds28 927 = true := by
  cega

/-- The nodes `896 ≤ a ≤ 927` pass their tests. -/
theorem periodNodeOk_block28 (a : ℕ) (h₁ : 896 ≤ a) (h₂ : a < 928) :
    periodNodeOk periodBounds28 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node896, periodNodeOk_node897, periodNodeOk_node898, periodNodeOk_node899,
    periodNodeOk_node900, periodNodeOk_node901, periodNodeOk_node902, periodNodeOk_node903,
    periodNodeOk_node904, periodNodeOk_node905, periodNodeOk_node906, periodNodeOk_node907,
    periodNodeOk_node908, periodNodeOk_node909, periodNodeOk_node910, periodNodeOk_node911,
    periodNodeOk_node912, periodNodeOk_node913, periodNodeOk_node914, periodNodeOk_node915,
    periodNodeOk_node916, periodNodeOk_node917, periodNodeOk_node918, periodNodeOk_node919,
    periodNodeOk_node920, periodNodeOk_node921, periodNodeOk_node922, periodNodeOk_node923,
    periodNodeOk_node924, periodNodeOk_node925, periodNodeOk_node926, periodNodeOk_node927]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
