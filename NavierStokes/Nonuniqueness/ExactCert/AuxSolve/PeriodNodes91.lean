/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes79
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2912 to 2943 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2912 ≤ a ≤ 2943`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `79` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds91`: the stored words of the 32 nodes.
* `periodNodeOk_node2912` to `periodNodeOk_node2943`: one node each.
* `periodNodeOk_block91`: the 32 nodes together.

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

/-- The stored words of the nodes `2912` to `2943`: four words of 64 bits a node, a node a line. -/
def periodBounds91 : List ℕ := [
  0x0002285d7f136012, 0x0002285d7f1ff3aa, 0x0000033d793fb4ce, 0x00000000067e9133,
  0x00022fcae1185c8a, 0x00022fcae124f022, 0x0000035c3c16d7b6, 0x0000000006d283dc,
  0x00023753fc3236e9, 0x00023753fc3eca81, 0x0000037c482ef407, 0x00000000072b4d2e,
  0x00023ef8b259e8aa, 0x00023ef8b2667c42, 0x0000039dad16bbfd, 0x0000000007893eea,
  0x000246b8f13033ed, 0x000246b8f13cc785, 0x000003c07b3253e8, 0x0000000007ecb061,
  0x00024e94cd2da798, 0x00024e94cd3a3b30, 0x000003e4c3c8e201, 0x000000000855fe41,
  0x0002568c94d803d9, 0x0002568c94e49771, 0x0000040a99130a23, 0x0000000008c58a75,
  0x00025ea0d7a8257d, 0x00025ea0d7b4b915, 0x000004320e4a4b64, 0x00000000093bbc54,
  0x000266d25ef9a845, 0x000266d25f063bdd, 0x0000045b37b93b9f, 0x0000000009b90121,
  0x00026f221a7203c4, 0x00026f221a7e975c, 0x000004862acca89b, 0x000000000a3dccf4,
  0x0002779104187044, 0x00027791042503dc, 0x000004b2fe25b611, 0x000000000aca9bf1,
  0x000280200239e510, 0x00028020024678a8, 0x000004e1c9ad1fed, 0x000000000b5ff3bf,
  0x000288cfcdc06dd5, 0x000288cfcdcd016d, 0x00000512a6a7d654, 0x000000000bfe6505,
  0x000291a0e2ba47c1, 0x000291a0e2c6db59, 0x00000545afcd31d4, 0x000000000ca68cdf,
  0x00029a937e9d39ab, 0x00029a937ea9cd43, 0x0000057b015f0060, 0x000000000d591603,
  0x0002a3a7acd58c7d, 0x0002a3a7ace22015, 0x000005b2b943a768, 0x000000000e16b9aa,
  0x0002acdd5f0ae1d2, 0x0002acdd5f17756a, 0x000005ecf7228da2, 0x000000000ee0401a,
  0x0002b6348be75bfa, 0x0002b6348bf3ef92, 0x00000629dc82f2ec, 0x000000000fb68105,
  0x0002bfad4dac35ce, 0x0002bfad4db8c966, 0x000006698ced5170, 0x00000000109a63ce,
  0x0002c947f9d409c9, 0x0002c947f9e09d61, 0x000006ac2e0f5c0e, 0x00000000118cdffb,
  0x0002d3052c77ab97, 0x0002d3052c843f2f, 0x000006f1e7e2ae5d, 0x00000000128efe04,
  0x0002dce5c4d1c401, 0x0002dce5c4de5799, 0x0000073ae4d64b4a, 0x0000000013a1d89a,
  0x0002e6ead3838168, 0x0002e6ead3901500, 0x0000078751fb18cc, 0x0000000014c69e8b,
  0x0002f1157e678075, 0x0002f1157e74140d, 0x000007d75f339eb2, 0x0000000015fe953b,
  0x0002fb66e019e185, 0x0002fb66e026751d, 0x0000082b3f676926, 0x00000000174b1b7c,
  0x000305dfea5df8da, 0x000305dfea6a8c72, 0x0000088328ba88ad, 0x0000000018adacac,
  0x0003108151f88a8a, 0x0003108152051e22, 0x000008df54c9be08, 0x000000001a27e3c2,
  0x00031b4b888f3796, 0x00031b4b889bcb2e, 0x0000094000ebed65, 0x000000001bbb7e0e,
  0x0003263ec611ef93, 0x0003263ec61e832b, 0x000009a56e7979b0, 0x000000001d6a5d80,
  0x0003315b1fca07eb, 0x0003315b1fd69b83, 0x00000a0fe31a2706, 0x000000001f368a56,
  0x00033ca0a821c6eb, 0x00033ca0a82e5a83, 0x00000a7fa91a1e19, 0x0000000021223431,
  0x0003480f903a72a5, 0x0003480f9047063d, 0x00000af50fc6a58c, 0x00000000232fb2aa]

/-- The node `a = 2912` passes its test. -/
theorem periodNodeOk_node2912 : periodNodeOk periodBounds91 2912 = true := by
  cega

/-- The node `a = 2913` passes its test. -/
theorem periodNodeOk_node2913 : periodNodeOk periodBounds91 2913 = true := by
  cega

/-- The node `a = 2914` passes its test. -/
theorem periodNodeOk_node2914 : periodNodeOk periodBounds91 2914 = true := by
  cega

/-- The node `a = 2915` passes its test. -/
theorem periodNodeOk_node2915 : periodNodeOk periodBounds91 2915 = true := by
  cega

/-- The node `a = 2916` passes its test. -/
theorem periodNodeOk_node2916 : periodNodeOk periodBounds91 2916 = true := by
  cega

/-- The node `a = 2917` passes its test. -/
theorem periodNodeOk_node2917 : periodNodeOk periodBounds91 2917 = true := by
  cega

/-- The node `a = 2918` passes its test. -/
theorem periodNodeOk_node2918 : periodNodeOk periodBounds91 2918 = true := by
  cega

/-- The node `a = 2919` passes its test. -/
theorem periodNodeOk_node2919 : periodNodeOk periodBounds91 2919 = true := by
  cega

/-- The node `a = 2920` passes its test. -/
theorem periodNodeOk_node2920 : periodNodeOk periodBounds91 2920 = true := by
  cega

/-- The node `a = 2921` passes its test. -/
theorem periodNodeOk_node2921 : periodNodeOk periodBounds91 2921 = true := by
  cega

/-- The node `a = 2922` passes its test. -/
theorem periodNodeOk_node2922 : periodNodeOk periodBounds91 2922 = true := by
  cega

/-- The node `a = 2923` passes its test. -/
theorem periodNodeOk_node2923 : periodNodeOk periodBounds91 2923 = true := by
  cega

/-- The node `a = 2924` passes its test. -/
theorem periodNodeOk_node2924 : periodNodeOk periodBounds91 2924 = true := by
  cega

/-- The node `a = 2925` passes its test. -/
theorem periodNodeOk_node2925 : periodNodeOk periodBounds91 2925 = true := by
  cega

/-- The node `a = 2926` passes its test. -/
theorem periodNodeOk_node2926 : periodNodeOk periodBounds91 2926 = true := by
  cega

/-- The node `a = 2927` passes its test. -/
theorem periodNodeOk_node2927 : periodNodeOk periodBounds91 2927 = true := by
  cega

/-- The node `a = 2928` passes its test. -/
theorem periodNodeOk_node2928 : periodNodeOk periodBounds91 2928 = true := by
  cega

/-- The node `a = 2929` passes its test. -/
theorem periodNodeOk_node2929 : periodNodeOk periodBounds91 2929 = true := by
  cega

/-- The node `a = 2930` passes its test. -/
theorem periodNodeOk_node2930 : periodNodeOk periodBounds91 2930 = true := by
  cega

/-- The node `a = 2931` passes its test. -/
theorem periodNodeOk_node2931 : periodNodeOk periodBounds91 2931 = true := by
  cega

/-- The node `a = 2932` passes its test. -/
theorem periodNodeOk_node2932 : periodNodeOk periodBounds91 2932 = true := by
  cega

/-- The node `a = 2933` passes its test. -/
theorem periodNodeOk_node2933 : periodNodeOk periodBounds91 2933 = true := by
  cega

/-- The node `a = 2934` passes its test. -/
theorem periodNodeOk_node2934 : periodNodeOk periodBounds91 2934 = true := by
  cega

/-- The node `a = 2935` passes its test. -/
theorem periodNodeOk_node2935 : periodNodeOk periodBounds91 2935 = true := by
  cega

/-- The node `a = 2936` passes its test. -/
theorem periodNodeOk_node2936 : periodNodeOk periodBounds91 2936 = true := by
  cega

/-- The node `a = 2937` passes its test. -/
theorem periodNodeOk_node2937 : periodNodeOk periodBounds91 2937 = true := by
  cega

/-- The node `a = 2938` passes its test. -/
theorem periodNodeOk_node2938 : periodNodeOk periodBounds91 2938 = true := by
  cega

/-- The node `a = 2939` passes its test. -/
theorem periodNodeOk_node2939 : periodNodeOk periodBounds91 2939 = true := by
  cega

/-- The node `a = 2940` passes its test. -/
theorem periodNodeOk_node2940 : periodNodeOk periodBounds91 2940 = true := by
  cega

/-- The node `a = 2941` passes its test. -/
theorem periodNodeOk_node2941 : periodNodeOk periodBounds91 2941 = true := by
  cega

/-- The node `a = 2942` passes its test. -/
theorem periodNodeOk_node2942 : periodNodeOk periodBounds91 2942 = true := by
  cega

/-- The node `a = 2943` passes its test. -/
theorem periodNodeOk_node2943 : periodNodeOk periodBounds91 2943 = true := by
  cega

/-- The nodes `2912 ≤ a ≤ 2943` pass their tests. -/
theorem periodNodeOk_block91 (a : ℕ) (h₁ : 2912 ≤ a) (h₂ : a < 2944) :
    periodNodeOk periodBounds91 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2912, periodNodeOk_node2913, periodNodeOk_node2914, periodNodeOk_node2915,
    periodNodeOk_node2916, periodNodeOk_node2917, periodNodeOk_node2918, periodNodeOk_node2919,
    periodNodeOk_node2920, periodNodeOk_node2921, periodNodeOk_node2922, periodNodeOk_node2923,
    periodNodeOk_node2924, periodNodeOk_node2925, periodNodeOk_node2926, periodNodeOk_node2927,
    periodNodeOk_node2928, periodNodeOk_node2929, periodNodeOk_node2930, periodNodeOk_node2931,
    periodNodeOk_node2932, periodNodeOk_node2933, periodNodeOk_node2934, periodNodeOk_node2935,
    periodNodeOk_node2936, periodNodeOk_node2937, periodNodeOk_node2938, periodNodeOk_node2939,
    periodNodeOk_node2940, periodNodeOk_node2941, periodNodeOk_node2942, periodNodeOk_node2943]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
