/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes80
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2944 to 2975 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2944 ≤ a ≤ 2975`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `80` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds92`: the stored words of the 32 nodes.
* `periodNodeOk_node2944` to `periodNodeOk_node2975`: one node each.
* `periodNodeOk_block92`: the 32 nodes together.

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

/-- The stored words of the nodes `2944` to `2975`: four words of 64 bits a node, a node a line. -/
def periodBounds92 : List ℕ := [
  0x000353a843ead2e5, 0x000353a843f7667d, 0x00000b706bd327c6, 0x000000002561858f,
  0x00035f6b79e6b3ab, 0x00035f6b79f34743, 0x00000bf217c727d4, 0x0000000027ba54e5,
  0x00036b5a345e7ef2, 0x00036b5a346b128b, 0x00000c7a7475e147, 0x000000002a3cf0c4,
  0x00037775b1cf16e8, 0x00037775b1dbaa80, 0x00000d09e9807703, 0x000000002cec50e8,
  0x000383bf513c6cfb, 0x000383bf51490093, 0x00000da0e5e3c90a, 0x000000002fcb93a9,
  0x000390386fe3de5f, 0x000390386ff071f7, 0x00000e3fe09346f8, 0x0000000032ddfbc5,
  0x00039ce247f3d516, 0x00039ce2480068ae, 0x00000ee75922571a, 0x000000003626ec24,
  0x0003a9bdd7adc5ce, 0x0003a9bdd7ba5966, 0x00000f97d87e2d13, 0x0000000039a9e086,
  0x0003b6cbd68da394, 0x0003b6cbd69a372c, 0x00001051f1ba2ad3, 0x000000003d6a61d8,
  0x0003c40cbb08c1fa, 0x0003c40cbb155593, 0x0000111642f12314, 0x00000000416bf4d1,
  0x0003d180cfd58f19, 0x0003d180cfe222b1, 0x000011e5763e0e8d, 0x0000000045b20144,
  0x0003df28543f0145, 0x0003df28544b94dd, 0x000012c042cf02b4, 0x000000004a3fb0af,
  0x0003ed03a08b287d, 0x0003ed03a097bc15, 0x000013a76e1581cb, 0x000000004f17c238,
  0x0003fb1346839ccb, 0x0003fb1346903063, 0x0000149bcd179959, 0x00000000543c525e,
  0x0004095826f5ee01, 0x0004095827028199, 0x0000159e45e5bfa5, 0x0000000059ae944d,
  0x000417d37764915d, 0x000417d3777124f5, 0x000016afd13a0228, 0x000000005f6e7aa3,
  0x00042686b69b6c99, 0x00042686b6a80031, 0x000017d17c45e4a0, 0x00000000657a4d33,
  0x0004357392a99613, 0x0004357392b629ab, 0x000019046ab54e79, 0x000000006bce2964,
  0x0004449bc60a6cf0, 0x0004449bc6170088, 0x00001a49d8ee14de, 0x0000000072636af8,
  0x00045400f3ce1244, 0x00045400f3daa5dc, 0x00001ba31e9513c4, 0x00000000792ffc13,
  0x000463a48ae012bf, 0x000463a48aeca657, 0x00001d11b1636098, 0x0000000080258d42,
  0x00047387b70fea98, 0x00047387b71c7e30, 0x00001e972857f1c7, 0x000000008730b9af,
  0x000483ab638ba681, 0x000483ab63983a19, 0x000020353f5426e8, 0x000000008e382140,
  0x000494104eb491fc, 0x000494104ec12594, 0x000021eddb33fc73, 0x00000000951b8b15,
  0x0004a4b72b6aa03b, 0x0004a4b72b7733d3, 0x000023c30e757813, 0x000000009bb32f76,
  0x0004b5a0c8f1b7c9, 0x0004b5a0c8fe4b61, 0x000025b71e861a21, 0x00000000a1cf5ae3,
  0x0004c6ce3916a8b5, 0x0004c6ce39233c4d, 0x000027cc89d0fd53, 0x00000000a738b5e1,
  0x0004d840ec929930, 0x0004d840ec9f2cc8, 0x00002a060eacea34, 0x00000000abb1a18a,
  0x0004e9fabfceb597, 0x0004e9fabfdb492f, 0x00002c66b34f25b3, 0x00000000aef94af8,
  0x0004fbfdf5a33a4c, 0x0004fbfdf5afcde4, 0x00002ef1ceee4fa0, 0x00000000b0d15b87,
  0x00050e4d21b9261d, 0x00050e4d21c5b9b5, 0x000031ab144862f8, 0x00000000b10787bc,
  0x000520eb07edd881, 0x000520eb07fa6c19, 0x000034969dc7fa29, 0x00000000af84b8aa]

/-- The node `a = 2944` passes its test. -/
theorem periodNodeOk_node2944 : periodNodeOk periodBounds92 2944 = true := by
  cega

/-- The node `a = 2945` passes its test. -/
theorem periodNodeOk_node2945 : periodNodeOk periodBounds92 2945 = true := by
  cega

/-- The node `a = 2946` passes its test. -/
theorem periodNodeOk_node2946 : periodNodeOk periodBounds92 2946 = true := by
  cega

/-- The node `a = 2947` passes its test. -/
theorem periodNodeOk_node2947 : periodNodeOk periodBounds92 2947 = true := by
  cega

/-- The node `a = 2948` passes its test. -/
theorem periodNodeOk_node2948 : periodNodeOk periodBounds92 2948 = true := by
  cega

/-- The node `a = 2949` passes its test. -/
theorem periodNodeOk_node2949 : periodNodeOk periodBounds92 2949 = true := by
  cega

/-- The node `a = 2950` passes its test. -/
theorem periodNodeOk_node2950 : periodNodeOk periodBounds92 2950 = true := by
  cega

/-- The node `a = 2951` passes its test. -/
theorem periodNodeOk_node2951 : periodNodeOk periodBounds92 2951 = true := by
  cega

/-- The node `a = 2952` passes its test. -/
theorem periodNodeOk_node2952 : periodNodeOk periodBounds92 2952 = true := by
  cega

/-- The node `a = 2953` passes its test. -/
theorem periodNodeOk_node2953 : periodNodeOk periodBounds92 2953 = true := by
  cega

/-- The node `a = 2954` passes its test. -/
theorem periodNodeOk_node2954 : periodNodeOk periodBounds92 2954 = true := by
  cega

/-- The node `a = 2955` passes its test. -/
theorem periodNodeOk_node2955 : periodNodeOk periodBounds92 2955 = true := by
  cega

/-- The node `a = 2956` passes its test. -/
theorem periodNodeOk_node2956 : periodNodeOk periodBounds92 2956 = true := by
  cega

/-- The node `a = 2957` passes its test. -/
theorem periodNodeOk_node2957 : periodNodeOk periodBounds92 2957 = true := by
  cega

/-- The node `a = 2958` passes its test. -/
theorem periodNodeOk_node2958 : periodNodeOk periodBounds92 2958 = true := by
  cega

/-- The node `a = 2959` passes its test. -/
theorem periodNodeOk_node2959 : periodNodeOk periodBounds92 2959 = true := by
  cega

/-- The node `a = 2960` passes its test. -/
theorem periodNodeOk_node2960 : periodNodeOk periodBounds92 2960 = true := by
  cega

/-- The node `a = 2961` passes its test. -/
theorem periodNodeOk_node2961 : periodNodeOk periodBounds92 2961 = true := by
  cega

/-- The node `a = 2962` passes its test. -/
theorem periodNodeOk_node2962 : periodNodeOk periodBounds92 2962 = true := by
  cega

/-- The node `a = 2963` passes its test. -/
theorem periodNodeOk_node2963 : periodNodeOk periodBounds92 2963 = true := by
  cega

/-- The node `a = 2964` passes its test. -/
theorem periodNodeOk_node2964 : periodNodeOk periodBounds92 2964 = true := by
  cega

/-- The node `a = 2965` passes its test. -/
theorem periodNodeOk_node2965 : periodNodeOk periodBounds92 2965 = true := by
  cega

/-- The node `a = 2966` passes its test. -/
theorem periodNodeOk_node2966 : periodNodeOk periodBounds92 2966 = true := by
  cega

/-- The node `a = 2967` passes its test. -/
theorem periodNodeOk_node2967 : periodNodeOk periodBounds92 2967 = true := by
  cega

/-- The node `a = 2968` passes its test. -/
theorem periodNodeOk_node2968 : periodNodeOk periodBounds92 2968 = true := by
  cega

/-- The node `a = 2969` passes its test. -/
theorem periodNodeOk_node2969 : periodNodeOk periodBounds92 2969 = true := by
  cega

/-- The node `a = 2970` passes its test. -/
theorem periodNodeOk_node2970 : periodNodeOk periodBounds92 2970 = true := by
  cega

/-- The node `a = 2971` passes its test. -/
theorem periodNodeOk_node2971 : periodNodeOk periodBounds92 2971 = true := by
  cega

/-- The node `a = 2972` passes its test. -/
theorem periodNodeOk_node2972 : periodNodeOk periodBounds92 2972 = true := by
  cega

/-- The node `a = 2973` passes its test. -/
theorem periodNodeOk_node2973 : periodNodeOk periodBounds92 2973 = true := by
  cega

/-- The node `a = 2974` passes its test. -/
theorem periodNodeOk_node2974 : periodNodeOk periodBounds92 2974 = true := by
  cega

/-- The node `a = 2975` passes its test. -/
theorem periodNodeOk_node2975 : periodNodeOk periodBounds92 2975 = true := by
  cega

/-- The nodes `2944 ≤ a ≤ 2975` pass their tests. -/
theorem periodNodeOk_block92 (a : ℕ) (h₁ : 2944 ≤ a) (h₂ : a < 2976) :
    periodNodeOk periodBounds92 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2944, periodNodeOk_node2945, periodNodeOk_node2946, periodNodeOk_node2947,
    periodNodeOk_node2948, periodNodeOk_node2949, periodNodeOk_node2950, periodNodeOk_node2951,
    periodNodeOk_node2952, periodNodeOk_node2953, periodNodeOk_node2954, periodNodeOk_node2955,
    periodNodeOk_node2956, periodNodeOk_node2957, periodNodeOk_node2958, periodNodeOk_node2959,
    periodNodeOk_node2960, periodNodeOk_node2961, periodNodeOk_node2962, periodNodeOk_node2963,
    periodNodeOk_node2964, periodNodeOk_node2965, periodNodeOk_node2966, periodNodeOk_node2967,
    periodNodeOk_node2968, periodNodeOk_node2969, periodNodeOk_node2970, periodNodeOk_node2971,
    periodNodeOk_node2972, periodNodeOk_node2973, periodNodeOk_node2974, periodNodeOk_node2975]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
