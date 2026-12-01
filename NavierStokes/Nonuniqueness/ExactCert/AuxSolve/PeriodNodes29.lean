/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes17
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 928 to 959 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `928 ≤ a ≤ 959`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `17` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds29`: the stored words of the 32 nodes.
* `periodNodeOk_node928` to `periodNodeOk_node959`: one node each.
* `periodNodeOk_block29`: the 32 nodes together.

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

/-- The stored words of the nodes `928` to `959`: four words of 64 bits a node, a node a line. -/
def periodBounds29 : List ℕ := [
  0x00002bf2efca295f, 0x00002bf2efd6bcf7, 0x0037b55fbbc549b0, 0x00046ba22183621b,
  0x00002c75fe15e1c3, 0x00002c75fe22755b, 0x00380f192dc5f027, 0x000473bf7d28f131,
  0x00002cd31b43accd, 0x00002cd31b504065, 0x0038500e4f3fe0e0, 0x00047a8b7c87644c,
  0x00002d0750c7bec1, 0x00002d0750d45259, 0x0038760b6d0ac0dd, 0x00047ff81da6f221,
  0x00002d1012adc1d2, 0x00002d1012ba556a, 0x00387f2053229e53, 0x000483f8d8e64ef6,
  0x00002ceb49f8429f, 0x00002ceb4a04d637, 0x003869ac4cdec4b8, 0x00048682d8c69d9f,
  0x00002c975ff1635a, 0x00002c975ffdf6f2, 0x0038346982bd1c4d, 0x0004878d330ea0ae,
  0x00002c1349ed554e, 0x00002c1349f9e8e6, 0x0037de777291ef31, 0x0004871122c0c7f3,
  0x00002b5e94c99ad8, 0x00002b5e94d62e70, 0x003767643d9bb619, 0x0004850a423b327c,
  0x00002a796f6568a8, 0x00002a796f71fc40, 0x0036cf3487d8001d, 0x00048176c4ac818b,
  0x00002964b364a58f, 0x00002964b3713927, 0x00361669a51f6e91, 0x00047c57add3d642,
  0x00002821ebbebb01, 0x00002821ebcb4e99, 0x00353e05d31fe825, 0x000475b106c576d6,
  0x000026b358d963c0, 0x000026b358e5f758, 0x0034478e4362a08c, 0x00046d8a0e290796,
  0x0000251bf231f457, 0x0000251bf23e87ef, 0x0033350abe443d4a, 0x000463ed621b9c71,
  0x0000235f65cfec68, 0x0000235f65dc8000, 0x00320902af3dc75a, 0x000458e92191eb75,
  0x0000218215dbd52a, 0x0000218215e868c2, 0x0030c6777432c639, 0x00044c8f02c9ba45,
  0x00001f8914b26706, 0x00001f8914befa9e, 0x002f70dbd4c83bac, 0x00043ef45c12d408,
  0x00001d7a1fa359bd, 0x00001d7a1fafed55, 0x002e0c08942a1405, 0x000430321bfe884f,
  0x00001b5b98478964, 0x00001b5b98541cfc, 0x002c9c2e1f2a9b29, 0x00042064ade16b08,
  0x000019347c108dae, 0x000019347c1d2146, 0x002b25c36a56c9e7, 0x00040fabc78f87f0,
  0x0000170c597d24e5, 0x0000170c5989b87d, 0x0029ad7227654d18, 0x0003fe2a1d61f8a0,
  0x000014eb424c4c39, 0x000014eb4258dfd1, 0x002838008f249724, 0x0003ec04f9f0708f,
  0x000012d9ba226acf, 0x000012d9ba2efe67, 0x0026ca3914720afc, 0x0003d963b783c205,
  0x000010e0a151da3a, 0x000010e0a15e6dd2, 0x002568d06d57f0a7, 0x0003c66f1a2799f4,
  0x00000f091bcbe28e, 0x00000f091bd87626, 0x0024184a78823a67, 0x0003b3508a6e809d,
  0x00000d5c749888f5, 0x00000d5c74a51c8d, 0x0022dcde9ddfe6b8, 0x0003a0313273a747,
  0x00000be3fe83157d, 0x00000be3fe8fa915, 0x0021ba5c60561b76, 0x00038d3900641b22,
  0x00000aa8f2e13160, 0x00000aa8f2edc4f8, 0x0020b410ea7d8bec, 0x00037a8d93cf0e9e,
  0x000009b44f6ec44c, 0x000009b44f7b57e4, 0x001fccae6fe36035, 0x000368511d151fe6,
  0x0000090eb421773e, 0x0000090eb42e0ad6, 0x001f0636457ebe81, 0x000356a1386a4895,
  0x000008c04195c504, 0x000008c041a2589c, 0x001e61e69541ea3f, 0x00034595cfd6e4e3,
  0x000008d0785c4c59, 0x000008d07868dff1, 0x001de02c884916da, 0x00033540114d1229]

/-- The node `a = 928` passes its test. -/
theorem periodNodeOk_node928 : periodNodeOk periodBounds29 928 = true := by
  cega

/-- The node `a = 929` passes its test. -/
theorem periodNodeOk_node929 : periodNodeOk periodBounds29 929 = true := by
  cega

/-- The node `a = 930` passes its test. -/
theorem periodNodeOk_node930 : periodNodeOk periodBounds29 930 = true := by
  cega

/-- The node `a = 931` passes its test. -/
theorem periodNodeOk_node931 : periodNodeOk periodBounds29 931 = true := by
  cega

/-- The node `a = 932` passes its test. -/
theorem periodNodeOk_node932 : periodNodeOk periodBounds29 932 = true := by
  cega

/-- The node `a = 933` passes its test. -/
theorem periodNodeOk_node933 : periodNodeOk periodBounds29 933 = true := by
  cega

/-- The node `a = 934` passes its test. -/
theorem periodNodeOk_node934 : periodNodeOk periodBounds29 934 = true := by
  cega

/-- The node `a = 935` passes its test. -/
theorem periodNodeOk_node935 : periodNodeOk periodBounds29 935 = true := by
  cega

/-- The node `a = 936` passes its test. -/
theorem periodNodeOk_node936 : periodNodeOk periodBounds29 936 = true := by
  cega

/-- The node `a = 937` passes its test. -/
theorem periodNodeOk_node937 : periodNodeOk periodBounds29 937 = true := by
  cega

/-- The node `a = 938` passes its test. -/
theorem periodNodeOk_node938 : periodNodeOk periodBounds29 938 = true := by
  cega

/-- The node `a = 939` passes its test. -/
theorem periodNodeOk_node939 : periodNodeOk periodBounds29 939 = true := by
  cega

/-- The node `a = 940` passes its test. -/
theorem periodNodeOk_node940 : periodNodeOk periodBounds29 940 = true := by
  cega

/-- The node `a = 941` passes its test. -/
theorem periodNodeOk_node941 : periodNodeOk periodBounds29 941 = true := by
  cega

/-- The node `a = 942` passes its test. -/
theorem periodNodeOk_node942 : periodNodeOk periodBounds29 942 = true := by
  cega

/-- The node `a = 943` passes its test. -/
theorem periodNodeOk_node943 : periodNodeOk periodBounds29 943 = true := by
  cega

/-- The node `a = 944` passes its test. -/
theorem periodNodeOk_node944 : periodNodeOk periodBounds29 944 = true := by
  cega

/-- The node `a = 945` passes its test. -/
theorem periodNodeOk_node945 : periodNodeOk periodBounds29 945 = true := by
  cega

/-- The node `a = 946` passes its test. -/
theorem periodNodeOk_node946 : periodNodeOk periodBounds29 946 = true := by
  cega

/-- The node `a = 947` passes its test. -/
theorem periodNodeOk_node947 : periodNodeOk periodBounds29 947 = true := by
  cega

/-- The node `a = 948` passes its test. -/
theorem periodNodeOk_node948 : periodNodeOk periodBounds29 948 = true := by
  cega

/-- The node `a = 949` passes its test. -/
theorem periodNodeOk_node949 : periodNodeOk periodBounds29 949 = true := by
  cega

/-- The node `a = 950` passes its test. -/
theorem periodNodeOk_node950 : periodNodeOk periodBounds29 950 = true := by
  cega

/-- The node `a = 951` passes its test. -/
theorem periodNodeOk_node951 : periodNodeOk periodBounds29 951 = true := by
  cega

/-- The node `a = 952` passes its test. -/
theorem periodNodeOk_node952 : periodNodeOk periodBounds29 952 = true := by
  cega

/-- The node `a = 953` passes its test. -/
theorem periodNodeOk_node953 : periodNodeOk periodBounds29 953 = true := by
  cega

/-- The node `a = 954` passes its test. -/
theorem periodNodeOk_node954 : periodNodeOk periodBounds29 954 = true := by
  cega

/-- The node `a = 955` passes its test. -/
theorem periodNodeOk_node955 : periodNodeOk periodBounds29 955 = true := by
  cega

/-- The node `a = 956` passes its test. -/
theorem periodNodeOk_node956 : periodNodeOk periodBounds29 956 = true := by
  cega

/-- The node `a = 957` passes its test. -/
theorem periodNodeOk_node957 : periodNodeOk periodBounds29 957 = true := by
  cega

/-- The node `a = 958` passes its test. -/
theorem periodNodeOk_node958 : periodNodeOk periodBounds29 958 = true := by
  cega

/-- The node `a = 959` passes its test. -/
theorem periodNodeOk_node959 : periodNodeOk periodBounds29 959 = true := by
  cega

/-- The nodes `928 ≤ a ≤ 959` pass their tests. -/
theorem periodNodeOk_block29 (a : ℕ) (h₁ : 928 ≤ a) (h₂ : a < 960) :
    periodNodeOk periodBounds29 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node928, periodNodeOk_node929, periodNodeOk_node930, periodNodeOk_node931,
    periodNodeOk_node932, periodNodeOk_node933, periodNodeOk_node934, periodNodeOk_node935,
    periodNodeOk_node936, periodNodeOk_node937, periodNodeOk_node938, periodNodeOk_node939,
    periodNodeOk_node940, periodNodeOk_node941, periodNodeOk_node942, periodNodeOk_node943,
    periodNodeOk_node944, periodNodeOk_node945, periodNodeOk_node946, periodNodeOk_node947,
    periodNodeOk_node948, periodNodeOk_node949, periodNodeOk_node950, periodNodeOk_node951,
    periodNodeOk_node952, periodNodeOk_node953, periodNodeOk_node954, periodNodeOk_node955,
    periodNodeOk_node956, periodNodeOk_node957, periodNodeOk_node958, periodNodeOk_node959]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
