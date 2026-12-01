/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes15
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 864 to 895 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `864 ≤ a ≤ 895`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `15` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds27`: the stored words of the 32 nodes.
* `periodNodeOk_node864` to `periodNodeOk_node895`: one node each.
* `periodNodeOk_block27`: the 32 nodes together.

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

/-- The stored words of the nodes `864` to `895`: four words of 64 bits a node, a node a line. -/
def periodBounds27 : List ℕ := [
  0x00023c03415df304, 0x00023c03416a869c, 0x0020a9e2b1ea3200, 0x0000ba57a2adf78f,
  0x0002215bd8842959, 0x0002215bd890bcf1, 0x00215ff06fec0059, 0x0000c1ceab6745dc,
  0x000207232278f420, 0x00020723228587b8, 0x0022120a1fed574a, 0x0000c98197d36a12,
  0x0001ed664f800156, 0x0001ed664f8c94ee, 0x0022bfaadcdef431, 0x0000d171b106a6e2,
  0x0001d431eb7a71ad, 0x0001d431eb870545, 0x0023684ec9db9898, 0x0000d9a04a35526f,
  0x0001bb91c422c79c, 0x0001bb91c42f5b34, 0x00240b7429bec283, 0x0000e20ec10a698f,
  0x0001a390c54834f0, 0x0001a390c554c888, 0x0024a89c89e144a2, 0x0000eabe7dda7023,
  0x00018c38d23113d6, 0x00018c38d23da76e, 0x00253f4dfe89d18e, 0x0000f3b0f3ab421b,
  0x00017592a3feb098, 0x00017592a40b4430, 0x0025cf146f3926f3, 0x0000fce7a0090271,
  0x00015fa5b3b9ee92, 0x00015fa5b3c6822a, 0x00265782f08e96f5, 0x000106640aa00845,
  0x00014a7833ff7801, 0x00014a78340c0b99, 0x0026d83529137e2d, 0x00011027c49388dd,
  0x0001360f1ad07d10, 0x0001360f1add10a8, 0x002750d0bdcc0ac9, 0x00011a346788c318,
  0x0001226e38b730ab, 0x0001226e38c3c443, 0x0027c106c2fab63d, 0x0001248b945e95df,
  0x00010f9857f6fa4c, 0x00010f9858038de4, 0x002828952d131bb1, 0x00012f2ef189a482,
  0x0000fd8f5d664e67, 0x0000fd8f5d72e1ff, 0x002887483d699ac6, 0x00013a20290d7137,
  0x0000ec5464f97072, 0x0000ec546506040a, 0x0028dcfbe5c0edf3, 0x00014560e60b228c,
  0x0000dbe7d5c06c01, 0x0000dbe7d5ccff99, 0x0029299d1d6f68ea, 0x000150f2d1defe84,
  0x0000cc496bae85ed, 0x0000cc496bbb1985, 0x00296d2b2275572f, 0x00015cd790c60d08,
  0x0000bd78384a3996, 0x0000bd783856cd2e, 0x0029a7b8a087ba88, 0x00016910be05d84c,
  0x0000af729db7a90d, 0x0000af729dc43ca5, 0x0029d96cb7c9b5a3, 0x0001759fe790f2a1,
  0x0000a23648e26d4b, 0x0000a23648ef00e3, 0x002a0283dcb6b2a7, 0x000182868923d37e,
  0x000095c02f98f34d, 0x000095c02fa586e5, 0x002a23508a9b7782, 0x00018fc606d6c855,
  0x00008a0c9642ef9e, 0x00008a0c964f8336, 0x002a3c3bc1f05835, 0x00019d5fa72323a0,
  0x00007f171edcd845, 0x00007f171ee96bdd, 0x002a4dc54bf5e0a4, 0x0001ab548c5b7e79,
  0x000074dae09adbd6, 0x000074dae0a76f6e, 0x002a5883bd226d47, 0x0001b9a5ad98bc8d,
  0x00006b52859a0a0d, 0x00006b5285a69da5, 0x002a5d24303c96b7, 0x0001c853cf1f801b,
  0x000062786ac66e6c, 0x000062786ad30204, 0x002a5c69b46dfadd, 0x0001d75f7a43ce47,
  0x00005a46bdce3c94, 0x00005a46bddad02c, 0x002a572c692d35c3, 0x0001e6c8f4d2c08b,
  0x000052b795956916, 0x000052b795a1fcae, 0x002a4e584395fa3f, 0x0001f690380c4159,
  0x00004bc502ea7a11, 0x00004bc502f70daa, 0x002a42eb79a3ed58, 0x000206b4e738f91f,
  0x0000456918e7fa4a, 0x0000456918f48de2, 0x002a35f490c8b468, 0x0002173645eac2a9,
  0x00003f9dee15dcb4, 0x00003f9dee22704c, 0x002a28900e7f81d0, 0x000228132df84189]

/-- The node `a = 864` passes its test. -/
theorem periodNodeOk_node864 : periodNodeOk periodBounds27 864 = true := by
  cega

/-- The node `a = 865` passes its test. -/
theorem periodNodeOk_node865 : periodNodeOk periodBounds27 865 = true := by
  cega

/-- The node `a = 866` passes its test. -/
theorem periodNodeOk_node866 : periodNodeOk periodBounds27 866 = true := by
  cega

/-- The node `a = 867` passes its test. -/
theorem periodNodeOk_node867 : periodNodeOk periodBounds27 867 = true := by
  cega

/-- The node `a = 868` passes its test. -/
theorem periodNodeOk_node868 : periodNodeOk periodBounds27 868 = true := by
  cega

/-- The node `a = 869` passes its test. -/
theorem periodNodeOk_node869 : periodNodeOk periodBounds27 869 = true := by
  cega

/-- The node `a = 870` passes its test. -/
theorem periodNodeOk_node870 : periodNodeOk periodBounds27 870 = true := by
  cega

/-- The node `a = 871` passes its test. -/
theorem periodNodeOk_node871 : periodNodeOk periodBounds27 871 = true := by
  cega

/-- The node `a = 872` passes its test. -/
theorem periodNodeOk_node872 : periodNodeOk periodBounds27 872 = true := by
  cega

/-- The node `a = 873` passes its test. -/
theorem periodNodeOk_node873 : periodNodeOk periodBounds27 873 = true := by
  cega

/-- The node `a = 874` passes its test. -/
theorem periodNodeOk_node874 : periodNodeOk periodBounds27 874 = true := by
  cega

/-- The node `a = 875` passes its test. -/
theorem periodNodeOk_node875 : periodNodeOk periodBounds27 875 = true := by
  cega

/-- The node `a = 876` passes its test. -/
theorem periodNodeOk_node876 : periodNodeOk periodBounds27 876 = true := by
  cega

/-- The node `a = 877` passes its test. -/
theorem periodNodeOk_node877 : periodNodeOk periodBounds27 877 = true := by
  cega

/-- The node `a = 878` passes its test. -/
theorem periodNodeOk_node878 : periodNodeOk periodBounds27 878 = true := by
  cega

/-- The node `a = 879` passes its test. -/
theorem periodNodeOk_node879 : periodNodeOk periodBounds27 879 = true := by
  cega

/-- The node `a = 880` passes its test. -/
theorem periodNodeOk_node880 : periodNodeOk periodBounds27 880 = true := by
  cega

/-- The node `a = 881` passes its test. -/
theorem periodNodeOk_node881 : periodNodeOk periodBounds27 881 = true := by
  cega

/-- The node `a = 882` passes its test. -/
theorem periodNodeOk_node882 : periodNodeOk periodBounds27 882 = true := by
  cega

/-- The node `a = 883` passes its test. -/
theorem periodNodeOk_node883 : periodNodeOk periodBounds27 883 = true := by
  cega

/-- The node `a = 884` passes its test. -/
theorem periodNodeOk_node884 : periodNodeOk periodBounds27 884 = true := by
  cega

/-- The node `a = 885` passes its test. -/
theorem periodNodeOk_node885 : periodNodeOk periodBounds27 885 = true := by
  cega

/-- The node `a = 886` passes its test. -/
theorem periodNodeOk_node886 : periodNodeOk periodBounds27 886 = true := by
  cega

/-- The node `a = 887` passes its test. -/
theorem periodNodeOk_node887 : periodNodeOk periodBounds27 887 = true := by
  cega

/-- The node `a = 888` passes its test. -/
theorem periodNodeOk_node888 : periodNodeOk periodBounds27 888 = true := by
  cega

/-- The node `a = 889` passes its test. -/
theorem periodNodeOk_node889 : periodNodeOk periodBounds27 889 = true := by
  cega

/-- The node `a = 890` passes its test. -/
theorem periodNodeOk_node890 : periodNodeOk periodBounds27 890 = true := by
  cega

/-- The node `a = 891` passes its test. -/
theorem periodNodeOk_node891 : periodNodeOk periodBounds27 891 = true := by
  cega

/-- The node `a = 892` passes its test. -/
theorem periodNodeOk_node892 : periodNodeOk periodBounds27 892 = true := by
  cega

/-- The node `a = 893` passes its test. -/
theorem periodNodeOk_node893 : periodNodeOk periodBounds27 893 = true := by
  cega

/-- The node `a = 894` passes its test. -/
theorem periodNodeOk_node894 : periodNodeOk periodBounds27 894 = true := by
  cega

/-- The node `a = 895` passes its test. -/
theorem periodNodeOk_node895 : periodNodeOk periodBounds27 895 = true := by
  cega

/-- The nodes `864 ≤ a ≤ 895` pass their tests. -/
theorem periodNodeOk_block27 (a : ℕ) (h₁ : 864 ≤ a) (h₂ : a < 896) :
    periodNodeOk periodBounds27 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node864, periodNodeOk_node865, periodNodeOk_node866, periodNodeOk_node867,
    periodNodeOk_node868, periodNodeOk_node869, periodNodeOk_node870, periodNodeOk_node871,
    periodNodeOk_node872, periodNodeOk_node873, periodNodeOk_node874, periodNodeOk_node875,
    periodNodeOk_node876, periodNodeOk_node877, periodNodeOk_node878, periodNodeOk_node879,
    periodNodeOk_node880, periodNodeOk_node881, periodNodeOk_node882, periodNodeOk_node883,
    periodNodeOk_node884, periodNodeOk_node885, periodNodeOk_node886, periodNodeOk_node887,
    periodNodeOk_node888, periodNodeOk_node889, periodNodeOk_node890, periodNodeOk_node891,
    periodNodeOk_node892, periodNodeOk_node893, periodNodeOk_node894, periodNodeOk_node895]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
