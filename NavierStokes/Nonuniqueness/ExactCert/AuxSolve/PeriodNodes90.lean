/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes78
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2880 to 2911 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2880 ≤ a ≤ 2911`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `78` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds90`: the stored words of the 32 nodes.
* `periodNodeOk_node2880` to `periodNodeOk_node2911`: one node each.
* `periodNodeOk_block90`: the 32 nodes together.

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

/-- The stored words of the nodes `2880` to `2911`: four words of 64 bits a node, a node a line. -/
def periodBounds90 : List ℕ := [
  0x00016b06b1d8cff1, 0x00016b06b1e56389, 0x00000116a652abf2, 0x00000000019ab5d0,
  0x00016fbc320afbba, 0x00016fbc32178f52, 0x0000011fc1fdce73, 0x0000000001aaaee8,
  0x00017482e48b4235, 0x00017482e497d5cd, 0x000001293255a27e, 0x0000000001bb7213,
  0x0001795b69513b4d, 0x0001795b695dcee5, 0x00000132fac4363d, 0x0000000001cd0914,
  0x00017e463f168fdf, 0x00017e463f232377, 0x0000013d1eda7f12, 0x0000000001df7eb6,
  0x00018343b5bd17c2, 0x00018343b5c9ab5a, 0x00000147a25203ad, 0x0000000001f2df0c,
  0x00018853eb1dfc3a, 0x00018853eb2a8fd2, 0x00000152890eb32d, 0x000000000207378b,
  0x00018d76d31a9fc3, 0x00018d76d327335b, 0x0000015dd720f72d, 0x00000000021c9707,
  0x000192ac494f5bb2, 0x000192ac495bef4a, 0x0000016990c8084d, 0x0000000002330d8c,
  0x000197f428a19b4a, 0x000197f428ae2ee2, 0x00000175ba74855a, 0x00000000024aac1e,
  0x00019d4e6388b0da, 0x00019d4e63954472, 0x0000018258cb459c, 0x0000000002638471,
  0x0001a2bb17b35cf6, 0x0001a2bb17bff08e, 0x0000018f70a85956, 0x00000000027da8af,
  0x0001a83a989ecce3, 0x0001a83a98ab607b, 0x0000019d07222912, 0x0000000002992b54,
  0x0001adcd6ea67877, 0x0001adcd6eb30c0f, 0x000001ab218ca5ca, 0x0000000002b61f36,
  0x0001b3744a9b515f, 0x0001b3744aa7e4f7, 0x000001b9c57c814d, 0x0000000002d497bd,
  0x0001b92ff07cfeaf, 0x0001b92ff0899247, 0x000001c8f8ca6e3a, 0x0000000002f4a93c,
  0x0001bf011def52a3, 0x0001bf011dfbe63b, 0x000001d8c1966fec, 0x0000000003166968,
  0x0001c4e8720587cb, 0x0001c4e872121b63, 0x000001e9264b4aea, 0x000000000339efd4,
  0x0001cae65bc1c8d9, 0x0001cae65bce5c71, 0x000001fa2da22bca, 0x00000000035f565e,
  0x0001d0fb133d03a3, 0x0001d0fb1349973b, 0x0000020bdea69c4b, 0x000000000386b975,
  0x0001d7269f1e1116, 0x0001d7269f2aa4ae, 0x0000021e40badb75, 0x0000000003b0383a,
  0x0001dd68e5560fb9, 0x0001dd68e562a351, 0x000002315b9ca75a, 0x0000000003dbf464,
  0x0001e3c1c3978690, 0x0001e3c1c3a41a28, 0x00000245376a7dd2, 0x00000000040a1208,
  0x0001ea312a3b7ed9, 0x0001ea312a481271, 0x00000259dca9503d, 0x00000000043ab746,
  0x0001f0b733a9ebec, 0x0001f0b733b67f84, 0x0000026f544a9e93, 0x00000000046e0c01,
  0x0001f754330a2897, 0x0001f7543316bc2f, 0x00000285a7b2e9ec, 0x0000000004a439ae,
  0x0001fe08b6dc4e9a, 0x0001fe08b6e8e232, 0x0000029ce0c06f64, 0x0000000004dd6b5f,
  0x000204d57ebf5a64, 0x000204d57ecbedfc, 0x000002b509d221e0, 0x000000000519ce0b,
  0x00020bbb667de367, 0x00020bbb668a76ff, 0x000002ce2dcee277, 0x000000000559910f,
  0x000212bb4ae1af46, 0x000212bb4aee42de, 0x000002e8582d02f4, 0x00000000059ce6e5,
  0x000219d5ee3b803c, 0x000219d5ee4813d4, 0x0000030394fa28f6, 0x0000000005e405f1,
  0x0002210be2ad9a58, 0x0002210be2ba2df0, 0x0000031ff0e3b0fa, 0x00000000062f2941]

/-- The node `a = 2880` passes its test. -/
theorem periodNodeOk_node2880 : periodNodeOk periodBounds90 2880 = true := by
  cega

/-- The node `a = 2881` passes its test. -/
theorem periodNodeOk_node2881 : periodNodeOk periodBounds90 2881 = true := by
  cega

/-- The node `a = 2882` passes its test. -/
theorem periodNodeOk_node2882 : periodNodeOk periodBounds90 2882 = true := by
  cega

/-- The node `a = 2883` passes its test. -/
theorem periodNodeOk_node2883 : periodNodeOk periodBounds90 2883 = true := by
  cega

/-- The node `a = 2884` passes its test. -/
theorem periodNodeOk_node2884 : periodNodeOk periodBounds90 2884 = true := by
  cega

/-- The node `a = 2885` passes its test. -/
theorem periodNodeOk_node2885 : periodNodeOk periodBounds90 2885 = true := by
  cega

/-- The node `a = 2886` passes its test. -/
theorem periodNodeOk_node2886 : periodNodeOk periodBounds90 2886 = true := by
  cega

/-- The node `a = 2887` passes its test. -/
theorem periodNodeOk_node2887 : periodNodeOk periodBounds90 2887 = true := by
  cega

/-- The node `a = 2888` passes its test. -/
theorem periodNodeOk_node2888 : periodNodeOk periodBounds90 2888 = true := by
  cega

/-- The node `a = 2889` passes its test. -/
theorem periodNodeOk_node2889 : periodNodeOk periodBounds90 2889 = true := by
  cega

/-- The node `a = 2890` passes its test. -/
theorem periodNodeOk_node2890 : periodNodeOk periodBounds90 2890 = true := by
  cega

/-- The node `a = 2891` passes its test. -/
theorem periodNodeOk_node2891 : periodNodeOk periodBounds90 2891 = true := by
  cega

/-- The node `a = 2892` passes its test. -/
theorem periodNodeOk_node2892 : periodNodeOk periodBounds90 2892 = true := by
  cega

/-- The node `a = 2893` passes its test. -/
theorem periodNodeOk_node2893 : periodNodeOk periodBounds90 2893 = true := by
  cega

/-- The node `a = 2894` passes its test. -/
theorem periodNodeOk_node2894 : periodNodeOk periodBounds90 2894 = true := by
  cega

/-- The node `a = 2895` passes its test. -/
theorem periodNodeOk_node2895 : periodNodeOk periodBounds90 2895 = true := by
  cega

/-- The node `a = 2896` passes its test. -/
theorem periodNodeOk_node2896 : periodNodeOk periodBounds90 2896 = true := by
  cega

/-- The node `a = 2897` passes its test. -/
theorem periodNodeOk_node2897 : periodNodeOk periodBounds90 2897 = true := by
  cega

/-- The node `a = 2898` passes its test. -/
theorem periodNodeOk_node2898 : periodNodeOk periodBounds90 2898 = true := by
  cega

/-- The node `a = 2899` passes its test. -/
theorem periodNodeOk_node2899 : periodNodeOk periodBounds90 2899 = true := by
  cega

/-- The node `a = 2900` passes its test. -/
theorem periodNodeOk_node2900 : periodNodeOk periodBounds90 2900 = true := by
  cega

/-- The node `a = 2901` passes its test. -/
theorem periodNodeOk_node2901 : periodNodeOk periodBounds90 2901 = true := by
  cega

/-- The node `a = 2902` passes its test. -/
theorem periodNodeOk_node2902 : periodNodeOk periodBounds90 2902 = true := by
  cega

/-- The node `a = 2903` passes its test. -/
theorem periodNodeOk_node2903 : periodNodeOk periodBounds90 2903 = true := by
  cega

/-- The node `a = 2904` passes its test. -/
theorem periodNodeOk_node2904 : periodNodeOk periodBounds90 2904 = true := by
  cega

/-- The node `a = 2905` passes its test. -/
theorem periodNodeOk_node2905 : periodNodeOk periodBounds90 2905 = true := by
  cega

/-- The node `a = 2906` passes its test. -/
theorem periodNodeOk_node2906 : periodNodeOk periodBounds90 2906 = true := by
  cega

/-- The node `a = 2907` passes its test. -/
theorem periodNodeOk_node2907 : periodNodeOk periodBounds90 2907 = true := by
  cega

/-- The node `a = 2908` passes its test. -/
theorem periodNodeOk_node2908 : periodNodeOk periodBounds90 2908 = true := by
  cega

/-- The node `a = 2909` passes its test. -/
theorem periodNodeOk_node2909 : periodNodeOk periodBounds90 2909 = true := by
  cega

/-- The node `a = 2910` passes its test. -/
theorem periodNodeOk_node2910 : periodNodeOk periodBounds90 2910 = true := by
  cega

/-- The node `a = 2911` passes its test. -/
theorem periodNodeOk_node2911 : periodNodeOk periodBounds90 2911 = true := by
  cega

/-- The nodes `2880 ≤ a ≤ 2911` pass their tests. -/
theorem periodNodeOk_block90 (a : ℕ) (h₁ : 2880 ≤ a) (h₂ : a < 2912) :
    periodNodeOk periodBounds90 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2880, periodNodeOk_node2881, periodNodeOk_node2882, periodNodeOk_node2883,
    periodNodeOk_node2884, periodNodeOk_node2885, periodNodeOk_node2886, periodNodeOk_node2887,
    periodNodeOk_node2888, periodNodeOk_node2889, periodNodeOk_node2890, periodNodeOk_node2891,
    periodNodeOk_node2892, periodNodeOk_node2893, periodNodeOk_node2894, periodNodeOk_node2895,
    periodNodeOk_node2896, periodNodeOk_node2897, periodNodeOk_node2898, periodNodeOk_node2899,
    periodNodeOk_node2900, periodNodeOk_node2901, periodNodeOk_node2902, periodNodeOk_node2903,
    periodNodeOk_node2904, periodNodeOk_node2905, periodNodeOk_node2906, periodNodeOk_node2907,
    periodNodeOk_node2908, periodNodeOk_node2909, periodNodeOk_node2910, periodNodeOk_node2911]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
