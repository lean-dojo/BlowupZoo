/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes77
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2848 to 2879 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2848 ≤ a ≤ 2879`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `77` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds89`: the stored words of the 32 nodes.
* `periodNodeOk_node2848` to `periodNodeOk_node2879`: one node each.
* `periodNodeOk_block89`: the 32 nodes together.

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

/-- The stored words of the nodes `2848` to `2879`: four words of 64 bits a node, a node a line. -/
def periodBounds89 : List ℕ := [
  0x0000f1bb850c46bc, 0x0000f1bb8518da54, 0x00000068ffdc4a0c, 0x000000000098275c,
  0x0000f4ca48c08389, 0x0000f4ca48cd1721, 0x0000006c18a47e7d, 0x00000000009bd753,
  0x0000f7e2c2fc49d0, 0x0000f7e2c308dd68, 0x0000006f4b3ed48a, 0x00000000009fb25d,
  0x0000fb04fa626317, 0x0000fb04fa6ef6af, 0x0000007298970fc8, 0x0000000000a3bab5,
  0x0000fe311d4492d7, 0x0000fe311d51266f, 0x0000007601a2766f, 0x0000000000a7f266,
  0x000101678273ebb1, 0x0001016782807f49, 0x000000798760534e, 0x0000000000ac5b48,
  0x000104a8a12b5f11, 0x000104a8a137f2a9, 0x0000007d2ada693c, 0x0000000000b0f718,
  0x000107f501bfdfdf, 0x000107f501cc7377, 0x00000080ed2555ba, 0x0000000000b5c792,
  0x00010b4d2a60f47d, 0x00010b4d2a6d8815, 0x00000084cf60e54d, 0x0000000000bacea1,
  0x00010eb18c1de614, 0x00010eb18c2a79ac, 0x00000088d2b86095, 0x0000000000c00e7e,
  0x000112227461b263, 0x00011222746e45fb, 0x0000008cf862dc25, 0x0000000000c589d5,
  0x000115a006294222, 0x000115a00635d5ba, 0x0000009141a3961f, 0x0000000000cb43d1,
  0x0001192a3c8e7404, 0x0001192a3c9b079c, 0x00000095afca6b3e, 0x0000000000d1401d,
  0x00011cc0f63a0210, 0x00011cc0f64695a8, 0x0000009a4434698a, 0x0000000000d782c9,
  0x0001206407565421, 0x000120640762e7b9, 0x0000009f004c81f5, 0x0000000000de1025,
  0x000124134e247a99, 0x000124134e310e31, 0x000000a3e58c54f8, 0x0000000000e4ec9d,
  0x000127cec5b0371c, 0x000127cec5bccab4, 0x000000a8f57d11c8, 0x0000000000ec1c87,
  0x00012b96927905c1, 0x00012b9692859959, 0x000000ae31b85d21, 0x0000000000f3a412,
  0x00012f6b062deb3e, 0x00012f6b063a7ed6, 0x000000b39be934a6, 0x0000000000fb8739,
  0x0001334c998b6f91, 0x0001334c99980329, 0x000000b935ccc616, 0x000000000103c9da,
  0x0001373bdd998c6b, 0x0001373bdda62003, 0x000000bf0133365e, 0x00000000010c6fd7,
  0x00013b396775da25, 0x00013b3967826dbd, 0x000000c5000059fe, 0x0000000001157d4c,
  0x00013f45bb15ab9d, 0x00013f45bb223f35, 0x000000cb342c6617, 0x00000000011ef6cb,
  0x0001436139b3afe6, 0x0001436139c0437f, 0x000000d19fc4a5a8, 0x000000000128e18c,
  0x0001478c17db8716, 0x0001478c17e81aae, 0x000000d844ec40a2, 0x000000000133438d,
  0x00014bc65d63e89c, 0x00014bc65d707c34, 0x000000df25dd21ab, 0x00000000013e239b,
  0x0001500fef7eb095, 0x0001500fef8b442d, 0x000000e644e903da, 0x000000000149893e,
  0x00015468a2cc755b, 0x00015468a2d908f3, 0x000000eda47aac2c, 0x0000000001557c94,
  0x000158d051937f77, 0x000158d051a0130f, 0x000000f547174c06, 0x0000000001620617,
  0x00015d46f13fa8c0, 0x00015d46f14c3c58, 0x000000fd2f600472, 0x00000000016f2e66,
  0x000161cca2657c9e, 0x000161cca2721036, 0x0000010560137db5, 0x00000000017cfe1d,
  0x00016661b7a7eefa, 0x00016661b7b48292, 0x0000010ddc0f8602, 0x00000000018b7dc2]

/-- The node `a = 2848` passes its test. -/
theorem periodNodeOk_node2848 : periodNodeOk periodBounds89 2848 = true := by
  cega

/-- The node `a = 2849` passes its test. -/
theorem periodNodeOk_node2849 : periodNodeOk periodBounds89 2849 = true := by
  cega

/-- The node `a = 2850` passes its test. -/
theorem periodNodeOk_node2850 : periodNodeOk periodBounds89 2850 = true := by
  cega

/-- The node `a = 2851` passes its test. -/
theorem periodNodeOk_node2851 : periodNodeOk periodBounds89 2851 = true := by
  cega

/-- The node `a = 2852` passes its test. -/
theorem periodNodeOk_node2852 : periodNodeOk periodBounds89 2852 = true := by
  cega

/-- The node `a = 2853` passes its test. -/
theorem periodNodeOk_node2853 : periodNodeOk periodBounds89 2853 = true := by
  cega

/-- The node `a = 2854` passes its test. -/
theorem periodNodeOk_node2854 : periodNodeOk periodBounds89 2854 = true := by
  cega

/-- The node `a = 2855` passes its test. -/
theorem periodNodeOk_node2855 : periodNodeOk periodBounds89 2855 = true := by
  cega

/-- The node `a = 2856` passes its test. -/
theorem periodNodeOk_node2856 : periodNodeOk periodBounds89 2856 = true := by
  cega

/-- The node `a = 2857` passes its test. -/
theorem periodNodeOk_node2857 : periodNodeOk periodBounds89 2857 = true := by
  cega

/-- The node `a = 2858` passes its test. -/
theorem periodNodeOk_node2858 : periodNodeOk periodBounds89 2858 = true := by
  cega

/-- The node `a = 2859` passes its test. -/
theorem periodNodeOk_node2859 : periodNodeOk periodBounds89 2859 = true := by
  cega

/-- The node `a = 2860` passes its test. -/
theorem periodNodeOk_node2860 : periodNodeOk periodBounds89 2860 = true := by
  cega

/-- The node `a = 2861` passes its test. -/
theorem periodNodeOk_node2861 : periodNodeOk periodBounds89 2861 = true := by
  cega

/-- The node `a = 2862` passes its test. -/
theorem periodNodeOk_node2862 : periodNodeOk periodBounds89 2862 = true := by
  cega

/-- The node `a = 2863` passes its test. -/
theorem periodNodeOk_node2863 : periodNodeOk periodBounds89 2863 = true := by
  cega

/-- The node `a = 2864` passes its test. -/
theorem periodNodeOk_node2864 : periodNodeOk periodBounds89 2864 = true := by
  cega

/-- The node `a = 2865` passes its test. -/
theorem periodNodeOk_node2865 : periodNodeOk periodBounds89 2865 = true := by
  cega

/-- The node `a = 2866` passes its test. -/
theorem periodNodeOk_node2866 : periodNodeOk periodBounds89 2866 = true := by
  cega

/-- The node `a = 2867` passes its test. -/
theorem periodNodeOk_node2867 : periodNodeOk periodBounds89 2867 = true := by
  cega

/-- The node `a = 2868` passes its test. -/
theorem periodNodeOk_node2868 : periodNodeOk periodBounds89 2868 = true := by
  cega

/-- The node `a = 2869` passes its test. -/
theorem periodNodeOk_node2869 : periodNodeOk periodBounds89 2869 = true := by
  cega

/-- The node `a = 2870` passes its test. -/
theorem periodNodeOk_node2870 : periodNodeOk periodBounds89 2870 = true := by
  cega

/-- The node `a = 2871` passes its test. -/
theorem periodNodeOk_node2871 : periodNodeOk periodBounds89 2871 = true := by
  cega

/-- The node `a = 2872` passes its test. -/
theorem periodNodeOk_node2872 : periodNodeOk periodBounds89 2872 = true := by
  cega

/-- The node `a = 2873` passes its test. -/
theorem periodNodeOk_node2873 : periodNodeOk periodBounds89 2873 = true := by
  cega

/-- The node `a = 2874` passes its test. -/
theorem periodNodeOk_node2874 : periodNodeOk periodBounds89 2874 = true := by
  cega

/-- The node `a = 2875` passes its test. -/
theorem periodNodeOk_node2875 : periodNodeOk periodBounds89 2875 = true := by
  cega

/-- The node `a = 2876` passes its test. -/
theorem periodNodeOk_node2876 : periodNodeOk periodBounds89 2876 = true := by
  cega

/-- The node `a = 2877` passes its test. -/
theorem periodNodeOk_node2877 : periodNodeOk periodBounds89 2877 = true := by
  cega

/-- The node `a = 2878` passes its test. -/
theorem periodNodeOk_node2878 : periodNodeOk periodBounds89 2878 = true := by
  cega

/-- The node `a = 2879` passes its test. -/
theorem periodNodeOk_node2879 : periodNodeOk periodBounds89 2879 = true := by
  cega

/-- The nodes `2848 ≤ a ≤ 2879` pass their tests. -/
theorem periodNodeOk_block89 (a : ℕ) (h₁ : 2848 ≤ a) (h₂ : a < 2880) :
    periodNodeOk periodBounds89 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2848, periodNodeOk_node2849, periodNodeOk_node2850, periodNodeOk_node2851,
    periodNodeOk_node2852, periodNodeOk_node2853, periodNodeOk_node2854, periodNodeOk_node2855,
    periodNodeOk_node2856, periodNodeOk_node2857, periodNodeOk_node2858, periodNodeOk_node2859,
    periodNodeOk_node2860, periodNodeOk_node2861, periodNodeOk_node2862, periodNodeOk_node2863,
    periodNodeOk_node2864, periodNodeOk_node2865, periodNodeOk_node2866, periodNodeOk_node2867,
    periodNodeOk_node2868, periodNodeOk_node2869, periodNodeOk_node2870, periodNodeOk_node2871,
    periodNodeOk_node2872, periodNodeOk_node2873, periodNodeOk_node2874, periodNodeOk_node2875,
    periodNodeOk_node2876, periodNodeOk_node2877, periodNodeOk_node2878, periodNodeOk_node2879]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
