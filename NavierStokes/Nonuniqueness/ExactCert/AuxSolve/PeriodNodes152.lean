/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes140
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4864 to 4895 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4864 ≤ a ≤ 4895`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `140` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds152`: the stored words of the 32 nodes.
* `periodNodeOk_node4864` to `periodNodeOk_node4895`: one node each.
* `periodNodeOk_block152`: the 32 nodes together.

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

/-- The stored words of the nodes `4864` to `4895`: four words of 64 bits a node, a node a line. -/
def periodBounds152 : List ℕ := [
  0x0028045b7958350c, 0x0028045b7964c8a4, 0x000e854df36c70fb, 0x00005f150e670c84,
  0x00292a9bb15ff711, 0x00292a9bb16c8aa9, 0x000f35c59ff03a10, 0x000063656b0a74a4,
  0x002a568076e14021, 0x002a568076edd3b9, 0x000fee11967b5b5e, 0x000067e08d2ce6ba,
  0x002b87b928b2c615, 0x002b87b928bf59ad, 0x0010ae4dc886ba32, 0x00006c876e9fa920,
  0x002cbdeac1dfeca7, 0x002cbdeac1ec803f, 0x00117690f8bb9b3a, 0x0000715b0a1943a4,
  0x002df8b008d1bccc, 0x002df8b008de5064, 0x001246ec43a80e1f, 0x0000765c5b898406,
  0x002f37999e9c37e5, 0x002f37999ea8cb7d, 0x00131f6aa82cc093, 0x00007b8c607cb797,
  0x00307a2dd0b75e7e, 0x00307a2dd0c3f216, 0x001400109082d005, 0x000080ec188e2672,
  0x0031bfe81e5e3b84, 0x0031bfe81e6acf1c, 0x0014e8db5ccb9ec3, 0x0000867c85e96567,
  0x00330838761e592a, 0x00330838762aecc2, 0x0015d9c0f02f32f8, 0x00008c3eadd98db7,
  0x0034528243780aee, 0x0034528243849e86, 0x0016d2af419edf96, 0x000092339964e193,
  0x00359e1b734c8bb5, 0x00359e1b73591f4d, 0x0017d38bf1618e63, 0x0000985c55f2e64f,
  0x0036ea4b9ca2ff5d, 0x0036ea4b9caf92f5, 0x0018dc33e49ca728, 0x00009eb9f5fa91a0,
  0x0038364b7837c5e0, 0x0038364b78445978, 0x0019ec7ae8180348, 0x0000a54d91b5cfa5,
  0x00398144c4bd47bb, 0x00398144c4c9db53, 0x001b042b5b8462ea, 0x0000ac1847d760e4,
  0x003aca52a24e16fa, 0x003aca52a25aaa93, 0x001c2305e692532b, 0x0000b31b3e3fcfa3,
  0x003c1082598fb20f, 0x003c1082599c45a7, 0x001d48c1392b387c, 0x0000ba57a2adf78f,
  0x003d52d46f67bd89, 0x003d52d46f745121, 0x001e7509d81f029b, 0x0000c1ceab6745dc,
  0x003e903dd984e337, 0x003e903dd99176cf, 0x001fa781f7969aa4, 0x0000c98197d36a12,
  0x003fc7a9257da204, 0x003fc7a9258a359c, 0x0020dfc16494dc60, 0x0000d171b106a6e2,
  0x0040f7f76cd06cff, 0x0040f7f76cdd0097, 0x00221d557ec550ae, 0x0000d9a04a355270,
  0x0042200101fb8ace, 0x0042200102081e66, 0x00235fc143c85430, 0x0000e20ec10a698f,
  0x00433e95da47f666, 0x00433e95da5489fe, 0x0024a67d6d174399, 0x0000eabe7dda7023,
  0x0044527dcf6f06e2, 0x0044527dcf7b9a7a, 0x0025f0f8a18035e0, 0x0000f3b0f3ab421b,
  0x00455a78e6727f07, 0x00455a78e67f129f, 0x00273e97bb176f5c, 0x0000fce7a0090271,
  0x0046553fd16719e9, 0x0046553fd173ad81, 0x00288eb62254f293, 0x000106640aa00845,
  0x00474184de50219e, 0x00474184de5cb536, 0x0029e0a63ee6a2ab, 0x00011027c49388dd,
  0x00481df575f4e0c4, 0x00481df57601745c, 0x002b33b1fe8bc501, 0x00011a346788c318,
  0x0048e93c35ed7bf5, 0x0048e93c35fa0f8d, 0x002c871b72160906, 0x0001248b945e95df,
  0x0049a20396215576, 0x0049a203962de90e, 0x002dda1d806f48fd, 0x00012f2ef189a482,
  0x004a46f8f193013c, 0x004a46f8f19f94d4, 0x002f2becaf42c4cf, 0x00013a20290d7137,
  0x004ad6cfba247acc, 0x004ad6cfba310e64, 0x00307bb800a53f99, 0x00014560e60b228d]

/-- The node `a = 4864` passes its test. -/
theorem periodNodeOk_node4864 : periodNodeOk periodBounds152 4864 = true := by
  cega

/-- The node `a = 4865` passes its test. -/
theorem periodNodeOk_node4865 : periodNodeOk periodBounds152 4865 = true := by
  cega

/-- The node `a = 4866` passes its test. -/
theorem periodNodeOk_node4866 : periodNodeOk periodBounds152 4866 = true := by
  cega

/-- The node `a = 4867` passes its test. -/
theorem periodNodeOk_node4867 : periodNodeOk periodBounds152 4867 = true := by
  cega

/-- The node `a = 4868` passes its test. -/
theorem periodNodeOk_node4868 : periodNodeOk periodBounds152 4868 = true := by
  cega

/-- The node `a = 4869` passes its test. -/
theorem periodNodeOk_node4869 : periodNodeOk periodBounds152 4869 = true := by
  cega

/-- The node `a = 4870` passes its test. -/
theorem periodNodeOk_node4870 : periodNodeOk periodBounds152 4870 = true := by
  cega

/-- The node `a = 4871` passes its test. -/
theorem periodNodeOk_node4871 : periodNodeOk periodBounds152 4871 = true := by
  cega

/-- The node `a = 4872` passes its test. -/
theorem periodNodeOk_node4872 : periodNodeOk periodBounds152 4872 = true := by
  cega

/-- The node `a = 4873` passes its test. -/
theorem periodNodeOk_node4873 : periodNodeOk periodBounds152 4873 = true := by
  cega

/-- The node `a = 4874` passes its test. -/
theorem periodNodeOk_node4874 : periodNodeOk periodBounds152 4874 = true := by
  cega

/-- The node `a = 4875` passes its test. -/
theorem periodNodeOk_node4875 : periodNodeOk periodBounds152 4875 = true := by
  cega

/-- The node `a = 4876` passes its test. -/
theorem periodNodeOk_node4876 : periodNodeOk periodBounds152 4876 = true := by
  cega

/-- The node `a = 4877` passes its test. -/
theorem periodNodeOk_node4877 : periodNodeOk periodBounds152 4877 = true := by
  cega

/-- The node `a = 4878` passes its test. -/
theorem periodNodeOk_node4878 : periodNodeOk periodBounds152 4878 = true := by
  cega

/-- The node `a = 4879` passes its test. -/
theorem periodNodeOk_node4879 : periodNodeOk periodBounds152 4879 = true := by
  cega

/-- The node `a = 4880` passes its test. -/
theorem periodNodeOk_node4880 : periodNodeOk periodBounds152 4880 = true := by
  cega

/-- The node `a = 4881` passes its test. -/
theorem periodNodeOk_node4881 : periodNodeOk periodBounds152 4881 = true := by
  cega

/-- The node `a = 4882` passes its test. -/
theorem periodNodeOk_node4882 : periodNodeOk periodBounds152 4882 = true := by
  cega

/-- The node `a = 4883` passes its test. -/
theorem periodNodeOk_node4883 : periodNodeOk periodBounds152 4883 = true := by
  cega

/-- The node `a = 4884` passes its test. -/
theorem periodNodeOk_node4884 : periodNodeOk periodBounds152 4884 = true := by
  cega

/-- The node `a = 4885` passes its test. -/
theorem periodNodeOk_node4885 : periodNodeOk periodBounds152 4885 = true := by
  cega

/-- The node `a = 4886` passes its test. -/
theorem periodNodeOk_node4886 : periodNodeOk periodBounds152 4886 = true := by
  cega

/-- The node `a = 4887` passes its test. -/
theorem periodNodeOk_node4887 : periodNodeOk periodBounds152 4887 = true := by
  cega

/-- The node `a = 4888` passes its test. -/
theorem periodNodeOk_node4888 : periodNodeOk periodBounds152 4888 = true := by
  cega

/-- The node `a = 4889` passes its test. -/
theorem periodNodeOk_node4889 : periodNodeOk periodBounds152 4889 = true := by
  cega

/-- The node `a = 4890` passes its test. -/
theorem periodNodeOk_node4890 : periodNodeOk periodBounds152 4890 = true := by
  cega

/-- The node `a = 4891` passes its test. -/
theorem periodNodeOk_node4891 : periodNodeOk periodBounds152 4891 = true := by
  cega

/-- The node `a = 4892` passes its test. -/
theorem periodNodeOk_node4892 : periodNodeOk periodBounds152 4892 = true := by
  cega

/-- The node `a = 4893` passes its test. -/
theorem periodNodeOk_node4893 : periodNodeOk periodBounds152 4893 = true := by
  cega

/-- The node `a = 4894` passes its test. -/
theorem periodNodeOk_node4894 : periodNodeOk periodBounds152 4894 = true := by
  cega

/-- The node `a = 4895` passes its test. -/
theorem periodNodeOk_node4895 : periodNodeOk periodBounds152 4895 = true := by
  cega

/-- The nodes `4864 ≤ a ≤ 4895` pass their tests. -/
theorem periodNodeOk_block152 (a : ℕ) (h₁ : 4864 ≤ a) (h₂ : a < 4896) :
    periodNodeOk periodBounds152 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4864, periodNodeOk_node4865, periodNodeOk_node4866, periodNodeOk_node4867,
    periodNodeOk_node4868, periodNodeOk_node4869, periodNodeOk_node4870, periodNodeOk_node4871,
    periodNodeOk_node4872, periodNodeOk_node4873, periodNodeOk_node4874, periodNodeOk_node4875,
    periodNodeOk_node4876, periodNodeOk_node4877, periodNodeOk_node4878, periodNodeOk_node4879,
    periodNodeOk_node4880, periodNodeOk_node4881, periodNodeOk_node4882, periodNodeOk_node4883,
    periodNodeOk_node4884, periodNodeOk_node4885, periodNodeOk_node4886, periodNodeOk_node4887,
    periodNodeOk_node4888, periodNodeOk_node4889, periodNodeOk_node4890, periodNodeOk_node4891,
    periodNodeOk_node4892, periodNodeOk_node4893, periodNodeOk_node4894, periodNodeOk_node4895]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
