/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes14
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 832 to 863 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `832 ≤ a ≤ 863`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `14` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds26`: the stored words of the 32 nodes.
* `periodNodeOk_node832` to `periodNodeOk_node863`: one node each.
* `periodNodeOk_block26`: the 32 nodes together.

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

/-- The stored words of the nodes `832` to `863`: four words of 64 bits a node, a node a line. -/
def periodBounds26 : List ℕ := [
  0x0004eeef54fccc50, 0x0004eeef55095fe9, 0x000b29fd27968a39, 0x00002db09f8ca23d,
  0x0004e80d9a9381ca, 0x0004e80d9aa01562, 0x000ba4dd90b716f3, 0x00002fd85f1f041b,
  0x0004dfd3e09066c7, 0x0004dfd3e09cfa5f, 0x000c23cf90eb4eb5, 0x0000321b766a5c75,
  0x0004d645181b3b2d, 0x0004d6451827cec5, 0x000ca6d8fde7c5d7, 0x0000347ad680c066,
  0x0004cb64dec87fb1, 0x0004cb64ded51349, 0x000d2dfcf90b6ab4, 0x000036f7721fb815,
  0x0004bf37a845cad2, 0x0004bf37a8525e6a, 0x000db93bb23912fd, 0x000039923d6f5181,
  0x0004b1c2f7799cc3, 0x0004b1c2f786305b, 0x000e48922953ff69, 0x00003c4c2dc32a6a,
  0x0004a30d99a72cc4, 0x0004a30d99b3c05c, 0x000edbf9eeba9789, 0x00003f26395ea0d9,
  0x0004931fd57f5149, 0x0004931fd58be4e1, 0x000f7368e3294914, 0x00004221573d7746,
  0x000482038293ac0a, 0x0004820382a03fa2, 0x00100ed0f77dfba8, 0x0000453e7ee23ee1,
  0x00046fc402c85b03, 0x00046fc402d4ee9b, 0x0010ae1fece2c153, 0x0000487ea82bc83a,
  0x00045c6e1dede8e1, 0x00045c6e1dfa7c79, 0x0011513f15f46574, 0x00004be2cb32b506,
  0x0004480fc61777af, 0x0004480fc6240b47, 0x0011f81319875d59, 0x00004f6be03015c4,
  0x000432b7d009aa1e, 0x000432b7d0163db6, 0x0012a27bb7bbb286, 0x0000531adf6dcebf,
  0x00041c75ad315ddd, 0x00041c75ad3df175, 0x00135053921f15cc, 0x000056f0c1415aff,
  0x000405593385d323, 0x00040559339266bc, 0x0014016ff7ab9f5f, 0x00005aee7e1170e5,
  0x0003ed727be78dd4, 0x0003ed727bf4216c, 0x0014b5a0b581d0a6, 0x00005f150e670c84,
  0x0003d4d1d9ec0a7d, 0x0003d4d1d9f89e15, 0x00156cafed4cf1bb, 0x000063656b0a74a4,
  0x0003bb87e9ece9f0, 0x0003bb87e9f97d88, 0x00162661f2514185, 0x000067e08d2ce6ba,
  0x0003a1a5ad0314b7, 0x0003a1a5ad0fa84f, 0x0016e2752e32e640, 0x00006c876e9fa920,
  0x0003873ca776bc59, 0x0003873ca7834ff2, 0x0017a0a20e923821, 0x0000715b0a1943a4,
  0x00036c5ef5c2f1ce, 0x00036c5ef5cf8566, 0x0018609afca51355, 0x0000765c5b898406,
  0x0003511f4e9ffc85, 0x0003511f4eac901e, 0x0019220c5ffc8d2e, 0x00007b8c607cb797,
  0x00033590ed045ea3, 0x00033590ed10f23b, 0x0019e49cadaa1dec, 0x000080ec188e2672,
  0x000319c7629cd219, 0x000319c762a965b1, 0x001aa7ec84f6ab88, 0x0000867c85e96567,
  0x0002fdd6588cca58, 0x0002fdd658995df0, 0x001b6b96dad8c859, 0x00008c3eadd98db8,
  0x0002e1d1481d4a96, 0x0002e1d14829de2e, 0x001c2f31354df8a2, 0x000092339964e193,
  0x0002c5cb367d8cee, 0x0002c5cb368a2086, 0x001cf24bf7ad11f6, 0x0000985c55f2e64f,
  0x0002a9d67d9f15e5, 0x0002a9d67daba97d, 0x001db472c0f5b2f1, 0x00009eb9f5fa91a0,
  0x00028e04a8e6a13c, 0x00028e04a8f334d4, 0x001e752cdd0a40ef, 0x0000a54d91b5cfa5,
  0x0002726667c68588, 0x0002726667d31920, 0x001f33fdc9a6427a, 0x0000ac1847d760e4,
  0x0002570b938053f7, 0x0002570b938ce78f, 0x001ff065cfc1b20b, 0x0000b31b3e3fcfa3]

/-- The node `a = 832` passes its test. -/
theorem periodNodeOk_node832 : periodNodeOk periodBounds26 832 = true := by
  cega

/-- The node `a = 833` passes its test. -/
theorem periodNodeOk_node833 : periodNodeOk periodBounds26 833 = true := by
  cega

/-- The node `a = 834` passes its test. -/
theorem periodNodeOk_node834 : periodNodeOk periodBounds26 834 = true := by
  cega

/-- The node `a = 835` passes its test. -/
theorem periodNodeOk_node835 : periodNodeOk periodBounds26 835 = true := by
  cega

/-- The node `a = 836` passes its test. -/
theorem periodNodeOk_node836 : periodNodeOk periodBounds26 836 = true := by
  cega

/-- The node `a = 837` passes its test. -/
theorem periodNodeOk_node837 : periodNodeOk periodBounds26 837 = true := by
  cega

/-- The node `a = 838` passes its test. -/
theorem periodNodeOk_node838 : periodNodeOk periodBounds26 838 = true := by
  cega

/-- The node `a = 839` passes its test. -/
theorem periodNodeOk_node839 : periodNodeOk periodBounds26 839 = true := by
  cega

/-- The node `a = 840` passes its test. -/
theorem periodNodeOk_node840 : periodNodeOk periodBounds26 840 = true := by
  cega

/-- The node `a = 841` passes its test. -/
theorem periodNodeOk_node841 : periodNodeOk periodBounds26 841 = true := by
  cega

/-- The node `a = 842` passes its test. -/
theorem periodNodeOk_node842 : periodNodeOk periodBounds26 842 = true := by
  cega

/-- The node `a = 843` passes its test. -/
theorem periodNodeOk_node843 : periodNodeOk periodBounds26 843 = true := by
  cega

/-- The node `a = 844` passes its test. -/
theorem periodNodeOk_node844 : periodNodeOk periodBounds26 844 = true := by
  cega

/-- The node `a = 845` passes its test. -/
theorem periodNodeOk_node845 : periodNodeOk periodBounds26 845 = true := by
  cega

/-- The node `a = 846` passes its test. -/
theorem periodNodeOk_node846 : periodNodeOk periodBounds26 846 = true := by
  cega

/-- The node `a = 847` passes its test. -/
theorem periodNodeOk_node847 : periodNodeOk periodBounds26 847 = true := by
  cega

/-- The node `a = 848` passes its test. -/
theorem periodNodeOk_node848 : periodNodeOk periodBounds26 848 = true := by
  cega

/-- The node `a = 849` passes its test. -/
theorem periodNodeOk_node849 : periodNodeOk periodBounds26 849 = true := by
  cega

/-- The node `a = 850` passes its test. -/
theorem periodNodeOk_node850 : periodNodeOk periodBounds26 850 = true := by
  cega

/-- The node `a = 851` passes its test. -/
theorem periodNodeOk_node851 : periodNodeOk periodBounds26 851 = true := by
  cega

/-- The node `a = 852` passes its test. -/
theorem periodNodeOk_node852 : periodNodeOk periodBounds26 852 = true := by
  cega

/-- The node `a = 853` passes its test. -/
theorem periodNodeOk_node853 : periodNodeOk periodBounds26 853 = true := by
  cega

/-- The node `a = 854` passes its test. -/
theorem periodNodeOk_node854 : periodNodeOk periodBounds26 854 = true := by
  cega

/-- The node `a = 855` passes its test. -/
theorem periodNodeOk_node855 : periodNodeOk periodBounds26 855 = true := by
  cega

/-- The node `a = 856` passes its test. -/
theorem periodNodeOk_node856 : periodNodeOk periodBounds26 856 = true := by
  cega

/-- The node `a = 857` passes its test. -/
theorem periodNodeOk_node857 : periodNodeOk periodBounds26 857 = true := by
  cega

/-- The node `a = 858` passes its test. -/
theorem periodNodeOk_node858 : periodNodeOk periodBounds26 858 = true := by
  cega

/-- The node `a = 859` passes its test. -/
theorem periodNodeOk_node859 : periodNodeOk periodBounds26 859 = true := by
  cega

/-- The node `a = 860` passes its test. -/
theorem periodNodeOk_node860 : periodNodeOk periodBounds26 860 = true := by
  cega

/-- The node `a = 861` passes its test. -/
theorem periodNodeOk_node861 : periodNodeOk periodBounds26 861 = true := by
  cega

/-- The node `a = 862` passes its test. -/
theorem periodNodeOk_node862 : periodNodeOk periodBounds26 862 = true := by
  cega

/-- The node `a = 863` passes its test. -/
theorem periodNodeOk_node863 : periodNodeOk periodBounds26 863 = true := by
  cega

/-- The nodes `832 ≤ a ≤ 863` pass their tests. -/
theorem periodNodeOk_block26 (a : ℕ) (h₁ : 832 ≤ a) (h₂ : a < 864) :
    periodNodeOk periodBounds26 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node832, periodNodeOk_node833, periodNodeOk_node834, periodNodeOk_node835,
    periodNodeOk_node836, periodNodeOk_node837, periodNodeOk_node838, periodNodeOk_node839,
    periodNodeOk_node840, periodNodeOk_node841, periodNodeOk_node842, periodNodeOk_node843,
    periodNodeOk_node844, periodNodeOk_node845, periodNodeOk_node846, periodNodeOk_node847,
    periodNodeOk_node848, periodNodeOk_node849, periodNodeOk_node850, periodNodeOk_node851,
    periodNodeOk_node852, periodNodeOk_node853, periodNodeOk_node854, periodNodeOk_node855,
    periodNodeOk_node856, periodNodeOk_node857, periodNodeOk_node858, periodNodeOk_node859,
    periodNodeOk_node860, periodNodeOk_node861, periodNodeOk_node862, periodNodeOk_node863]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
