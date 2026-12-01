/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public meta import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms
import CAS.Numerics.Tactic

/-!
# The weights of the rows `832` to `863` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `832` to `863`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0832` to `forcingWeightA0863`, `forcingWeightB0832` to
  `forcingWeightB0863`: the stored numerators.
* `forcingWeight_check0832` to `forcingWeight_check0863`: the rows pass the test.
* `forcingWeightAs26`, `forcingWeightBs26`, `forcingWeights_check26`: the same as lists and
  one statement for the module.

## Relations

`orbitWeightCheck`, `orbitWeightA`, `orbitWeightB` are those of
`Exact/Transport/OrbitWeightPrograms.lean`; what a passed test proves is
`orbitWeights_le_of_check` (`Exact/Transport/OrbitWeights.lean`). `WeightSums.lean` collects the
38 modules.

## What stays open

Nothing here. Written by `Computation/Exact/generate-forcing-weights.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Transport

/-- The numerator over `2⁸⁰` of the weight `a` of the row `832`. Computed during
elaboration. -/
def forcingWeightA0832 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 832)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `832`. Computed during
elaboration. -/
def forcingWeightB0832 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 832)

/-- The stored weights of the row `832` pass the kernel test. -/
theorem forcingWeight_check0832 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 832 forcingWeightA0832
      forcingWeightB0832 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `833`. Computed during
elaboration. -/
def forcingWeightA0833 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 833)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `833`. Computed during
elaboration. -/
def forcingWeightB0833 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 833)

/-- The stored weights of the row `833` pass the kernel test. -/
theorem forcingWeight_check0833 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 833 forcingWeightA0833
      forcingWeightB0833 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `834`. Computed during
elaboration. -/
def forcingWeightA0834 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 834)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `834`. Computed during
elaboration. -/
def forcingWeightB0834 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 834)

/-- The stored weights of the row `834` pass the kernel test. -/
theorem forcingWeight_check0834 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 834 forcingWeightA0834
      forcingWeightB0834 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `835`. Computed during
elaboration. -/
def forcingWeightA0835 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 835)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `835`. Computed during
elaboration. -/
def forcingWeightB0835 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 835)

/-- The stored weights of the row `835` pass the kernel test. -/
theorem forcingWeight_check0835 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 835 forcingWeightA0835
      forcingWeightB0835 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `836`. Computed during
elaboration. -/
def forcingWeightA0836 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 836)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `836`. Computed during
elaboration. -/
def forcingWeightB0836 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 836)

/-- The stored weights of the row `836` pass the kernel test. -/
theorem forcingWeight_check0836 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 836 forcingWeightA0836
      forcingWeightB0836 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `837`. Computed during
elaboration. -/
def forcingWeightA0837 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 837)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `837`. Computed during
elaboration. -/
def forcingWeightB0837 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 837)

/-- The stored weights of the row `837` pass the kernel test. -/
theorem forcingWeight_check0837 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 837 forcingWeightA0837
      forcingWeightB0837 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `838`. Computed during
elaboration. -/
def forcingWeightA0838 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 838)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `838`. Computed during
elaboration. -/
def forcingWeightB0838 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 838)

/-- The stored weights of the row `838` pass the kernel test. -/
theorem forcingWeight_check0838 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 838 forcingWeightA0838
      forcingWeightB0838 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `839`. Computed during
elaboration. -/
def forcingWeightA0839 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 839)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `839`. Computed during
elaboration. -/
def forcingWeightB0839 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 839)

/-- The stored weights of the row `839` pass the kernel test. -/
theorem forcingWeight_check0839 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 839 forcingWeightA0839
      forcingWeightB0839 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `840`. Computed during
elaboration. -/
def forcingWeightA0840 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 840)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `840`. Computed during
elaboration. -/
def forcingWeightB0840 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 840)

/-- The stored weights of the row `840` pass the kernel test. -/
theorem forcingWeight_check0840 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 840 forcingWeightA0840
      forcingWeightB0840 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `841`. Computed during
elaboration. -/
def forcingWeightA0841 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 841)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `841`. Computed during
elaboration. -/
def forcingWeightB0841 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 841)

/-- The stored weights of the row `841` pass the kernel test. -/
theorem forcingWeight_check0841 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 841 forcingWeightA0841
      forcingWeightB0841 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `842`. Computed during
elaboration. -/
def forcingWeightA0842 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 842)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `842`. Computed during
elaboration. -/
def forcingWeightB0842 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 842)

/-- The stored weights of the row `842` pass the kernel test. -/
theorem forcingWeight_check0842 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 842 forcingWeightA0842
      forcingWeightB0842 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `843`. Computed during
elaboration. -/
def forcingWeightA0843 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 843)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `843`. Computed during
elaboration. -/
def forcingWeightB0843 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 843)

/-- The stored weights of the row `843` pass the kernel test. -/
theorem forcingWeight_check0843 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 843 forcingWeightA0843
      forcingWeightB0843 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `844`. Computed during
elaboration. -/
def forcingWeightA0844 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 844)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `844`. Computed during
elaboration. -/
def forcingWeightB0844 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 844)

/-- The stored weights of the row `844` pass the kernel test. -/
theorem forcingWeight_check0844 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 844 forcingWeightA0844
      forcingWeightB0844 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `845`. Computed during
elaboration. -/
def forcingWeightA0845 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 845)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `845`. Computed during
elaboration. -/
def forcingWeightB0845 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 845)

/-- The stored weights of the row `845` pass the kernel test. -/
theorem forcingWeight_check0845 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 845 forcingWeightA0845
      forcingWeightB0845 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `846`. Computed during
elaboration. -/
def forcingWeightA0846 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 846)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `846`. Computed during
elaboration. -/
def forcingWeightB0846 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 846)

/-- The stored weights of the row `846` pass the kernel test. -/
theorem forcingWeight_check0846 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 846 forcingWeightA0846
      forcingWeightB0846 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `847`. Computed during
elaboration. -/
def forcingWeightA0847 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 847)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `847`. Computed during
elaboration. -/
def forcingWeightB0847 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 847)

/-- The stored weights of the row `847` pass the kernel test. -/
theorem forcingWeight_check0847 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 847 forcingWeightA0847
      forcingWeightB0847 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `848`. Computed during
elaboration. -/
def forcingWeightA0848 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 848)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `848`. Computed during
elaboration. -/
def forcingWeightB0848 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 848)

/-- The stored weights of the row `848` pass the kernel test. -/
theorem forcingWeight_check0848 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 848 forcingWeightA0848
      forcingWeightB0848 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `849`. Computed during
elaboration. -/
def forcingWeightA0849 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 849)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `849`. Computed during
elaboration. -/
def forcingWeightB0849 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 849)

/-- The stored weights of the row `849` pass the kernel test. -/
theorem forcingWeight_check0849 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 849 forcingWeightA0849
      forcingWeightB0849 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `850`. Computed during
elaboration. -/
def forcingWeightA0850 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 850)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `850`. Computed during
elaboration. -/
def forcingWeightB0850 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 850)

/-- The stored weights of the row `850` pass the kernel test. -/
theorem forcingWeight_check0850 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 850 forcingWeightA0850
      forcingWeightB0850 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `851`. Computed during
elaboration. -/
def forcingWeightA0851 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 851)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `851`. Computed during
elaboration. -/
def forcingWeightB0851 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 851)

/-- The stored weights of the row `851` pass the kernel test. -/
theorem forcingWeight_check0851 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 851 forcingWeightA0851
      forcingWeightB0851 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `852`. Computed during
elaboration. -/
def forcingWeightA0852 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 852)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `852`. Computed during
elaboration. -/
def forcingWeightB0852 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 852)

/-- The stored weights of the row `852` pass the kernel test. -/
theorem forcingWeight_check0852 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 852 forcingWeightA0852
      forcingWeightB0852 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `853`. Computed during
elaboration. -/
def forcingWeightA0853 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 853)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `853`. Computed during
elaboration. -/
def forcingWeightB0853 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 853)

/-- The stored weights of the row `853` pass the kernel test. -/
theorem forcingWeight_check0853 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 853 forcingWeightA0853
      forcingWeightB0853 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `854`. Computed during
elaboration. -/
def forcingWeightA0854 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 854)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `854`. Computed during
elaboration. -/
def forcingWeightB0854 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 854)

/-- The stored weights of the row `854` pass the kernel test. -/
theorem forcingWeight_check0854 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 854 forcingWeightA0854
      forcingWeightB0854 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `855`. Computed during
elaboration. -/
def forcingWeightA0855 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 855)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `855`. Computed during
elaboration. -/
def forcingWeightB0855 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 855)

/-- The stored weights of the row `855` pass the kernel test. -/
theorem forcingWeight_check0855 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 855 forcingWeightA0855
      forcingWeightB0855 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `856`. Computed during
elaboration. -/
def forcingWeightA0856 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 856)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `856`. Computed during
elaboration. -/
def forcingWeightB0856 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 856)

/-- The stored weights of the row `856` pass the kernel test. -/
theorem forcingWeight_check0856 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 856 forcingWeightA0856
      forcingWeightB0856 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `857`. Computed during
elaboration. -/
def forcingWeightA0857 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 857)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `857`. Computed during
elaboration. -/
def forcingWeightB0857 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 857)

/-- The stored weights of the row `857` pass the kernel test. -/
theorem forcingWeight_check0857 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 857 forcingWeightA0857
      forcingWeightB0857 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `858`. Computed during
elaboration. -/
def forcingWeightA0858 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 858)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `858`. Computed during
elaboration. -/
def forcingWeightB0858 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 858)

/-- The stored weights of the row `858` pass the kernel test. -/
theorem forcingWeight_check0858 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 858 forcingWeightA0858
      forcingWeightB0858 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `859`. Computed during
elaboration. -/
def forcingWeightA0859 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 859)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `859`. Computed during
elaboration. -/
def forcingWeightB0859 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 859)

/-- The stored weights of the row `859` pass the kernel test. -/
theorem forcingWeight_check0859 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 859 forcingWeightA0859
      forcingWeightB0859 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `860`. Computed during
elaboration. -/
def forcingWeightA0860 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 860)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `860`. Computed during
elaboration. -/
def forcingWeightB0860 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 860)

/-- The stored weights of the row `860` pass the kernel test. -/
theorem forcingWeight_check0860 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 860 forcingWeightA0860
      forcingWeightB0860 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `861`. Computed during
elaboration. -/
def forcingWeightA0861 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 861)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `861`. Computed during
elaboration. -/
def forcingWeightB0861 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 861)

/-- The stored weights of the row `861` pass the kernel test. -/
theorem forcingWeight_check0861 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 861 forcingWeightA0861
      forcingWeightB0861 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `862`. Computed during
elaboration. -/
def forcingWeightA0862 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 862)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `862`. Computed during
elaboration. -/
def forcingWeightB0862 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 862)

/-- The stored weights of the row `862` pass the kernel test. -/
theorem forcingWeight_check0862 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 862 forcingWeightA0862
      forcingWeightB0862 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `863`. Computed during
elaboration. -/
def forcingWeightA0863 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 863)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `863`. Computed during
elaboration. -/
def forcingWeightB0863 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 863)

/-- The stored weights of the row `863` pass the kernel test. -/
theorem forcingWeight_check0863 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 863 forcingWeightA0863
      forcingWeightB0863 = true := by
  cega

/-- The stored numerators `a` of the rows `832` to `863`. -/
def forcingWeightAs26 : List ℕ := [
  forcingWeightA0832, forcingWeightA0833, forcingWeightA0834, forcingWeightA0835,
  forcingWeightA0836, forcingWeightA0837, forcingWeightA0838, forcingWeightA0839,
  forcingWeightA0840, forcingWeightA0841, forcingWeightA0842, forcingWeightA0843,
  forcingWeightA0844, forcingWeightA0845, forcingWeightA0846, forcingWeightA0847,
  forcingWeightA0848, forcingWeightA0849, forcingWeightA0850, forcingWeightA0851,
  forcingWeightA0852, forcingWeightA0853, forcingWeightA0854, forcingWeightA0855,
  forcingWeightA0856, forcingWeightA0857, forcingWeightA0858, forcingWeightA0859,
  forcingWeightA0860, forcingWeightA0861, forcingWeightA0862, forcingWeightA0863]

/-- The stored numerators `b` of the rows `832` to `863`. -/
def forcingWeightBs26 : List ℕ := [
  forcingWeightB0832, forcingWeightB0833, forcingWeightB0834, forcingWeightB0835,
  forcingWeightB0836, forcingWeightB0837, forcingWeightB0838, forcingWeightB0839,
  forcingWeightB0840, forcingWeightB0841, forcingWeightB0842, forcingWeightB0843,
  forcingWeightB0844, forcingWeightB0845, forcingWeightB0846, forcingWeightB0847,
  forcingWeightB0848, forcingWeightB0849, forcingWeightB0850, forcingWeightB0851,
  forcingWeightB0852, forcingWeightB0853, forcingWeightB0854, forcingWeightB0855,
  forcingWeightB0856, forcingWeightB0857, forcingWeightB0858, forcingWeightB0859,
  forcingWeightB0860, forcingWeightB0861, forcingWeightB0862, forcingWeightB0863]

/-- The rows `832` to `863` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check26 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (832 + r)
      (forcingWeightAs26.getD r 0) (forcingWeightBs26.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0832
  · exact forcingWeight_check0833
  · exact forcingWeight_check0834
  · exact forcingWeight_check0835
  · exact forcingWeight_check0836
  · exact forcingWeight_check0837
  · exact forcingWeight_check0838
  · exact forcingWeight_check0839
  · exact forcingWeight_check0840
  · exact forcingWeight_check0841
  · exact forcingWeight_check0842
  · exact forcingWeight_check0843
  · exact forcingWeight_check0844
  · exact forcingWeight_check0845
  · exact forcingWeight_check0846
  · exact forcingWeight_check0847
  · exact forcingWeight_check0848
  · exact forcingWeight_check0849
  · exact forcingWeight_check0850
  · exact forcingWeight_check0851
  · exact forcingWeight_check0852
  · exact forcingWeight_check0853
  · exact forcingWeight_check0854
  · exact forcingWeight_check0855
  · exact forcingWeight_check0856
  · exact forcingWeight_check0857
  · exact forcingWeight_check0858
  · exact forcingWeight_check0859
  · exact forcingWeight_check0860
  · exact forcingWeight_check0861
  · exact forcingWeight_check0862
  · exact forcingWeight_check0863

end NavierStokes.Nonuniqueness.Exact.November
