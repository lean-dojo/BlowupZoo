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
# The weights of the rows `864` to `895` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `864` to `895`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0864` to `forcingWeightA0895`, `forcingWeightB0864` to
  `forcingWeightB0895`: the stored numerators.
* `forcingWeight_check0864` to `forcingWeight_check0895`: the rows pass the test.
* `forcingWeightAs27`, `forcingWeightBs27`, `forcingWeights_check27`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `864`. Computed during
elaboration. -/
def forcingWeightA0864 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 864)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `864`. Computed during
elaboration. -/
def forcingWeightB0864 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 864)

/-- The stored weights of the row `864` pass the kernel test. -/
theorem forcingWeight_check0864 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 864 forcingWeightA0864
      forcingWeightB0864 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `865`. Computed during
elaboration. -/
def forcingWeightA0865 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 865)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `865`. Computed during
elaboration. -/
def forcingWeightB0865 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 865)

/-- The stored weights of the row `865` pass the kernel test. -/
theorem forcingWeight_check0865 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 865 forcingWeightA0865
      forcingWeightB0865 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `866`. Computed during
elaboration. -/
def forcingWeightA0866 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 866)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `866`. Computed during
elaboration. -/
def forcingWeightB0866 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 866)

/-- The stored weights of the row `866` pass the kernel test. -/
theorem forcingWeight_check0866 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 866 forcingWeightA0866
      forcingWeightB0866 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `867`. Computed during
elaboration. -/
def forcingWeightA0867 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 867)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `867`. Computed during
elaboration. -/
def forcingWeightB0867 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 867)

/-- The stored weights of the row `867` pass the kernel test. -/
theorem forcingWeight_check0867 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 867 forcingWeightA0867
      forcingWeightB0867 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `868`. Computed during
elaboration. -/
def forcingWeightA0868 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 868)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `868`. Computed during
elaboration. -/
def forcingWeightB0868 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 868)

/-- The stored weights of the row `868` pass the kernel test. -/
theorem forcingWeight_check0868 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 868 forcingWeightA0868
      forcingWeightB0868 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `869`. Computed during
elaboration. -/
def forcingWeightA0869 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 869)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `869`. Computed during
elaboration. -/
def forcingWeightB0869 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 869)

/-- The stored weights of the row `869` pass the kernel test. -/
theorem forcingWeight_check0869 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 869 forcingWeightA0869
      forcingWeightB0869 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `870`. Computed during
elaboration. -/
def forcingWeightA0870 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 870)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `870`. Computed during
elaboration. -/
def forcingWeightB0870 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 870)

/-- The stored weights of the row `870` pass the kernel test. -/
theorem forcingWeight_check0870 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 870 forcingWeightA0870
      forcingWeightB0870 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `871`. Computed during
elaboration. -/
def forcingWeightA0871 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 871)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `871`. Computed during
elaboration. -/
def forcingWeightB0871 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 871)

/-- The stored weights of the row `871` pass the kernel test. -/
theorem forcingWeight_check0871 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 871 forcingWeightA0871
      forcingWeightB0871 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `872`. Computed during
elaboration. -/
def forcingWeightA0872 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 872)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `872`. Computed during
elaboration. -/
def forcingWeightB0872 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 872)

/-- The stored weights of the row `872` pass the kernel test. -/
theorem forcingWeight_check0872 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 872 forcingWeightA0872
      forcingWeightB0872 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `873`. Computed during
elaboration. -/
def forcingWeightA0873 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 873)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `873`. Computed during
elaboration. -/
def forcingWeightB0873 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 873)

/-- The stored weights of the row `873` pass the kernel test. -/
theorem forcingWeight_check0873 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 873 forcingWeightA0873
      forcingWeightB0873 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `874`. Computed during
elaboration. -/
def forcingWeightA0874 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 874)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `874`. Computed during
elaboration. -/
def forcingWeightB0874 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 874)

/-- The stored weights of the row `874` pass the kernel test. -/
theorem forcingWeight_check0874 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 874 forcingWeightA0874
      forcingWeightB0874 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `875`. Computed during
elaboration. -/
def forcingWeightA0875 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 875)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `875`. Computed during
elaboration. -/
def forcingWeightB0875 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 875)

/-- The stored weights of the row `875` pass the kernel test. -/
theorem forcingWeight_check0875 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 875 forcingWeightA0875
      forcingWeightB0875 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `876`. Computed during
elaboration. -/
def forcingWeightA0876 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 876)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `876`. Computed during
elaboration. -/
def forcingWeightB0876 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 876)

/-- The stored weights of the row `876` pass the kernel test. -/
theorem forcingWeight_check0876 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 876 forcingWeightA0876
      forcingWeightB0876 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `877`. Computed during
elaboration. -/
def forcingWeightA0877 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 877)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `877`. Computed during
elaboration. -/
def forcingWeightB0877 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 877)

/-- The stored weights of the row `877` pass the kernel test. -/
theorem forcingWeight_check0877 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 877 forcingWeightA0877
      forcingWeightB0877 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `878`. Computed during
elaboration. -/
def forcingWeightA0878 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 878)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `878`. Computed during
elaboration. -/
def forcingWeightB0878 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 878)

/-- The stored weights of the row `878` pass the kernel test. -/
theorem forcingWeight_check0878 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 878 forcingWeightA0878
      forcingWeightB0878 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `879`. Computed during
elaboration. -/
def forcingWeightA0879 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 879)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `879`. Computed during
elaboration. -/
def forcingWeightB0879 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 879)

/-- The stored weights of the row `879` pass the kernel test. -/
theorem forcingWeight_check0879 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 879 forcingWeightA0879
      forcingWeightB0879 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `880`. Computed during
elaboration. -/
def forcingWeightA0880 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 880)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `880`. Computed during
elaboration. -/
def forcingWeightB0880 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 880)

/-- The stored weights of the row `880` pass the kernel test. -/
theorem forcingWeight_check0880 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 880 forcingWeightA0880
      forcingWeightB0880 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `881`. Computed during
elaboration. -/
def forcingWeightA0881 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 881)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `881`. Computed during
elaboration. -/
def forcingWeightB0881 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 881)

/-- The stored weights of the row `881` pass the kernel test. -/
theorem forcingWeight_check0881 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 881 forcingWeightA0881
      forcingWeightB0881 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `882`. Computed during
elaboration. -/
def forcingWeightA0882 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 882)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `882`. Computed during
elaboration. -/
def forcingWeightB0882 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 882)

/-- The stored weights of the row `882` pass the kernel test. -/
theorem forcingWeight_check0882 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 882 forcingWeightA0882
      forcingWeightB0882 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `883`. Computed during
elaboration. -/
def forcingWeightA0883 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 883)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `883`. Computed during
elaboration. -/
def forcingWeightB0883 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 883)

/-- The stored weights of the row `883` pass the kernel test. -/
theorem forcingWeight_check0883 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 883 forcingWeightA0883
      forcingWeightB0883 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `884`. Computed during
elaboration. -/
def forcingWeightA0884 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 884)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `884`. Computed during
elaboration. -/
def forcingWeightB0884 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 884)

/-- The stored weights of the row `884` pass the kernel test. -/
theorem forcingWeight_check0884 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 884 forcingWeightA0884
      forcingWeightB0884 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `885`. Computed during
elaboration. -/
def forcingWeightA0885 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 885)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `885`. Computed during
elaboration. -/
def forcingWeightB0885 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 885)

/-- The stored weights of the row `885` pass the kernel test. -/
theorem forcingWeight_check0885 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 885 forcingWeightA0885
      forcingWeightB0885 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `886`. Computed during
elaboration. -/
def forcingWeightA0886 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 886)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `886`. Computed during
elaboration. -/
def forcingWeightB0886 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 886)

/-- The stored weights of the row `886` pass the kernel test. -/
theorem forcingWeight_check0886 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 886 forcingWeightA0886
      forcingWeightB0886 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `887`. Computed during
elaboration. -/
def forcingWeightA0887 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 887)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `887`. Computed during
elaboration. -/
def forcingWeightB0887 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 887)

/-- The stored weights of the row `887` pass the kernel test. -/
theorem forcingWeight_check0887 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 887 forcingWeightA0887
      forcingWeightB0887 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `888`. Computed during
elaboration. -/
def forcingWeightA0888 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 888)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `888`. Computed during
elaboration. -/
def forcingWeightB0888 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 888)

/-- The stored weights of the row `888` pass the kernel test. -/
theorem forcingWeight_check0888 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 888 forcingWeightA0888
      forcingWeightB0888 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `889`. Computed during
elaboration. -/
def forcingWeightA0889 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 889)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `889`. Computed during
elaboration. -/
def forcingWeightB0889 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 889)

/-- The stored weights of the row `889` pass the kernel test. -/
theorem forcingWeight_check0889 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 889 forcingWeightA0889
      forcingWeightB0889 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `890`. Computed during
elaboration. -/
def forcingWeightA0890 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 890)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `890`. Computed during
elaboration. -/
def forcingWeightB0890 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 890)

/-- The stored weights of the row `890` pass the kernel test. -/
theorem forcingWeight_check0890 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 890 forcingWeightA0890
      forcingWeightB0890 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `891`. Computed during
elaboration. -/
def forcingWeightA0891 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 891)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `891`. Computed during
elaboration. -/
def forcingWeightB0891 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 891)

/-- The stored weights of the row `891` pass the kernel test. -/
theorem forcingWeight_check0891 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 891 forcingWeightA0891
      forcingWeightB0891 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `892`. Computed during
elaboration. -/
def forcingWeightA0892 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 892)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `892`. Computed during
elaboration. -/
def forcingWeightB0892 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 892)

/-- The stored weights of the row `892` pass the kernel test. -/
theorem forcingWeight_check0892 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 892 forcingWeightA0892
      forcingWeightB0892 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `893`. Computed during
elaboration. -/
def forcingWeightA0893 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 893)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `893`. Computed during
elaboration. -/
def forcingWeightB0893 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 893)

/-- The stored weights of the row `893` pass the kernel test. -/
theorem forcingWeight_check0893 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 893 forcingWeightA0893
      forcingWeightB0893 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `894`. Computed during
elaboration. -/
def forcingWeightA0894 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 894)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `894`. Computed during
elaboration. -/
def forcingWeightB0894 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 894)

/-- The stored weights of the row `894` pass the kernel test. -/
theorem forcingWeight_check0894 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 894 forcingWeightA0894
      forcingWeightB0894 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `895`. Computed during
elaboration. -/
def forcingWeightA0895 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 895)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `895`. Computed during
elaboration. -/
def forcingWeightB0895 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 895)

/-- The stored weights of the row `895` pass the kernel test. -/
theorem forcingWeight_check0895 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 895 forcingWeightA0895
      forcingWeightB0895 = true := by
  cega

/-- The stored numerators `a` of the rows `864` to `895`. -/
def forcingWeightAs27 : List ℕ := [
  forcingWeightA0864, forcingWeightA0865, forcingWeightA0866, forcingWeightA0867,
  forcingWeightA0868, forcingWeightA0869, forcingWeightA0870, forcingWeightA0871,
  forcingWeightA0872, forcingWeightA0873, forcingWeightA0874, forcingWeightA0875,
  forcingWeightA0876, forcingWeightA0877, forcingWeightA0878, forcingWeightA0879,
  forcingWeightA0880, forcingWeightA0881, forcingWeightA0882, forcingWeightA0883,
  forcingWeightA0884, forcingWeightA0885, forcingWeightA0886, forcingWeightA0887,
  forcingWeightA0888, forcingWeightA0889, forcingWeightA0890, forcingWeightA0891,
  forcingWeightA0892, forcingWeightA0893, forcingWeightA0894, forcingWeightA0895]

/-- The stored numerators `b` of the rows `864` to `895`. -/
def forcingWeightBs27 : List ℕ := [
  forcingWeightB0864, forcingWeightB0865, forcingWeightB0866, forcingWeightB0867,
  forcingWeightB0868, forcingWeightB0869, forcingWeightB0870, forcingWeightB0871,
  forcingWeightB0872, forcingWeightB0873, forcingWeightB0874, forcingWeightB0875,
  forcingWeightB0876, forcingWeightB0877, forcingWeightB0878, forcingWeightB0879,
  forcingWeightB0880, forcingWeightB0881, forcingWeightB0882, forcingWeightB0883,
  forcingWeightB0884, forcingWeightB0885, forcingWeightB0886, forcingWeightB0887,
  forcingWeightB0888, forcingWeightB0889, forcingWeightB0890, forcingWeightB0891,
  forcingWeightB0892, forcingWeightB0893, forcingWeightB0894, forcingWeightB0895]

/-- The rows `864` to `895` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check27 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (864 + r)
      (forcingWeightAs27.getD r 0) (forcingWeightBs27.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0864
  · exact forcingWeight_check0865
  · exact forcingWeight_check0866
  · exact forcingWeight_check0867
  · exact forcingWeight_check0868
  · exact forcingWeight_check0869
  · exact forcingWeight_check0870
  · exact forcingWeight_check0871
  · exact forcingWeight_check0872
  · exact forcingWeight_check0873
  · exact forcingWeight_check0874
  · exact forcingWeight_check0875
  · exact forcingWeight_check0876
  · exact forcingWeight_check0877
  · exact forcingWeight_check0878
  · exact forcingWeight_check0879
  · exact forcingWeight_check0880
  · exact forcingWeight_check0881
  · exact forcingWeight_check0882
  · exact forcingWeight_check0883
  · exact forcingWeight_check0884
  · exact forcingWeight_check0885
  · exact forcingWeight_check0886
  · exact forcingWeight_check0887
  · exact forcingWeight_check0888
  · exact forcingWeight_check0889
  · exact forcingWeight_check0890
  · exact forcingWeight_check0891
  · exact forcingWeight_check0892
  · exact forcingWeight_check0893
  · exact forcingWeight_check0894
  · exact forcingWeight_check0895

end NavierStokes.Nonuniqueness.Exact.November
