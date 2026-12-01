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
# The weights of the rows `960` to `991` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `960` to `991`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0960` to `forcingWeightA0991`, `forcingWeightB0960` to
  `forcingWeightB0991`: the stored numerators.
* `forcingWeight_check0960` to `forcingWeight_check0991`: the rows pass the test.
* `forcingWeightAs30`, `forcingWeightBs30`, `forcingWeights_check30`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `960`. Computed during
elaboration. -/
def forcingWeightA0960 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 960)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `960`. Computed during
elaboration. -/
def forcingWeightB0960 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 960)

/-- The stored weights of the row `960` pass the kernel test. -/
theorem forcingWeight_check0960 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 960 forcingWeightA0960
      forcingWeightB0960 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `961`. Computed during
elaboration. -/
def forcingWeightA0961 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 961)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `961`. Computed during
elaboration. -/
def forcingWeightB0961 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 961)

/-- The stored weights of the row `961` pass the kernel test. -/
theorem forcingWeight_check0961 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 961 forcingWeightA0961
      forcingWeightB0961 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `962`. Computed during
elaboration. -/
def forcingWeightA0962 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 962)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `962`. Computed during
elaboration. -/
def forcingWeightB0962 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 962)

/-- The stored weights of the row `962` pass the kernel test. -/
theorem forcingWeight_check0962 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 962 forcingWeightA0962
      forcingWeightB0962 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `963`. Computed during
elaboration. -/
def forcingWeightA0963 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 963)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `963`. Computed during
elaboration. -/
def forcingWeightB0963 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 963)

/-- The stored weights of the row `963` pass the kernel test. -/
theorem forcingWeight_check0963 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 963 forcingWeightA0963
      forcingWeightB0963 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `964`. Computed during
elaboration. -/
def forcingWeightA0964 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 964)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `964`. Computed during
elaboration. -/
def forcingWeightB0964 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 964)

/-- The stored weights of the row `964` pass the kernel test. -/
theorem forcingWeight_check0964 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 964 forcingWeightA0964
      forcingWeightB0964 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `965`. Computed during
elaboration. -/
def forcingWeightA0965 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 965)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `965`. Computed during
elaboration. -/
def forcingWeightB0965 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 965)

/-- The stored weights of the row `965` pass the kernel test. -/
theorem forcingWeight_check0965 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 965 forcingWeightA0965
      forcingWeightB0965 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `966`. Computed during
elaboration. -/
def forcingWeightA0966 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 966)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `966`. Computed during
elaboration. -/
def forcingWeightB0966 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 966)

/-- The stored weights of the row `966` pass the kernel test. -/
theorem forcingWeight_check0966 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 966 forcingWeightA0966
      forcingWeightB0966 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `967`. Computed during
elaboration. -/
def forcingWeightA0967 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 967)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `967`. Computed during
elaboration. -/
def forcingWeightB0967 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 967)

/-- The stored weights of the row `967` pass the kernel test. -/
theorem forcingWeight_check0967 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 967 forcingWeightA0967
      forcingWeightB0967 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `968`. Computed during
elaboration. -/
def forcingWeightA0968 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 968)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `968`. Computed during
elaboration. -/
def forcingWeightB0968 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 968)

/-- The stored weights of the row `968` pass the kernel test. -/
theorem forcingWeight_check0968 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 968 forcingWeightA0968
      forcingWeightB0968 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `969`. Computed during
elaboration. -/
def forcingWeightA0969 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 969)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `969`. Computed during
elaboration. -/
def forcingWeightB0969 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 969)

/-- The stored weights of the row `969` pass the kernel test. -/
theorem forcingWeight_check0969 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 969 forcingWeightA0969
      forcingWeightB0969 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `970`. Computed during
elaboration. -/
def forcingWeightA0970 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 970)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `970`. Computed during
elaboration. -/
def forcingWeightB0970 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 970)

/-- The stored weights of the row `970` pass the kernel test. -/
theorem forcingWeight_check0970 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 970 forcingWeightA0970
      forcingWeightB0970 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `971`. Computed during
elaboration. -/
def forcingWeightA0971 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 971)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `971`. Computed during
elaboration. -/
def forcingWeightB0971 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 971)

/-- The stored weights of the row `971` pass the kernel test. -/
theorem forcingWeight_check0971 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 971 forcingWeightA0971
      forcingWeightB0971 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `972`. Computed during
elaboration. -/
def forcingWeightA0972 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 972)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `972`. Computed during
elaboration. -/
def forcingWeightB0972 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 972)

/-- The stored weights of the row `972` pass the kernel test. -/
theorem forcingWeight_check0972 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 972 forcingWeightA0972
      forcingWeightB0972 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `973`. Computed during
elaboration. -/
def forcingWeightA0973 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 973)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `973`. Computed during
elaboration. -/
def forcingWeightB0973 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 973)

/-- The stored weights of the row `973` pass the kernel test. -/
theorem forcingWeight_check0973 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 973 forcingWeightA0973
      forcingWeightB0973 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `974`. Computed during
elaboration. -/
def forcingWeightA0974 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 974)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `974`. Computed during
elaboration. -/
def forcingWeightB0974 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 974)

/-- The stored weights of the row `974` pass the kernel test. -/
theorem forcingWeight_check0974 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 974 forcingWeightA0974
      forcingWeightB0974 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `975`. Computed during
elaboration. -/
def forcingWeightA0975 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 975)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `975`. Computed during
elaboration. -/
def forcingWeightB0975 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 975)

/-- The stored weights of the row `975` pass the kernel test. -/
theorem forcingWeight_check0975 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 975 forcingWeightA0975
      forcingWeightB0975 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `976`. Computed during
elaboration. -/
def forcingWeightA0976 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 976)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `976`. Computed during
elaboration. -/
def forcingWeightB0976 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 976)

/-- The stored weights of the row `976` pass the kernel test. -/
theorem forcingWeight_check0976 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 976 forcingWeightA0976
      forcingWeightB0976 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `977`. Computed during
elaboration. -/
def forcingWeightA0977 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 977)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `977`. Computed during
elaboration. -/
def forcingWeightB0977 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 977)

/-- The stored weights of the row `977` pass the kernel test. -/
theorem forcingWeight_check0977 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 977 forcingWeightA0977
      forcingWeightB0977 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `978`. Computed during
elaboration. -/
def forcingWeightA0978 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 978)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `978`. Computed during
elaboration. -/
def forcingWeightB0978 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 978)

/-- The stored weights of the row `978` pass the kernel test. -/
theorem forcingWeight_check0978 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 978 forcingWeightA0978
      forcingWeightB0978 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `979`. Computed during
elaboration. -/
def forcingWeightA0979 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 979)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `979`. Computed during
elaboration. -/
def forcingWeightB0979 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 979)

/-- The stored weights of the row `979` pass the kernel test. -/
theorem forcingWeight_check0979 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 979 forcingWeightA0979
      forcingWeightB0979 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `980`. Computed during
elaboration. -/
def forcingWeightA0980 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 980)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `980`. Computed during
elaboration. -/
def forcingWeightB0980 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 980)

/-- The stored weights of the row `980` pass the kernel test. -/
theorem forcingWeight_check0980 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 980 forcingWeightA0980
      forcingWeightB0980 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `981`. Computed during
elaboration. -/
def forcingWeightA0981 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 981)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `981`. Computed during
elaboration. -/
def forcingWeightB0981 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 981)

/-- The stored weights of the row `981` pass the kernel test. -/
theorem forcingWeight_check0981 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 981 forcingWeightA0981
      forcingWeightB0981 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `982`. Computed during
elaboration. -/
def forcingWeightA0982 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 982)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `982`. Computed during
elaboration. -/
def forcingWeightB0982 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 982)

/-- The stored weights of the row `982` pass the kernel test. -/
theorem forcingWeight_check0982 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 982 forcingWeightA0982
      forcingWeightB0982 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `983`. Computed during
elaboration. -/
def forcingWeightA0983 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 983)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `983`. Computed during
elaboration. -/
def forcingWeightB0983 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 983)

/-- The stored weights of the row `983` pass the kernel test. -/
theorem forcingWeight_check0983 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 983 forcingWeightA0983
      forcingWeightB0983 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `984`. Computed during
elaboration. -/
def forcingWeightA0984 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 984)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `984`. Computed during
elaboration. -/
def forcingWeightB0984 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 984)

/-- The stored weights of the row `984` pass the kernel test. -/
theorem forcingWeight_check0984 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 984 forcingWeightA0984
      forcingWeightB0984 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `985`. Computed during
elaboration. -/
def forcingWeightA0985 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 985)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `985`. Computed during
elaboration. -/
def forcingWeightB0985 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 985)

/-- The stored weights of the row `985` pass the kernel test. -/
theorem forcingWeight_check0985 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 985 forcingWeightA0985
      forcingWeightB0985 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `986`. Computed during
elaboration. -/
def forcingWeightA0986 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 986)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `986`. Computed during
elaboration. -/
def forcingWeightB0986 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 986)

/-- The stored weights of the row `986` pass the kernel test. -/
theorem forcingWeight_check0986 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 986 forcingWeightA0986
      forcingWeightB0986 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `987`. Computed during
elaboration. -/
def forcingWeightA0987 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 987)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `987`. Computed during
elaboration. -/
def forcingWeightB0987 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 987)

/-- The stored weights of the row `987` pass the kernel test. -/
theorem forcingWeight_check0987 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 987 forcingWeightA0987
      forcingWeightB0987 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `988`. Computed during
elaboration. -/
def forcingWeightA0988 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 988)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `988`. Computed during
elaboration. -/
def forcingWeightB0988 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 988)

/-- The stored weights of the row `988` pass the kernel test. -/
theorem forcingWeight_check0988 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 988 forcingWeightA0988
      forcingWeightB0988 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `989`. Computed during
elaboration. -/
def forcingWeightA0989 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 989)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `989`. Computed during
elaboration. -/
def forcingWeightB0989 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 989)

/-- The stored weights of the row `989` pass the kernel test. -/
theorem forcingWeight_check0989 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 989 forcingWeightA0989
      forcingWeightB0989 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `990`. Computed during
elaboration. -/
def forcingWeightA0990 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 990)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `990`. Computed during
elaboration. -/
def forcingWeightB0990 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 990)

/-- The stored weights of the row `990` pass the kernel test. -/
theorem forcingWeight_check0990 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 990 forcingWeightA0990
      forcingWeightB0990 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `991`. Computed during
elaboration. -/
def forcingWeightA0991 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 991)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `991`. Computed during
elaboration. -/
def forcingWeightB0991 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 991)

/-- The stored weights of the row `991` pass the kernel test. -/
theorem forcingWeight_check0991 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 991 forcingWeightA0991
      forcingWeightB0991 = true := by
  cega

/-- The stored numerators `a` of the rows `960` to `991`. -/
def forcingWeightAs30 : List ℕ := [
  forcingWeightA0960, forcingWeightA0961, forcingWeightA0962, forcingWeightA0963,
  forcingWeightA0964, forcingWeightA0965, forcingWeightA0966, forcingWeightA0967,
  forcingWeightA0968, forcingWeightA0969, forcingWeightA0970, forcingWeightA0971,
  forcingWeightA0972, forcingWeightA0973, forcingWeightA0974, forcingWeightA0975,
  forcingWeightA0976, forcingWeightA0977, forcingWeightA0978, forcingWeightA0979,
  forcingWeightA0980, forcingWeightA0981, forcingWeightA0982, forcingWeightA0983,
  forcingWeightA0984, forcingWeightA0985, forcingWeightA0986, forcingWeightA0987,
  forcingWeightA0988, forcingWeightA0989, forcingWeightA0990, forcingWeightA0991]

/-- The stored numerators `b` of the rows `960` to `991`. -/
def forcingWeightBs30 : List ℕ := [
  forcingWeightB0960, forcingWeightB0961, forcingWeightB0962, forcingWeightB0963,
  forcingWeightB0964, forcingWeightB0965, forcingWeightB0966, forcingWeightB0967,
  forcingWeightB0968, forcingWeightB0969, forcingWeightB0970, forcingWeightB0971,
  forcingWeightB0972, forcingWeightB0973, forcingWeightB0974, forcingWeightB0975,
  forcingWeightB0976, forcingWeightB0977, forcingWeightB0978, forcingWeightB0979,
  forcingWeightB0980, forcingWeightB0981, forcingWeightB0982, forcingWeightB0983,
  forcingWeightB0984, forcingWeightB0985, forcingWeightB0986, forcingWeightB0987,
  forcingWeightB0988, forcingWeightB0989, forcingWeightB0990, forcingWeightB0991]

/-- The rows `960` to `991` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check30 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (960 + r)
      (forcingWeightAs30.getD r 0) (forcingWeightBs30.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0960
  · exact forcingWeight_check0961
  · exact forcingWeight_check0962
  · exact forcingWeight_check0963
  · exact forcingWeight_check0964
  · exact forcingWeight_check0965
  · exact forcingWeight_check0966
  · exact forcingWeight_check0967
  · exact forcingWeight_check0968
  · exact forcingWeight_check0969
  · exact forcingWeight_check0970
  · exact forcingWeight_check0971
  · exact forcingWeight_check0972
  · exact forcingWeight_check0973
  · exact forcingWeight_check0974
  · exact forcingWeight_check0975
  · exact forcingWeight_check0976
  · exact forcingWeight_check0977
  · exact forcingWeight_check0978
  · exact forcingWeight_check0979
  · exact forcingWeight_check0980
  · exact forcingWeight_check0981
  · exact forcingWeight_check0982
  · exact forcingWeight_check0983
  · exact forcingWeight_check0984
  · exact forcingWeight_check0985
  · exact forcingWeight_check0986
  · exact forcingWeight_check0987
  · exact forcingWeight_check0988
  · exact forcingWeight_check0989
  · exact forcingWeight_check0990
  · exact forcingWeight_check0991

end NavierStokes.Nonuniqueness.Exact.November
