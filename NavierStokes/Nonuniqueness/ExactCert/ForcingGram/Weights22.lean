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
# The weights of the rows `704` to `735` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `704` to `735`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0704` to `forcingWeightA0735`, `forcingWeightB0704` to
  `forcingWeightB0735`: the stored numerators.
* `forcingWeight_check0704` to `forcingWeight_check0735`: the rows pass the test.
* `forcingWeightAs22`, `forcingWeightBs22`, `forcingWeights_check22`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `704`. Computed during
elaboration. -/
def forcingWeightA0704 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 704)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `704`. Computed during
elaboration. -/
def forcingWeightB0704 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 704)

/-- The stored weights of the row `704` pass the kernel test. -/
theorem forcingWeight_check0704 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 704 forcingWeightA0704
      forcingWeightB0704 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `705`. Computed during
elaboration. -/
def forcingWeightA0705 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 705)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `705`. Computed during
elaboration. -/
def forcingWeightB0705 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 705)

/-- The stored weights of the row `705` pass the kernel test. -/
theorem forcingWeight_check0705 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 705 forcingWeightA0705
      forcingWeightB0705 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `706`. Computed during
elaboration. -/
def forcingWeightA0706 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 706)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `706`. Computed during
elaboration. -/
def forcingWeightB0706 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 706)

/-- The stored weights of the row `706` pass the kernel test. -/
theorem forcingWeight_check0706 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 706 forcingWeightA0706
      forcingWeightB0706 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `707`. Computed during
elaboration. -/
def forcingWeightA0707 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 707)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `707`. Computed during
elaboration. -/
def forcingWeightB0707 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 707)

/-- The stored weights of the row `707` pass the kernel test. -/
theorem forcingWeight_check0707 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 707 forcingWeightA0707
      forcingWeightB0707 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `708`. Computed during
elaboration. -/
def forcingWeightA0708 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 708)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `708`. Computed during
elaboration. -/
def forcingWeightB0708 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 708)

/-- The stored weights of the row `708` pass the kernel test. -/
theorem forcingWeight_check0708 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 708 forcingWeightA0708
      forcingWeightB0708 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `709`. Computed during
elaboration. -/
def forcingWeightA0709 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 709)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `709`. Computed during
elaboration. -/
def forcingWeightB0709 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 709)

/-- The stored weights of the row `709` pass the kernel test. -/
theorem forcingWeight_check0709 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 709 forcingWeightA0709
      forcingWeightB0709 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `710`. Computed during
elaboration. -/
def forcingWeightA0710 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 710)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `710`. Computed during
elaboration. -/
def forcingWeightB0710 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 710)

/-- The stored weights of the row `710` pass the kernel test. -/
theorem forcingWeight_check0710 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 710 forcingWeightA0710
      forcingWeightB0710 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `711`. Computed during
elaboration. -/
def forcingWeightA0711 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 711)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `711`. Computed during
elaboration. -/
def forcingWeightB0711 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 711)

/-- The stored weights of the row `711` pass the kernel test. -/
theorem forcingWeight_check0711 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 711 forcingWeightA0711
      forcingWeightB0711 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `712`. Computed during
elaboration. -/
def forcingWeightA0712 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 712)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `712`. Computed during
elaboration. -/
def forcingWeightB0712 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 712)

/-- The stored weights of the row `712` pass the kernel test. -/
theorem forcingWeight_check0712 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 712 forcingWeightA0712
      forcingWeightB0712 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `713`. Computed during
elaboration. -/
def forcingWeightA0713 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 713)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `713`. Computed during
elaboration. -/
def forcingWeightB0713 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 713)

/-- The stored weights of the row `713` pass the kernel test. -/
theorem forcingWeight_check0713 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 713 forcingWeightA0713
      forcingWeightB0713 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `714`. Computed during
elaboration. -/
def forcingWeightA0714 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 714)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `714`. Computed during
elaboration. -/
def forcingWeightB0714 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 714)

/-- The stored weights of the row `714` pass the kernel test. -/
theorem forcingWeight_check0714 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 714 forcingWeightA0714
      forcingWeightB0714 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `715`. Computed during
elaboration. -/
def forcingWeightA0715 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 715)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `715`. Computed during
elaboration. -/
def forcingWeightB0715 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 715)

/-- The stored weights of the row `715` pass the kernel test. -/
theorem forcingWeight_check0715 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 715 forcingWeightA0715
      forcingWeightB0715 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `716`. Computed during
elaboration. -/
def forcingWeightA0716 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 716)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `716`. Computed during
elaboration. -/
def forcingWeightB0716 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 716)

/-- The stored weights of the row `716` pass the kernel test. -/
theorem forcingWeight_check0716 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 716 forcingWeightA0716
      forcingWeightB0716 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `717`. Computed during
elaboration. -/
def forcingWeightA0717 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 717)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `717`. Computed during
elaboration. -/
def forcingWeightB0717 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 717)

/-- The stored weights of the row `717` pass the kernel test. -/
theorem forcingWeight_check0717 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 717 forcingWeightA0717
      forcingWeightB0717 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `718`. Computed during
elaboration. -/
def forcingWeightA0718 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 718)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `718`. Computed during
elaboration. -/
def forcingWeightB0718 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 718)

/-- The stored weights of the row `718` pass the kernel test. -/
theorem forcingWeight_check0718 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 718 forcingWeightA0718
      forcingWeightB0718 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `719`. Computed during
elaboration. -/
def forcingWeightA0719 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 719)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `719`. Computed during
elaboration. -/
def forcingWeightB0719 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 719)

/-- The stored weights of the row `719` pass the kernel test. -/
theorem forcingWeight_check0719 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 719 forcingWeightA0719
      forcingWeightB0719 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `720`. Computed during
elaboration. -/
def forcingWeightA0720 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 720)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `720`. Computed during
elaboration. -/
def forcingWeightB0720 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 720)

/-- The stored weights of the row `720` pass the kernel test. -/
theorem forcingWeight_check0720 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 720 forcingWeightA0720
      forcingWeightB0720 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `721`. Computed during
elaboration. -/
def forcingWeightA0721 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 721)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `721`. Computed during
elaboration. -/
def forcingWeightB0721 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 721)

/-- The stored weights of the row `721` pass the kernel test. -/
theorem forcingWeight_check0721 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 721 forcingWeightA0721
      forcingWeightB0721 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `722`. Computed during
elaboration. -/
def forcingWeightA0722 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 722)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `722`. Computed during
elaboration. -/
def forcingWeightB0722 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 722)

/-- The stored weights of the row `722` pass the kernel test. -/
theorem forcingWeight_check0722 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 722 forcingWeightA0722
      forcingWeightB0722 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `723`. Computed during
elaboration. -/
def forcingWeightA0723 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 723)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `723`. Computed during
elaboration. -/
def forcingWeightB0723 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 723)

/-- The stored weights of the row `723` pass the kernel test. -/
theorem forcingWeight_check0723 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 723 forcingWeightA0723
      forcingWeightB0723 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `724`. Computed during
elaboration. -/
def forcingWeightA0724 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 724)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `724`. Computed during
elaboration. -/
def forcingWeightB0724 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 724)

/-- The stored weights of the row `724` pass the kernel test. -/
theorem forcingWeight_check0724 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 724 forcingWeightA0724
      forcingWeightB0724 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `725`. Computed during
elaboration. -/
def forcingWeightA0725 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 725)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `725`. Computed during
elaboration. -/
def forcingWeightB0725 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 725)

/-- The stored weights of the row `725` pass the kernel test. -/
theorem forcingWeight_check0725 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 725 forcingWeightA0725
      forcingWeightB0725 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `726`. Computed during
elaboration. -/
def forcingWeightA0726 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 726)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `726`. Computed during
elaboration. -/
def forcingWeightB0726 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 726)

/-- The stored weights of the row `726` pass the kernel test. -/
theorem forcingWeight_check0726 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 726 forcingWeightA0726
      forcingWeightB0726 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `727`. Computed during
elaboration. -/
def forcingWeightA0727 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 727)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `727`. Computed during
elaboration. -/
def forcingWeightB0727 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 727)

/-- The stored weights of the row `727` pass the kernel test. -/
theorem forcingWeight_check0727 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 727 forcingWeightA0727
      forcingWeightB0727 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `728`. Computed during
elaboration. -/
def forcingWeightA0728 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 728)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `728`. Computed during
elaboration. -/
def forcingWeightB0728 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 728)

/-- The stored weights of the row `728` pass the kernel test. -/
theorem forcingWeight_check0728 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 728 forcingWeightA0728
      forcingWeightB0728 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `729`. Computed during
elaboration. -/
def forcingWeightA0729 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 729)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `729`. Computed during
elaboration. -/
def forcingWeightB0729 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 729)

/-- The stored weights of the row `729` pass the kernel test. -/
theorem forcingWeight_check0729 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 729 forcingWeightA0729
      forcingWeightB0729 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `730`. Computed during
elaboration. -/
def forcingWeightA0730 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 730)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `730`. Computed during
elaboration. -/
def forcingWeightB0730 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 730)

/-- The stored weights of the row `730` pass the kernel test. -/
theorem forcingWeight_check0730 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 730 forcingWeightA0730
      forcingWeightB0730 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `731`. Computed during
elaboration. -/
def forcingWeightA0731 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 731)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `731`. Computed during
elaboration. -/
def forcingWeightB0731 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 731)

/-- The stored weights of the row `731` pass the kernel test. -/
theorem forcingWeight_check0731 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 731 forcingWeightA0731
      forcingWeightB0731 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `732`. Computed during
elaboration. -/
def forcingWeightA0732 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 732)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `732`. Computed during
elaboration. -/
def forcingWeightB0732 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 732)

/-- The stored weights of the row `732` pass the kernel test. -/
theorem forcingWeight_check0732 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 732 forcingWeightA0732
      forcingWeightB0732 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `733`. Computed during
elaboration. -/
def forcingWeightA0733 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 733)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `733`. Computed during
elaboration. -/
def forcingWeightB0733 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 733)

/-- The stored weights of the row `733` pass the kernel test. -/
theorem forcingWeight_check0733 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 733 forcingWeightA0733
      forcingWeightB0733 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `734`. Computed during
elaboration. -/
def forcingWeightA0734 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 734)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `734`. Computed during
elaboration. -/
def forcingWeightB0734 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 734)

/-- The stored weights of the row `734` pass the kernel test. -/
theorem forcingWeight_check0734 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 734 forcingWeightA0734
      forcingWeightB0734 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `735`. Computed during
elaboration. -/
def forcingWeightA0735 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 735)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `735`. Computed during
elaboration. -/
def forcingWeightB0735 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 735)

/-- The stored weights of the row `735` pass the kernel test. -/
theorem forcingWeight_check0735 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 735 forcingWeightA0735
      forcingWeightB0735 = true := by
  cega

/-- The stored numerators `a` of the rows `704` to `735`. -/
def forcingWeightAs22 : List ℕ := [
  forcingWeightA0704, forcingWeightA0705, forcingWeightA0706, forcingWeightA0707,
  forcingWeightA0708, forcingWeightA0709, forcingWeightA0710, forcingWeightA0711,
  forcingWeightA0712, forcingWeightA0713, forcingWeightA0714, forcingWeightA0715,
  forcingWeightA0716, forcingWeightA0717, forcingWeightA0718, forcingWeightA0719,
  forcingWeightA0720, forcingWeightA0721, forcingWeightA0722, forcingWeightA0723,
  forcingWeightA0724, forcingWeightA0725, forcingWeightA0726, forcingWeightA0727,
  forcingWeightA0728, forcingWeightA0729, forcingWeightA0730, forcingWeightA0731,
  forcingWeightA0732, forcingWeightA0733, forcingWeightA0734, forcingWeightA0735]

/-- The stored numerators `b` of the rows `704` to `735`. -/
def forcingWeightBs22 : List ℕ := [
  forcingWeightB0704, forcingWeightB0705, forcingWeightB0706, forcingWeightB0707,
  forcingWeightB0708, forcingWeightB0709, forcingWeightB0710, forcingWeightB0711,
  forcingWeightB0712, forcingWeightB0713, forcingWeightB0714, forcingWeightB0715,
  forcingWeightB0716, forcingWeightB0717, forcingWeightB0718, forcingWeightB0719,
  forcingWeightB0720, forcingWeightB0721, forcingWeightB0722, forcingWeightB0723,
  forcingWeightB0724, forcingWeightB0725, forcingWeightB0726, forcingWeightB0727,
  forcingWeightB0728, forcingWeightB0729, forcingWeightB0730, forcingWeightB0731,
  forcingWeightB0732, forcingWeightB0733, forcingWeightB0734, forcingWeightB0735]

/-- The rows `704` to `735` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check22 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (704 + r)
      (forcingWeightAs22.getD r 0) (forcingWeightBs22.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0704
  · exact forcingWeight_check0705
  · exact forcingWeight_check0706
  · exact forcingWeight_check0707
  · exact forcingWeight_check0708
  · exact forcingWeight_check0709
  · exact forcingWeight_check0710
  · exact forcingWeight_check0711
  · exact forcingWeight_check0712
  · exact forcingWeight_check0713
  · exact forcingWeight_check0714
  · exact forcingWeight_check0715
  · exact forcingWeight_check0716
  · exact forcingWeight_check0717
  · exact forcingWeight_check0718
  · exact forcingWeight_check0719
  · exact forcingWeight_check0720
  · exact forcingWeight_check0721
  · exact forcingWeight_check0722
  · exact forcingWeight_check0723
  · exact forcingWeight_check0724
  · exact forcingWeight_check0725
  · exact forcingWeight_check0726
  · exact forcingWeight_check0727
  · exact forcingWeight_check0728
  · exact forcingWeight_check0729
  · exact forcingWeight_check0730
  · exact forcingWeight_check0731
  · exact forcingWeight_check0732
  · exact forcingWeight_check0733
  · exact forcingWeight_check0734
  · exact forcingWeight_check0735

end NavierStokes.Nonuniqueness.Exact.November
