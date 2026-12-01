/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileBudgetPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizes
public import CAS.Numerics.Tactic
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored numbers.
meta import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileBudgetPrograms -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizes -- shake: keep

/-!
# The masses of the stored rows and of the series of the profile

## Motivation

The rows in `θ` of the residual table of a stored odd field are products of rows of the field
with the ten rows of the profile, the leaves `13` to `22`. The radial rule of the ball family of
(4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the coefficients in `β` of every
row by bands of the frequency, so also of these ten. The bound is a sum of absolute values of
the coefficients of the profile with the weights of its mode families and the sizes of its
angular rows. Which numbers are these sums for the November profile?

## The idea

The stored rows of the profile are within one unit of their grid of its coefficients, so the
mass of a stored row is the sum over the 350 columns of the absolute value of its slot plus one,
times the stored size of the angular row of the column. For each pair of a source and a family
of angular rows that a leaf reads, Lean computes the table of the masses of the 700 rows when
the module is elaborated (`nat_literal%`), and the kernel compares every row of the table with
the mass of the row (`massTableCheck`). From the stored tables Lean computes the masses of the
ten series in the 23 bands of width 64 the same way, and the kernel compares every one with its
sum over the stored tables (`profileSeriesMassCheck`). The stored numbers are data; the checks
are what is proved. In this folder the masses of the series are in `ProfileSeriesMasses.lean`.

## Main results

* `profileMassTableR0`, `profileMassTableR1`, `profileMassTableT2`, `profileMassTableT3`,
  `profileMassTableS4`, `profileMassTableS5`, `profileMassTableS6` (one example, the November
  profile): the stored tables, with the kernel checks `…_check`.
* `profileMassTables`, `profileMassTables_check`: the tables by source and family, with their
  checks for the pairs of `profilePairs`.

## Relations

`profileMass`, `profilePairs`, `profileSeriesMassRow`, `profileSeriesMassCheck`
(`Exact/OddPrograms/ProfileBudgetPrograms.lean`); `massTable`, `massTableCheck`, `tableMass`
(`BudgetPrograms.lean`); the stored rows `November.opKernel.prad`, `psw`
(`ExactCert/OperatorRows/Instance.lean`); the sizes `profileColumnSize` of the angular rows
(`ColumnSizes.lean`). What the checks give for the budgets of the leaves `13` to `22` is in
`Exact/OddPrograms/ProfileBudgets.lean`.

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.November (opKernel)

/-- The masses of the 700 radial rows of the profile for the sizes of the family `0` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableR0 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 0 0))

/-- Every one of the 700 masses of the radial rows of the profile for the family `0` is at most its
stored number: a kernel check. -/
theorem profileMassTableR0_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 0 0)
      profileMassTableR0 = true := by
  cega

/-- The masses of the 700 radial rows of the profile for the sizes of the family `1` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableR1 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 0 1))

/-- Every one of the 700 masses of the radial rows of the profile for the family `1` is at most its
stored number: a kernel check. -/
theorem profileMassTableR1_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 0 1)
      profileMassTableR1 = true := by
  cega

/-- The masses of the 700 radial rows of the profile for the sizes of the family `2` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableT2 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 1 2))

/-- Every one of the 700 masses of the radial rows of the profile for the family `2` is at most its
stored number: a kernel check. -/
theorem profileMassTableT2_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 1 2)
      profileMassTableT2 = true := by
  cega

/-- The masses of the 700 radial rows of the profile for the sizes of the family `3` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableT3 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 1 3))

/-- Every one of the 700 masses of the radial rows of the profile for the family `3` is at most its
stored number: a kernel check. -/
theorem profileMassTableT3_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 1 3)
      profileMassTableT3 = true := by
  cega

/-- The masses of the 700 swirl rows of the profile for the sizes of the family `4` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableS4 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 4))

/-- Every one of the 700 masses of the swirl rows of the profile for the family `4` is at most its
stored number: a kernel check. -/
theorem profileMassTableS4_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 4)
      profileMassTableS4 = true := by
  cega

/-- The masses of the 700 swirl rows of the profile for the sizes of the family `5` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableS5 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 5))

/-- Every one of the 700 masses of the swirl rows of the profile for the family `5` is at most its
stored number: a kernel check. -/
theorem profileMassTableS5_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 5)
      profileMassTableS5 = true := by
  cega

/-- The masses of the 700 swirl rows of the profile for the sizes of the family `6` of its angular
rows, each slot of a row with one unit more for its rounding, in slots of 256 bits. -/
def profileMassTableS6 : ℕ :=
  nat_literal% (massTable 256 700
    (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 6))

/-- Every one of the 700 masses of the swirl rows of the profile for the family `6` is at most its
stored number: a kernel check. -/
theorem profileMassTableS6_check :
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize 2 6)
      profileMassTableS6 = true := by
  cega

/-- The stored tables of the profile by source and family: the tables of the radial rows for the
radial source with the families `0`, `1` and for the polar source, which reads the same rows, with
the families `2`, `3`; the tables of the swirl rows with the families `4`, `5`, `6`. -/
def profileMassTables (p f : ℕ) : ℕ :=
  cond (Nat.beq p 2)
    (List.getD [profileMassTableS4, profileMassTableS5, profileMassTableS6] (Nat.sub f 4) 0)
    (cond (Nat.beq p 1) (List.getD [profileMassTableT2, profileMassTableT3] (Nat.sub f 2) 0)
      (List.getD [profileMassTableR0, profileMassTableR1] f 0))

/-- **The seven stored tables of the profile pass their checks**, for every pair of a source and a
family of `profilePairs`. -/
theorem profileMassTables_check : ∀ p ∈ profilePairs,
    massTableCheck 256 700
      (profileMass 224 350 opKernel.prad opKernel.psw profileColumnSize p.1 p.2)
      (profileMassTables p.1 p.2) = true := by
  intro p hp
  simp only [profilePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [profileMassTableR0_check, profileMassTableR1_check, profileMassTableT2_check,
    profileMassTableT3_check, profileMassTableS4_check, profileMassTableS5_check,
    profileMassTableS6_check]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
