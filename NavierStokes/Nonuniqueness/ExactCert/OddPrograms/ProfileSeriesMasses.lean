/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ProfileMasses

-- Compiled producers used by nat_literal% while elaborating the stored numbers.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ProfileMasses -- shake: keep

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
are what is proved. In this folder the tables of the masses of the rows are in
`ProfileMasses.lean`.

## Main results

* `profileSeriesMasses`, `profileSeriesMasses_check` (one example, the November profile): the
  stored masses of the series and their kernel check.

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

/-- The masses of the ten series of the leaves of the profile in the 23 bands of width 64, from its
stored tables, in slots of 320 bits. -/
def profileSeriesMasses : ℕ :=
  nat_literal% (profileSeriesMassRow 64 23 700
    (tableMass 256 profileMassTables))

/-- Every mass of a series of the profile in a band is at most its stored number: a kernel check. -/
theorem profileSeriesMasses_check :
    profileSeriesMassCheck 64 23 700
      (tableMass 256 profileMassTables) profileSeriesMasses = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
