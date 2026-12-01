/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Data.Profile
public import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair
public import NavierStokes.Nonuniqueness.Exact.Data.Auxiliary
public import NavierStokes.Nonuniqueness.Exact.Data.Compensation
public import NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd
import CAS.Numerics.Tactic

/-!
# Reading the November data in the kernel: a few entries

## Motivation

Do the data modules load, and does the kernel read from them the numbers of the authors' files, with
their signs and their exact values?

## The idea

Every data module already shows the corner words of its tables. Here a few entries are read for what
they say: the stored eigenvalue with its exact value, the scale of all 46 fields, the retained
eigenvalues of the ball in their order, a negative zero that keeps its sign bit, and entries reached
through the index of a family. Each theorem is decided by the kernel on the stored literals
(`cega`): it evaluates the selection of the row, the slot, the flip of the top bit and, where a
value is compared, the exact rational of the word.

## Main results

* All of them cover one example, the stored numbers of the authors.
* `eigenvalue_eq`, `eigenvalue_lt`: the stored eigenvalue of `up_eig.mat` is `-4077108353970909 / 2
  ^ 55`, which is below `-1131 / 10000`.
* `scale_eq`: the scale of the profile, the eigenpair, the auxiliary field and the 43 inverse trial
  fields is `22`.
* `evenValues_ge`, `oddValues_ge`, `evenValues_lt`, `oddValues_lt`: the 18 even and the 25 odd
  retained eigenvalues are at least `9 / 20` and strictly decreasing.
* `a11_negativeZero`: entry `(104, 149)` of `A11` is a negative zero, and its value is `0`.
* `inverseEven_last`, `inverseOdd_multiplier`: the last word of the last even field and the
  multiplier of the first odd field, through the index.

## Relations

The theorems read `Eigenpair.eigenvalue`, the `field` of every data module,
`BallEigenpairs.evenValues` and `oddValues`, `Compensation.a11`, `InverseEven.field` and
`InverseOdd.multiplier`, through `word` and `value` of `Layout.lean`. `eigenvalue_lt` follows from
`eigenvalue_eq` by a comparison of two rationals; it is stated for the number that the proof will
use. The paper's bound (4.67) is on the eigenvalue after the correction of Step 2 of the authors'
notebooks, which is another number.

## What stays open

These are samples. That every word of every table is the word of the source is checked outside the
build (`Computation/Exact/check-data.py`), not proved here. That a stored number is finite is proved
here for these entries only. The 65 negative zeros of the compensation matrix are counted by the
script that wrote this module, not by a theorem.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Samples

open CAS.Numerics

/-- **The stored eigenvalue.** The number `lambda` of `up_eig.mat`, `-0.1131624892117519` in
decimal, is exactly `-4077108353970909 / 2 ^ 55`. This is the raw candidate, in the convention in
which a negative eigenvalue is growth. -/
theorem eigenvalue_eq :
    binary64DyadicValue Eigenpair.eigenvalue = -4077108353970909 / 2 ^ 55 := by
  cega

/-- The stored eigenvalue is below `-1131 / 10000`. The paper's bound (4.67) has the same number for
the eigenvalue after the correction of Step 2, which is not this one. -/
theorem eigenvalue_lt : binary64DyadicValue Eigenpair.eigenvalue < -1131 / 10000 := by
  rw [eigenvalue_eq]
  cega

/-- **One scale for all fields.** The profile, the eigenpair, the auxiliary field, the 18 even and
the 25 odd inverse trial fields all have the scale `22`: their radius is `22 tan β`. -/
theorem scale_eq :
    binary64DyadicValue Profile.field.scale = 22 ∧
      binary64DyadicValue Eigenpair.field.scale = 22 ∧
      binary64DyadicValue Auxiliary.field.scale = 22 ∧
      (∀ j : Fin 18, binary64DyadicValue (InverseEven.field j).scale = 22) ∧
      ∀ j : Fin 25, binary64DyadicValue (InverseOdd.field j).scale = 22 := by
  cega

/-- The 18 retained even eigenvalues of `eig.mat` are at least `9 / 20`: Section 6.3 of the paper
keeps the eigenvalues from `0.45` on. -/
theorem evenValues_ge (j : Fin 18) :
    (9 / 20 : ℚ) ≤ value BallEigenpairs.evenValues 0 j := by
  revert j
  cega

/-- The 18 retained even eigenvalues of `eig.mat` are stored in strictly decreasing order. -/
theorem evenValues_lt (j : Fin 17) :
    value BallEigenpairs.evenValues 0 (j.val + 1) <
      value BallEigenpairs.evenValues 0 j.val := by
  revert j
  cega

/-- The 25 retained odd eigenvalues of `eig.mat` are at least `9 / 20`: Section 6.3 of the paper
keeps the eigenvalues from `0.45` on. -/
theorem oddValues_ge (j : Fin 25) :
    (9 / 20 : ℚ) ≤ value BallEigenpairs.oddValues 0 j := by
  revert j
  cega

/-- The 25 retained odd eigenvalues of `eig.mat` are stored in strictly decreasing order. -/
theorem oddValues_lt (j : Fin 24) :
    value BallEigenpairs.oddValues 0 (j.val + 1) <
      value BallEigenpairs.oddValues 0 j.val := by
  revert j
  cega

/-- **A negative zero keeps its sign.** Entry `(104, 149)` of `A11` of `approx_Q.mat` is the word of
`-0`, with the sign bit set, and its value is `0`. The tables hold words, so the two zeros of
binary64 stay apart. -/
theorem a11_negativeZero :
    word Compensation.a11 104 149 = 0x8000000000000000 ∧
      value Compensation.a11 104 149 = 0 := by
  cega

/-- The last word of the pressure of the last even inverse trial field, reached through the index of
the family. -/
theorem inverseEven_last : word (InverseEven.field 17).p 299 149 = 0xbd8fd0240a155de2 := by
  cega

/-- The constraint multiplier of the first odd inverse trial field, the number `-18.21384521752219`,
reached through the index of the family. -/
theorem inverseOdd_multiplier : InverseOdd.multiplier 0 = 0xc03236be8f67a9f0 := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Samples
