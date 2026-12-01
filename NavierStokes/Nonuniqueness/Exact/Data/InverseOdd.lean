/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Cert.Shard
public meta import CAS.Cert.Shard
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J00
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J01
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J02
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J03
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J04
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J05
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J06
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J07
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J08
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J09
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J10
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J11
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J12
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J13
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J14
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J15
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J16
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J17
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J18
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J19
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J20
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J21
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J22
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J23
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J24
import CAS.Numerics.Tactic

/-!
# The 25 odd inverse trial fields of the November data, by their index

## Motivation

How does a proof that runs over the 25 odd inverse trial fields `Φ_jᵛ`, a Gram matrix for example,
reach the field of a given index?

## The idea

Each field has a module of its own, `InverseOdd/J00.lean` to `InverseOdd/J24.lean`, so that Lake
builds them side by side. This module selects among them by a tree of comparisons (`nat_tree%` of
SymLean), so the kernel reaches the field of index `j` in about 5 steps. The index is that of the
file name, `j = 0` to `24`, and of the retained odd eigenpair `j` of `BallEigenpairs.lean`. An index
past the end selects one of the fields.

## Main results

* Definitions and their checks (one example, the stored numbers of the authors).
* `field`: the field of index `j`, for `j` from `0` to `24`.
* `multiplier`: the word of the constraint multiplier of the field of index `j`.
* `field_eq`: for each of the 25 indices, `field j` is the field of the module of the file of index
  `j`.
* `multiplier_eq`: the same for the multipliers.
* `field_shape`: each of the 25 fields has 300 radial and 150 angular modes and the scale word of
  `22`.

## Relations

`InverseOdd/J00.lean` and the modules after it embed the tables. `Layout.lean` has `Field`.
`Samples.lean` reads an entry through this index. The paper's inverse field is the stored one with
the other sign, after the projection off the eigenfunction: Section 4.4 before (4.45) and Section
6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v = -P_v
Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`, section 1).

## What stays open

These are literals: no residual and no norm of the inverse field is bounded here. That the text
files hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd

/-- The odd inverse trial field of index `j`, for `j` from `0` to `24`: the field of
`phi_odd/up_phi_0.mat` for `j = 0`, and so on. -/
def field (j : ℕ) : Field :=
  (nat_tree% [
    J00.field, J01.field, J02.field, J03.field, J04.field, J05.field, J06.field, J07.field,
    J08.field, J09.field, J10.field, J11.field, J12.field, J13.field, J14.field, J15.field,
    J16.field, J17.field, J18.field, J19.field, J20.field, J21.field, J22.field, J23.field,
    J24.field]) j

/-- The binary64 word of the constraint multiplier of the odd inverse trial field of index `j`, for
`j` from `0` to `24`. -/
def multiplier (j : ℕ) : ℕ :=
  (nat_tree% [
    J00.multiplier, J01.multiplier, J02.multiplier, J03.multiplier, J04.multiplier, J05.multiplier,
    J06.multiplier, J07.multiplier, J08.multiplier, J09.multiplier, J10.multiplier, J11.multiplier,
    J12.multiplier, J13.multiplier, J14.multiplier, J15.multiplier, J16.multiplier, J17.multiplier,
    J18.multiplier, J19.multiplier, J20.multiplier, J21.multiplier, J22.multiplier, J23.multiplier,
    J24.multiplier]) j

/-- **The index is the index of the file.** For each `j` from `0` to `24`, `field j` is the field of
the module `J<j>`, which embeds the file of index `j`. The selection tree reduces to its leaf, so
each part holds by `rfl`. -/
theorem field_eq :
    field 0 = J00.field ∧ field 1 = J01.field ∧ field 2 = J02.field ∧ field 3 = J03.field ∧
      field 4 = J04.field ∧ field 5 = J05.field ∧ field 6 = J06.field ∧ field 7 = J07.field ∧
      field 8 = J08.field ∧ field 9 = J09.field ∧ field 10 = J10.field ∧ field 11 = J11.field ∧
      field 12 = J12.field ∧ field 13 = J13.field ∧ field 14 = J14.field ∧ field 15 = J15.field ∧
      field 16 = J16.field ∧ field 17 = J17.field ∧ field 18 = J18.field ∧ field 19 = J19.field ∧
      field 20 = J20.field ∧ field 21 = J21.field ∧ field 22 = J22.field ∧ field 23 = J23.field ∧
      field 24 = J24.field :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- For each `j` from `0` to `24`, `multiplier j` is the multiplier of the file of index `j`. -/
theorem multiplier_eq :
    multiplier 0 = J00.multiplier ∧ multiplier 1 = J01.multiplier ∧
      multiplier 2 = J02.multiplier ∧ multiplier 3 = J03.multiplier ∧
      multiplier 4 = J04.multiplier ∧ multiplier 5 = J05.multiplier ∧
      multiplier 6 = J06.multiplier ∧ multiplier 7 = J07.multiplier ∧
      multiplier 8 = J08.multiplier ∧ multiplier 9 = J09.multiplier ∧
      multiplier 10 = J10.multiplier ∧ multiplier 11 = J11.multiplier ∧
      multiplier 12 = J12.multiplier ∧ multiplier 13 = J13.multiplier ∧
      multiplier 14 = J14.multiplier ∧ multiplier 15 = J15.multiplier ∧
      multiplier 16 = J16.multiplier ∧ multiplier 17 = J17.multiplier ∧
      multiplier 18 = J18.multiplier ∧ multiplier 19 = J19.multiplier ∧
      multiplier 20 = J20.multiplier ∧ multiplier 21 = J21.multiplier ∧
      multiplier 22 = J22.multiplier ∧ multiplier 23 = J23.multiplier ∧
      multiplier 24 = J24.multiplier :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each of the 25 odd inverse trial fields has 300 radial and 150 angular modes, and its scale is
the word of `22`. The kernel evaluates the selection for every index. -/
theorem field_shape (j : Fin 25) :
    (field j).radial = 300 ∧ (field j).angular = 150 ∧
      (field j).scale = 0x4036000000000000 := by
  revert j
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd
