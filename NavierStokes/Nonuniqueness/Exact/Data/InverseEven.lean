/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Cert.Shard
public meta import CAS.Cert.Shard
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J00
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J01
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J02
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J03
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J04
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J05
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J06
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J07
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J08
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J09
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J10
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J11
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J12
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J13
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J14
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J15
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J16
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J17
import CAS.Numerics.Tactic

/-!
# The 18 even inverse trial fields of the November data, by their index

## Motivation

How does a proof that runs over the 18 even inverse trial fields `Φ_jᵁ`, a Gram matrix for example,
reach the field of a given index?

## The idea

Each field has a module of its own, `InverseEven/J00.lean` to `InverseEven/J17.lean`, so that Lake
builds them side by side. This module selects among them by a tree of comparisons (`nat_tree%` of
SymLean), so the kernel reaches the field of index `j` in about 5 steps. The index is that of the
file name, `j = 0` to `17`, and of the retained even eigenpair `j` of `BallEigenpairs.lean`. An
index past the end selects one of the fields.

## Main results

* Definitions and their checks (one example, the stored numbers of the authors).
* `field`: the field of index `j`, for `j` from `0` to `17`.
* `field_eq`: for each of the 18 indices, `field j` is the field of the module of the file of index
  `j`.
* `field_shape`: each of the 18 fields has 300 radial and 150 angular modes and the scale word of
  `22`.

## Relations

`InverseEven/J00.lean` and the modules after it embed the tables. `Layout.lean` has `Field`.
`Samples.lean` reads an entry through this index. The paper's inverse field is the stored one with
the other sign: (4.13) and Section 6.4, in the basis of Remark 12, where the stored field is the raw
trial `Φ_j^U` and the paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section
1).

## What stays open

These are literals: no residual and no norm of the inverse field is bounded here. That the text
files hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseEven

/-- The even inverse trial field of index `j`, for `j` from `0` to `17`: the field of
`phi_even/UP_phi_0.mat` for `j = 0`, and so on. -/
def field (j : ℕ) : Field :=
  (nat_tree% [
    J00.field, J01.field, J02.field, J03.field, J04.field, J05.field, J06.field, J07.field,
    J08.field, J09.field, J10.field, J11.field, J12.field, J13.field, J14.field, J15.field,
    J16.field, J17.field]) j

/-- **The index is the index of the file.** For each `j` from `0` to `17`, `field j` is the field of
the module `J<j>`, which embeds the file of index `j`. The selection tree reduces to its leaf, so
each part holds by `rfl`. -/
theorem field_eq :
    field 0 = J00.field ∧ field 1 = J01.field ∧ field 2 = J02.field ∧ field 3 = J03.field ∧
      field 4 = J04.field ∧ field 5 = J05.field ∧ field 6 = J06.field ∧ field 7 = J07.field ∧
      field 8 = J08.field ∧ field 9 = J09.field ∧ field 10 = J10.field ∧ field 11 = J11.field ∧
      field 12 = J12.field ∧ field 13 = J13.field ∧ field 14 = J14.field ∧ field 15 = J15.field ∧
      field 16 = J16.field ∧ field 17 = J17.field :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each of the 18 even inverse trial fields has 300 radial and 150 angular modes, and its scale is
the word of `22`. The kernel evaluates the selection for every index. -/
theorem field_shape (j : Fin 18) :
    (field j).radial = 300 ∧ (field j).angular = 150 ∧
      (field j).scale = 0x4036000000000000 := by
  revert j
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseEven
