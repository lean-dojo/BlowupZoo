/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A11
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A12
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A13
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A22
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A23
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices.A33
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Families

/-!
# The coefficient matrices and the entry rows of the November compensation matrix

## Motivation

Which program does a node certificate of the fields `Q ψ` of Section 4.5.1 of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) run for the six entries of the November `Q`?

## The idea

The twelve matrix literals are read by entry and column order. With the radial family
`cos((2m+1) π ρ / 64)` of all six entries and the angular families of p. 61, `entryRows` gives
the six doubled two-sided rows at a node. This module has definitions only, so that a node
certificate depends on them and not on the proofs.

## Main results

Definitions only (one example, the November `Q`).

* `radial`: the radial families.
* `entryMatLit`, `entryMat`: the matrix literals and the signed matrices by entry.
* `nodeEntryRows`: the six entry rows at the node `u / v`.

## Relations

`entryRows`, `matrixOfLit` are those of `Exact/Forcing/EntryPrograms.lean`; `angular` is
`ExactCert/Ball/Families.lean`. `EntryRows.lean` proves what the rows certify. Level 8's twin is
`gramQRows qMatLit` (`Ball/QGram/QData.lean`).

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-entry-matrices.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The radial families of the six entries of the November `Q`: `cos((2m+1) π ρ / 64)` for all
of them (p. 61), in a form that compiled code can read. -/
def radial : Fin 6 → TrigFamily := fun _ ↦ .cosOdd

/-- The matrix literals of the six entries `11, 12, 13, 22, 23, 33`, with the angular modes in
order (`false`) or reversed (`true`). -/
def entryMatLit (s : Fin 6) (rev : Bool) : ℕ :=
  bif rev then
    (![entryMatA11t, entryMatA12t, entryMatA13t,
      entryMatA22t, entryMatA23t, entryMatA33t] : Fin 6 → ℕ) s
  else
    (![entryMatA11f, entryMatA12f, entryMatA13f,
      entryMatA22f, entryMatA23f, entryMatA33f] : Fin 6 → ℕ) s

/-- The signed coefficient matrices of the six entries of the November `Q`. -/
def entryMat (s : Fin 6) (rev : Bool) : ℤ := matrixOfLit (entryMatLit s rev)

/-- **The entry rows of the November `Q` at the node `u / v`**: six doubled two-sided rows of
`601` slots on the grid `2 ^ (-52)`. -/
def nodeEntryRows (u v : ℕ) : Six := entryRows radial angular entryMat u v

end NavierStokes.Nonuniqueness.Exact.November
