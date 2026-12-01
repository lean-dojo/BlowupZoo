/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataRows
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel

/-!
# The records of the row program of the residual for the November data

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of stored odd fields
(`Exact/OddPrograms/RowPrograms.lean`) is general in its record. Which records give the rows
that (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need: those of the 25
odd inverse fields, of the eigenfunction and of the trial of (4.87), at the November profile?

## The idea

The three families share everything but their data rows and the grid of these: the sizes
(`300` by `150` modes for a field, `700` by `350` for the profile), the slot widths (`224` bits
for the stages, the vectors and the series, `640` for the rows), the rows of the profile and
their angular rows (those of the even program), the angular rows of the odd family, the guard
widths and the caps. `residualBase` holds them. The first stages are rounded to the grid
`2^-80`, so the shift of a family is its data grid plus `62` minus `80`: `93` for the inverse
fields and the trial (grid `2^-111`), `109` for the eigenfunction (grid `2^-127`).

A node is a pair of a mesh `N` and a literal `lit` of words, with the index `a` of the
program: the words `slot 64 (2 * (k * a % (4 N)) + i) lit` are read as `cos (k β)`, `sin (k β)`.
The eigenvalue is an argument too: an integer `lam` on a grid `2^-gl`. A block of consecutive
fields of the inverse family is a record of its own (`j₀`, `F`), so that a kernel check can
take a few fields at a time.

## Main results

Definitions only (one example, the November data).

* `residualScalarGuard`, `residualLeafCap`: the guard widths of the 23 vectors and the caps of
  the 27 leaves.
* `residualBase N lit F r`: the shared part of a record, with the caps `2^245` of a row of the
  residual and `2^92` of a row of the weighted velocity.
* `inverseRowKernel N lit lam gl j₀ F`: the fields `j₀, …, j₀ + F - 1` of the 25 odd inverse
  fields; `eigenRowKernel N lit lam gl`: the eigenfunction; `auxiliaryRowKernel N lit lam gl`:
  the trial of (4.87).
* `meshKernel N lit F r rad sw pr lam gl`: a record at the mesh `N` with the words `lit`, with
  `F` fields, the shift `r`, the data rows `rad`, `sw`, `pr` and the integer `lam` on the grid
  `2^-gl`. The three records of the families are of this form at every mesh; the statements
  are in `MeshRows.lean`.

## Relations

`RowKernel` (`Exact/OddPrograms/RowPrograms.lean`); the data rows `rad`, `sw`, `pr`, `eigenRad`,
`eigenSw`, `eigenPr`, `auxiliaryRad`, `auxiliarySw`, `auxiliaryPr` of this folder; `oddLam`
(`AngularRows.lean`); `November.opLamP` (`ExactCert/OperatorRows/RowKernel.lean`),
`Residual.profileRad`, `Residual.profileSw` (`ExactCert/Residual/`), the rows of the profile
that the even program reads. The record of the even family is `November.operatorKernelOf`
(`Exact/InverseResidual/NovemberOperator.lean`).

## What stays open

Nothing is proved here. The caps of the leaves are the sizes measured with the interpreter at
one node of one field (the node `705` of the mesh `1410`, field `0`), with ten bits more for
the fields; the entries of the profile are those of the even record. The guard widths of the
17 vectors of the fields were first set in the same way; five of them were then raised,
because a floating-point evaluation over all nodes of the mesh `1410` and the three families
finds entries of the vectors `7` and `11` above the first widths near `β = 0` (for the field
`1` at the node `54` the kernel decides that the first width `80` of the vector `11` fails
and that the width `82` passes). The same evaluation leaves at least `2.9` bits below the cap
of every leaf of a field and of the profile and of every row (the constant leaf `23` has the
sum `2` against its cap `4` at every node). It is not a proof: a node that exceeds a width or
a cap fails its kernel check, and the widths were not evaluated at another mesh.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.November (opLamP)

/-- The guard widths of the 23 vectors of scalars, which are on the grid `2^-80`: an entry of
the vector `i` passes its guard if it is below `2^(g - 1)` in absolute value for the width
`g` of the vector. For the 17 vectors of the fields the widths leave at least four bits above
the largest entry that a floating-point evaluation finds over all nodes of the mesh 1410 for
the 25 odd inverse fields, the eigenfunction and the trial, and none is above `104`; the
vectors `2`, `5`, `7`, `11` and `14` (the swirl stages and the quotients by `sin β`, which
grow towards `β = 0`) are wider than the entries of the node in the middle of the mesh
suggest. The six of the profile have the widths of the even record. The widths are not
proved to suffice: the kernel check of a node decides it for that node. -/
def residualScalarGuard (i : ℕ) : ℕ :=
  List.getD [86, 92, 83, 91, 96, 87, 98, 95, 104, 92, 91, 86, 92, 98, 87, 95, 94, 90, 92, 88,
    92, 96, 90] i 0

/-- The caps of the sums of absolute values of the 27 leaves: two to the bits of the largest
sum seen at a node of one field and ten more for the leaves of the fields, the caps of the even
record for the ten of the profile, and `2` bits for the row of `2 cos θ`. -/
def residualLeafCap (i : ℕ) : ℕ :=
  Nat.pow 2 (List.getD [242, 241, 236, 88, 87, 83, 92, 92, 87, 92, 91, 86, 83, 88, 88, 88, 91,
    91, 91, 92, 92, 92, 88, 2, 240, 240, 230] i 0)

/-- The part of a record that the three families share, for the mesh `N` with the words `lit`,
`F` fields and the shift `r` of the first stages of the fields: the sizes, the slot widths, the
rows of the November profile, the angular rows of the odd family and of the profile, the guard
widths and the caps: `capX` for the rows of the residual, `capY` for the rows of the weighted
velocity (`Exact/OddPrograms/VelocityRowPrograms.lean`). The fields of the even record that
the odd programs do not read are zero. -/
def residualBase (N lit F r : ℕ) : OperatorKernel where
  N := N
  lit := lit
  F := F
  M := 300
  L := 150
  N₁ := 700
  K := 350
  w := 224
  v := 224
  wt := 224
  rad := fun _ ↦ 0
  pol := fun _ ↦ 0
  sw := fun _ ↦ 0
  pr := fun _ ↦ 0
  tab := fun _ _ ↦ 0
  prad := Residual.profileRad
  psw := Residual.profileSw
  r := r
  rp := r
  rt := 0
  rq := 102
  rs := 102
  W₂ := 224
  lam := fun f l ↦ slotLookup (224 * 601) 0 8 (oddLam f) l
  plam := fun f l ↦ slotLookup (224 * 1401) 0 9 (opLamP f) l
  r₂ := 80
  W := 640
  lg := 11
  moment := 0
  Tm := 0
  r₃ := 0
  gS := residualScalarGuard
  cap := residualLeafCap
  capX := Nat.pow 2 245
  capY := Nat.pow 2 92

/-- The record of the fields `j₀, …, j₀ + F - 1` of the 25 odd inverse fields, at the mesh `N`
with the words `lit` and the eigenvalue `lam` on the grid `2^-gl`. -/
def inverseRowKernel (N lit : ℕ) (lam : ℤ) (gl j₀ F : ℕ) : RowKernel where
  base := residualBase N lit F 93
  rad := fun j ↦ rad (Nat.add j₀ j)
  sw := fun j ↦ sw (Nat.add j₀ j)
  pr := fun j ↦ pr (Nat.add j₀ j)
  lam := lam
  gl := gl

/-- The record of the eigenfunction, a family of one field, at the mesh `N` with the words `lit`
and the eigenvalue `lam` on the grid `2^-gl`. -/
def eigenRowKernel (N lit : ℕ) (lam : ℤ) (gl : ℕ) : RowKernel where
  base := residualBase N lit 1 109
  rad := fun _ ↦ eigenRad
  sw := fun _ ↦ eigenSw
  pr := fun _ ↦ eigenPr
  lam := lam
  gl := gl

/-- The record of the trial of (4.87), a family of one field, at the mesh `N` with the words
`lit` and the eigenvalue `lam` on the grid `2^-gl`. -/
def auxiliaryRowKernel (N lit : ℕ) (lam : ℤ) (gl : ℕ) : RowKernel where
  base := residualBase N lit 1 93
  rad := fun _ ↦ auxiliaryRad
  sw := fun _ ↦ auxiliarySw
  pr := fun _ ↦ auxiliaryPr
  lam := lam
  gl := gl

/-- **A record of the row programs at the mesh `N` with the words `lit`**: the base
`residualBase N lit F r`, for `F` fields and the shift `r` of their first stages, the data
rows `rad`, `sw`, `pr` of the fields, and the integer `lam` on the grid `2^-gl` that stands
for the number `λ`. Every record with a base `residualBase` is of this form. -/
def meshKernel (N lit F r : ℕ) (rad sw pr : ℕ → ℕ → ℕ) (lam : ℤ) (gl : ℕ) : RowKernel where
  base := residualBase N lit F r
  rad := rad
  sw := sw
  pr := pr
  lam := lam
  gl := gl

end NavierStokes.Nonuniqueness.Exact.OddPrograms
