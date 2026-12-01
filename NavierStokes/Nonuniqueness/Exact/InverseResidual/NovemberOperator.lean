/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Kernel
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Wide
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven

/-!
# The row program of the operator family for the November data

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) needs the norm over `ℝ³` of the operator part of
the residual of each of the 18 even inverse fields less its stored table. The row program of
`Exact/InverseResidual/OperatorRowPrograms.lean` is general in its record. Which record is the
one of the November data, and which stored rows does it read?

## The idea

The mesh is `N = 1410`, for which a kernel-checked table of words exists and which is above
level 8's bound `1304` for the exact rule. The velocity rows of the fields are those of the
certificate of (4.85) (grid `2^-103`, slots of `186` bits), the rows of the profile those of
the certificate of (4.65) (grid `2^-120`, slots of `224` bits), the table rows those of the
certificate of the ball. New are the rows of the stored pressure of the fields (`opPressRow`;
the program takes the opposite sign, which is the pressure of the operator field), the angular
rows of thirteen families for the fields and seven for the
profile on the grid `2^-80` (`opLamFieldRow`, `opLamProfileRow`), and the moment row
(`momentRow 640 80 2002`). Their literals are arguments of the record, so that this module
stores nothing.

Grids: every rounded first stage, every vector of scalars and every rounded series is on
`2^-80`; the rows are on `2^-222`; a form is on `2^-524` and is stored over `2^374`.

## Main results

Definitions only (one example, the November data).

* `opBinomField`, `opBinomProfile`, `opProfileKind`, `opLamFieldRow`, `opLamProfileRow`: the
  angular rows.
* `opPressRow`, `opTableRow`: the pressure rows and the table rows, all fields side by side.
* `opScalarGuard`, `opLeafCap`: the guard widths of the scalars and the caps of the leaves.
* `operatorKernelOf`, `opRowCheckOf`: the record and the check of a row.
* `OperatorKernel.withRows`, `opRowSumsOf`: the stored value of a row, for compiled code.

## Relations

`OperatorKernel`, `opRowCheck`, `opRowSums` (`Exact/InverseResidual/OperatorRowPrograms.lean`);
`angRow`, `momentRow` (`AngularRowPrograms.lean`); `Interaction.kernel`, `catLit0`, `catLit1`,
`catLit2` (`ExactCert/Interaction/Kernel.lean`); `Residual.profileRad`, `profileSw`, `binomLit`,
`trigTableLiteral1410` (`ExactCert/Residual/`); `inverseTableWide0`, `inverseTableWide1`,
`inverseTableWide2` (`ExactCert/InverseResidualTable/Wide.lean`); `centralBinomLiteral`
(`Profile/AngularConversionRows.lean`). The literals and the checks of the rows are in
`ExactCert/OperatorRows/`.

## What stays open

Nothing is proved here. The guard widths and the caps are sizes measured on rows of the mesh
with the interpreter; a row that exceeds one of them fails its kernel check.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased slotsArray)

/-- The central binomial coefficient `C(2n, n)`, `n ≤ 302`, from level 8's table. -/
def opBinomField (n : ℕ) : ℕ := slot 640 n NavierStokes.SpectralProfile.centralBinomLiteral

/-- The central binomial coefficient `C(2n, n)`, `n ≤ 700`, from the table of the certificate of
(4.65). -/
def opBinomProfile (n : ℕ) : ℕ := slot 1408 n Residual.binomLit

/-- The family of `angEntry` of the profile family `f`. -/
def opProfileKind (f : ℕ) : ℕ := List.getD [0, 1, 13, 14, 6, 7, 8] f 0

/-- The row of the column `l` of the family `κ` of the fields: `601` slots of `224` bits, on the
grid `2^-80`. -/
def opLamFieldRow (κ l : ℕ) : ℕ := angRow opBinomField 224 80 150 κ l

/-- The row of the column `l` of the family `f` of the profile: `1401` slots of `224` bits, on
the grid `2^-80`. -/
def opLamProfileRow (f l : ℕ) : ℕ := angRow opBinomProfile 224 80 350 (opProfileKind f) l

/-- The pressure row `m` of the 18 fields side by side: the numerators on the grid `2^103` of
the stored pressure words, in signed slots of `186` bits. -/
def opPressRow (m : ℕ) : ℕ :=
  packSlots (186 * 150) 18 fun j ↦ biasedPack 186 150 fun l ↦
    decodeWordToGrid 103 (Data.word (Data.InverseEven.field j).p m l)

/-- The row `m` of the component `k` of the stored tables, in slots of `144` bits. -/
def opTableRow (k m : ℕ) : ℕ :=
  cond (Nat.beq k 0) (inverseTableWide0.getNat m)
    (cond (Nat.beq k 1) (inverseTableWide1.getNat m) (inverseTableWide2.getNat m))

/-- The guard widths of the 23 vectors of scalars, which are on the grid `2^-80`: `80` bits, the
bits of the largest value seen on the rows of a float survey, three more, and the sign. -/
def opScalarGuard (i : ℕ) : ℕ :=
  List.getD [84, 88, 84, 86, 94, 84, 96, 84, 104, 90, 88, 84, 88, 88, 88, 88, 84, 90, 92, 88, 92,
    96, 90] i 0

/-- The caps of the sums of absolute values of the 27 leaves: the exponent of the grid of the
leaf (`222` for the field-only parts and the tables, `80` for the series, `0` for the row of
`2 cos θ`) plus the bits of the largest sum seen on the rows of a float survey and three more. -/
def opLeafCap (i : ℕ) : ℕ :=
  Nat.pow 2 (List.getD [235, 235, 235, 83, 83, 83, 86, 86, 86, 86, 86, 86, 83, 88, 88, 88, 91,
    91, 91, 92, 92, 92, 88, 2, 232, 232, 232] i 0)

/-- The record of the row program of the November data, for the literals `lamF f` and `lamP f`
of the angular rows of the fields and of the profile, `pressLit` of the pressure rows and
`momentLit` of the moment row. -/
def operatorKernelOf (lamF lamP : ℕ → ℕ) (pressLit momentLit : ℕ) : OperatorKernel where
  N := 1410
  lit := Residual.trigTableLiteral1410
  F := 18
  M := 300
  L := 150
  N₁ := 700
  K := 350
  w := 186
  v := 224
  wt := 144
  rad := Interaction.kernel.data 0
  pol := Interaction.kernel.data 1
  sw := Interaction.kernel.data 2
  pr := fun m ↦ slotLookup (186 * 2700) 0 9 pressLit m
  tab := opTableRow
  prad := Residual.profileRad
  psw := Residual.profileSw
  r := 85
  rp := 85
  rt := 22
  rq := 102
  rs := 102
  W₂ := 224
  lam := fun f l ↦ slotLookup (224 * 601) 0 8 (lamF f) l
  plam := fun f l ↦ slotLookup (224 * 1401) 0 9 (lamP f) l
  r₂ := 80
  W := 640
  lg := 11
  moment := zOfBiased 640 4005 momentLit
  Tm := 2002
  r₃ := 374
  gS := opScalarGuard
  cap := opLeafCap
  capX := Nat.pow 2 235
  capY := Nat.pow 2 235

/-- **The check of the row `a` of the mesh `1410`** (`β = aπ/2820`, `a ≤ 1410`) against the
stored value `S`. -/
def opRowCheckOf (lamF lamP : ℕ → ℕ) (pressLit momentLit a S : ℕ) : Bool :=
  (operatorKernelOf lamF lamP pressLit momentLit).opRowCheck a S

end NavierStokes.Nonuniqueness.Exact.November

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorKernel

/-- A record with its rows read from arrays: `D` holds the radial, polar, swirl and pressure
rows of the fields and the radial and swirl rows of the profile, `T` the rows of the three
components of the tables, `C` and `CP` the angular rows of the families of the fields and of
the profile. Compiled code reads a row of an array at once. -/
def withRows (K : OperatorKernel) (D T C CP : Array (Array ℕ)) : OperatorKernel :=
  { K with
    rad := fun m ↦ (D.getD 0 #[]).getD m 0
    pol := fun m ↦ (D.getD 1 #[]).getD m 0
    sw := fun m ↦ (D.getD 2 #[]).getD m 0
    pr := fun m ↦ (D.getD 3 #[]).getD m 0
    prad := fun m ↦ (D.getD 4 #[]).getD m 0
    psw := fun m ↦ (D.getD 5 #[]).getD m 0
    tab := fun k m ↦ (T.getD k #[]).getD m 0
    lam := fun f l ↦ (C.getD f #[]).getD l 0
    plam := fun f l ↦ (CP.getD f #[]).getD l 0 }

end NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorKernel

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (slotsArray)

/-- The record of the November data with its rows read into arrays, for compiled code. -/
def operatorKernelFast (lamF lamP : ℕ → ℕ) (pressLit momentLit : ℕ) : OperatorKernel :=
  (operatorKernelOf lamF lamP pressLit momentLit).withRows
    #[slotsArray (186 * 2700) 9 Interaction.catLit0, slotsArray (186 * 2700) 9 Interaction.catLit1,
      slotsArray (186 * 2700) 9 Interaction.catLit2, slotsArray (186 * 2700) 9 pressLit,
      Array.ofFn (n := 700) fun m ↦ Residual.profileRad m.val,
      Array.ofFn (n := 700) fun m ↦ Residual.profileSw m.val]
    #[Array.ofFn (n := 301) fun m ↦ opTableRow 0 m.val,
      Array.ofFn (n := 301) fun m ↦ opTableRow 1 m.val,
      Array.ofFn (n := 301) fun m ↦ opTableRow 2 m.val]
    (Array.ofFn (n := 13) fun f ↦ slotsArray (224 * 601) 8 (lamF f.val))
    (Array.ofFn (n := 7) fun f ↦ slotsArray (224 * 1401) 9 (lamP f.val))

/-- The stored value of the row `a`: `54` signed slots of width `256`. Compiled code computes
it once, with every row read into arrays; it proves nothing, and the kernel tests it with
`opRowCheckOf`. -/
def opRowSumsOf (lamF lamP : ℕ → ℕ) (pressLit momentLit a : ℕ) : ℕ :=
  (operatorKernelFast lamF lamP pressLit momentLit).opRowSums a

/-- The stored values of the rows `a₀, …, a₀ + n - 1`, one after the other in slots of
`256 * 54` bits. Compiled code reads the rows into arrays once for the `n` rows. -/
def opRowBatchOf (lamF lamP : ℕ → ℕ) (pressLit momentLit a₀ n : ℕ) : ℕ :=
  let K := operatorKernelFast lamF lamP pressLit momentLit
  packSlots (256 * 54) n fun i ↦ K.opRowSums (a₀ + i)

end NavierStokes.Nonuniqueness.Exact.November
