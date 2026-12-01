/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowPrograms
public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePrograms
public import CAS.Numerics.Tactic

/-!
# The kernel test of a node of the pairings of the odd residual columns with the eigenfunction

## Motivation

(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
need three kinds of integrals over `ℝ³` or off the ball of radius `32`: the 25 pairings
`⟨R_j, v_raw⟩` of the residuals `R_j = (𝓛^U - λ_raw) Φ_j - ∇p_j` of the stored odd inverse
fields with the stored eigenfunction, the 25 norms off the ball of the columns
`T_j = R_j - μ_j v_raw`, and the norm of `v_raw`. All three are sums over the `8032` nodes
`a π / 4016` of the period of the mesh `2008` of integrals in `θ` of products of two tables. Which
test does the kernel run at one node?

## The idea

At a node the kernel computes the three rows of the residual table of every inverse field
(hwy-x-odd's row program) and the three rows of the weighted velocity of the eigenfunction, once.
From them it forms, on integers, the rows of `T_j` (`subScaledRow` with the integer
`μ_j · 484 · 2^142`) and three kinds of forms: `⟨R_j, V⟩`, `⟨T_j, T_j⟩` and `⟨V, V⟩`. Each form
is tested against a stored number with a tolerance (`pairFormsCheck`); the stored numbers are
floating point values and prove nothing. The stored value of a node is one natural number of
`54` signed slots of `96` bits: the slots `0` to `24` for `⟨R_j, V⟩` (grid
`1 / (484 · 2^50)`), `25` to `49` for `⟨T_j, T_j⟩` (grid `1 / (484² · 2^50)`), `50` for `⟨V, V⟩`
(grid `2^-60`), `51` to `53` caps of the sums of absolute values of the rows of `V` (units
`2^40`), of `R_j` and of `T_j` (units `2^180`). The weights of the nodes are not tested here:
their enclosures at this mesh are stored and proved in `ExactCert/EigenResidual/`.

A node is tested in two declarations, the fields `0` to `12` with the form `⟨V, V⟩`, and
the fields `13` to `24`: the kernel keeps what it computes until the end of a declaration,
and two declarations need 15.7 GB where one needs 21.2 GB, for two more seconds (measured at the
mesh 1410).

## Main results

Definitions only, for one example (the November data at the mesh `2008`).

* `multiplierNumerator`: the integers `μ_j · 484 · 2^142`.
* `fieldsKernel`, `velocityKernel`: the records of hwy-x-odd's programs at the mesh `2008`.
* `consChunk`, `storedForm`, `storedCapY`, `storedCapX`, `storedCapT`: the stored value of a
  node in chunks, and its slots.
* `residualRows`, `velocityRows`, `columnRows`: the rows of `R_j`, `V` and `T_j` at a node.
* `fieldsCheck`: for the fields `j₀, …, j₀ + n - 1`, the checks of the rows of hwy-x-odd's
  programs and the forms `⟨R_j, V⟩` and `⟨T_j, T_j⟩`.
* `normCheck`: the form `⟨V, V⟩`.
* `firstCheck`: `fieldsCheck 0 13` and `normCheck`, one declaration of a node.
* `NodeChecks`: the two tests of a node as one proposition.

## Relations

`RowKernel.rowCheck`, `residualRow`, `weightedVelocityCheck`, `weightedVelocityRow`
(`Exact/OddPrograms/RowPrograms.lean`, `VelocityRowPrograms.lean`) with the records
`inverseRowKernel`, `eigenRowKernel` (`ExactCert/OddPrograms/Records.lean`) at the words
`EigenResidual.trigTableLiteral2008` (hwy-x-odd names the records of the mesh `1410` only);
`pairFormsCheck`, `subScaledRow` (`Exact/RowPairing/NodePrograms.lean`); the weights of the
nodes are `EigenResidual.eigenWeightLower`, `eigenWeightUpper`
(`ExactCert/EigenResidual/PeriodWeightBounds.lean`); the record of the moments is the one of the
even family
(`November.opKernel` is `operatorKernelOf opLamF opLamP opPressLit opMomentLit`,
written out here so that this family does not import the nodes of that family). What a passed
test proves: `Exact/RowPairing/NodeSound.lean` and the soundness of the row program
(`inverseRowKernel_trigTableLiteral2008_residualRowsNear`,
`eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear`).

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
  NavierStokes.Nonuniqueness.Exact.OddPrograms NavierStokes.Nonuniqueness.Exact.RowPairing
open NavierStokes.Nonuniqueness.Exact.November (opLamF opLamP opPressLit opMomentLit
  operatorKernelOf)

/-- The integer `μ_j · 484 · 2^142` of the stored multiplier `μ_j` of the inverse field `j`:
the factor of the velocity rows, on the grid `2^-80`, in the rows of `T_j` on the grid
`1 / (484 · 2^222)`. -/
def multiplierNumerator (j : ℕ) : ℤ :=
  List.getD
    [-49148060875053993623272250773214689765319770112,
     55180479285316937495676267642200319787414847488,
     10039605686238149956360367957497384000852852736,
     -15384809643009527145197660887984150614437265408,
     -11158846199099330590606783633309650429793009664,
     8172669573844702702548784500674368753545248768,
     -6413557431111706132196009728259275861709029376,
     4416348502380570184817926239924733926786990080,
     -4726057643097380005644530351450692960319963136,
     4519280681018574027628468626825564022642835456,
     -2397512690017924458776713713431846358683222016,
     2251558771470464655582816643263023914577559552,
     2228566434234970827254553631024709731941875712,
     -1747239066110395317090043862435689743178006528,
     -1836303958410861866577304516114251405559070720,
     -5697890251543314289523670432157337393299456, 2059504426248660753267665489741495917036437504,
     -546534525483957432240515764058988643769909248,
     -1065101627147894610843037715605698445072924672,
     1233259032674715585434610501399188481496842240,
     -260919945869371645379289405237346254582710272,
     -1306758170335987463555145108348740847102066688,
     -276564394243685784263999220137189236501643264,
     -915232936814973170937285559220604462706982912, -35657520448300767695938835583333134298513408]
    j 0

/-- The record of the row program for the inverse fields `j₀, …, j₀ + n - 1` at the mesh `2008`,
with the stored eigenvalue `-4077108353970909 / 2^55` as the number `λ`. -/
def fieldsKernel (j₀ n : ℕ) : RowKernel :=
  inverseRowKernel 2008 EigenResidual.trigTableLiteral2008 (-4077108353970909) 55 j₀ n

/-- The record of the row programs for the eigenfunction at the mesh `2008`, with the stored
eigenvalue as the number `λ`. -/
def velocityKernel : RowKernel :=
  eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 (-4077108353970909) 55

/-- The number `c + rest · 2^w`: a stored value from its lowest chunk `c` of `w` bits and the
rest above it. A chain `consChunk w c₀ <| consChunk w c₁ <| … <| c_n` writes the stored value of
a node in short lines; the kernel reads it with one addition and one shift a chunk. -/
def consChunk (w c rest : ℕ) : ℕ := Nat.add c (Nat.shiftLeft rest w)

/-- The signed slot `p` of the stored value `L` of a node. -/
def storedForm (L p : ℕ) : ℤ := signedSlot 96 p L

/-- The stored cap of the sums of absolute values of the three velocity rows. -/
def storedCapY (L : ℕ) : ℕ := Nat.mul (Int.toNat (storedForm L 51)) (Nat.pow 2 40)

/-- The stored cap of the sums of absolute values of the rows of the residual tables. -/
def storedCapX (L : ℕ) : ℕ := Nat.mul (Int.toNat (storedForm L 52)) (Nat.pow 2 180)

/-- The stored cap of the sums of absolute values of the rows of the columns `T_j`. -/
def storedCapT (L : ℕ) : ℕ := Nat.mul (Int.toNat (storedForm L 53)) (Nat.pow 2 180)

/-- The row of the component `k` of the residual table of the inverse field `j₀ + j` at the
node `a`, from the record of the fields `j₀, …, j₀ + n - 1`. -/
def residualRows (j₀ n a j k : ℕ) : ℤ :=
  (fieldsKernel j₀ n).residualRow a j k

/-- The row of the component `k` of the weighted velocity of the eigenfunction at the node
`a`. -/
def velocityRows (a k : ℕ) : ℤ :=
  velocityKernel.weightedVelocityRow a 0 k

/-- The row of the component `k` of `T_j = R_j - μ_j V` for the inverse field `j₀ + j` at the
node `a`, on the grid of the residual rows. -/
def columnRows (j₀ n a j k : ℕ) : ℤ :=
  subScaledRow 640 701 (multiplierNumerator (Nat.add j₀ j)) (residualRows j₀ n a j k)
    (velocityRows a k)

/-- **The test of the fields `j₀, …, j₀ + n - 1` at the node `a`**: the check of the rows of
the residual tables, the check of the velocity rows, the forms `⟨R_j, V⟩` against the slots
`j₀ + j` and the forms `⟨T_j, T_j⟩` against the slots `25 + j₀ + j`. -/
def fieldsCheck (j₀ n a L : ℕ) : Bool :=
  (fieldsKernel j₀ n).rowCheck a &&
    velocityKernel.weightedVelocityCheck a 0 &&
    pairFormsCheck (operatorKernelOf opLamF opLamP opPressLit opMomentLit) 1001 300 332 36 292 4 n
      (residualRows j₀ n a) (fun _ ↦ velocityRows a) (fun j ↦ storedForm L (Nat.add j₀ j))
      (storedCapX L) (storedCapY L) &&
    pairFormsCheck (operatorKernelOf opLamF opLamP opPressLit opMomentLit) 1001 1001 474 36 434 4 n
      (columnRows j₀ n a) (columnRows j₀ n a)
      (fun j ↦ storedForm L (Nat.add 25 (Nat.add j₀ j)))
      (max (storedCapX L) (storedCapT L)) (storedCapT L)

/-- **The test of the form `⟨V, V⟩` of the node `a`** against the slot `50`, with the cap of
the velocity rows. -/
def normCheck (a L : ℕ) : Bool :=
  pairFormsCheck (operatorKernelOf opLamF opLamP opPressLit opMomentLit) 300 300 180 36 140 4 1
    (fun _ ↦ velocityRows a) (fun _ ↦ velocityRows a) (fun _ ↦ storedForm L 50)
    (storedCapY L) (storedCapY L)

/-- The first declaration of a node: the fields `0` to `12` and the form `⟨V, V⟩`. -/
def firstCheck (a L : ℕ) : Bool := fieldsCheck 0 13 a L && normCheck a L

/-- The two tests of the node `a` with the stored value `L`. -/
def NodeChecks (a L : ℕ) : Prop :=
  firstCheck a L = true ∧ fieldsCheck 13 12 a L = true

end NavierStokes.Nonuniqueness.Exact.OddPairing
