/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableExteriorPrograms
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Rows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableExteriorPrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Rows
public meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field `15` of the stored table of the inverse residuals

## Motivation

The energy outside the ball of radius `32` of the stored table field `P_15` of the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a quadratic form of its
coefficients. What does the program of that form return for the three frame components of this
field?

## The idea

Each value is computed once by compiled code when this module is elaborated. Nothing is trusted
in that step: the kernel evaluates the same program on the same rows and compares.

## Main results

For each frame component `k` (one example each): `inverseExtLitC15K{k}` and
`inverseExtC15K{k}` (the literal is the nonnegative part of
`tableExtValue exteriorLiterals inverseTableLayout inverseTableRow 15 k`).

## Relations

The program `tableExtValue` is that of `Exact/InverseResidual/TableExteriorPrograms.lean`; the
rounded moments are level 8's literals `exteriorLiterals`
(`Profile/FiniteRank/ExteriorLiteralsData.lean`); the table is that of
`ExactCert/InverseResidualTable/`. `Values.lean` collects the fields.

## What stays open

Nothing for the values. That they bound the energy of `P_15` outside the ball is in
`Bound.lean` (`inverseTable_hout`).
Written by `Computation/Exact/generate-residual-outside.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (exteriorLiterals intSum)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The nonnegative part of the exterior program of the radial component (`k = 0`) of
the field `15` of the stored table, computed during elaboration. A literal proves nothing:
`inverseExtC15K0` is its check. -/
def inverseExtLitC15K0 : ℕ :=
  computed_nat% (
    let T := inverseTableLayout
    let coef := (Array.range 301).map fun m ↦ tableExtCoefRow T (inverseTableRow 0) 15 m
    let theta := (Array.range 150).map fun l ↦ tableExtThetaRow exteriorLiterals T 0 l
    Int.toNat (intSum 301 fun m ↦
      let win := tableCoefWindow T (inverseTableRow 0) 15 m
      let beta := exteriorLiterals.betaRow m
      tableRowDot T.extLeftWidth T.extRightWidth
        (packedRowCombination T.extLeftWidth 150 150 (slotBias T.coefWidth)
          (fun l ↦ slot T.coefWidth l win) (fun l ↦ theta.getD l 0))
        (packedRowCombination T.extRightWidth 150 301 (slotBias 66)
          (fun m' ↦ slot 66 m' beta) (fun m' ↦ coef.getD m' 0))))

/-- The kernel evaluates the exterior program of the radial component of the field `15`
of the stored table: its nonnegative part is the stored literal. -/
theorem inverseExtC15K0 :
    Int.toNat (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow 15 0) =
      inverseExtLitC15K0 := by
  cega

/-- The nonnegative part of the exterior program of the polar component (`k = 1`) of
the field `15` of the stored table, computed during elaboration. A literal proves nothing:
`inverseExtC15K1` is its check. -/
def inverseExtLitC15K1 : ℕ :=
  computed_nat% (
    let T := inverseTableLayout
    let coef := (Array.range 301).map fun m ↦ tableExtCoefRow T (inverseTableRow 1) 15 m
    let theta := (Array.range 150).map fun l ↦ tableExtThetaRow exteriorLiterals T 1 l
    Int.toNat (intSum 301 fun m ↦
      let win := tableCoefWindow T (inverseTableRow 1) 15 m
      let beta := exteriorLiterals.betaRow m
      tableRowDot T.extLeftWidth T.extRightWidth
        (packedRowCombination T.extLeftWidth 150 150 (slotBias T.coefWidth)
          (fun l ↦ slot T.coefWidth l win) (fun l ↦ theta.getD l 0))
        (packedRowCombination T.extRightWidth 150 301 (slotBias 66)
          (fun m' ↦ slot 66 m' beta) (fun m' ↦ coef.getD m' 0))))

/-- The kernel evaluates the exterior program of the polar component of the field `15`
of the stored table: its nonnegative part is the stored literal. -/
theorem inverseExtC15K1 :
    Int.toNat (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow 15 1) =
      inverseExtLitC15K1 := by
  cega

/-- The nonnegative part of the exterior program of the swirl component (`k = 2`) of
the field `15` of the stored table, computed during elaboration. A literal proves nothing:
`inverseExtC15K2` is its check. -/
def inverseExtLitC15K2 : ℕ :=
  computed_nat% (
    let T := inverseTableLayout
    let coef := (Array.range 301).map fun m ↦ tableExtCoefRow T (inverseTableRow 2) 15 m
    let theta := (Array.range 150).map fun l ↦ tableExtThetaRow exteriorLiterals T 2 l
    Int.toNat (intSum 301 fun m ↦
      let win := tableCoefWindow T (inverseTableRow 2) 15 m
      let beta := exteriorLiterals.betaRow m
      tableRowDot T.extLeftWidth T.extRightWidth
        (packedRowCombination T.extLeftWidth 150 150 (slotBias T.coefWidth)
          (fun l ↦ slot T.coefWidth l win) (fun l ↦ theta.getD l 0))
        (packedRowCombination T.extRightWidth 150 301 (slotBias 66)
          (fun m' ↦ slot 66 m' beta) (fun m' ↦ coef.getD m' 0))))

/-- The kernel evaluates the exterior program of the swirl component of the field `15`
of the stored table: its nonnegative part is the stored literal. -/
theorem inverseExtC15K2 :
    Int.toNat (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow 15 2) =
      inverseExtLitC15K2 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
