/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs
public import NavierStokes.Unforced.FracCell.MeshSkeletonPair
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The inverse matrix of the gauge of a tree entry

A tree entry shifts the pressure data of a perturbation by multiples of its gauge directions, with
coefficients that need the inverse of the matrix of the directions at the deleted keys. We define
that inverse from the values of the entry: `Breakdown.CertCell.GaugeKey.GaugeKeyValues.inverse` is
the complex matrix `inverse c e = incidenceInv c e / deletedWeight e`.
`NavierStokes.Unforced.CertCell.GaugeKeyValues` proves that it is a right inverse of the gauge
matrix under the conditions on the gauge values, and `NavierStokes.Unforced.CertCell.TopStatements`
uses it.

## Motivation

A tree entry shifts the pressure data of a perturbation by multiples of its gauge directions.
The coefficients are fixed by asking that the shifted values vanish at one deleted key for
each gauge class, which needs the inverse of the matrix of the directions at the deleted
keys. This module defines that inverse from the values of the entry. It serves the gauge
statement of the cell layer (question `unforced`).

## The idea

The gauge values contain an integer incidence matrix, a rational matrix `incidenceInv`, and
the weight of each deleted key. The conditions on the values say that the matrix of the
directions at the deleted keys is the incidence matrix with the row `e` multiplied by the
weight of the deleted key `e`, and that `incidenceInv` inverts the incidence matrix. So the
inverse is `incidenceInv` with the column `e` divided by that weight.

## Main results

The module has one definition.

* **definition** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.inverse`: the complex matrix
  `inverse c e = incidenceInv c e / deletedWeight e`.

## Relations

`Breakdown.CertCell.GaugeKey.GaugeKeyValues` and its conditions are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertCell.GaugeKey.GaugeKeyValues.matrix_mul_inverse`
(`NavierStokes.Unforced.CertCell.GaugeKeyValues`) proves that it is a right inverse of the
gauge matrix, and `NavierStokes.Unforced.CertCell.TopStatements` uses it in
`Breakdown.CertCell.TreeEntry.fieldGauge`.

## What stays open

Nothing is proved here. That the matrix is an inverse needs the conditions on the gauge
values, which are conditions on the data of a cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.GaugeKey

open Breakdown.CellCert.CellCoordinates Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellCoordinates.MeshSkeletonInternal

namespace GaugeKeyValues

variable (G : GaugeKeyValues)

/-- The complex matrix `inverse c e = incidenceInv c e / deletedWeight e`. Under the conditions on
the gauge values it is a right inverse of the gauge matrix (`GaugeKeyValues.matrix_mul_inverse`). -/
def inverse : Matrix (Fin G.count) (Fin G.count) ℂ :=
  fun c e => (G.incidenceInv c e : ℂ) / (G.deletedWeight e : ℂ)

end GaugeKeyValues

end Breakdown.CertCell.GaugeKey
