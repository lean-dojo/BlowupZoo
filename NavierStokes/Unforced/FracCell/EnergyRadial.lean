/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.EnergyRadialParts
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula

/-!
# The radial part of the energy of a cell as a quadratic form in the coefficients

## Motivation

The energy of a resolved mode on a cell has a part that comes from the derivative in the
radius `r`. Like the height part and the angular part, it must equal the value of a matrix on
the data vector of the field. This module puts the three pieces of that identity together.
It serves the analogue with fractional dissipation, in the bound of one cell
(question `unforced`).

## The idea

Let `F` be a combination of gradient modes and `dF` the same combination of their radial
derivative modes. The radial energy is the sum of three terms. The first is the weighted norm
of the derivative in `r` of the polynomial projection of `F`. The second, present only for a
cell that does not touch the axis, is a test supremum of `dF` with the weight
`(r - r₁)(1 - r̂²)`, where `r̂` is the radius scaled to `[-1, 1]`. The third is a test supremum
of `r̂ · dF` with the weight `r`. Each term is the value of one matrix, by a lemma of the
module of the parts. The matrix of the cell is the sum of the three matrices, and the value
of a sum of matrices is the sum of the values.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.componentRadial`: the proposition
  `RadialTraceStatement` implies `ComponentRadialStatement`: in an energy setting, for every
  resolved mode and every array `C`, the value at `u` of the radial projection matrix plus
  the radial inner matrix (omitted for a cell on the axis) plus the radial outer matrix equals
  the radial energy of the strain field and the radial field of `C`.

## Relations

The proof uses `Breakdown.CellCert.CellEnergy.RadialPieces.proj_piece`,
`Breakdown.CellCert.CellEnergy.RadialPieces.inner_piece` and
`Breakdown.CellCert.CellEnergy.RadialPieces.outer_piece` of
`NavierStokes.Unforced.FracCell.EnergyRadialParts`. The propositions are defined there and in
`NavierStokes.Unforced.FracCell.StEnergyProof`. The hypothesis is proved in
`NavierStokes.Unforced.FracCell.RadialTrace`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

The theorem has the trace statement in the radius as a hypothesis; another module of the
folder proves it.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

theorem componentRadial (hT : RadialTraceStatement) : ComponentRadialStatement := by
  intro α D _ _ k N c K B S modes Q q I v G H u hE n C
  rw [CellFormula.value_add, CellFormula.value_add,
    RadialPieces.proj_piece hT α c K B S I v G H u hE n C,
    RadialPieces.outer_piece hT α c K B S I v G H u hE n C]
  unfold CellBox.radialEnergy
  by_cases h : K.r₁ = 0
  · simp only [h, ite_true, RadialForm.value_zero]
  · simp only [h, ite_false, RadialPieces.inner_piece hT α c K B S I v G H u hE n C h]

end Breakdown.CellCert.CellEnergy
