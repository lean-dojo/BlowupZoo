/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceSides

/-!
# Rows evaluated on the cell data: linearity, polynomial test functions, corner values

## Motivation

The quadratic form of one cell is evaluated on finitely many data of a field (`trueData`):
coefficients inside the cell and moments on its faces. The family of the modules
`StrainFace` shows that each moment of an entry of the gradient on a face is a fixed linear
combination of these data (`StrainFaceStatement`). The composition of the rules of the
family rests on a few algebraic facts about rows and about polynomial test functions. This
module states these facts. It serves the analogue with fractional dissipation, in the bound
for one cell (question `unforced`).

## The idea

A row is a complex function `R` on the index set of the data of a cell layout `L`. Its value
on a tuple of fields `x` is `ev L x R = ∑_d R d · L.trueData x d`. This value is linear in
the row, and the unit row at a datum returns that datum. The test functions on a face are
polynomials. A sum `∑_{i ≤ D} cᵢ uⁱ` is a polynomial function of degree at most `D`, its
derivative has degree at most `D - 1`, and its product with the variable has degree at most
`D + 1`. The corner row of a cell returns the value of a velocity mode at a corner of the
rectangle.

## Main results

The module has private declarations only: one definition and eleven lemmas. The definition
`ev` is the value of a row on the data of a tuple of fields. Five lemmas say that `ev` is
additive, commutes with differences, with the sign and with the multiplication by a complex
number, and that the unit row at `d` gives `L.trueData x d`. Five lemmas are about
`IsPolyFn`: the sum `∑_{i ≤ D} cᵢ uⁱ` has degree at most `D`; a bound on the degree can be
raised; the derivative has degree at most `D - 1`; `r ↦ r f(r)` has degree at most `D + 1`;
a polynomial function of bounded degree is a polynomial function (`IsAnyPolyFn`). The last
lemma says that in a valid cell layout the row `cornerAt n i j a` evaluated on the data is
`cornerValue n x i j a`, for the corners on the outer radial face and, when `r₁ ≠ 0`, for
all four corners.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StrainFaceSides`. The definitions
`Breakdown.CellCert.CellFormula.IsPolyFn` and
`Breakdown.CellCert.CellFormula.CellLayout.cornerValue` are in
`NavierStokes.Unforced.FracCell.StrainFaceDefs`. The modules
`NavierStokes.Unforced.FracCell.StrainFaceGuarded` and
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` import the module. The first one
states the same twelve declarations again, as private declarations of its own, and proves
`Breakdown.CellCert.CellFormula.StrainFaceStatement` with them
(`Breakdown.CellCert.CellFormula.strainFace_of_axis`).

## What stays open

Nothing in the lemmas themselves. The lemma on the corner row does not cover the two corners
on the axis of a cell with `r₁ = 0`.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section
