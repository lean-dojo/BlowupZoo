/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCellBound

/-!
# The statement of the bound in modes for one cell

## Motivation

The analytic half of the bound for one cell is proved in two steps: the density of the form is
rewritten in angular modes, and then the integral of the mode density is bounded from below.
This module states the second step (`CellModeBoundStatement`). It serves the analogue with
fractional dissipation, and the cell layer of the unforced chain reaches it too
(question `unforced`).

## The idea

The statement is for an admissible tuple `x`, pin multipliers `ζ` and a free vector `μ` of row
multipliers that vanishes outside the rows of the cell. Its right side is the integral over
the rectangle of `r` times the mode density (the sum over the modes of the local density, the
coupling with the model and the actuator terms), plus the pin terms, plus
`(2 / (4π)) ∑_a μ_a ⟨highCouplingField, row_a⟩`. Its left side is the local cell form, minus
the near and far weighted sums of high coefficients, minus terms in `μ`: twice
`∑_a μ_a · rowYPair a`, the class weights times `μ_a²`, and the near and far row squares. The
vector `μ` is what later produces the squares of the row residuals.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CellAnalysis.CellModeBoundStatement`: for `1 < α < 5/4`,
  form data `c`, cell data `IsCellData α c K S B Cl R` with an axisymmetric weight, every
  admissible `x`, every `ζ` and every `μ` with `μ a = 0` outside `R.rowSet`,
  `localCellForm - nearWeighted - farWeighted / farShare - 2 ∑_a μ_a · rowYPair a`
  `- ∑_a classRowWeight a · μ_a² - rowSquare μ - rowSquareFar μ / (1 - farShare)`
  is at most the right side described above.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StCellBound`. The statement is a hypothesis
of `Breakdown.CellCert.CellAnalysis.cellFormBound_of_modes` in
`NavierStokes.Unforced.FracCell.CellFormBound` and the conclusion of
`Breakdown.CellCert.CellAnalysis.cellModeBound_of_sharp` in
`NavierStokes.Unforced.FracCell.CellFormBoundSharp`.

## What stays open

Nothing is proved here; the module only states the proposition.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def CellModeBoundStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ, ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      CellScalars.localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1
          - CellScalars.nearWeighted c K S B x.2.2.2.1 ζ x.1 x.2.1 R
          - CellScalars.farWeighted c K S B x.2.2.2.1 ζ x.1 x.2.1 R / R.farShare
          - 2 * ∑ a ∈ R.rowSet, μ a * CellScalars.rowYPair c K S R B x.2.2.2.1 ζ x.1 x.2.1 a
          - ∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2
          - CellScalars.rowSquare c K S R B μ (fun _ _ => True)
          - CellScalars.rowSquareFar c K S R B μ / (1 - R.farShare)
        ≤ (∫ p in K.rect, p.1 * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
              + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p))
          + (∑ i, 2 * ζ i * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p)
          + 2 / (4 * Real.pi) *
              ∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a)

end CellAnalysis

end CellCert

end Breakdown
