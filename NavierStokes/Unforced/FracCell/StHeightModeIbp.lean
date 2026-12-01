/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statement: integration by parts in the height for an angular mode on a cell

## Motivation

The relations between the coefficients of a velocity mode and of its axial derivative on the
rectangle of a cell come from an integration by parts in `z`. The modes have only weak
derivatives, so this step is stated as a proposition and proved separately. This module
states it. It serves the analogue with fractional dissipation, in the bound of one cell
(question `unforced`); the cell layer of the unforced equations uses it too.

## The idea

For a field of second order, the column `Gₙ(a, 2)` of the gradient mode is the derivative in
`z` of the velocity mode `vₙ(a)`. On the rectangle `[r₁, r₂] × [z₁, z₂]`, with the line weight
and a test function `f(r) h(z)` whose factor `h` vanishes at `z₁` and `z₂`, there is no
boundary term: `∫ lineWeight · vₙ(a) · f h' = -∫ lineWeight · Gₙ(a, 2) · f h`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CellFormula.HeightModeIbpStatement`: for every field of
  second order, every `n`, every cell box `K` and every component `a`, the function
  `lineWeight(r) · gradMode n a 2` is integrable on `K.rect`, and the identity above holds for
  every continuous `f` and every `h` of class `C¹` with `h(z₁) = h(z₂) = 0`.

## Relations

The modes are defined in `NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.HeightModeIbp` proves the statement. It is a hypothesis in
`NavierStokes.Unforced.FracCell.RelHeightCoef`, `NavierStokes.Unforced.FracCell.RelHeightSide`,
`NavierStokes.Unforced.FracCell.SharpCoefTail` and
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

The module states the proposition and does not prove it.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

def HeightModeIbpStatement : Prop :=
  ∀ (m : ℕ) (n : ℤ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ K : CellBox, IsCellBox K → ∀ a : Fin 3,
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a 2 p) K.rect ∧
      ∀ f h : ℝ → ℝ, Continuous f → ContDiff ℝ 1 h → h K.z₁ = 0 → h K.z₂ = 0 →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * modeVec m n v p.1 p.2 a * ((f p.1 * deriv h p.2 : ℝ) : ℂ) =
          -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * gradMode m n G a 2 p * ((f p.1 * h p.2 : ℝ) : ℂ)

end Breakdown.CellCert.CellFormula
