/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDefs

/-!
# Statements: the formula of a cell is a quadratic form in finitely many real coordinates

## Motivation

The cell calculus computes the cell form of a perturbation from finitely many data by an
explicit formula, and compares a given matrix with it. For this the formula must be a
quadratic form in the coordinates, with a matrix that can be read off by polarization, and
its ingredients must be linear in the low coefficients. This module states these facts. It
serves the analogue with fractional dissipation, in the bound of one cell (question
`unforced`); the cell layer of the unforced equations uses it too.

## The idea

The augmented vector of a field collects the coefficients of its low parts and the numbers
`κ` and `ζ`. The low parts are recovered from the augmented vector by a synthesis with the
polynomial basis (`SynthesisStatement`), and the coefficients of the targets of the sharp form
are linear in it (`YCoefLinearStatement`). A function `f` on `ℝ^ι` is a real quadratic form if
`f w = w · M w` for some matrix `M`. Then the polarized matrix, with entries
`(f(eᵢ + eⱼ) - f(eᵢ) - f(eⱼ))/2`, represents `f` (`PolarizationStatement`). The value of the
formula of a cell is such a function of the coordinates when the map from coordinates to data
is linear (`FormulaQuadraticStatement`).

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellFormula.SynthesisStatement`: for `1 < α < 5/4`, form
  data, a cell box with bases, an admissible field, every `ζ`, every resolved `n` and every
  point of the rectangle, the low parts of the mode `n` are `synthStrain` and `synthVelocity`
  of the augmented vector.
* **definition** `Breakdown.CellCert.CellFormula.YCoefLinearStatement`: for `1 < α < 5/4`,
  form data, cell data and every vector `U`, `yCoef U n j l a b = ∑ U e · yVec n j l a b e` and
  `yVelCoef U n j l a = ∑ U e · velVec n j l a e`, the sums over the entries `e`.
* **definition** `Breakdown.CellCert.CellFormula.IsRealQuadratic`,
  `Breakdown.CellCert.CellFormula.polarized`: real quadratic forms on `ℝ^ι` and the polarized
  matrix of a function.
* **definition** `Breakdown.CellCert.CellFormula.PolarizationStatement`: for a real quadratic
  form `f`, `quadValue (polarized f) w = f w` for all `w`.
* **definition** `Breakdown.CellCert.CellFormula.FormulaQuadraticStatement`: for formula
  inputs `F` with a linear map `F.coordToData`, `F.formulaValue c K B R` is a real quadratic
  form.

## Relations

The formula inputs and the augmented vector are defined in
`NavierStokes.Unforced.FracCell.StatementDefs` and `NavierStokes.Unforced.FracCell.FormulaDefs`.
The statements are proved in `NavierStokes.Unforced.FracCell.FormulaSynthesis`,
`NavierStokes.Unforced.FracCell.FormulaYLinear`, `NavierStokes.Unforced.FracCell.FormulaPolar`
and `NavierStokes.Unforced.FracCell.FormulaQuadratic`;
`NavierStokes.Unforced.FracCell.FormulaRepresents` and
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` use them.

## What stays open

The module states the propositions and proves none.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

def SynthesisStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases), IsCellBox K → IsCellBases K B →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ, ∀ n ∈ S.resolved, ∀ p ∈ K.rect,
      K.lowStrainAt c.order n S.degHigh x.2.1 p = synthStrain S B (augVector c K S B x ζ) n p ∧
        K.lowVelocityAt c.order n S.degHigh x.1 p = synthVelocity S B (augVector c K S B x ζ) n p

def YCoefLinearStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R →
    ∀ (U : Aug S k → ℂ) (n : ℤ) (j l : ℕ),
      (∀ a b : Fin 3, yCoef c K S B U n j l a b = ∑ e, U e * yVec c K S B n j l a b e) ∧
        ∀ a : Fin 3, yVelCoef c K S B U n j l a = ∑ e, U e * velVec c K S B n j l a e

def IsRealQuadratic {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ M : Matrix ι ι ℝ, ∀ w, f w = w ⬝ᵥ (M *ᵥ w)

def polarized {ι : Type} [DecidableEq ι] (f : (ι → ℝ) → ℝ) : Matrix ι ι ℝ := fun e e' =>
  (f (Pi.single e 1 + Pi.single e' 1) - f (Pi.single e 1) - f (Pi.single e' 1)) / 2

def PolarizationStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ), IsRealQuadratic f →
    ∀ w, Finite.quadValue (polarized f) w = f w

def FormulaQuadraticStatement : Prop :=
  ∀ {k N slots : ℕ} {S : CellScalars} (F : CellFormulaInputs k N S) (c : FracCellData k N) (K : CellBox)
    (B : CellBases) (R : CellRows N slots k), IsLinearMap ℝ F.coordToData →
    letI := F.dataFintype; IsRealQuadratic (F.formulaValue c K B R)

end CellFormula

end CellCert

end Breakdown
