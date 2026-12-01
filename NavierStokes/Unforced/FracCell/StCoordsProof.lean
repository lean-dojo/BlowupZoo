/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellCoordsDefs

/-!
# Statements: the linear relations of the data of a cell layout, and the exact formula bound

## Motivation

In the cell calculus an admissible field is represented on one cell by finitely many data:
coefficients of low parts and moments on the sides. These data are not independent. They
satisfy linear relations, which a parametrization uses to eliminate some of them. This module
states the relations, one proposition for each family, and the proposition that compares the
exact formula of a cell with the cell form. It serves the analogue with fractional
dissipation, in the bound of one cell (question `unforced`); the cell layer of the unforced
equations uses it too.

## The idea

A cell layout `L` has a matrix of relations `L.relationRow ρ d`, with rows indexed by ten
families of relations and columns by the data. Each proposition says: for a cell layout of a
cell and an admissible field `x`, `∑ L.relationRow ρ d · L.trueData x d = 0`, the sum over the
data `d`, for every `ρ` of one family. The families express, in the coefficients: the
velocity coefficients of positive radial degree, and of positive height degree, through the
coefficients of the radial and of the axial derivative; the angular column of the gradient
through the velocity; the vanishing trace of the gradient; a vanishing entry of the mode zero;
integrations by parts against the sides in `r` and in `z`; a relation on the axis; the flux
through a segment as a difference of stream values at its ends; and the moments of a side as
sums over its segments.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellFormula.RelRadialCoefStatement`,
  `Breakdown.CellCert.CellFormula.RelHeightCoefStatement`: the relations for the velocity
  coefficients of positive radial degree and of positive height degree.
* **definition** `Breakdown.CellCert.CellFormula.RelTurnStatement`,
  `Breakdown.CellCert.CellFormula.RelTraceStatement`,
  `Breakdown.CellCert.CellFormula.RelZeroModeStatement`: the angular relation, the trace and
  the mode zero.
* **definition** `Breakdown.CellCert.CellFormula.RelRadialSideStatement`,
  `Breakdown.CellCert.CellFormula.RelHeightSideStatement`,
  `Breakdown.CellCert.CellFormula.RelAxisStatement`: the relations with the side data in `r`
  and in `z`, and on the axis.
* **definition** `Breakdown.CellCert.CellFormula.RelStreamStatement`,
  `Breakdown.CellCert.CellFormula.RelSideSplitStatement`: the stream relation of each segment
  and the splitting of a side into segments.
* **definition** `Breakdown.CellCert.CellFormula.IsConjClosedParam`: the skeleton and the
  solved set of a parametrization are closed under the conjugation of data.
* **definition** `Breakdown.CellCert.CellFormula.ExactFormulaBoundStatement`: for
  `1 < α < 5/4`, form data, cell data with `R.farSupport ⊆ lowSupport S`, positive
  `c.splitVisc` and formula inputs `F` with `IsFormulaInputs`: for every admissible `x` and
  every `ζ`, the quadratic form of `F.exactFormula c K B R` at the coordinates
  `F.coordsOf x ζ c.splitVisc` is at most `cellForm / c.splitVisc`.

## Relations

The layout, its relation rows and its true data are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`, the formula inputs in the definition modules
imported through `NavierStokes.Unforced.FracCell.CellCoordsDefs`. The relations are proved in
the modules `NavierStokes.Unforced.FracCell.RelRadialCoef`,
`NavierStokes.Unforced.FracCell.RelHeightCoef`, `NavierStokes.Unforced.FracCell.RelTurn` and
the other modules with the prefix `Rel`; `NavierStokes.Unforced.FracCell.RelationsHold`
collects them. The exact formula bound is proved in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and used, with `IsConjClosedParam`, by
`NavierStokes.Unforced.FracCell.CellMatrixBound`.

## What stays open

The module states the propositions and proves none.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def RelRadialCoefStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inl ρ) d * L.trueData x d) = 0

def RelHeightCoefStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inl ρ)) d * L.trueData x d) = 0

def RelTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inl ρ))) d * L.trueData x d) = 0

def RelTraceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ)))) d * L.trueData x d) = 0

def RelZeroModeStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ))))) d * L.trueData x d) = 0

def RelRadialSideStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ)))))) d
        * L.trueData x d) = 0

def RelHeightSideStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ))))))) d
        * L.trueData x d) = 0

def RelAxisStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl ρ)))))))) d * L.trueData x d) = 0

def RelStreamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl ρ))))))))) d * L.trueData x d) = 0

def RelSideSplitStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr ρ))))))))) d * L.trueData x d) = 0

def IsConjClosedParam (L : CellLayout) (P : ParamData L.Datum) : Prop :=
  ∀ d, (d ∈ P.skeleton ↔ L.conjDatum d ∈ P.skeleton) ∧ (d ∈ P.solvedSet ↔ L.conjDatum d ∈ P.solvedSet)

def ExactFormulaBoundStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R → R.farSupport ⊆ lowSupport S → 0 < c.splitVisc →
    ∀ F : CellFormulaInputs k N S, IsFormulaInputs α c K S B Cl R.rowSet F →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      Finite.quadValue (F.exactFormula c K B R) (F.coordsOf x ζ c.splitVisc) ≤
        CellScalars.cellForm c K S R α B Cl x ζ / c.splitVisc

end CellFormula

end CellCert

end Breakdown
