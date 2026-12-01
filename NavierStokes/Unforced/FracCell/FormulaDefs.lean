/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.FracCell.ParamDefs
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.EnergyDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The augmented vector of a cell, the row functional of a layout, and valid formula inputs

## Motivation

The form of one cell must be compared with an explicit real matrix, the exact formula, in
finitely many coordinates of the field. For this each part of the form has to be written as
a function of finitely many numbers. Which vector carries the low coefficients, which
identities express the parts, and what must a set of inputs satisfy? This module holds the
definitions and the statements. It serves the analogue with fractional dissipation, in the
cell calculus; the cell layer of the unforced equations also reaches it (question `unforced`).

## The idea

The form of a cell is the local form, minus a near part, minus a far part divided by a
share, plus squares of combinations of row residuals. The local form is bounded below by a
matrix on the data vector of the field. The near part is a weighted sum of squared
coefficients of fields that the low parts produce through the model; it is the value of a
matrix on the augmented vector, which lists the low coefficients of the resolved modes, the
multipliers `κ` and the numbers `ζ`. The far part is the value of a second matrix on the
same vector. A row residual is a row value minus a pairing; the pairing is a real linear
form of the augmented vector, and the row value is a real linear form of the data of a cell
layout and of `κ`, if the modes of the rows are polynomials on the cell and on its sides.
Formula inputs are valid if their coordinates give the data of every admissible field
linearly, and if the low coefficients, the row values and the lower bound of the local form
are as stated.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellFormula.augVector`: the vector of the low
  coefficients of a field tuple, of its multipliers `κ` and of `ζ`.
* **definition** `Breakdown.CellCert.CellFormula.NearIdentityStatement`,
  `Breakdown.CellCert.CellFormula.FarIdentityStatement`: the near weighted sum, and the far
  form, equal the values of the near matrix and of the far matrix at the augmented vector.
* **definition** `Breakdown.CellCert.CellFormula.RowYIdentityStatement`: for each row of the
  cell, the pairing of the row with the produced fields is the real part of a fixed linear
  form of the augmented vector.
* **definition** `Breakdown.CellCert.CellFormula.layoutRowValue`: the real linear form of the
  data of a layout and of `κ` attached to a row.
* **definition** `Breakdown.CellCert.CellFormula.IsRowShape`: the regularity of the rows of
  a cell: Lipschitz on the upper half of the solid, of class `C²` away from the axis, mirror
  symmetric, divergence free, of the class, and with modes that are polynomials on the
  rectangle after multiplication by a power of `r`.
* **definition** `Breakdown.CellCert.CellFormula.LayoutRowValueStatement`: for cell data, a
  row shape and a pressure layout, if the modes of the rows restricted to the segments are
  combinations of the test polynomials, the low row value of an admissible field is the row
  functional of its data.
* **definition** `Breakdown.CellCert.CellFormula.GaugeInvarianceStatement`: the row
  functional does not change when a pressure shift of a gauge shift is added to the data.
* **definition** `Breakdown.CellCert.CellFormula.IsFormulaInputs`, with
  `Breakdown.CellCert.CellFormula.CellFormulaInputs.coordsOf`: the five conditions on formula
  inputs described above, and the coordinates of a field: skeleton, interior, `κ/ν`, `ζ/ν`.
* **definition** `Breakdown.CellCert.CellFormula.CanonicalInputsValidStatement`: the
  canonical inputs of a pressure layout with a parametrization and a gauge shift are valid.

## Relations

The matrices, the layouts and the formula inputs are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`; the parts of the cell form in
`NavierStokes.Unforced.FracCell.CellDataDefs`. The statements are proved, some of them from
further statements, in
`NavierStokes.Unforced.FracCell.FormulaNear`, `NavierStokes.Unforced.FracCell.FormulaFar`,
`NavierStokes.Unforced.FracCell.FormulaRowY`, `NavierStokes.Unforced.FracCell.LayoutRowValue`,
`NavierStokes.Unforced.FracCell.GaugeInvariance` and
`NavierStokes.Unforced.FracCell.CanonicalInputs`.
`NavierStokes.Unforced.FracCell.FormulaRepresents` uses the valid inputs.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

section Synthesis

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)

end Synthesis

section Pieces

variable {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
  (R : CellRows N slots k)

def augVector (x : FieldTuple k) (ζ : Fin k → ℝ) : Aug S k → ℂ :=
  Sum.elim (fun i => lowCoef c K S B x i.1)
    (Sum.elim (fun i => ((x.2.2.2.1 i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

end Pieces

def NearIdentityStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      nearWeighted c K S B x.2.2.2.1 ζ x.1 x.2.1 R =
        quadFormValue (nearMatrix c K S B R) (augVector c K S B x ζ)

def RowYIdentityStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ, ∀ a ∈ R.rowSet,
      rowYPair c K S R B x.2.2.2.1 ζ x.1 x.2.1 a = (linForm (rowYVec c K S B R a) (augVector c K S B x ζ)).re

def FarIdentityStatement : Prop :=
  ∀ {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
    (R : CellRows N slots k), R.farSupport ⊆ lowSupport S →
    ∀ (x : FieldTuple k) (ζ : Fin k → ℝ),
      farFormValue c K S R B x ζ = quadFormValue (farMatrix S R) (augVector c K S B x ζ)

section RowFunctional

variable {k N slots : ℕ} (c : FracCellData k N) (α : ℝ)

def layoutRowValue (L : CellLayout) (R : CellRows N slots k) (a : Fin N) (u : L.Datum → ℂ) (κ : Fin k → ℝ) : ℝ :=
  (∑ d : L.Datum, layoutRowData c α L R a d * u d).re + ∑ i : Fin k, κ i * layoutRowKappa c a i

end RowFunctional

structure IsRowShape {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)
    (R : CellRows N slots k) : Prop where
  row_slope : ∀ a ∈ R.rowSet, ∃ L : NNReal,
    LipschitzOnWith L (c.row a) (K.solid ∩ {y | 0 ≤ cylHeight y})
  row_smooth : ∀ a ∈ R.rowSet, ∀ δ : ℝ, 0 < δ → ∃ f : Space → Space, ContDiff ℝ 2 f ∧
    ∀ y ∈ K.solid, 0 ≤ cylHeight y → δ ≤ cylRadius y → c.row a y = f y
  row_mirror : ∀ a ∈ R.rowSet, ∀ y ∈ K.solid, cylHeight y < 0 → c.row a y = mirror (c.row a (mirror y))
  row_solenoidal : ∀ a ∈ R.rowSet, ∀ y ∈ K.solid,
    ∑ i : Fin 3, inner ℝ (fderiv ℝ (c.row a) y (unitVector i)) (unitVector i) = 0
  row_class : ∀ a ∈ R.rowSet, IsClassField c.order (c.row a)
  row_low_velocity : ∀ a ∈ R.rowSet, ∀ n i, ∃ P ∈ polyFn (S.degHigh - 1) (S.degHigh - 1),
    ∀ p ∈ K.rect, p.1 ≠ 0 → ((rHat K p : ℝ) : ℂ) * rowModeVec c a n p i = P p
  row_low_position : ∀ a ∈ R.rowSet, ∀ n i b, ∃ P ∈ polyFn S.degHigh S.degHigh,
    ∀ p ∈ K.rect, p.1 ≠ 0 → ((rHat K p : ℝ) : ℂ) * (frameY p b * rowModeVec c a n p i) = P p
  row_low_turn : ∀ a ∈ R.rowSet, ∀ n i b, ∃ P ∈ polyFn S.degHigh S.degHigh,
    ∀ p ∈ K.rect, p.1 ≠ 0 → ((rHat K p : ℝ) : ℂ) * (frameTurnY p b * rowModeVec c a n p i) = P p
  row_low_gradient : ∀ a ∈ R.rowSet, ∀ n i b, ∃ P ∈ polyFn S.degHigh S.degHigh,
    ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ((rHat K p : ℝ) : ℂ) * rowModeGrad c a n p i b = P p

def LayoutRowValueStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R → IsRowShape c K S R → ∀ L : CellLayout, IsPressureLayout c K S B L →
    (∀ a ∈ R.rowSet, ∀ s n i, ∃ P : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, P t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = P p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = P p.1)) →
    (∀ a ∈ R.rowSet, ∀ s n, ∃ P : ℝ → ℂ, (∃ cf : Fin L.degSide → ℂ, ∀ t, P t = ∑ d, cf d * ((L.presSegment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.presSegment s).radial → p.1 = (L.presSegment s).level → rowModeVec c a n p 0 = P p.2) ∧
        (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level → rowModeVec c a n p 2 = P p.1)) →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ a ∈ R.rowSet,
      lowRowValue c K S α x a = layoutRowValue c α L R a (L.trueData x) x.2.2.2.1

def GaugeInvarianceStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R → IsRowShape c K S R → ∀ (L : CellLayout), IsPressureLayout c K S B L →
    (∀ a ∈ R.rowSet, ∀ s n, ∃ Pl : ℝ → ℂ, (∃ cf : Fin L.degSide → ℂ, ∀ t, Pl t = ∑ d, cf d * ((L.presSegment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.presSegment s).radial → p.1 = (L.presSegment s).level → rowModeVec c a n p 0 = Pl p.2) ∧
        (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level → rowModeVec c a n p 2 = Pl p.1)) →
    ∀ g : GaugeShift k, IsGaugeShift c L g → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ a ∈ R.rowSet, ∀ (u : L.Datum → ℂ) (κ : Fin k → ℝ),
        layoutRowValue c α L R a (fun d => u d + L.pressureShift g x d) κ = layoutRowValue c α L R a u κ

namespace CellFormulaInputs

variable {k N slots : ℕ} {S : CellScalars} (F : CellFormulaInputs k N S) (c : FracCellData k N) (K : CellBox)
  (B : CellBases) (R : CellRows N slots k)

def coordsOf (x : FieldTuple k) (ζ : Fin k → ℝ) (visc : ℝ) : F.Coord → ℝ :=
  Sum.elim (F.skeleton x) (Sum.elim (F.interior x) (Sum.elim (fun i => x.2.2.2.1 i / visc) (fun i => ζ i / visc)))

end CellFormulaInputs

structure IsFormulaInputs (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)
    (B : CellBases) (Cl : CellClasses) (rowSet : Finset (Fin N)) (F : CellFormulaInputs k N S) : Prop where
  coord_linear : IsLinearMap ℝ F.coordToData
  data_represents : ∀ x : FieldTuple k, IsAdmissible c x →
    F.coordToData (Sum.elim (F.skeleton x) (F.interior x)) = F.trueData x
  lowEntry_agree : ∀ x : FieldTuple k, IsAdmissible c x → ∀ i : LowSupp S,
    (F.lowEntry i).elim 0 (F.trueData x) = lowCoef c K S B x i.1
  row_value : ∀ x : FieldTuple k, IsAdmissible c x → ∀ a ∈ rowSet,
    lowRowValue c K S α x a = F.rowValue a (F.trueData x) x.2.2.2.1
  local_form : ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
    letI := F.dataFintype; letI := F.dataDecEq;
    quadFormValue F.localForm (F.dataVec (F.trueData x) x.2.2.2.1 ζ) ≤
      localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1

section Canonical

variable {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
  (R : CellRows N slots k) (L : CellLayout) (P : ParamData L.Datum) (α : ℝ) (g : GaugeShift k)

end Canonical

def CanonicalInputsValidStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N slots : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N slots k),
    IsCellData α c K S B Cl R → IsRowShape c K S R → ∀ (L : CellLayout) (P : ParamData L.Datum)
    (sel : Fin P.relCount → L.RelIndex), IsPressureLayout c K S B L → IsCellParam L P sel →
    ∀ g : GaugeShift k, IsGaugeShift c L g →
    (∀ a ∈ R.rowSet, ∀ s n i, ∃ Pl : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, Pl t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = Pl p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = Pl p.1)) →
    (∀ a ∈ R.rowSet, ∀ s n, ∃ Pl : ℝ → ℂ, (∃ cf : Fin L.degSide → ℂ, ∀ t, Pl t = ∑ d, cf d * ((L.presSegment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.presSegment s).radial → p.1 = (L.presSegment s).level → rowModeVec c a n p 0 = Pl p.2) ∧
        (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level → rowModeVec c a n p 2 = Pl p.1)) →
    IsFormulaInputs α c K S B Cl R.rowSet (canonicalInputs c K S B Cl R L P α g)

end CellFormula

end CellCert

end Breakdown
