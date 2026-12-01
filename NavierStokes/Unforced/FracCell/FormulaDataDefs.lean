/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ParamDefs
public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Statements on the data of a field in a cell layout

A cell layout lists the numbers that describe a field in one cell: coefficients of low modes,
moments on segments of the sides, values at corners. Here are the propositions the cell calculus
needs about them, among them `Breakdown.CellCert.CellFormula.RelationsHoldStatement`: every relation
row of a cell layout vanishes on the data of an admissible field. Others say that moments do not
depend on the strip chosen and that the data of the mode `-n` are conjugates of those of `n`.
Nothing is proved here; `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.CanonicalInputs` use the statements.

## Motivation

A cell layout lists the numbers that describe a field in one cell: coefficients of low
modes, moments on segments of the sides, values at corners. The cell calculus needs to know
that these numbers are well defined, satisfy linear relations, and can be reduced to real
coordinates after a shift of the pressure. Which statements say this? This module holds
them. It serves the analogue with fractional dissipation, in the cell calculus; the cell
layer of the unforced equations also reaches it (question `unforced`).

## The idea

A trace of a mode on a side is written as a strip moment, an integral over a strip next to
the side that involves the mode and its normal derivative. The face moments are the strip
moments on the four sides of the rectangle, against a test function. The statements then
say, for every admissible field: the moments do not depend on the strip chosen (segments and
corners); the data satisfy the linear relations of the layout, so they are recovered from a
free part by a parametrization; the face moments of the gradient modes are linear in the
data; the data of the mode `-n` are the conjugates of the data of the mode `n`; and the data
on the plane `z = 0` that the mirror symmetry forbids vanish. The pressure is defined up to
a constant in each cell. A gauge shift adds to the pressure data the data of a function that
is constant on the left side and on the right side; the last statements say that a suitable
shift makes the chosen pressure data vanish, and that the shifted data are fixed by real
coordinates.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellFormula.radialFaceMoment`,
  `Breakdown.CellCert.CellFormula.heightFaceMoment`: the strip moments of a pair `(F, dF)` on
  the sides `r = r₁`, `r = r₂` and on the sides `z = z₁`, `z = z₂` (with the weight `r`).
* **definition** `Breakdown.CellCert.CellFormula.SegmentIndependenceStatement`,
  `Breakdown.CellCert.CellFormula.CornerIndependenceStatement`: two segment records with the
  same line, ends and test functions give the same moments of the modes; two opposite corners
  give the same corner moment.
* **definition** `Breakdown.CellCert.CellFormula.RelationsHoldStatement`,
  `Breakdown.CellCert.CellFormula.TrueParamStatement`: every relation row of a cell layout
  vanishes on the data of an admissible field; a parametrization of the layout returns these
  data.
* **definition** `Breakdown.CellCert.CellFormula.StrainFaceStatement`, with
  `Breakdown.CellCert.CellFormula.CellLayout.strainFaceValue`: the face moment of a gradient
  mode against a basis polynomial is the strain face row applied to the data.
* **definition** `Breakdown.CellCert.CellFormula.LowEntryStatement`: the datum that a layout
  assigns to a low index is the low coefficient of the field.
* **definition** `Breakdown.CellCert.CellFormula.ConjugateDataStatement`,
  `Breakdown.CellCert.CellFormula.PlaneDeletedStatement`: the datum at the conjugate index is
  the conjugate datum; the data marked as deleted on the plane `z = 0` are zero.
* **definition** `Breakdown.CellCert.CellFormula.IsGaugeShift`, with
  `Breakdown.CellCert.CellFormula.CellLayout.rootShifted`: a shift with left, right and point
  values that are linear on admissible fields and agree at `r₁` and `r₂`; and a pressure datum
  after the shift.
* **definition** `Breakdown.CellCert.CellFormula.GaugeShiftOfStatement`,
  `Breakdown.CellCert.CellFormula.ShiftedRealReductionStatement`,
  `Breakdown.CellCert.CellFormula.ShiftedParamStatement`: the shift built from two linear
  functionals that annihilate the chosen pressure data is a gauge shift and its data vanish at
  the gauge deleted indices; the shifted data are determined by their real system coordinates;
  and a parametrization returns the shifted data.

## Relations

The layouts, the strip moments and the data are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. Most statements are proved in the module of the
same name without the suffix, for example `NavierStokes.Unforced.FracCell.SegmentIndependence`,
`NavierStokes.Unforced.FracCell.CornerIndependence`, `NavierStokes.Unforced.FracCell.RelationsHold`
and `NavierStokes.Unforced.FracCell.GaugeShiftOf`; the statement on the face moments is proved
in `NavierStokes.Unforced.FracCell.StrainFaceGuarded`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.CanonicalInputs` use them. Sixteen modules import this one.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def radialFaceMoment (K : CellBox) (F dF : ℝ × ℝ → ℂ) (e : Fin 2) (t : ℝ → ℝ) : ℂ :=
  if e = 1 then radialStripMoment K.r₂ K.r₁ K.z₁ K.z₂ F dF t
  else radialStripMoment K.r₁ K.r₂ K.z₁ K.z₂ F dF t

def heightFaceMoment (K : CellBox) (F dF : ℝ × ℝ → ℂ) (e : Fin 2) (t : ℝ → ℝ) : ℂ :=
  if e = 1 then heightStripMoment K.z₂ K.z₁ K.r₁ K.r₂ (fun r => r) F dF t
  else heightStripMoment K.z₁ K.z₂ K.r₁ K.r₂ (fun r => r) F dF t

def LowEntryStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ i d, L.lowEntry i = some d → L.trueData x d = CellScalars.lowCoef c K S B x i

def SegmentIndependenceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (n : ℤ) (S S' : FaceSegment),
      IsFaceSegment S → IsFaceSegment S' → S.radial = S'.radial → S.level = S'.level → S.lo = S'.lo →
        S.hi = S'.hi → S.testCoef = S'.testCoef → (S.radial → S.level ≠ 0) →
        (S.radial → 0 ≤ min S.level S.other ∧ 0 ≤ min S'.level S'.other) → ∀ (a : Fin 3) (d : ℕ),
          S.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d =
            S'.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d ∧
          (if S.radial then S.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) (L.secondModeOf n x a 0 2) d
            else S.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) =
          (if S'.radial then S'.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) (L.secondModeOf n x a 0 2) d
            else S'.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) ∧
          S.moment true (L.pressMode n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d =
            S'.moment true (L.pressMode n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d

def CornerIndependenceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (n : ℤ) (cr cz orr oz orr' oz' : ℝ), cr ≠ 0 → orr ≠ cr → oz ≠ cz →
      orr' ≠ cr → oz' ≠ cz → 0 ≤ min cr orr → 0 ≤ min cr orr' → ∀ a : Fin 3,
        cornerMoment cr orr cz oz (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
            (L.secondModeOf n x a 0 2) =
          cornerMoment cr orr' cz oz' (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
            (L.secondModeOf n x a 0 2)

def RelationsHoldStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ : L.RelIndex, ∑ d, L.relationRow ρ d * L.trueData x d = 0

def TrueParamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ (P : ParamData L.Datum) (sel : Fin P.relCount → L.RelIndex), IsCellParam L P sel →
      ∀ x : FieldTuple k, IsAdmissible c x → P.param (L.trueData x) = L.trueData x

namespace CellLayout

variable (L : CellLayout)

def strainFaceValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a b : Fin 3) (l : ℕ) : ℂ :=
  if e.val < 2 then radialFaceMoment L.box (L.gradModeOf n x a b) (L.secondModeOf n x a b 0)
      (sideRadialIndex e) (L.bases.heightPoly l)
  else heightFaceMoment L.box (L.gradModeOf n x a b) (L.secondModeOf n x a b 2)
      (sideHeightIndex e) (L.bases.radialPoly l)

end CellLayout

def StrainFaceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ), l ≤ L.degSide → (e.val = 0 → K.r₁ ≠ 0) →
        L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d

def ConjugateDataStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsPressureLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ d, L.trueData x (L.conjDatum d) = (starRingEnd ℂ) (L.trueData x d)

def PlaneDeletedStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsPressureLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ d, L.IsPlaneDeleted d → L.trueData x d = 0

structure IsGaugeShift {k N : ℕ} (c : FracCellData k N) (L : CellLayout) (g : GaugeShift k) : Prop where
  linear : ∀ (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
    g.left (a • x + b • y) = a * g.left x + b * g.left y ∧
      g.right (a • x + b • y) = a * g.right x + b * g.right y ∧
      ∀ r, g.point (a • x + b • y) r = a * g.point x r + b * g.point y r
  point_left : L.box.r₁ ≠ 0 → ∀ x, g.point x L.box.r₁ = g.left x
  point_right : ∀ x, g.point x L.box.r₂ = g.right x

namespace CellLayout

variable (L : CellLayout)

def rootShifted {k : ℕ} (left right : FieldTuple k → ℝ) (x : FieldTuple k)
    (i : Fin L.presCount × Fin L.degSide) : ℝ :=
  L.pressureDatumValue x i + L.shiftCoefLeft i * left x + L.shiftCoefRight i * right x

end CellLayout

def GaugeShiftOfStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (sp : GaugeSpec L), IsPressureLayout c K S B L → IsGaugeSpec L sp →
    ∀ left right : FieldTuple k → ℝ,
      (∀ (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
        left (a • x + b • y) = a * left x + b * left y ∧ right (a • x + b • y) = a * right x + b * right y) →
      (∀ e, sp.edge = some e → ∀ x, IsAdmissible c x → right x = left x + L.gaugeJump sp x) →
      (∀ r ∈ sp.roots, ∀ x, IsAdmissible c x → L.rootShifted left right x r = 0) →
      IsGaugeShift c L (L.gaugeShiftOf left right) ∧
        ∀ x : FieldTuple k, IsAdmissible c x → ∀ d, L.IsGaugeDeleted d →
          L.shiftedData (L.gaugeShiftOf left right) x d = 0

def ShiftedRealReductionStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (g : GaugeShift k), IsPressureLayout c K S B L → IsGaugeShift c L g → ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ d, L.IsGaugeDeleted d → L.shiftedData g x d = 0) →
      L.expandSystem (L.realPart (L.shiftedData g x)) = L.realPart (L.shiftedData g x)

def ShiftedParamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ (P : ParamData L.Datum) (sel : Fin P.relCount → L.RelIndex), IsCellParam L P sel →
      ∀ (g : GaugeShift k) (x : FieldTuple k), IsAdmissible c x →
        P.param (L.shiftedData g x) = L.shiftedData g x

end CellFormula

end CellCert

end Breakdown
