/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula

/-!
# The gauge shift of a cell layout built from two side values

## Motivation

The pressure of a cell is known up to a constant. The cell calculus removes this freedom: it
shifts the side pressure data of the angular mode zero so that chosen data, the gauge deleted
ones, vanish. This module proves that the shift built from two functionals `left` and `right`
is a valid gauge shift and that the deleted data of the shifted system vanish. It serves the
bound for one cell in the analogue with fractional dissipation, and the cell layer of the
unforced equations uses the same lemmas (question `unforced`).

## The idea

`L.gaugeShiftOf left right` takes the value `left x` on the side `r = r₁` and `right x` on the
side `r = r₂`; on a horizontal side it takes `right x` at the point `r₂` and `left x` elsewhere.
For the mode zero the shift of the side pressure datum `(s, j)` is then
`shiftCoefLeft (s, j) · left x + shiftCoefRight (s, j) · right x`. The true datum of the mode
zero is real, because conjugation of the data exchanges the modes `n` and `-n`. A gauge
specification names the deleted data: at most one edge datum and a set of root data. For the
edge the hypotheses give `right x = left x + gaugeJump` and opposite coefficients, so the
shifted datum is zero by a short computation. For a root the hypothesis `rootShifted = 0` is the
claim.

## Main results

* **all** `Breakdown.CellCert.CellFormula.gaugeShiftOf_of`: if `ConjugateDataStatement` holds,
  then `GaugeShiftOfStatement` holds. That is: for every pressure layout `L` with a gauge
  specification `sp` (`IsGaugeSpec`), and all `left`, `right` that are linear on admissible
  field tuples, satisfy `right x = left x + L.gaugeJump sp x` when `sp` has an edge, and
  `L.rootShifted left right x r = 0` for every root `r`, the shift `L.gaugeShiftOf left right`
  satisfies `IsGaugeShift`, and `L.shiftedData` of it vanishes at every datum with
  `L.IsGaugeDeleted`, for every admissible `x`.
* **all** `Breakdown.CellCert.CellFormula.GaugeShiftOf.Internal.shift_eq`: for the mode zero,
  the pressure shift of `L.gaugeShiftOf left right` at the side pressure datum `(s, j)` equals
  `L.shiftCoefLeft (s, j) * left x + L.shiftCoefRight (s, j) * right x`.
* **all** `Breakdown.CellCert.CellFormula.GaugeShiftOf.Internal.pdv_eq`: if `0` is a mode of
  `L`, then `L.pressureDatumValue x (s, j)` is the real part of the true side pressure datum of
  the mode zero.
* **all** `Breakdown.CellCert.CellFormula.GaugeShiftOf.Internal.true_real`: under
  `ConjugateDataStatement`, for a pressure layout and an admissible `x`, the true side pressure
  data of the mode zero are real.

## Relations

The two statements and `IsGaugeShift` are defined in
`NavierStokes.Unforced.FracCell.FormulaDataDefs`; `gaugeShiftOf`, `pressureShift`, the two
coefficients and `IsGaugeSpec` are in `NavierStokes.Unforced.FracCell.StatementDefs`. The
hypothesis is proved as `Breakdown.CellCert.CellFormula.conjugateData_holds`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` combines the two into
`Breakdown.CellCert.CellFormula.gaugeShiftOf_holds`. The modules
`NavierStokes.Unforced.FracCell.MeshMomentLinear` and
`NavierStokes.Unforced.FracCell.MeshSkeletonPair` use `shift_eq` and `pdv_eq`.

The module uses the shared lemma `Breakdown.CellCert.CellFormula.negMode_zero` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

## What stays open

`ConjugateDataStatement` is a hypothesis of this module; another module proves it. The
linearity of `left` and `right`, the jump condition at the edge and the root conditions are
hypotheses of the statement: the module that builds `left` and `right` has to supply them.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

namespace GaugeShiftOf.Internal

variable (L : CellLayout)

theorem shift_eq {k : ℕ} (left right : FieldTuple k → ℝ) (x : FieldTuple k)
    (n : L.modes) (s : Fin L.presCount) (j : Fin L.degSide) (h0 : (n : ℤ) = 0) :
    L.pressureShift (L.gaugeShiftOf left right) x (CellDatum.sidePressure n s j) =
      ((L.shiftCoefLeft (s, j) * left x + L.shiftCoefRight (s, j) * right x : ℝ) : ℂ) := by
  simp only [CellLayout.pressureShift, CellDatum.sidePressure, Sum.elim_inl, Sum.elim_inr, ite_eq_left h0]
  simp only [CellLayout.shiftCoefLeft, CellLayout.shiftCoefRight, CellLayout.gaugeShiftOf]
  split_ifs <;> push_cast <;> ring

theorem pdv_eq {k : ℕ} (hz : (0 : ℤ) ∈ L.modes) (x : FieldTuple k) (s : Fin L.presCount) (j : Fin L.degSide) :
    L.pressureDatumValue x (s, j) = (L.trueData x (CellDatum.sidePressure ⟨0, hz⟩ s j)).re := by
  simp only [CellLayout.pressureDatumValue, CellLayout.zeroMode, dite_eq_left hz]

theorem true_real (hc : ConjugateDataStatement) {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} (hL : IsPressureLayout c K S B L) {x : FieldTuple k} (hx : IsAdmissible c x)
    (n : L.modes) (h : (n : ℤ) = 0) (s : Fin L.presCount) (j : Fin L.degSide) :
    L.trueData x (CellDatum.sidePressure n s j) = ((L.trueData x (CellDatum.sidePressure n s j)).re : ℂ) := by
  have hcj := hc c K S B L hL x hx (CellDatum.sidePressure n s j)
  have hd : L.conjDatum (CellDatum.sidePressure n s j) = CellDatum.sidePressure n s j := by
    simp only [CellLayout.conjDatum, CellDatum.sidePressure, Sum.map_inr, Sum.map_inl, negMode_zero L n h]
  rw [hd] at hcj
  exact (Complex.conj_eq_iff_re.mp hcj.symm).symm

end GaugeShiftOf.Internal

open GaugeShiftOf.Internal in
theorem gaugeShiftOf_of (hc : ConjugateDataStatement) : GaugeShiftOfStatement := by
  intro k N c K S B L sp hL hsp left right hlin hedge hroot
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y a b hx hy
    obtain ⟨h1, h2⟩ := hlin x y a b hx hy
    refine ⟨h1, h2, fun r => ?_⟩
    simp only [CellLayout.gaugeShiftOf]
    split_ifs
    · exact h2
    · exact h1
  · intro _ x
    simp only [CellLayout.gaugeShiftOf, ite_eq_right hsp.box_ne]
  · intro x
    simp only [CellLayout.gaugeShiftOf, ite_true]
  · intro x hx d hd
    rcases d with i | i | i | i | ⟨n, s, j⟩ | i | i | i <;>
      simp only [CellLayout.IsGaugeDeleted, Sum.elim_inl, Sum.elim_inr] at hd
    obtain ⟨hn0, hmem⟩ := hd
    have hn : n = ⟨0, hsp.zero_mode⟩ := Subtype.ext hn0
    subst hn
    have hshift := shift_eq L left right x ⟨0, hsp.zero_mode⟩ s j rfl
    have hreal := true_real L hc hL hx ⟨0, hsp.zero_mode⟩ rfl s j
    have hpdv := pdv_eq L hsp.zero_mode x s j
    change L.trueData x (CellDatum.sidePressure _ s j) +
      L.pressureShift (L.gaugeShiftOf left right) x (CellDatum.sidePressure _ s j) = 0
    rw [hshift, hreal, ← hpdv, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
    rcases (hsp.deleted_eq (s, j)).mp hmem with he | hr
    · have hb := hsp.edge_balanced _ he
      have hne := hsp.edge_right_ne _ he
      have hj := hedge _ he x hx
      have hg : L.gaugeJump sp x = -(L.pressureDatumValue x (s, j)) / L.shiftCoefRight (s, j) := by
        simp only [CellLayout.gaugeJump, he]
      have hl : L.shiftCoefLeft (s, j) = -L.shiftCoefRight (s, j) := by linarith
      rw [hj, hg, hl]
      field_simp
      ring
    · have hz := hroot _ hr x hx
      unfold CellLayout.rootShifted at hz
      linarith

end Breakdown.CellCert.CellFormula
