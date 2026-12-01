/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.LayoutRowPressureBoundary

/-!
# The pressure pairing of one mode of a row, with the coefficients of the layout

## Motivation

The row value formula uses, for the pressure, the coefficients `presSideRowCoef` of the
layout, which are defined from the traces of the row modes on the pressure segments. This
module states the pressure boundary identity of one mode with exactly these coefficients.
It serves the analogue with fractional dissipation (question `unforced`), in the row value
formula of the bound for one cell.

## The idea

By hypothesis, on the line of each pressure segment the normal component of the row mode is
a combination `Σ_d cf_d · test_d` of the test polynomials of the segment. The coefficient
`presSideRowCoef c L a n s d` is a sign times a radius factor times the conjugate of
`segmentTrace` of that component with the test polynomial `d`. By
`Breakdown.FracInternal.LayoutRowPressureBoundary.trace_coef` the trace is the integral of
the component against `test_d` over the segment. In a valid pressure layout the test
polynomials of a segment are orthonormal on it, so this integral is `cf_d`. Hence the
coefficients of the layout are the coefficients `cf` with the sign and the radius factor,
and the boundary identity with the coefficients `cf` is the identity with the coefficients
of the layout.

## Main results

* **all** `Breakdown.FracInternal.LayoutRowPressureModeIdentity.mode_identity`: for
  `1 < α < 5/4`, valid cell data, row shape and pressure layout, an admissible field tuple
  `x` and a row `a` of the cell whose normal traces on the pressure segments are
  combinations of the test polynomials: for every mode `n`,
  `∫_rect r · pairC (mode n of the pressure gradient) (rowModeVec c a n p)` equals
  `Σ_s Σ_d presSideRowCoef c L a n s d` times the pressure moment of the segment `s` with
  the test polynomial `d`.

The module has 2 private lemmas.

## Relations

The module uses `Breakdown.FracInternal.LayoutRowPressureBoundary.boundary_pairing` and
`Breakdown.FracInternal.LayoutRowPressureBoundary.trace_coef`.
`NavierStokes.Unforced.FracCell.LayoutRowValuePressure` sums the identity over the modes of
the row.

## What stays open

Nothing inside the module. The hypothesis on the normal traces is the second trace
hypothesis of `Breakdown.CellCert.CellFormula.LayoutRowValueStatement`.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.FracInternal.LayoutRowPressureModeIdentity

open CellCert CellCert.CellFormula CellCert.CellAnalysis CellCert.CellAnalysis.CellScalars SteadyCert
  CellCert.Assembly

theorem mode_identity {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet)
    (hpres : ∀ a ∈ R.rowSet, ∀ s n, ∃ P : ℝ → ℂ, (∃ cf : Fin L.degSide → ℂ, ∀ t, P t = ∑ d, cf d * ((L.presSegment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.presSegment s).radial → p.1 = (L.presSegment s).level → rowModeVec c a n p 0 = P p.2) ∧
        (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level → rowModeVec c a n p 2 = P p.1))
    (n : ℤ) :
    ∫ p in K.rect, (p.1 : ℂ) * pairC (modeVec c.order n x.2.2.2.2 p.1 p.2) (rowModeVec c a n p) =
      ∑ s : Fin L.presCount, ∑ d : Fin L.degSide, presSideRowCoef c L a n s d *
        (L.presSegment s).moment true (L.pressMode n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d := by
  choose P hPcf hPtr using fun s => hpres a ha s n
  choose cf hcf using hPcf
  have htr : ∀ s, ∀ p ∈ K.rect,
      ((L.presSegment s).radial → p.1 = (L.presSegment s).level →
          rowModeVec c a n p 0 = ∑ d, cf s d * ((L.presSegment s).test d p.2 : ℂ)) ∧
        (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level →
          rowModeVec c a n p 2 = ∑ d, cf s d * ((L.presSegment s).test d p.1 : ℂ)) := by
    intro s p hp
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [(hPtr s p hp).1 h1 h2, hcf s]
    · rw [(hPtr s p hp).2 h1 h2, hcf s]
  have hcoef : ∀ s (d : Fin L.degSide), presSideRowCoef c L a n s d =
      edgeSign (L.presSegment s).level (L.presSegment s).other *
        (if (L.presSegment s).radial then ((L.presSegment s).level : ℂ) else 1) * (starRingEnd ℂ) (cf s d) := by
    intro s d
    unfold presSideRowCoef
    rw [LayoutRowPressureBoundary.trace_coef hα1 hα2 hc hD hR hL ha n s (P s) (hPtr s) d]
    have hP : P s = fun t => ∑ d', cf s d' * (((L.presSegment s).test d' t : ℝ) : ℂ) := funext (hcf s)
    rw [hP, CellCert.CellFormula.coef_of_trace (L.presSegment s) L.degSide (hL.presSegment_orthonormal s) (cf s) d]
  simp_rw [hcoef]
  exact LayoutRowPressureBoundary.boundary_pairing hα1 hα2 hc hD hR hL hx ha n cf htr

end Breakdown.FracInternal.LayoutRowPressureModeIdentity
