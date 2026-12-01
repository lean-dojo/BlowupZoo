/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpRowIdentity
public import NavierStokes.Unforced.FracCell.SharpTargetSquare

/-!
# The row coupling coefficients of a cell are square integrable

## Motivation

The pairing of a row field with the convection term is written mode by mode with the
coefficients `rowCouplingStrain`, `rowCouplingVelocity` and `rowCouplingFolded`. The
identities for these sums need the coefficients to be square integrable on the rectangle of
the cell. This module proves it. It serves the analogue with fractional dissipation, in the
bound for one cell of the fractional cell system (question `unforced`).

## The idea

Each coefficient is `r / w` (`w` the line weight) times a finite sum of products of a mode of
the model velocity or of the model curl with a mode of the row field. The model is bounded on
the region of the mesh, so its modes are bounded on the rectangle, and `r / w` is bounded
there. The row field is square integrable, so its modes are square integrable for the weight
`w`. A bounded function times a weighted square integrable one is weighted square integrable.
For a mode that the cell does not resolve, `rowCouplingFolded` adds `r` times a fixed linear
image of the velocity coefficient, which is treated in the same way.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.rowCouplingSquare_holds`: `RowCouplingSquareStatement`
  holds. For `1 < α < 5/4`, form data, cell data with an axisymmetric weight, a row `a` of the
  cell and every mode `n`, every entry of `rowCouplingStrain`, of `rowCouplingVelocity` and of
  `rowCouplingFolded` is measurable on the rectangle and its square times the line weight is
  integrable there.

This is the only declaration of the module.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.RowCouplingSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpRowIdentity`. The proof uses the lemmas on bounded and
weighted square integrable functions of `NavierStokes.Unforced.FracCell.SharpTargetSquare`. The
theorem is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

Nothing inside the module. That the model is bounded and measurable and that the row fields
are square integrable are parts of the form data, which a fractional cell system supplies.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpTargetSquare.Internal

theorem rowCouplingSquare_holds : RowCouplingSquareStatement := by
  intro α _ _ k N c hform K S B Cl slots R hcell _ a ha n
  have hK := hcell.box
  obtain ⟨C0, hC0⟩ := hform.model_bounded
  obtain ⟨mV, mC, _, _⟩ := hform.model_measurable
  have hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)) := boundedOnRect_rHat hK
  have bV : ∀ β j, BoundedOnRect K (fun p => modeVec c.order β c.modelVelocity p.1 p.2 j) :=
    fun β j => modeVec_bd hK mV _ _ j (fun y hy => (hC0 y (hcell.solid_in_region hy)).1)
  have bC : ∀ β j, BoundedOnRect K (fun p => modeVec c.order β c.modelCurl p.1 p.2 j) :=
    fun β j => modeVec_bd hK mC _ _ j (fun y hy => (hC0 y (hcell.solid_in_region hy)).2.1)
  have wRow : ∀ n j, IsWeightedSquareOn K (fun p => CellScalars.rowMode c a n p j) :=
    fun n j => modeVec_W hK (hform.base.row_two a) _ _ j
  refine ⟨fun i q => rowS_W hK c R a n hR bV wRow i q, fun i => rowV_W hK c R a n hR bC wRow i, fun i q => ?_⟩
  unfold CellScalars.rowCouplingFolded
  by_cases hn : n ∈ S.resolved
  · simp only [ite_eq_left hn]
    exact rowS_W hK c R a n hR bV wRow i q
  · simp only [ite_eq_right hn]
    exact fold_W hK _ (rowS_W hK c R a n hR bV wRow) (rowV_W hK c R a n hR bC wRow) i q

end Breakdown.CellCert.CellAnalysis
