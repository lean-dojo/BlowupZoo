/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import PDE.Analysis.Calculus.FDeriv

/-!
# Pieces of the difference between the profile and the model: gradients and measurability

In the cell chain the difference of the profile and the model profile is a finite sum of pieces with
bounds. Under `BridgeStanding`, for pieces that are `C¹` in `(σ, y)` and sum to `profile - model`,
`Breakdown.CertReduction.smoothShiftPiecesHolds` shows that `∇profile - ∇model` is the sum of their
gradients, and that the pieces and their gradients are strongly measurable in `(σ, y)`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it to the composition, where
`Breakdown.CellLayerSystem.shiftValid_of_parts` derives `ShiftPiecesValid` for the pieces of a cell
system.

## Motivation

The clauses `gap_transfer` and `form_shift` of an extended certificate bound the cost of
replacing the profile by the model profile, and the cell chain writes the difference of the
two as a finite sum of pieces with bounds. This module proves, for continuously differentiable
pieces, the regularity facts that this decomposition needs, in the step from a cell system to
an extended certificate (question `unforced`).

## The idea

Let `profile - model = Σₐ pieceₐ` at every point, for every parameter of the parameter set,
with the profile and each piece continuously differentiable in `(σ, y)`. Then the model is the
profile minus a finite sum of differentiable fields, so it is differentiable in `y`, and the
derivative of the sum is the sum of the derivatives: `∇profile - ∇model = Σₐ ∇pieceₐ`. A
continuously differentiable function of `(σ, y)` is continuous, hence strongly measurable. Its
derivative in `y` is the full derivative composed with the inclusion of space into time and
space, so it is continuous and strongly measurable as well.

## Main results

* **all** `Breakdown.CertReduction.smoothShiftPiecesHolds`: the proposition
  `SmoothShiftPiecesHolds`. For all extended certificate data `d` with `BridgeStanding d` and
  all shift pieces `r`: if each piece is continuously differentiable in `(σ, y)` for the
  parameters of `d.params`, `pieceGrad` is the derivative of `piece` in `y`, and
  `profile - model` is the sum of the pieces, then `∇profile - ∇model` is the sum of the
  `pieceGrad`, and the pieces and the `pieceGrad` are strongly measurable in `(σ, y)`.

## Relations

`Breakdown.CertReduction.SmoothShiftPiecesHolds`, `Breakdown.CertReduction.BridgeStanding` and
`Breakdown.CertReduction.ShiftPieces` are defined in
`NavierStokes.Unforced.CellReduction.ReductionStatements`.
`Breakdown.CellLayerSystem.shiftValid_of_parts` of
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose` uses the proposition to prove
`Breakdown.CertReduction.ShiftPiecesValid` for the pieces of a cell system, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes this proof to it.

The module uses the shared lemmas `PDE.Analysis.hasFDerivAt_comp_prodMk_right_of_contDiff` and
`PDE.Analysis.continuous_fderiv_comp_prodMk_right` of `PDE.Analysis.Calculus.FDeriv`.

## What stays open

The bounds of the pieces (`piece_sup`, `piece_grad` of `ShiftPiecesValid`) are not proved here;
they are conditions of a cell system. The module proves only the three regularity facts.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

end Internal

open Internal in
/-- For shift pieces that are continuously differentiable in `(σ, y)` and sum to `profile - model`,
the `pieceGrad` sum to `∇profile - ∇model`. The pieces and the `pieceGrad` are then strongly
measurable in `(σ, y)`. This is the proposition `SmoothShiftPiecesHolds`, for extended certificate
data `d` with `BridgeStanding d`, parameters in `d.params`, and `pieceGrad` the derivative of
`piece` in `y`. -/
theorem smoothShiftPiecesHolds : SmoothShiftPiecesHolds := by
  intro k d r hB hC hG hV
  refine ⟨?_, ?_, ?_⟩
  · intro q hq σ y
    have hP : ∀ x, DifferentiableAt ℝ (d.profile q σ) x := fun x =>
      (hasFDerivAt_comp_prodMk_right_of_contDiff (hB.profile_smooth q hq) σ x).differentiableAt
    have hA : ∀ a x, DifferentiableAt ℝ (r.piece a q σ) x := fun a x =>
      (hasFDerivAt_comp_prodMk_right_of_contDiff (hC a q hq) σ x).differentiableAt
    have hM : d.model q σ = fun x => d.profile q σ x - ∑ a, r.piece a q σ x := by
      funext x
      rw [← hV q hq σ x, sub_sub_cancel]
    have hMd : DifferentiableAt ℝ (d.model q σ) y := by
      rw [hM]
      exact (hP y).sub (DifferentiableAt.fun_sum fun a _ => hA a y)
    have hD : (fun x => d.profile q σ x - d.model q σ x) = fun x => ∑ a, r.piece a q σ x :=
      funext (hV q hq σ)
    rw [← fderiv_fun_sub (hP y) hMd, hD, fderiv_fun_sum fun a _ => hA a y]
    exact Finset.sum_congr rfl fun a _ => (hG a q σ y).symm
  · intro a q hq
    exact (hC a q hq).continuous.stronglyMeasurable
  · intro a q hq
    have h : (fun z : ℝ × Space => r.pieceGrad a q z.1 z.2) =
        fun z => fderiv ℝ (fun x => (fun w : ℝ × Space => r.piece a q w.1 w.2) (z.1, x)) z.2 := by
      funext z
      exact hG a q z.1 z.2
    rw [h]
    exact (continuous_fderiv_comp_prodMk_right (hC a q hq)).stronglyMeasurable

end CertReduction

end Breakdown
