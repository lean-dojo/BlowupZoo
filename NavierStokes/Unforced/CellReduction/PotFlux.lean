/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotentialShape

/-!
# The flux potential is regular: its weak divergence and its decay put together

The bridge asks four things of the flux potential, a matrix field: measurability, a weak divergence
that is the pointwise one, decay of the flux, and decay of its divergence.
`Breakdown.PotentialShape.fluxPotentialRegular_of` assembles them into `FluxPotentialRegular` from
two hypotheses: the weak divergence, and the measurability with the two decay bounds for one
constant. `NavierStokes.Unforced.CellReduction.PotentialPartsClosed` applies it to
`Breakdown.PotentialShape.fluxMap_weakMatrixDivergence_of` and
`Breakdown.PotentialShape.fluxMap_measurable_decay`.

## Motivation

The remainder of an adjoint defect contains the divergence of a matrix field, the flux
potential. The bridge asks four things of it: measurability, a weak divergence that is the
pointwise one, decay of the flux, and decay of its divergence. This module joins the two
halves of the proof into the proposition `FluxPotentialRegular`. It serves the potentials of
the adjoint defect in the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

The proposition is a conjunction. The weak divergence is one hypothesis of the theorem. The
measurability and the two decay bounds, with one constant, are the other. The theorem takes
the constant of the second hypothesis and returns the four statements.

## Main results

* **all** `Breakdown.PotentialShape.fluxPotentialRegular_of`: if, for all valid shape
  parameters and potential series, the flux map has `matrixDivergence` as weak divergence at
  each time, and is measurable with `‖flux‖ ≤ C/(1 + |y|)²` everywhere and
  `|y| ‖div flux‖ ≤ C/(1 + |y|)²` almost everywhere, then `FluxPotentialRegular` holds.

The module has this one declaration.

## Relations

`Breakdown.PotentialShape.FluxPotentialRegular` is stated in
`NavierStokes.Unforced.CellReduction.PotentialShape`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` applies the theorem to
`Breakdown.PotentialShape.fluxMap_weakMatrixDivergence_of` and
`Breakdown.PotentialShape.fluxMap_measurable_decay`, and puts the result into the field `flux`
of `Breakdown.PotentialShape.PotentialPieces`.

## What stays open

Nothing here: the theorem only assembles. Its two hypotheses are proved in
`NavierStokes.Unforced.CellReduction.PotFluxDivergence` and
`NavierStokes.Unforced.CellReduction.PotFluxDecay`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

/-- If the flux map `fluxMap P F` has `matrixDivergence` as weak divergence at each time and is
measurable with two decay bounds, then `FluxPotentialRegular`. Both hypotheses are for all valid
shape parameters `P` and potential series `F`, and the bounds are `‖fluxMap P F σ y‖ ≤ C/(1 + |y|)²`
everywhere and `|y| ‖matrixDivergence (fluxMap P F σ) y‖ ≤ C/(1 + |y|)²` almost everywhere, with one
`C`. `FluxPotentialRegular` is the conjunction of these four statements with one constant. -/
theorem fluxPotentialRegular_of
    (hdiv : ∀ (P : ShapeParams) (F : PotentialSeries), IsShapeParams P → IsPotentialSeries F →
      ∀ σ, IsWeakMatrixDivergence (fluxMap P F σ) (matrixDivergence (fluxMap P F σ)))
    (hdec : ∀ (P : ShapeParams) (F : PotentialSeries), IsShapeParams P → IsPotentialSeries F → ∃ C : ℝ,
      AEStronglyMeasurable (fun z : ℝ × Space => fluxMap P F z.1 z.2) volume ∧
      (∀ σ y, ‖fluxMap P F σ y‖ ≤ C / (1 + ‖y‖) ^ 2) ∧
      ∀ σ, ∀ᵐ y, ‖y‖ * ‖matrixDivergence (fluxMap P F σ) y‖ ≤ C / (1 + ‖y‖) ^ 2) :
    FluxPotentialRegular := by
  intro P F hP hF
  obtain ⟨C, hmeas, hbound, hdivbound⟩ := hdec P F hP hF
  exact ⟨C, hmeas, hdiv P F hP hF, hbound, hdivbound⟩

end PotentialShape

end Breakdown
