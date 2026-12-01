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
# The pressure potential is regular: its weak gradient and its decay put together

The bridge asks of the pressure potential, a scalar, that it be measurable, have its pointwise
gradient as weak gradient, and decay with its gradient.
`Breakdown.PotentialShape.pressurePotentialRegular_of` joins the two halves, stated here as
`PressureWeakGradientRegular` and `PressureDecayRegular`, into the proposition
`PressurePotentialRegular`. `NavierStokes.Unforced.CellReduction.PotentialPartsClosed` applies it to
`Breakdown.PotentialShape.pressureValue_measurable_weak` and
`Breakdown.PotentialShape.pressureValue_decay_bounds`.

## Motivation

The remainder of an adjoint defect contains the gradient of a scalar, the pressure
potential. The bridge asks for measurability, a weak gradient that is the pointwise one, and
decay of the pressure and of its gradient. This module states the two halves and joins them
into the proposition `PressurePotentialRegular`. It serves the potentials of the adjoint
defect in the cell layer, for the clause `adjoint_defect` of the extended certificate
(question `unforced`).

## The idea

The proposition is a conjunction of four statements with one constant. The first two, on
measurability and on the weak gradient, form `PressureWeakGradientRegular`. The last two, on
decay, form `PressureDecayRegular`. The theorem takes the constant of the second and returns
the four statements.

## Main results

* **definition** `Breakdown.PotentialShape.PressureWeakGradientRegular`: for valid shape
  parameters and a valid potential series, the pressure potential is measurable in `(σ, y)`
  and, at each time, has its pointwise gradient as weak gradient.
* **definition** `Breakdown.PotentialShape.PressureDecayRegular`: for the same data there is
  `C` with `|p| ≤ C/(1 + |y|)²` everywhere and, almost everywhere, `|y| |∇p| ≤ C` and
  `|y|³ |∇p| ≤ C`.
* **all** `Breakdown.PotentialShape.pressurePotentialRegular_of`: the two propositions give
  `PressurePotentialRegular`.

## Relations

`Breakdown.PotentialShape.PressurePotentialRegular` is stated in
`NavierStokes.Unforced.CellReduction.PotentialShape`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` applies the theorem to
`Breakdown.PotentialShape.pressureValue_measurable_weak` and
`Breakdown.PotentialShape.pressureValue_decay_bounds`, and puts the result into the field
`pressure` of `Breakdown.PotentialShape.PotentialPieces`.

## What stays open

Nothing here: the theorem only assembles. Its two hypotheses are proved in
`NavierStokes.Unforced.CellReduction.PotPressureWeak` and
`NavierStokes.Unforced.CellReduction.PotPressureDecay`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

/-- The proposition that the pressure potential is measurable in `(σ, y)` and, at each time, has its
pointwise gradient as weak gradient. It is asked for valid shape parameters `P` and a valid
potential series `F`. The pressure potential is `pressureValue P F`, and measurable means up to a
null set. -/
def PressureWeakGradientRegular : Prop :=
  ∀ (P : ShapeParams) (F : PotentialSeries), IsShapeParams P → IsPotentialSeries F →
    AEStronglyMeasurable (fun z : ℝ × Space => pressureValue P F z.1 z.2) volume ∧
    ∀ σ, IsWeakScalarGradient (pressureValue P F σ) (gradientAt (pressureValue P F σ))

/-- The proposition that the pressure potential `p = pressureValue P F` decays, for valid shape
parameters `P` and a valid potential series `F`. It asks for `C` with `|p| ≤ C/(1 + |y|)²`
everywhere and, at each time, `|y| |∇p| ≤ C` and `|y|³ |∇p| ≤ C` almost everywhere. -/
def PressureDecayRegular : Prop :=
  ∀ (P : ShapeParams) (F : PotentialSeries), IsShapeParams P → IsPotentialSeries F → ∃ C : ℝ,
    (∀ σ y, |pressureValue P F σ y| ≤ C / (1 + ‖y‖) ^ 2) ∧
    ∀ σ, ∀ᵐ y, ‖y‖ * ‖gradientAt (pressureValue P F σ) y‖ ≤ C ∧
      ‖y‖ ^ 3 * ‖gradientAt (pressureValue P F σ) y‖ ≤ C

/-- `PressureWeakGradientRegular` and `PressureDecayRegular` imply `PressurePotentialRegular`. That
is: for valid shape parameters and a valid potential series, the pressure potential `p` is
measurable up to a null set and has its pointwise gradient as weak gradient at each time. There is
`C` with `|p| ≤ C/(1 + |y|)²` everywhere and `|y| |∇p| ≤ C`, `|y|³ |∇p| ≤ C` almost everywhere. -/
theorem pressurePotentialRegular_of (hw : PressureWeakGradientRegular) (hd : PressureDecayRegular) :
    PressurePotentialRegular := by
  intro P F hP hF
  obtain ⟨hm, hg⟩ := hw P F hP hF
  obtain ⟨C, hv, ha⟩ := hd P F hP hF
  exact ⟨C, hm, hg, hv, ha⟩

end PotentialShape

end Breakdown
