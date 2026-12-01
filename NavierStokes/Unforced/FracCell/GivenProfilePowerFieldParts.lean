/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.GivenToolkit
public import NavierStokes.Unforced.FracCell.GivenProfileSmoothField
public import NavierStokes.Unforced.FracCell.GivenProfileBoundsFieldParts
public import NavierStokes.Unforced.FracCell.GivenProfilePowerFieldJumps

/-!
# The second derivative of a chart field: existence, decay and weighted modulus

## Motivation

The `L²` modulus of the second derivative of a chart field is derived from three facts on
that derivative. This module collects them in one statement. It serves the analogue with
fractional dissipation (question `unforced`), in the step from the cell system to the cell
certificate (the clause on the fractional power of the given profile).

## The idea

The gradient of a chart field is Lipschitz on every closed ball. A map that is Lipschitz on
balls is differentiable almost everywhere, and its derivative `H` is a weak derivative and
is measurable; so `H` is a weak second derivative of the field. The bound
`‖H y‖ ≤ C (1 + |y|)⁻³` and the weighted modulus are theorems of
`NavierStokes.Unforced.FracCell.GivenProfilePowerFieldJumps`.

## Main results

* **all** `Breakdown.FracInternal.ProfilePowerParts.fieldOf_second_parts`: for valid chart
  parameters `P`, field data `D` of order one and every `β` there is `H` such that: `H` is a
  weak second derivative of the gradient of `fieldOf P D β`; `H` is almost everywhere
  strongly measurable; `‖H y‖ ≤ C (1 + ‖y‖)⁻³` for all `y`; and
  `∫ (1 + ‖y‖)⁻³ ‖H (y + h) - H y‖ dy ≤ K ‖h‖` for all `‖h‖ ≤ 1`.

The module has no further declarations.

## Relations

The module uses `Breakdown.FracInternal.weakSecond_of_slopeOn` of
`NavierStokes.Unforced.FracCell.GivenToolkit`, `Breakdown.FracInternal.fieldOf_fderiv_slopeOn`
of `NavierStokes.Unforced.FracCell.GivenProfileSmoothField`, and
`Breakdown.FracInternal.ProfilePowerJumps.second_decay` and
`Breakdown.FracInternal.ProfilePowerJumps.fieldOf_second_weighted_modulus` of
`NavierStokes.Unforced.FracCell.GivenProfilePowerFieldJumps`.
`NavierStokes.Unforced.FracCell.GivenProfilePowerField` uses the theorem.

## What stays open

Nothing: the statement holds for all valid chart parameters and field data of order one.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracInternal

namespace ProfilePowerParts

open CellCert.GivenFields SteadyCert

theorem fieldOf_second_parts {P : ChartParams} {D : FieldData} (hP : IsChartParams P)
    (hD : IsFieldData P 1 D) (β : ℝ) :
    ∃ H : Space → (Space →L[ℝ] Space →L[ℝ] Space),
      IsWeakSecondDerivOf (fun y => fderiv ℝ (fieldOf P D β) y) H ∧ AEStronglyMeasurable H volume ∧
        (∃ C : ℝ, ∀ y : Space, ‖H y‖ ≤ C * (1 + ‖y‖) ^ (-(3 : ℝ))) ∧
          ∃ K : ℝ, ∀ h : Space, ‖h‖ ≤ 1 →
            ∫ y, (1 + ‖y‖) ^ (-(3 : ℝ)) * ‖H (y + h) - H y‖ ≤ K * ‖h‖ := by
  obtain ⟨hw, hm⟩ := weakSecond_of_slopeOn
    (_root_.Breakdown.FracInternal.fieldOf_fderiv_slopeOn hP hD β)
  exact ⟨fderiv ℝ (fderiv ℝ (fieldOf P D β)), hw, hm, Breakdown.FracInternal.ProfilePowerJumps.second_decay hP hD β,
    ProfilePowerJumps.fieldOf_second_weighted_modulus hP hD β⟩

end ProfilePowerParts

end FracInternal

end Breakdown
