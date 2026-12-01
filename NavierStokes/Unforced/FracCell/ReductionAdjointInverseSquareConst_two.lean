/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCert.InverseSquare

/-!
# The inverse square inequality holds with the constant 2 for fields of second order

## Motivation

The bound of the pairing with an adjoint field has terms in which a field is divided by the
distance to the origin. They are bounded through a constant `Hc` such that
`∫ |v|²/|y|² ≤ Hc² ∫ |∇v|²` for all fields of second order of a given symmetry order. This
module shows that `Hc = 2` is such a constant for every order. It serves the analogue with
fractional dissipation, in the bounds for the adjoint fields of the cell certificate
(question `unforced`).

## The idea

The inequality of Hardy in `ℝ³`, `∫ |v|²/|y|² ≤ 4 ∫ |∇v|²`, is proved in the folder of the
steady certificate for a measurable field in `L⁶` whose weak gradient is square integrable. A
field of second order has these properties, and `4 = 2²`. The symmetry of the field and its
second derivative are not used.

## Main results

The module has one theorem and no other declaration.

* **all** `Breakdown.CellCert.Reduction.inverseSquareConst_two`: for every natural number `m`,
  `InverseSquareConstStatement m 2` holds. That is: `0 ≤ 2`, and for every field of second order
  `(v, G, K)` of order `m` the function `|v|²/|y|²` is integrable and
  `∫ |v|²/|y|² ≤ 2² ∫ entrySq G`.

## Relations

Uses `Breakdown.SteadyCert.inverseSquareBound` of `NavierStokes.Unforced.FracCert.InverseSquare`
and the definition `Breakdown.CellCert.Reduction.InverseSquareConstStatement` of
`NavierStokes.Unforced.FracCell.ReductionAdjointDefs`. `NavierStokes.Unforced.FracCell.FinalChain`
passes it, with `Hc = 2`, to the bound of the adjoint pairing
(`Breakdown.CellCert.Reduction.adjointLocal_of_dual`), for the clause `adjoint_local`.

## What stays open

Nothing: the statement is proved for every order `m`. It does not use the symmetry of the
field, so it gives the constant of the inequality of Hardy for general fields.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

theorem inverseSquareConst_two (m : ℕ) : InverseSquareConstStatement m 2 := by
  refine ⟨by norm_num, ?_⟩
  intro v G K hv
  obtain ⟨hint, hle⟩ := inverseSquareBound v G hv.measurable_velocity hv.velocity_six hv.gradient_two
    hv.weak_gradient
  refine ⟨hint, ?_⟩
  calc (∫ y, ‖v y‖ ^ 2 / ‖y‖ ^ 2) ≤ 4 * ∫ y, entrySq (G y) := hle
    _ = (2 : ℝ) ^ 2 * ∫ y, entrySq (G y) := by norm_num

end Reduction

end CellCert

end Breakdown
