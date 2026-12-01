/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallNode
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableOutside

/-!
# The energy outside the ball of the fields of the stored table of the residuals

## Motivation

`November.even_residual_le_of_tables` asks, as its hypothesis `hout`, for bounds of the norms
outside the ball of radius `32` of the fields `P_j = tableField 22 (inverseTable j)` of the stored
table, for (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43). Which finite sum is this
norm, in the terms of the stored coefficients?

## The idea

A table field outside a ball is an integral over the compactified radius `β ∈ [β₀, π / 2]`,
`β₀ = arctan (32 / 22)`, and the tables of the stored table are sums of products
`cos 2mβ · Θ_{k,l}(θ)`. So the energy is `22³ · 4π` times the quadratic form of the stored
coefficients with the moments of the cosines on `[β₀, π / 2]` and of the angular modes.

## Main results

* `integral_compl_ball_tableField_inverseTable` (one example, all fields): the energy outside
  the ball of `tableField 22 (inverseTable j)` is `22³ · 4π` times the quadratic form of the
  coefficients `tableCoeffs inverseTableLayout inverseTableRow j`.
* `inverseTable_hout_of_form` (one example, all bounds `p`): the hypothesis `hout` of
  `even_residual_le_of_tables` from bounds of the quadratic forms.

## Relations

`FiniteRank.integral_compl_ball_tableField_intermediateTable` (`TableOutside.lean`),
`inverseTable` (`BallNode.lean`), `tableCoeffs` (`TableRowSound.lean`). Level 8 bounds the same
form for its table by a kernel family (`Profile/FiniteRank/ExteriorProgram.lean`,
`ExteriorEnergy.lean`, `ExteriorValues.lean`, `ExteriorBound.lean`).

## What stays open

The bounds of the quadratic forms are not here: the program of the form
(`TableExteriorPrograms.lean`), its soundness for every layout with a positive coefficient
width (`TableExteriorSound.lean`, `TableExteriorBound.lean`) and its kernel values with the
bounds of the 18 fields (`ExactCert/InverseResidualOutside/`: `inverseTable_hout`).
-/

@[expose] public noncomputable section

open MeasureTheory
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.FiniteRank (tableField thetaMode
  integral_compl_ball_tableField_intermediateTable)

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **The energy outside the ball of radius `32` of the field of the stored table of the
field `j`** is `22³ · 4π` times the quadratic form of its coefficients with the moments
`∫_{arctan (32/22)}^{π/2} cos 2mβ cos 2m'β dβ` and `∫₀^{π/2} Θ_{k,l} Θ_{k,l'} sin θ dθ`. -/
theorem integral_compl_ball_tableField_inverseTable (j : ℕ) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖tableField 22 (inverseTable j) x‖ ^ 2 =
      22 ^ 3 * (4 * Real.pi * ∑ k, ∑ m, ∑ l, ∑ m', ∑ l',
        tableCoeffs inverseTableLayout inverseTableRow j k m l *
          tableCoeffs inverseTableLayout inverseTableRow j k m' l' *
        ((∫ β in Real.arctan (32 / 22)..(Real.pi / 2),
            Real.cos (2 * m * β) * Real.cos (2 * m' * β)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), thetaMode k l θ * thetaMode k l' θ * Real.sin θ)) :=
  integral_compl_ball_tableField_intermediateTable
    (tableCoeffs inverseTableLayout inverseTableRow j) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **The hypothesis `hout` of `even_residual_le_of_tables` from bounds of the quadratic forms.** If
for every field `j` the number `22³ · 4π` times the quadratic form of the stored coefficients with
the moments outside the ball is at most `p j ²`, then the norm outside the ball of the field of
the stored table is at most `p j`. -/
theorem inverseTable_hout_of_form {p : Fin 18 → ℝ}
    (h : ∀ j : Fin 18, 22 ^ 3 * (4 * Real.pi * ∑ k, ∑ m, ∑ l, ∑ m', ∑ l',
        tableCoeffs inverseTableLayout inverseTableRow j k m l *
          tableCoeffs inverseTableLayout inverseTableRow j k m' l' *
        ((∫ β in Real.arctan (32 / 22)..(Real.pi / 2),
            Real.cos (2 * m * β) * Real.cos (2 * m' * β)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), thetaMode k l θ * thetaMode k l' θ * Real.sin θ)) ≤
        p j ^ 2) (j : Fin 18) :
    ∫ y in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖tableField 22 (inverseTable j) y‖ ^ 2 ≤ p j ^ 2 :=
  (integral_compl_ball_tableField_inverseTable j).le.trans (h j)

end NavierStokes.Nonuniqueness.Exact.November
