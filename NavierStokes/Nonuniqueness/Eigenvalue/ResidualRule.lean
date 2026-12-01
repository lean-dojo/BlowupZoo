/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualTrace
public import NavierStokes.Nonuniqueness.Determinant.OddBallRule

/-!
# The rule bound of the ball energies

`ballRuleBound y e` bounds the ball energy of `Q ψ̄_a - T_a` by the radial rule (`40` panels on
`[0, 32]`) from node values `y` of the radial integrand within `e`. It enters the residual field
of the frozen fields from node values (`Eigenvalue.frozen_residual_field_of_rule`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Ball Real Finset

/-- The rule bound of the ball energy of `Q ψ̄_a - T_a` from node values `y` within `e`. -/
def ballRuleBound (y e : ℕ → Fin 32 → ℝ) : ℝ :=
  2 * π * ballQuadratureValue radialRule 32 40 y +
    2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
      2 / 10 ^ 11)

end NavierStokes.Nonuniqueness.Eigenvalue
