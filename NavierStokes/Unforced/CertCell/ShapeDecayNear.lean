/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements

/-!
# A smooth key field and its first two derivatives are bounded on every ball

The decay bounds for a key vector are proved in chart coordinates away from the origin, and on a
ball they follow from regularity alone.
`Breakdown.CertCell.GivenShape.IsKeyFieldSmooth.bounded_on_ball` shows that if `IsKeyFieldSmooth f`,
then for every `R` there is `C` with `‖f y‖ ≤ C`, `‖fderiv ℝ f y‖ ≤ C` and
`‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C` for all `‖y‖ ≤ R`. The second derivative is bounded because the
first is Lipschitz on a larger ball. `NavierStokes.Unforced.CertCell.ShapeTypeOneDecay`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecay` and
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder` use the lemma.

## Motivation

The decay bounds for a key vector are proved in chart coordinates away from the origin.
Near the origin, and on any ball, the bounds follow from regularity alone. This module
records that step. It serves the decay of the fields defined from shape data, in the cell
layer (question `unforced`).

## The idea

`IsKeyFieldSmooth f` says that `f` is continuously differentiable and that its derivative
is Lipschitz on every closed ball. A continuous function is bounded on a closed ball of
`ℝ³`, so `f` and its derivative are bounded there. The derivative of a function that is
Lipschitz with constant `L` near a point has norm at most `L` at that point, and where the
second derivative does not exist it is zero by convention; so the second derivative is
bounded on the ball as well.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.IsKeyFieldSmooth.bounded_on_ball`: if
  `IsKeyFieldSmooth f`, then for every `R` there is `C` such that `‖f y‖ ≤ C`,
  `‖fderiv ℝ f y‖ ≤ C` and `‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C` for all `y` with `‖y‖ ≤ R`.

## Relations

`Breakdown.CertCell.GivenShape.IsKeyFieldSmooth` is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The lemma is used by
`NavierStokes.Unforced.CertCell.ShapeTypeOneDecay`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecay` and
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- A field `f` with `IsKeyFieldSmooth f` and its first two derivatives are bounded on every ball.
For every `R` there is `C` such that `‖f y‖ ≤ C`, `‖fderiv ℝ f y‖ ≤ C` and
`‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C` for all `y` with `‖y‖ ≤ R`. -/
theorem IsKeyFieldSmooth.bounded_on_ball {f : Space → Fin 3 → ℂ} (hf : IsKeyFieldSmooth f) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ y : Space, ‖y‖ ≤ R →
      ‖f y‖ ≤ C ∧ ‖fderiv ℝ f y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C := by
  intro R
  have hK : IsCompact (Metric.closedBall (0 : Space) R) := isCompact_closedBall 0 R
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hf.smooth.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (hf.smooth.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨L, hL⟩ := hf.gradient_slope_bound (R + 1)
  refine ⟨max (max C₀ C₁) L, fun y hy => ?_⟩
  have hyK : y ∈ Metric.closedBall (0 : Space) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy
  have hnhds : Metric.closedBall (0 : Space) (R + 1) ∈ nhds y := by
    refine Metric.closedBall_mem_nhds_of_mem ?_
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (hC₀ y hyK).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC₁ y hyK).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (norm_fderiv_le_of_lipschitzOn ℝ hnhds hL).trans (le_max_right _ _)

end GivenShape

end CertCell

end Breakdown
