/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Topology.Continuity

/-!
# Key fields of type two: from regularity off the origin and near the origin to regularity

The open sets `{0}ᶜ` and a ball about the origin cover `ℝ³`, so the regularity of a type two key
field can be proved on each. `Breakdown.CertCell.GivenShape.typeTwoKeySmooth_of` proves
`TypeTwoKeySmooth`, that is `C¹` on `ℝ³` with a gradient Lipschitz on every ball, from two
hypotheses on the type two key fields of valid data. They are `C¹` on `{0}ᶜ` with a derivative
Lipschitz on every shell `r ≤ ‖y‖ ≤ R` with `r > 0`, and `C¹` with a Lipschitz derivative on some
ball about the origin. `NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem.

## Motivation

The regularity of a type two key field is proved in two regions: on the complement of the
origin, with Lipschitz bounds on shells, and on a ball about the origin. This module glues
the two statements into the property that the shape step asks: continuously differentiable
on `ℝ³`, with a gradient that is Lipschitz on every ball. It serves the shape step of the
cell layer (question `unforced`).

## The idea

The two open sets, the complement of the origin and the ball of radius `ρ`, cover `ℝ³`, so a
function that is continuously differentiable on both is continuously differentiable. For the
Lipschitz bound, a closed ball of radius `R` is convex and is covered by two closed sets: the
closed ball of radius `ρ / 2` and the shell `ρ / 2 ≤ ‖y‖ ≤ R`. A map that is Lipschitz with
the same constant on two closed sets that cover a convex set is Lipschitz on it: the segment
between two points in different parts meets the intersection, and the two bounds add along
the segment.

## Main results

* **all** `Breakdown.CertCell.GivenShape.typeTwoKeySmooth_of`: if every key field of type two
  of valid data is continuously differentiable on `{0}ᶜ` with a derivative that is Lipschitz
  on every shell `r ≤ ‖y‖ ≤ R`, `r > 0`, and is continuously differentiable with a Lipschitz
  derivative on some ball about the origin, then `TypeTwoKeySmooth` holds.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.keyFieldSmooth_of_pieces`: the same for
  one function `f` from `ℝ³` to `ℂ³`, with the conclusion `IsKeyFieldSmooth f`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.contDiff_of_punctured_and_ball`: a
  function that is continuously differentiable on `{0}ᶜ` and on a ball of positive radius
  about the origin is continuously differentiable.
* **general lemma**
  `Breakdown.CertCell.GivenShape.Internal.slopeBoundOn_closedBall_of_annuli_and_ball`: a map on `ℝ³`
  that is Lipschitz on every shell and on a ball about the origin is Lipschitz on every closed ball
  about the origin.

## Relations

`Breakdown.CertCell.GivenShape.IsKeyFieldSmooth` and
`Breakdown.CertCell.GivenShape.TypeTwoKeySmooth` are defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The two hypotheses are proved in
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOff` and
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin`, and
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem to them.

The module uses the shared lemmas `PDE.Analysis.lipschitzOnWith_of_closed_cover_of_convex` of
`PDE.Analysis.Topology.Continuity`.

## What stays open

The two regional statements are hypotheses here; the library proves both, from facts on
splines and on the origin profile.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- A function that is continuously differentiable on `{0}ᶜ` and on a ball of positive radius about
the origin is continuously differentiable. -/
theorem contDiff_of_punctured_and_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} {ρ : ℝ} (hoff : ContDiffOn ℝ 1 f {0}ᶜ) (hball : ContDiffOn ℝ 1 f (Metric.ball 0 ρ))
    (hρ : 0 < ρ) : ContDiff ℝ 1 f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    exact hball.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  · exact hoff.contDiffAt (isOpen_compl_singleton.mem_nhds hy)

/-- A map on `ℝ³` that is Lipschitz on every shell and on a ball about the origin is Lipschitz on
every closed ball about the origin. -/
theorem slopeBoundOn_closedBall_of_annuli_and_ball {F : Type*} [PseudoMetricSpace F] {g : Space → F} {ρ : ℝ}
    (hρ : 0 < ρ) (hann : ∀ r R : ℝ, 0 < r → ∃ L : NNReal, LipschitzOnWith L g {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R})
    (hball : ∃ L : NNReal, LipschitzOnWith L g (Metric.ball 0 ρ)) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L g (Metric.closedBall 0 R) := by
  obtain ⟨L₁, h₁⟩ := hball
  obtain ⟨L₂, h₂⟩ := hann (ρ / 2) R (half_pos hρ)
  have hBc : IsClosed {y : Space | ρ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  refine ⟨max L₁ L₂, lipschitzOnWith_of_closed_cover_of_convex (convex_closedBall 0 R)
    (Metric.isClosed_closedBall (x := (0 : Space)) (ε := ρ / 2)) hBc ?_ ?_ ?_⟩
  · intro y hy
    by_cases h : ‖y‖ ≤ ρ / 2
    · left
      simpa using h
    · right
      refine ⟨le_of_lt (not_le.mp h), ?_⟩
      simpa using hy
  · refine (h₁.mono ?_).weaken (le_max_left _ _)
    exact Metric.closedBall_subset_ball (half_lt_self hρ)
  · exact h₂.weaken (le_max_right _ _)

/-- A map `f` from `ℝ³` to `ℂ³` satisfies `IsKeyFieldSmooth f` if it is regular on `{0}ᶜ` and on a
ball of positive radius about the origin. On `{0}ᶜ` it is `C¹` with a derivative that is Lipschitz
on every shell `r ≤ ‖y‖ ≤ R`, `r > 0`, and on the ball it is `C¹` with a Lipschitz derivative.
`IsKeyFieldSmooth f` says that `f` is continuously differentiable with a derivative that is
Lipschitz on every closed ball about the origin. -/
theorem keyFieldSmooth_of_pieces {f : Space → Fin 3 → ℂ}
    (hoff : ContDiffOn ℝ 1 f {0}ᶜ ∧
      ∀ r R : ℝ, 0 < r → ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R})
    (horig : ∃ ρ : ℝ, 0 < ρ ∧ ContDiffOn ℝ 1 f (Metric.ball 0 ρ) ∧
      ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (Metric.ball 0 ρ)) :
    IsKeyFieldSmooth f := by
  obtain ⟨ρ, hρ, hC, hL⟩ := horig
  exact ⟨contDiff_of_punctured_and_ball hoff.1 hC hρ,
    slopeBoundOn_closedBall_of_annuli_and_ball hρ hoff.2 hL⟩

end Internal

/-- If every key field of type two of valid data is regular off the origin and near the origin, then
`TypeTwoKeySmooth` holds. Off the origin means continuously differentiable on `{0}ᶜ` with a
derivative that is Lipschitz on every shell `r ≤ ‖y‖ ≤ R`, `r > 0`, and near the origin means
continuously differentiable with a Lipschitz derivative on some ball about the origin. The key
fields of type two are `keyVector P κ (D.amp κ) σ` with `κ.label.1 = 0`, and `TypeTwoKeySmooth` says
that they satisfy `IsKeyFieldSmooth`. -/
theorem typeTwoKeySmooth_of
    (hoff : ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P →
      IsTimeFieldData D → κ ∈ D.keys → κ.label.1 = 0 →
        ContDiffOn ℝ 1 (keyVector P κ (D.amp κ) σ) {0}ᶜ ∧
          ∀ r R : ℝ, 0 < r → ∃ L : NNReal,
            LipschitzOnWith L (fderiv ℝ (keyVector P κ (D.amp κ) σ)) {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R})
    (horig : ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P →
      IsTimeFieldData D → κ ∈ D.keys → κ.label.1 = 0 →
        ∃ ρ : ℝ, 0 < ρ ∧ ContDiffOn ℝ 1 (keyVector P κ (D.amp κ) σ) (Metric.ball 0 ρ) ∧
          ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (keyVector P κ (D.amp κ) σ)) (Metric.ball 0 ρ)) :
    TypeTwoKeySmooth := fun P D κ σ hP hD hκ h0 =>
  Internal.keyFieldSmooth_of_pieces (hoff P D κ σ hP hD hκ h0) (horig P D κ σ hP hD hκ h0)

end GivenShape

end CertCell

end Breakdown
