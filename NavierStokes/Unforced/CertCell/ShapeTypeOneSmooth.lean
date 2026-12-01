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
# Key fields of type one: from regularity off the origin and at the origin to regularity

A type one key field is `C¹` on `ℝ³` with a gradient that is Lipschitz on every ball, once this is
known off the origin and near the origin.
`Breakdown.CertCell.GivenShape.typeOneKeySmooth_of_off_origin` proves `TypeOneKeySmooth` from two
hypotheses on the key fields of type one of valid data, one for each region. Off the origin the
field is `C¹` with a derivative that is Lipschitz on compact subsets of `{0}ᶜ`, and at the origin it
is differentiable with a derivative that is Lipschitz on a closed ball about it.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem.

## Motivation

The regularity of a type one key field is proved in two regions by different arguments: on
the complement of the origin, and on a small ball about the origin. This module glues the two
statements into the property that the shape step asks: continuously differentiable on `ℝ³`,
with a gradient that is Lipschitz on every ball. It serves the shape step of the cell layer
(question `unforced`).

## The idea

Let `f` be continuously differentiable off the origin, differentiable at the origin, with a
gradient that is Lipschitz on a closed ball of radius `δ` about the origin. The gradient is
then continuous at the origin, so `f` is continuously differentiable everywhere. For the
Lipschitz bound on a ball of radius `R`, take two points. If both lie in the small ball, or
both in the shell `δ / 2 ≤ ‖y‖ ≤ R`, which is compact and avoids the origin, one of the two
given bounds applies. Otherwise one point has norm below `δ / 2` and the other above `δ`, so
their distance is at least `δ / 2`; the gradient is bounded by some `M` on the ball, and
`2 M ≤ (4 M / δ) · dist`.

## Main results

* **all** `Breakdown.CertCell.GivenShape.typeOneKeySmooth_of_off_origin`: if every key field
  of type one of valid data is continuously differentiable on `{0}ᶜ` with a derivative that is
  Lipschitz on the compact subsets of `{0}ᶜ`, and is differentiable at the origin with a
  derivative that is Lipschitz on a closed ball about the origin, then `TypeOneKeySmooth`
  holds.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.isKeyFieldSmooth_of_off_origin`: the
  same for one function `f` from `ℝ³` to `ℂ³`, with the conclusion `IsKeyFieldSmooth f`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.contDiff_one_of_off_origin`: under these
  hypotheses, without the bound on compact sets, `f` is continuously differentiable.

## Relations

`Breakdown.CertCell.GivenShape.IsKeyFieldSmooth` and
`Breakdown.CertCell.GivenShape.TypeOneKeySmooth` are defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The two hypotheses are proved in
`NavierStokes.Unforced.CertCell.ShapeTypeOneOff` and
`NavierStokes.Unforced.CertCell.ShapeTypeOneOrigin`, and
`Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem to them.

The module uses the shared lemmas `PDE.Analysis.exists_lipschitzOnWith_closedBall_of_off_zero` and
`PDE.Analysis.dist_le_mul_dist_of_far` of `PDE.Analysis.Topology.Continuity`.

## What stays open

The two regional statements are hypotheses here; the library proves both.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- A map `f` from `ℝ³` to `ℂ³` that is `C¹` on `{0}ᶜ` and differentiable at `0`, with a derivative
that is Lipschitz near `0`, is continuously differentiable. Near `0` means on a closed ball of
positive radius about the origin. -/
theorem contDiff_one_of_off_origin {f : Space → Fin 3 → ℂ}
    (hoff : ContDiffOn ℝ 1 f {0}ᶜ) (h0 : DifferentiableAt ℝ f 0)
    (hball : ∃ δ > 0, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (Metric.closedBall 0 δ)) :
    ContDiff ℝ 1 f := by
  obtain ⟨δ, hδ, L, hL⟩ := hball
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => ?_, continuous_iff_continuousAt.2 fun y => ?_⟩
  · by_cases hy : y = 0
    · subst hy
      exact h0
    · exact (hoff.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num)
  · by_cases hy : y = 0
    · subst hy
      exact hL.continuousOn.continuousAt (Metric.closedBall_mem_nhds 0 hδ)
    · exact ((hoff.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).fderiv_right
        (m := 0) (by norm_num)).continuousAt

/-- A map `f` from `ℝ³` to `ℂ³` satisfies `IsKeyFieldSmooth f` if it is `C¹` on `{0}ᶜ` and
differentiable at `0`, with two Lipschitz bounds for its derivative. The derivative is Lipschitz on
every compact subset of `{0}ᶜ` and on a closed ball of positive radius about the origin.
`IsKeyFieldSmooth f` says that `f` is continuously differentiable with a derivative that is
Lipschitz on every closed ball about the origin. -/
theorem isKeyFieldSmooth_of_off_origin {f : Space → Fin 3 → ℂ}
    (hoff : ContDiffOn ℝ 1 f {0}ᶜ)
    (hK : ∀ K : Set Space, IsCompact K → K ⊆ {0}ᶜ → ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) K)
    (h0 : DifferentiableAt ℝ f 0)
    (hball : ∃ δ > 0, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (Metric.closedBall 0 δ)) :
    IsKeyFieldSmooth f := by
  have hf := contDiff_one_of_off_origin hoff h0 hball
  exact ⟨hf, exists_lipschitzOnWith_closedBall_of_off_zero (hf.continuous_fderiv (by norm_num)) hK hball⟩

end Internal

/-- If every key field of type one of valid data is regular off the origin and at the origin, then
`TypeOneKeySmooth` holds. Off the origin means continuously differentiable on `{0}ᶜ` with a
derivative that is Lipschitz on the compact subsets of `{0}ᶜ`, and at the origin means
differentiable with a derivative that is Lipschitz on a closed ball about the origin. The key fields
of type one are `keyVector P κ (D.amp κ) σ` with `κ.label.1 ≠ 0`, and `TypeOneKeySmooth` says that
they satisfy `IsKeyFieldSmooth`. -/
theorem typeOneKeySmooth_of_off_origin
    (hoff : ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P →
      IsTimeFieldData D → κ ∈ D.keys → κ.label.1 ≠ 0 →
        ContDiffOn ℝ 1 (keyVector P κ (D.amp κ) σ) {0}ᶜ ∧
        ∀ K : Set Space, IsCompact K → K ⊆ {0}ᶜ →
          ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (keyVector P κ (D.amp κ) σ)) K)
    (horigin : ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P →
      IsTimeFieldData D → κ ∈ D.keys → κ.label.1 ≠ 0 →
        DifferentiableAt ℝ (keyVector P κ (D.amp κ) σ) 0 ∧
        ∃ δ > 0, ∃ L : NNReal,
          LipschitzOnWith L (fderiv ℝ (keyVector P κ (D.amp κ) σ)) (Metric.closedBall 0 δ)) :
    TypeOneKeySmooth := by
  intro P D κ σ hP hD hκ h1
  obtain ⟨ha, hb⟩ := hoff P D κ σ hP hD hκ h1
  obtain ⟨hc, hd⟩ := horigin P D κ σ hP hD hκ h1
  exact Internal.isKeyFieldSmooth_of_off_origin ha hb hc hd

end GivenShape

end CertCell

end Breakdown
