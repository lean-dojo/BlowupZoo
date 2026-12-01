/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhaseJetBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement

/-!
# The coordinate directions of `ℝ³`

We fix the three unit vectors `e₀`, `e₁`, `e₂` along the coordinate axes of `ℝ³` and expand every
vector along them. The vector `e_i` is `TorusEuler.coordinateDirection`, with the coordinate `i`
equal to one and the other two equal to zero, and `TorusEuler.sum_coordinateDirection` says that
every vector `a` is the sum of `a i • e_i`. The coordinate derivatives of the library are taken
along these directions, by `TorusEuler.spatialDerivativeWord` in
`Euler.Torus.Hierarchy.PhaseJetBounds`, and `Euler.Torus.Launch.FirstWaveInitialization` writes the
first wave with them.

## Motivation

Along which directions does the library take the coordinate derivatives `∂^β f` of a field? The
finite norms of Appendix D of the paper, `|f|_m = Σ_{|β| = m} sup |∂^β f|`, are sums over
coordinate derivatives in the label or in the position. This module fixes the three coordinate
directions of `Vec3`, the space `ℝ³` of the statement, and the expansion of a vector along them.
It carries no numbered result of the paper. The ordered derivative words in which the estimates
of Section 5 and of Appendix D are written are built on it.

## The idea

The direction `e_i` is the vector whose coordinate `i` is one and whose other coordinates are
zero. A vector is the sum of its coordinates times these directions, which is checked one
coordinate at a time.

## Main results

* **definition** `TorusEuler.coordinateDirection`: the unit vector `e_i` of `Vec3` for
  `i = 0, 1, 2`.
* **lemma** `TorusEuler.sum_coordinateDirection`: every vector `a` of `Vec3` is the sum of
  `a i • e_i` over the three indices `i`.
* **lemma** `TorusEuler.coordinateDirection_apply`, `TorusEuler.norm_coordinateDirection` and
  `TorusEuler.coordinateDirection_ne_zero`: the coordinate `j` of `e_i` is one for `j = i` and
  zero otherwise, `e_i` has norm one, and `e_i` is not zero.

## Relations

The module uses only the type `TorusEuler.Vec3` of `Euler.Torus.Statement`.
`TorusEuler.spatialDerivativeWord` (`Euler.Torus.Hierarchy.PhaseJetBounds`) differentiates along
the directions `coordinateDirection i`, and `TorusEuler.hierarchyLabelDirection`
(`Euler.Torus.Hierarchy.SourceBounds`) scales them by the envelope radius. Through these two
definitions the weighted norms of the folders `Endpoint`, `Hierarchy`, `Paper` and `Terminal`
depend on this module. The expansion `sum_coordinateDirection` is used in
`Euler.Torus.Hierarchy.PhaseJetBounds`, `Euler.Torus.Hierarchy.LinearRelayBounds`,
`Euler.Torus.Paper.AppendixDCoordinate` and `Euler.Torus.Terminal.HierarchyNonlinearTime` to
expand a linear or multilinear map, such as a derivative, as a sum over the coordinate
directions, and in `Euler.Torus.Hierarchy.PhysicalGraph` for the gradient in the labels. The
explicit first wave of Section 6 is written with the same directions
(`Euler.Torus.Launch.FirstWaveInitialization`, `Euler.Torus.Launch.FirstWaveLocalized`): the
shear `B_s`, the wave vector `freq · e₀` and the seed `c · e₁` at time zero. These two modules
had a second definition of the directions before, a reducible abbreviation; the statements of
theirs that are written with Mathlib's `EuclideanSpace.single i 1` mean the same vectors, by
definition. `norm_coordinateDirection` is used in `Euler.Torus.Flow.ParentResidualEstimates`.

## What stays open

Nothing is estimated here: the module fixes a convention, and the bounds for coordinate
derivatives are proved in the modules that use it.
-/

@[expose] public section

namespace TorusEuler

/-- The Eulerian coordinate directions in the lift: `coordinateDirection i` is the vector of
`Vec3` whose coordinate `i` is one and whose other two coordinates are zero. The coordinate
derivatives of the library, and through them the finite norms of Appendix D of the paper, are
taken along these three directions. -/
noncomputable def coordinateDirection (i : Fin 3) : Vec3 := EuclideanSpace.single i 1

/-- A vector of `Vec3` is the sum of its coordinates times the coordinate directions. The
modules on derivative words use this to expand a linear or multilinear map, such as a
derivative, as a sum over the coordinate directions. The proof compares the two sides one
coordinate at a time. -/
theorem sum_coordinateDirection (a : Vec3) :
    (∑ i, (a i) • coordinateDirection i) = a := by
  apply PiLp.ext
  intro j
  let eval := (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ)
  change eval (∑ i, a i • coordinateDirection i) = a j
  rw [map_sum]
  simp [eval, coordinateDirection, EuclideanSpace.single, PiLp.single_apply]

/-- The coordinate `j` of the direction `e_i` is one for `j = i` and zero otherwise. The explicit
first wave of Section 6 is computed in coordinates with it. It is the definition of the vector. -/
theorem coordinateDirection_apply (i j : Fin 3) :
    coordinateDirection i j = if j = i then 1 else 0 := by
  simp [coordinateDirection, EuclideanSpace.single, PiLp.single_apply]

/-- Each coordinate direction has norm one. The bounds for derivative words use it to pass from
a multilinear derivative to its value on coordinate directions, and the first wave starts from
such a unit vector. -/
theorem norm_coordinateDirection (i : Fin 3) : ‖coordinateDirection i‖ = 1 := by
  simp [coordinateDirection]

/-- No coordinate direction is zero, since its norm is one. The first wave starts from nonzero
multiples of `e₀` and `e₁`. -/
theorem coordinateDirection_ne_zero (i : Fin 3) : coordinateDirection i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_coordinateDirection]; exact one_ne_zero)

end TorusEuler
