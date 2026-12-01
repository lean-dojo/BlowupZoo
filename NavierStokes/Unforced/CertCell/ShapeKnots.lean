/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeDefs
public import NavierStokes.Unforced.CertCell.ShapeKnotHessian
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The knot set of shape data is closed under the mirror map; statement of its null measure

Setting the second derivative of the given field to zero on the knot set needs two facts: the set is
closed under `(r, z) ↦ (r, -z)`, and its preimage in space has measure zero.
`Breakdown.CertCell.GivenShape.mirrorKnots_closed` proves the first for `mirrorKnots P D`, the set
of the points `p` of the half plane such that `p` or its mirror image is a knot. The second is only
stated, as `Breakdown.CertCell.GivenShape.ShapeKnotsNullSpace` for valid shape parameters, and
`NavierStokes.Unforced.CertCell.ShapeKnotsNull` proves it.
`NavierStokes.Unforced.CertCell.ShapeJetScaled` uses the first.

## Motivation

The second derivative of the given field is set to zero on the knot set, the set where the
polynomial pieces of the amplitudes meet. The lemmas that justify this need two facts about
the set: it is closed under `(r, z) ↦ (r, -z)`, and its preimage in space has measure zero.
This module proves the first and states the second. It serves the shape step of the cell layer
(question `unforced`).

## The idea

In the half plane with coordinates `(r, z)` the knot set `shapeKnots P D` is the union of the
line `z = 0`, the axis `r = 0`, the origin, the circles `|p| = chartRadius P b` for the breaks
`b` in `t` of the amplitude splines and for the edge of the origin profile, and the rays
`z = b |p|` for the breaks `b` in `x`. The set `mirrorKnots P D` consists of the points `p`
such that `p` or its mirror image `(r, -z)` is a knot. It is closed under the mirror map by
construction, since the map is an involution.

## Main results

* **all** `Breakdown.CertCell.GivenShape.mirrorKnots_closed`: for all shape parameters `P` and
  field data `D`, `mirrorKnots P D` satisfies `KnotZero.IsMirrorClosed`.
* **definition** `Breakdown.CertCell.GivenShape.ShapeKnotsNullSpace`: the proposition that for
  all valid shape parameters `P` and all field data `D`, the set of points `y` of space with
  `KnotZero.planeOf y ∈ mirrorKnots P D` has measure zero.

## Relations

`Breakdown.CertCell.GivenShape.shapeKnots` and `Breakdown.CertCell.GivenShape.mirrorKnots` are
defined in `NavierStokes.Unforced.CertCell.StatementDefs`, and
`Breakdown.CertCell.KnotZero.IsMirrorClosed` in
`NavierStokes.Unforced.CertCell.ShapeKnotHessian`. The proposition `ShapeKnotsNullSpace` is
proved in `NavierStokes.Unforced.CertCell.ShapeKnotsNull`. Both the lemma and that proof are
used by `Breakdown.CertCell.GivenShape.layerShapeFacts_of_scaled` in
`NavierStokes.Unforced.CertCell.ShapeJetScaled`.

## What stays open

Nothing for the lemma. `ShapeKnotsNullSpace` is only stated here.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline)

/-- The set `mirrorKnots P D` is closed under the mirror map `(r, z) ↦ (r, -z)`, for all shape
parameters `P` and field data `D`. That is, `KnotZero.IsMirrorClosed (mirrorKnots P D)`: a point `p`
is in the set if and only if `(p.1, -p.2)` is. -/
theorem mirrorKnots_closed (P : ShapeParams) (D : TimeFieldData) : KnotZero.IsMirrorClosed (mirrorKnots P D) := by
  intro p
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by simpa using h)

/-- The proposition that the points of space over the knot set `mirrorKnots P D` form a null set.
That is, `volume {y : Space | KnotZero.planeOf y ∈ mirrorKnots P D} = 0` for all valid shape
parameters `P` and all field data `D`. -/
def ShapeKnotsNullSpace : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P →
    volume {y : Space | KnotZero.planeOf y ∈ mirrorKnots P D} = 0

end GivenShape

end CertCell

end Breakdown
