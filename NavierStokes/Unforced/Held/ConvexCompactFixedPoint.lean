/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Held.Statements
import PDE.Analysis.FixedPoint.Brouwer.CompactConvex

/-!
# The fixed point theorem of Brouwer for a convex compact set in `ℝᵏ`

## Motivation

The extended certificate finds the parameter at which the multipliers vanish on a set that is
a product of intervals in some coordinates and an ellipsoid in the others, and the first form
of a certificate does the same on a box. Both need the fixed point theorem of Brouwer for a
convex compact set. It serves the last step of the fixed point argument from a certificate
(step 5 of the chain; question `unforced`). The chains certificate, cell and fractional reach
the module.

## The idea

The theorem is general mathematics, and PDEAtlas has it for every nonempty compact convex set
of a finite dimensional real normed space
(`PDE.FixedPoint.exists_isFixedPt_of_isCompact_convex_finiteDimensional`). The package of the
authors proved it for a box in six modules, by a combinatorial lemma on a grid, and derived
the convex compact case with the nearest point map; in this repository the theorem is taken
from PDEAtlas. A map that is continuous on `K` and maps `K` into itself is a continuous map of
the subtype of `K` into itself, and a fixed point of that map is a fixed point in `K`.

## Main results

* **general lemma** `Breakdown.Held.convexCompactFixedPoint`: every map of `ℝᵏ` that is continuous
  on a nonempty convex compact set and maps the set into itself has a fixed point in the set
  (`ConvexCompactFixedPointStatement`).

This is the only declaration of the module.

## Relations

The module uses `PDE.FixedPoint.exists_isFixedPt_of_isCompact_convex_finiteDimensional` of
PDEAtlas. `NavierStokes.Unforced.Held.Exports` combines the theorem with
`Breakdown.Held.testSetZero_of`, and `Breakdown.exists_fixedPoint_box` of
`NavierStokes.Unforced.Cert.FixedPointBox` is its case of a box.

## What stays open

Nothing: the theorem is proved in full generality as stated, in finite dimension.
-/

@[expose] public section

open Set

namespace Breakdown.Held

/-- The fixed point theorem of Brouwer on a nonempty convex compact set `K` of `ℝᵏ`, for a map
that is continuous on `K` and maps `K` into itself: from the theorem of PDEAtlas for continuous
maps of the subtype of `K`. -/
theorem convexCompactFixedPoint : ConvexCompactFixedPointStatement := by
  intro k K hconv hcomp hne f hf hmaps
  obtain ⟨x, hx⟩ := PDE.FixedPoint.exists_isFixedPt_of_isCompact_convex_finiteDimensional hne
    hcomp hconv ⟨fun x ↦ ⟨f x, hmaps x.2⟩, hf.domRestrict.subtype_mk _⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

end Breakdown.Held
