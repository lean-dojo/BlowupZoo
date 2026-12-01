/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Held.ConvexCompactFixedPoint
public import NavierStokes.Unforced.Held.TestSetZero
public import NavierStokes.Unforced.Held.AdjointEnclosure

/-!
# A continuous map with enclosed values has a zero in the test set

A continuous map `Φ` on a test set, a box in some coordinates and an ellipsoid in the others, has a
zero there if `Uᵀ Φ(p)` stays within matching enclosures around `sⱼ pⱼ`, with `U` invertible. This
is `Breakdown.Held.testSetZero`, the proposition `TestSetZeroStatement`, which we get without
hypotheses by applying `Breakdown.Held.testSetZero_of` to `Breakdown.Held.convexCompactFixedPoint`.
`Breakdown.extended_certificate_orbit_proved` in `NavierStokes.Unforced.Cert.ExtendedMain` and
`NavierStokes.Unforced.FracCert.HeldZero` use it.

## Motivation

The extended certificate must find a parameter at which the multipliers of the auxiliary
forces vanish. This module closes the abstract statement that gives such a zero, without
hypotheses, by combining the two modules that prove it. It serves the extended certificate
(step 5 of the chain; question `unforced`) and its fractional analogue. The chains
certificate, cell and fractional reach the module.

## The idea

`Breakdown.Held.testSetZero_of` derives the zero from the fixed point theorem of Brouwer for
convex compact sets, and `Breakdown.Held.convexCompactFixedPoint` proves that theorem. The
module applies one to the other.

## Main results

* **general lemma** `Breakdown.Held.testSetZero`: let `Φ` be continuous on the test set
  `{p : |pⱼ| ≤ radⱼ for j in Ja, ∑_{j not in Ja} (sⱼ pⱼ)² ≤ εs²}`, with `sⱼ ≠ 0`, and let `U`
  be an invertible matrix. If on the test set `|(Uᵀ Φ(p))ⱼ - sⱼ pⱼ| ≤ |sⱼ| radⱼ` for `j` in
  `Ja`, and `∑_{j not in Ja} ((Uᵀ Φ(p))ⱼ - sⱼ pⱼ)² ≤ εs²`, then `Φ` has a zero in the test set
  (`TestSetZeroStatement`).

## Relations

The module imports `NavierStokes.Unforced.Held.ConvexCompactFixedPoint`,
`NavierStokes.Unforced.Held.TestSetZero` and `NavierStokes.Unforced.Held.AdjointEnclosure`.
`NavierStokes.Unforced.Cert.ExtendedMain` uses `Breakdown.Held.testSetZero` and
`Breakdown.Held.adjointEnclosure` for the extended certificate, and
`NavierStokes.Unforced.FracCert.HeldZero` uses `Breakdown.Held.testSetZero` for the fractional
certificate.

## What stays open

Nothing: the statement is proved as stated. The enclosures of `Uᵀ Φ` are hypotheses here; for
an extended certificate they come from its conditions.
-/

@[expose] public section

namespace Breakdown.Held

/-- A continuous map on the test set whose values are enclosed as in `TestSetZeroStatement` has a
zero in the test set. The test set is `{p : |pⱼ| ≤ radⱼ for j in Ja, ∑_{j not in Ja} (sⱼ pⱼ)² ≤
εs²}` with all `sⱼ ≠ 0`, and the enclosures are on `Uᵀ Φ(p) - s p` for an invertible `U`. The proof
is `testSetZero_of` applied to `convexCompactFixedPoint`, the fixed point theorem of Brouwer for
convex compact sets. -/
theorem testSetZero : TestSetZeroStatement := testSetZero_of convexCompactFixedPoint

end Breakdown.Held
