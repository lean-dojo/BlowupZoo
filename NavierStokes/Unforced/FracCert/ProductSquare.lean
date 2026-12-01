/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldUniqueParts
public import NavierStokes.Unforced.FracCert.QuadraticSquare
public import NavierStokes.Unforced.FracCert.SecondOrderComplete

/-!
# The symmetric product of two fields of second order is square integrable

## Motivation

The uniqueness of the held solution subtracts two solutions, and the difference of the
quadratic terms is a symmetric product `½ (Gᵤ w + G_w u)` of two fields of second order. The
estimates need it in `L²`. This module proves it. It serves the step "a certificate gives a
weak rotating profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

Polarization. The quadratic term `G v` of a field of second order is in `L²`, and the sum of
two fields of second order is one. So `(Gᵤ + G_w)(u + w)`, `Gᵤ u` and `G_w w` are in `L²`, and
the symmetric product is half of the first minus the other two.

## Main results

* **all** `Breakdown.SteadyCert.productSquare`: for every `m` and all fields of second order
  `(u, Gᵤ, Hᵤ)` and `(w, G_w, H_w)`, the field `symProduct u Gᵤ w G_w` is in `L²`
  (`ProductSquareStatement`).

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.HeldUniqueParts`. The proof uses
`Breakdown.SteadyCert.quadraticSquareIntegrable`
(`NavierStokes.Unforced.FracCert.QuadraticSquare`) and `Breakdown.SteadyCert.secondOrderLinear`
(`NavierStokes.Unforced.FracCert.SecondOrderComplete`).
`NavierStokes.Unforced.FracCert.Main` passes the theorem to `Breakdown.SteadyCert.heldUnique`.

## What stays open

Nothing: the statement is proved for all fields of second order.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

theorem productSquare : ProductSquareStatement := by
  intro m u Gu Hu w Gw Hw hu hw
  have hs := secondOrderLinear m u w Gu Gw Hu Hw 1 hu hw
  have h1 := quadraticSquareIntegrable m _ _ _ hs
  have h2 := quadraticSquareIntegrable m _ _ _ hu
  have h3 := quadraticSquareIntegrable m _ _ _ hw
  have h := ((h1.sub h2).sub h3).const_smul (1 / 2 : ℝ)
  have he : symProduct u Gu w Gw = (1 / 2 : ℝ) • (((fun y => (Gu y + (1 : ℝ) • Gw y) (u y + (1 : ℝ) • w y)) -
      fun y => Gu y (u y)) - fun y => Gw y (w y)) := by
    funext y
    simp only [symProduct, Pi.smul_apply, Pi.sub_apply, one_smul, add_apply, map_add]
    congr 1
    abel
  rw [he]
  exact h

end SteadyCert

end Breakdown
