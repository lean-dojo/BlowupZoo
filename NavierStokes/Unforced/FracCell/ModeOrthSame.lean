/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksFamily

/-!
# The cylindrical frame at a point is orthonormal

## Motivation

The spectral bounds for the blocks of rows expand a field and its gradient in the frame of
radial, angular and axial unit vectors at each point. Squared norms and inner products then
become sums over the frame components. This module provides the two identities behind that
step. It serves the analogue with fractional dissipation (question `unforced`), in the
spectral part of the cell calculus.

## The idea

At a point `w` with angle `θ` about the axis, the vectors `frameVector c w` are
`(cos θ, sin θ, 0)`, `(-sin θ, cos θ, 0)` and `e_z`. Their inner products are computed in
coordinates with `cos² θ + sin² θ = 1`, which gives orthonormality. The second identity is
the expansion of an inner product in the standard basis of `ℝ³`: the sum over the
coordinates of the products of the coordinates of two vectors is their inner product.

## Main results

* **general lemma** `Breakdown.CellCert.Spectral.Internal.ModeOrthSame.coord_inner_sum`: for vectors
  `u`, `v` of `ℝ³`, `Σ_i ⟨u, e_i⟩ ⟨v, e_i⟩ = ⟨u, v⟩`.

## Relations

`Breakdown.CellCert.Spectral.frameVector` is defined in
`NavierStokes.Unforced.FracCell.SpectralDefs`. The two lemmas are used by
`NavierStokes.Unforced.FracCell.OffAxisCoreGrad`.

The module uses the shared lemmas `Breakdown.CellCert.Spectral.frameVector_inner` of
`NavierStokes.Unforced.FracCell.SpectralDefs`.

## What stays open

Nothing: the two lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

namespace Internal.ModeOrthSame


theorem coord_inner_sum (u v : Space) :
    ∑ i : Fin 3, inner ℝ u (unitVector i) * inner ℝ v (unitVector i) = inner ℝ u v := by
  simp [unitVector, PiLp.inner_apply, mul_comm]

end Internal.ModeOrthSame
