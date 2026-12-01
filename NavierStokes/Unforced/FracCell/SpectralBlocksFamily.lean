/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StSpectral

/-!
# Fields and matrix fields with one angular mode on the solid of a block

## Motivation

The spectral bound of the rows of a cell certificate is proved block by block, with an
approximant for each block. The approximants of different blocks must be orthogonal. For that
they are taken in classes of fields that have the shape of the block: supported on its solid,
with one angular mode. This module defines these classes. It serves the analogue with
fractional dissipation, in the spectral clauses of the cell certificate (question `unforced`).

## The idea

A block `g` has two solids of revolution, given by its radii and heights: the points whose
distance to the axis lies between the two radii and whose height `z` lies between the two
heights, and the mirror image of this set under `z ↦ -z`. A field `F` has `ModeField g F` if,
at every point, it is the sum over the two solids of the indicator of the solid times
`∑_c (∑_t trigMode t (m θ) · f s c t (r, z)) · frameVector c`: in the moving frame
(radial, angular, axial) its components are `cos(m θ)` and `sin(m θ)` times measurable
functions of `(r, z)`, with `m` the mode of the block. `ModeGradient g D` is the same
condition for a field of linear maps, with the nine components in the moving frame.

## Main results

The module has only definitions, these two.

* **definition** `Breakdown.CellCert.Spectral.ModeField`: the class of fields above, for a
  block `g`.
* **definition** `Breakdown.CellCert.Spectral.ModeGradient`: the class of matrix fields above.

## Relations

The module builds on the blocks and their solids of
`NavierStokes.Unforced.FracCell.StatementDefs` and on the moving frame of
`NavierStokes.Unforced.FracCell.SpectralDefs`. The two classes appear in the propositions of
`NavierStokes.Unforced.FracCell.SpectralBlocksField`,
`NavierStokes.Unforced.FracCell.FieldWitnessSt`, `NavierStokes.Unforced.FracCell.OffAxisCoreSt`
and `NavierStokes.Unforced.FracCell.OnAxisLiftSt`, and in lemmas of
`NavierStokes.Unforced.FracCell.BlockLocal` and `NavierStokes.Unforced.FracCell.AxisLiftParts`.

## What stays open

The module has only definitions and proves nothing.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def ModeField (g : CellBlock) (F : Space → Space) : Prop :=
  ∃ f : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ, (∀ s c t, Measurable (Function.uncurry (f s c t))) ∧
    ∀ y, F y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
        * f s c t (radialCoord w) (w 2)) • frameVector c w) y

def ModeGradient (g : CellBlock) (D : Space → (Space →L[ℝ] Space)) : Prop :=
  ∃ f : Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ, (∀ s c d t, Measurable (Function.uncurry (f s c d t))) ∧
    ∀ y, D y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, ∑ d : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
        * f s c d t (radialCoord w) (w 2)) • (innerSL ℝ (frameVector d w)).smulRight (frameVector c w)) y

end Spectral

end CellCert

end Breakdown
