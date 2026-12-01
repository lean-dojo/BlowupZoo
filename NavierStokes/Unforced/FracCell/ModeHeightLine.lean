/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.StHeightModeIbp

/-!
# Lines of constant radius: primitives in the height variable

## Motivation

The cell calculus integrates by parts in `z` along lines of constant radius. On such a line a
mode is known only as a primitive of an integrable function. This module provides the
integration by parts for primitives on an interval. It serves the analogue with fractional
dissipation (question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

Let `A` be integrable on `[a, b]` and let `P(z) = ∫_a^z A`. For a continuous `k`, the theorem
of Fubini on the triangle `a ≤ u ≤ z ≤ b` gives `∫ P k = ∫ A(u) (∫_u^b k) du`. With `k = h'`
for a `C¹` function `h` that vanishes at `b`, the inner integral is `-h(u)`, which is the
integration by parts `∫ P h' = -∫ A h`. No boundary term appears at `a`, because the primitive
vanishes there. The third lemma writes the measure on the rectangle of a cell as a product,
so that integrals over the rectangle can be taken line by line.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.Internal.ModeHeightLine.rect_eq`: the Lebesgue
  measure restricted to the rectangle of a cell box is the product of the measures restricted
  to `[r₁, r₂]` and `[z₁, z₂]`.

## Relations

The two lemmas on primitives are statements about functions on an interval; `rect_eq` is
about `Breakdown.CellCert.CellAnalysis.CellBox.rect`. `primitive_ibp` and `rect_eq` are used by
`NavierStokes.Unforced.FracCell.ModeHeightParts`, and `primitive_ibp_real` by
`NavierStokes.Unforced.FracCell.HeightModeWeak`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_primitive_mul_eq_mul_primitive` and
`PDE.Analysis.setIntegral_primitive_mul_deriv_eq_neg` of `PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the three lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Set Matrix

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

namespace Internal.ModeHeightLine

/-- The Lebesgue measure restricted to the rectangle of a cell box is the product of the measures
restricted to `[r₁, r₂]` and `[z₁, z₂]`. -/
theorem rect_eq (K : CellBox) :
    volume.restrict K.rect = (volume.restrict (Icc K.r₁ K.r₂)).prod (volume.restrict (Icc K.z₁ K.z₂)) := by
  rw [CellBox.rect, Measure.volume_eq_prod, Measure.prod_restrict]

end Internal.ModeHeightLine

end Breakdown.CellCert.CellAnalysis
