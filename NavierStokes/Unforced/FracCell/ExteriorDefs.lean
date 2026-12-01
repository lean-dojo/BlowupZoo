/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.AssemblyDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The conditions on the exterior of the cells

## Motivation

The cells of a cell system cover a bounded region. Outside it the perturbation is not
resolved, and the density of the quadratic form must be nonnegative after integration for a
reason that does not use finitely many coefficients. Which conditions on the centre field and
on a few bound functions make this true? This module defines them. It serves the analogue
with fractional dissipation, in the proof that the exterior part of the form is nonnegative;
the cell layer of the unforced equations also reaches it (question `unforced`).

## The idea

The exterior is star shaped: up to a null set it is the set `{y : R(y) < |y|}` for a
function `R` that depends only on the direction of `y` and lies between two positive
constants. On such a set an inequality of Hardy type holds along rays. Outside the cell
region the model fields are those of the centre field. The data bound its strain from above
by `strainBound` and its curl gradient by the sum of a mean bound and a wave bound, and the
curl gradient has trace zero. A lower bound `coefLower` of the coefficient of `|∇v|²` in the
density, and the two weighted bounds `|y|² · (√(7/2)/2) · wave / splitLength ≤ weightedWave`
and `|y| · √(7/2) · mean ≤ weightedMean`, enter one numeric test:
`4 · weightedWave + 2 · weightedMean ≤ coefLower`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.Exterior.IsExteriorData`: for an exponent `α`, cell data
  `c` and exterior data `e`, the 19 clauses: the radius function is measurable, homogeneous
  of degree zero and between `radiusMin > 0` and `radiusMax`; the complement of the cell
  region is `{y : radius(y) < |y|}` up to a null set; `coercivity ≤ innerWeight ≤ splitVisc`;
  outside the region the centre curl gradient has trace zero, the centre strain is at most
  the measurable function `strainBound`, and the norm of the centre curl gradient is at most
  the sum of the mean and wave bounds, which are nonnegative; `splitLength` is measurable and
  positive outside the region; `coefLower` is a lower bound of the gradient coefficient; the
  two weighted bounds; and the test `4 · weightedWave + 2 · weightedMean ≤ coefLower`.

## Relations

The exterior data `Breakdown.CellCert.Exterior.ExteriorData` and the gradient coefficient are
defined in `NavierStokes.Unforced.FracCell.StatementDefs`. The definition is used by
`NavierStokes.Unforced.FracCell.StExterior`, `NavierStokes.Unforced.FracCell.ExteriorPointwise`,
`NavierStokes.Unforced.FracCell.ExteriorNonneg`, `NavierStokes.Unforced.FracCell.ExteriorPart`
and `NavierStokes.Unforced.FracCell.FinalChain`.

## What stays open

Nothing is proved here. The clauses are bounds at every point outside the cell region; a cell
system has to supply them.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

namespace ExteriorData

variable {k N : ℕ} (c : FracCellData k N) (e : ExteriorData)

end ExteriorData

structure IsExteriorData (α : ℝ) {k N : ℕ} (c : FracCellData k N) (e : ExteriorData) : Prop where
  radius_measurable : Measurable e.radius
  radiusMin_pos : 0 < e.radiusMin
  radius_between : ∀ y, e.radiusMin ≤ e.radius y ∧ e.radius y ≤ e.radiusMax
  radius_homogeneous : ∀ (t : ℝ) (y : Space), 0 < t → e.radius (t • y) = e.radius y
  exterior_eq : c.cellRegionᶜ =ᵐ[volume] {y : Space | e.radius y < ‖y‖}
  innerWeight_ge : c.coercivity ≤ c.innerWeight
  innerWeight_le : c.innerWeight ≤ c.splitVisc
  curlGrad_traceFree : ∀ y ∉ c.cellRegion, ∑ i : Fin 3, entry (c.centreCurlGrad y) i i = 0
  strainBound_measurable : Measurable e.strainBound
  strain_le : ∀ y ∉ c.cellRegion, ∀ u : Space, inner ℝ (c.centreStrain y u) u ≤ e.strainBound y * ‖u‖ ^ 2
  curlGrad_le : ∀ y ∉ c.cellRegion, ‖c.centreCurlGrad y‖ ≤ e.meanCurlGradBound y + e.waveCurlGradBound y
  meanCurlGradBound_nonneg : ∀ y, 0 ≤ e.meanCurlGradBound y
  waveCurlGradBound_nonneg : ∀ y, 0 ≤ e.waveCurlGradBound y
  splitLength_pos : ∀ y ∉ c.cellRegion, 0 < e.splitLength y
  splitLength_measurable : Measurable e.splitLength
  coef_lower : ∀ y ∉ c.cellRegion, e.coefLower ≤ ExteriorData.gradientCoef c e α y
  wave_bound : ∀ y ∉ c.cellRegion,
    ‖y‖ ^ 2 * ((traceFreeConst / 2) * e.waveCurlGradBound y / e.splitLength y) ≤ e.weightedWave
  mean_bound : ∀ y ∉ c.cellRegion, ‖y‖ * (traceFreeConst * e.meanCurlGradBound y) ≤ e.weightedMean
  exterior_test : 4 * e.weightedWave + 2 * e.weightedMean ≤ e.coefLower

end Exterior

end CellCert

end Breakdown
