/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyExteriorValueSets

/-!
# The far field conditions give the charge bounds outside the mesh

If a scalar chart bound is axially symmetric, a bound by its value at angle zero holds at every
angle. The main result is `Breakdown.CertCell.Assembly.exteriorValuesChargeHolds`: given
`Breakdown.CertCell.ScalarShape.ChartBoundFacts`, if `FarFieldConditions D Tb` holds, the charges
`D.charges none` satisfy `IsRegionChargeBound` on the exterior of the mesh in the half plane.
`Breakdown.CertCell.cellLayerParts_of_cell` uses it as the part `exterior_values` of the cell layer.

## Motivation

Outside the mesh the charges of the modes must bound the strain and the vorticity gradient of
the given field. This module derives these bounds from the far field conditions of a cell
system. It serves the cell layer (question `unforced`), in the treatment of the exterior of
the mesh.

## The idea

The far field conditions bound the given field at the point with cylindrical coordinates
`(r, θ, z)` by a scalar chart bound evaluated at that point, and they say that the charges at
`(r, z)` are the values of the chart bounds at the point of the half plane with angle zero. A
chart bound is axially symmetric, so its value does not depend on `θ`. Hence the charges bound
the field at every angle, which is what `IsRegionChargeBound` asks. The positivity and the
equality of the lengths are copied from the conditions.

## Main results

* **all** `Breakdown.CertCell.Assembly.exteriorValuesChargeHolds`: the proposition
  `ExteriorValuesChargeHolds`. Given `ScalarShape.ChartBoundFacts`, for all cell layer data
  `D` and far field value sets `Tb` with `FarFieldConditions D Tb`, the charges
  `D.charges none` satisfy `IsRegionChargeBound` on the exterior of the mesh in the half
  plane.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorValueSets.eval_cylPoint`: given
  `ScalarShape.ChartBoundFacts`, a chart bound has the same value at `(r, θ, z)` and at
  `(r, 0, z)`.

## Relations

The proposition is stated in `NavierStokes.Unforced.CertCell.AssemblyExteriorValueSets`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses
`Breakdown.CertCell.Assembly.exteriorValuesChargeHolds` as the part `exterior_values` of the
cell layer. Its conclusion is a hypothesis of
`Breakdown.CertCell.Assembly.exteriorStretchCharged`.

The module uses the shared lemma `Breakdown.CertCell.rot_plane` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

The far field conditions (`FarFieldConditions`) and the facts on chart bounds
(`ScalarShape.ChartBoundFacts`) are hypotheses. The first is a condition of a cell system; the
second is proved in the modules on scalar shapes
(`Breakdown.CertCell.ScalarShape.chartBoundFacts`).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal.ExteriorValueSets

/-- If `ScalarShape.ChartBoundFacts`, then a chart bound has the same value at `(r, θ, z)` and at
`(r, 0, z)`. That is, `B.eval P (cylPoint p.1 θ p.2) = B.eval P (planePoint p)`.
`ScalarShape.ChartBoundFacts` says that every `B.eval P` is measurable and axisymmetric, and that
`B.mirror.eval P (flipPoint y) = B.eval P y`. -/
theorem eval_cylPoint (hF : ScalarShape.ChartBoundFacts) (P : CellCert.GivenFields.ChartParams)
    (B : ScalarShape.ChartBound) (p : ℝ × ℝ) (θ : ℝ) :
    B.eval P (cylPoint p.1 θ p.2) = B.eval P (planePoint p) := by
  rw [← rot_plane]
  exact (hF P B).2.1 θ (planePoint p)

end Internal.ExteriorValueSets

open Internal.ExteriorValueSets in
/-- The proposition `ExteriorValuesChargeHolds`. If `ScalarShape.ChartBoundFacts` holds, then for
all cell layer data `D` and far field value sets `Tb` with `FarFieldConditions D Tb`, the charges
`D.charges none` satisfy `IsRegionChargeBound` on the exterior of the mesh in the half plane. -/
theorem exteriorValuesChargeHolds : ExteriorValuesChargeHolds := by
  intro hF k C nE nM D Tb h
  refine ⟨?_, ?_, ?_, h.length_common, h.length_pos, ?_⟩
  · intro ι p hp σ θ u
    rw [(h.charges_eq ι p hp).1, ← eval_cylPoint hF Tb.chart Tb.strain p θ]
    exact h.strain_enclosed p hp σ θ u
  · intro ι p hp
    rw [(h.charges_eq ι p hp).2.1]
    exact h.mean_enclosed p hp
  · intro ι p hp σ θ u
    rw [(h.charges_eq ι p hp).2.2, ← eval_cylPoint hF Tb.chart Tb.waveGrad p θ]
    exact h.wave_enclosed p hp σ θ u
  · intro ι p hp
    rw [(h.charges_eq ι p hp).2.1, (h.charges_eq ι p hp).2.2]
    exact h.valueSets_nonneg p hp

end Assembly

end CertCell

end Breakdown
