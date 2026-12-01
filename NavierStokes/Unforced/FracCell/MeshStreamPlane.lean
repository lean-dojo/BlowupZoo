/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StMesh
public import NavierStokes.Unforced.FracCell.PlaneDeleted

/-!
# The stream value vanishes on the plane of symmetry

## Motivation

Admissible fields are symmetric under the reflection `z ↦ -z` (`IsClassField`), and the cells
cover the upper half space only. On the plane `z = 0` the mesh sets the stream value to zero. This
module proves that the stream value of an admissible field is zero there. It serves the
analogue with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

For a field with the mirror symmetry, the axial component of a velocity mode is odd in `z`
and its derivative in `z` is even. So the height strip moment at the level `0` with the
opposite level `o` is minus the moment with the opposite level `-o`. By
`StreamIndependenceStatement` the two moments are equal. Hence both are zero. For the radius
`0` the strip has measure zero and the moment is zero.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.streamPlane_of`: `StreamIndependenceStatement`
  gives `StreamPlaneStatement`: for an admissible `x`, a layout of the order of `c`, `r ≥ 0`
  and `o ≠ 0`, `streamValue L x r 0 o = 0`.

The one private lemma is the case `r = 0`.

## Relations

`Breakdown.CellCert.CellCoordinates.StreamPlaneStatement` is defined in
`NavierStokes.Unforced.FracCell.StMesh`. The symmetry of the modes and the reflection of a
strip moment are in `NavierStokes.Unforced.FracCell.PlaneDeleted`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the theorem for
`Breakdown.CellCert.CellCoordinates.FluxStreamStatement`.

## What stays open

`StreamIndependenceStatement` is a hypothesis here;
`NavierStokes.Unforced.FracCell.MeshStreamInd` proves it.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

private theorem stream_radius_zero (L : CellLayout) {k : ℕ} (x : FieldTuple k) (o : ℝ) :
    streamValue L x 0 0 o = 0 := by
  unfold streamValue heightStripMoment
  have h : (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (min 0 o) (max 0 o)) = 0 := by
    rw [Set.Icc_self, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [setIntegral_measure_zero _ h, mul_zero]

theorem streamPlane_of (hS : StreamIndependenceStatement) : StreamPlaneStatement := by
  intro k N c x hx L hord r o hr ho
  rcases hr.eq_or_lt with rfl | hr
  · exact stream_radius_zero L x o
  have key := hS c x hx L hord r 0 o (-o) hr ho (neg_ne_zero.mpr ho)
  have hae := Internal.PlaneDeleted.modes_ae c x L hord
    (fun n => Internal.PlaneDeleted.modes_mirror hx.1 n) 0
  unfold streamValue
  refine Internal.PlaneDeleted.height_zero o 0 r ho le_rfl _ _ _ _ ?_ key
  filter_upwards [hae] with p hp hpos
  obtain ⟨h1, h2, -⟩ := hp hpos
  rw [h1, h2]
  simp [Internal.PlaneDeleted.sR]

end CellCoordinates

end CellCert

end Breakdown
