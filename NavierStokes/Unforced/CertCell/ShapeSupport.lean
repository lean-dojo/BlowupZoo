/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.InstancePairStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The support of the actuators lies in the cells of the mesh

The cell layer needs every actuator to vanish outside the region that the mesh covers. If
`CompactFieldSupportRadius` holds and `ActuatorSupportFacts D F H`, then
`Breakdown.CertCell.GivenShape.actuatorSupportInCells_of_shape` gives
`InstancePair.ActuatorSupportInCells D`: wherever an actuator is not zero, the point
`(√(y₀² + y₁²), |y₂|)` lies in the rectangle of some cell. The first hypothesis,
`Breakdown.CertCell.GivenShape.CompactFieldSupportRadius`, bounds the support of a field of compact
shape data by the radius `L tb / (1 - tb)` of its edge `tb`, if `tb` is a break of its amplitude
meshes (`HasEdgeBreak`). `Breakdown.CertCell.pairSharesBound_of_hypothesis` uses the theorem.

## Motivation

The cell layer treats the terms that pair the actuators (the auxiliary forces) with a
perturbation cell by cell. For this it asks that the actuators vanish outside the region that
the mesh covers (`InstancePair.ActuatorSupportInCells`). This module derives that from the
compact support of fields given by shape data. It serves the bound of the pair shares in the
cell layer (question `unforced`).

## The idea

An actuator is the field of compact shape data: its amplitudes vanish for chart times
`t ≥ tb`, with `tb < 1`. `CompactFieldSupportRadius` says that such a field vanishes at the
points with `‖y‖ > L tb / (1 - tb)`, the radius whose chart time is `tb`, when `tb` is a break
of each amplitude mesh. `ActuatorSupportFacts D F H` says that these radii are at most `H` and
that every point of the square `[0, H] × [0, H]` of the half plane lies in the rectangle of a
cell. A point where an actuator is not zero has `‖y‖ ≤ H`, so its half plane coordinates
`(√(y₀² + y₁²), |y₂|)` lie in the square, hence in a cell.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.CompactFieldSupportRadius`: the proposition
  that for valid shape parameters `P`, compact field data `D` with the edge `tb` and
  `HasEdgeBreak tb D`, `shapeInfoField P D σ y = 0` whenever
  `P.chartLength * tb / (1 - tb) < ‖y‖`.
* **all** `Breakdown.CertCell.GivenShape.actuatorSupportInCells_of_shape`: assume
  `CompactFieldSupportRadius`. For cell layer data `D`, a shape entry `F` and a number `H`
  with `ActuatorSupportFacts D F H`, the proposition `InstancePair.ActuatorSupportInCells D`
  holds: wherever an actuator `D.cert.actuator i σ y` is not zero, the point
  `(√(y₀² + y₁²), |y₂|)` lies in the rectangle of some cell of the mesh.

## Relations

`Breakdown.CertCell.GivenShape.ActuatorSupportFacts` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and
`Breakdown.CertCell.InstancePair.ActuatorSupportInCells` in
`NavierStokes.Unforced.CertCell.InstancePairStatements`. The proposition is proved in
`NavierStokes.Unforced.CertCell.ShapeSupportRadius`. The theorem is used by
`Breakdown.CertCell.pairSharesBound_of_hypothesis` in
`NavierStokes.Unforced.CertCell.TopStatements`, and
`NavierStokes.Unforced.CellReduction.PotentialShape` uses the proposition.

## What stays open

`CompactFieldSupportRadius` is a hypothesis here; the library proves it.
`ActuatorSupportFacts D F H` is a hypothesis that the cell hypothesis of a cell system
supplies.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- The proposition that a shape field with compact data vanishes outside a ball. For valid shape
parameters `P` and field data `D` with `IsCompactTimeFieldData tb D` and `HasEdgeBreak tb D`,
`shapeInfoField P D σ y = 0` whenever `P.chartLength * tb / (1 - tb) < ‖y‖`. -/
def CompactFieldSupportRadius : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (tb : ℝ), IsShapeParams P → IsCompactTimeFieldData tb D →
    HasEdgeBreak tb D → ∀ σ y, P.chartLength * tb / (1 - tb) < ‖y‖ → shapeInfoField P D σ y = 0

/-- If `CompactFieldSupportRadius`, then the actuators of cell layer data `D` with
`ActuatorSupportFacts D F H` are supported over the cells. That is,
`InstancePair.ActuatorSupportInCells D` holds: wherever `D.cert.actuator i σ y` is not zero, the
point `(Real.sqrt (y 0 ^ 2 + y 1 ^ 2), |y 2|)` lies in the rectangle of some cell of the mesh. -/
theorem actuatorSupportInCells_of_shape (hs : CompactFieldSupportRadius) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (F : GivenShapeEntry k) (H : ℝ) (h : ActuatorSupportFacts D F H) :
    InstancePair.ActuatorSupportInCells D := by
  intro i σ y hne
  have hle : ‖y‖ ≤ H := by
    by_contra hlt
    push Not at hlt
    apply hne
    rw [h.actuator_eq i]
    exact hs _ _ _ (h.actuatorParams_valid i) (h.actuators_valid i) (h.edge_break i) σ y
      (lt_of_le_of_lt (h.radius_le i) hlt)
  have hn : ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  refine h.mesh_covers _ ⟨⟨Real.sqrt_nonneg _, ?_⟩, ⟨abs_nonneg _, ?_⟩⟩
  · refine le_trans ?_ hle
    rw [hn]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 2)])
  · refine le_trans ?_ hle
    rw [hn, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])

end GivenShape

end CertCell

end Breakdown
