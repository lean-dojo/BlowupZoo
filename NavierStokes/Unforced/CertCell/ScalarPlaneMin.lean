/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeScalarStatements
public import NavierStokes.Unforced.CertCell.InstanceBasic

/-!
# Chart bounds are measurable, axisymmetric and compatible with the flip

The bounds on the harmonics of the given field are functions on `ℝ³` given by tables of values on a
mesh in chart coordinates. `Breakdown.CertCell.ScalarShape.chartBoundFacts` proves
`ChartBoundFacts`: for all chart parameters `P` and every chart bound `B`, `B.eval P` is measurable
and invariant under rotations about the axis, and `B.mirror.eval P (flipPoint y) = B.eval P y`. The
passage from space-time integrals of the densities to forms on the half plane needs these three
properties. `NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the theorem.

## Motivation

The bounds on the harmonics of the given field are functions on `ℝ³` given by tables of
values on a mesh in chart coordinates. The passage from space-time integrals of the densities to
forms on the half plane needs these functions to be measurable, invariant under rotations
about the axis, and exchanged by the flip with the bound of the flipped harmonic. This
module proves the three properties for every chart bound. It serves the cell layer
(question `unforced`).

## The idea

A step datum gives two tables of values, one for the upper half space and one for the lower
one, on a mesh in the chart coordinates `t = |y|/(|y| + L₀)` and `x = y₂/|y|`. Its value at
`y` is a power of `1 - t` times the entry of the cell that contains `(t, ±x)`; on the plane
`y₂ = 0` the smaller of the two entries is taken (`planeMinEval`). A chart bound multiplies
this by a power of `t` and has a separate value at the origin. Both chart coordinates are
measurable and invariant under rotations about the axis, so the bound is measurable and
axisymmetric. The flip keeps `|y|` and changes the sign of `y₂`, so it exchanges the upper
and the lower table: the bound of the mirrored datum at the flipped point equals the bound
at the point. On the plane the minimum is symmetric in the two tables.

## Main results

* **all** `Breakdown.CertCell.ScalarShape.chartBoundFacts`: the proposition
  `ChartBoundFacts`. For all chart parameters `P` and every chart bound `B`, `B.eval P` is
  measurable, is invariant under rotations about the axis (`IsAxisymmetric`), and
  `B.mirror.eval P (flipPoint y) = B.eval P y` for every `y`.
* **general lemma** `Breakdown.CertCell.ScalarShape.Internal.PlaneMin.planeMinEval_measurable`,
  `Breakdown.CertCell.ScalarShape.Internal.PlaneMin.planeMinEval_axialRot`,
  `Breakdown.CertCell.ScalarShape.Internal.PlaneMin.planeMinEval_flip`: the same three
  properties for `planeMinEval P S` of a step datum `S`.

The other 8 public declarations include the same properties for the upper and lower values
of a step datum, and the fact that a rotation about the axis or the flip maps only the
origin to the origin.

## Relations

The proposition is defined in `NavierStokes.Unforced.CertCell.ShapeScalarStatements`.
The theorem is used by `NavierStokes.Unforced.CertCell.CellLayerJunctions`; the module is
also imported by `NavierStokes.Unforced.CertCell.CellLayerConclusion`.

## What stays open

Nothing: the properties hold for every chart bound. That the bounds of a cell system are
given by chart bounds and dominate the harmonics of the given field are separate
conditions of the cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace ScalarShape

open CellCert.GivenFields (ChartParams chartT heightRatio)
open Instance (StepDatum)
open Instance.BasicFactsInternal (chartT_axialRot chartT_flipPoint chartT_measurable
  values_measurable)

namespace Internal.PlaneMin

theorem upperValue_measurable (P : ChartParams) (S : StepDatum) :
    Measurable (fun y : Space => StepDatum.upperValue P S y) := by
  have h := values_measurable P S.mesh S.upper 1
  simp only [one_mul] at h
  exact h

theorem lowerValue_measurable (P : ChartParams) (S : StepDatum) :
    Measurable (fun y : Space => StepDatum.lowerValue P S y) := by
  have h := values_measurable P S.mesh S.lower (-1)
  simp only [neg_one_mul] at h
  exact h

theorem upperValue_axialRot (P : ChartParams) (S : StepDatum) (φ : ℝ) (y : Space) :
    StepDatum.upperValue P S (axialRot φ y) = StepDatum.upperValue P S y := by
  simp only [StepDatum.upperValue, chartT_axialRot, CellCert.GivenFields.rot_heightRatio]

theorem lowerValue_axialRot (P : ChartParams) (S : StepDatum) (φ : ℝ) (y : Space) :
    StepDatum.lowerValue P S (axialRot φ y) = StepDatum.lowerValue P S y := by
  simp only [StepDatum.lowerValue, chartT_axialRot, CellCert.GivenFields.rot_heightRatio]

theorem mirror_upperValue_flip (P : ChartParams) (S : StepDatum) (y : Space) :
    StepDatum.upperValue P S.mirror (flipPoint y) = StepDatum.lowerValue P S y := by
  simp only [StepDatum.upperValue, StepDatum.lowerValue, StepDatum.mirror, chartT_flipPoint,
    heightRatio_flipPoint]

theorem mirror_lowerValue_flip (P : ChartParams) (S : StepDatum) (y : Space) :
    StepDatum.lowerValue P S.mirror (flipPoint y) = StepDatum.upperValue P S y := by
  simp only [StepDatum.upperValue, StepDatum.lowerValue, StepDatum.mirror, chartT_flipPoint,
    heightRatio_flipPoint, neg_neg]

theorem planeMinEval_measurable (P : ChartParams) (S : StepDatum) : Measurable (planeMinEval P S) := by
  have hd : Measurable (fun y : Space => (1 - chartT P y) ^ S.decay) :=
    (measurable_const.sub (chartT_measurable P)).pow_const _
  have h2 : Measurable (fun y : Space => y 2) := by fun_prop
  have hz : MeasurableSet {y : Space | y 2 = 0} := measurableSet_eq_fun h2 measurable_const
  have hp : MeasurableSet {y : Space | 0 < y 2} := measurableSet_lt measurable_const h2
  exact hd.mul (Measurable.ite hz ((upperValue_measurable P S).min (lowerValue_measurable P S))
    (Measurable.ite hp (upperValue_measurable P S) (lowerValue_measurable P S)))

theorem planeMinEval_axialRot (P : ChartParams) (S : StepDatum) (φ : ℝ) (y : Space) :
    planeMinEval P S (axialRot φ y) = planeMinEval P S y := by
  simp only [planeMinEval, chartT_axialRot, rot_coord2, upperValue_axialRot, lowerValue_axialRot]

theorem planeMinEval_flip (P : ChartParams) (S : StepDatum) (y : Space) :
    planeMinEval P S.mirror (flipPoint y) = planeMinEval P S y := by
  have hd : S.mirror.decay = S.decay := rfl
  unfold planeMinEval
  rw [hd, chartT_flipPoint, flip_two, mirror_upperValue_flip, mirror_lowerValue_flip]
  congr 1
  rcases lt_trichotomy (y 2) 0 with h | h | h
  · rw [ite_eq_right (neg_ne_zero.mpr h.ne), ite_eq_left (neg_pos.mpr h), ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le)]
  · rw [ite_eq_left (by rw [h, neg_zero]), ite_eq_left h, min_comm]
  · rw [ite_eq_right (neg_ne_zero.mpr h.ne'), ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), ite_eq_right h.ne', ite_eq_left h]

theorem axialRot_eq_zero_iff (φ : ℝ) (y : Space) : axialRot φ y = 0 ↔ y = 0 := by
  rw [← norm_eq_zero, rot_norm, norm_eq_zero]

theorem flipPoint_eq_zero_iff (y : Space) : flipPoint y = 0 ↔ y = 0 := by
  rw [← norm_eq_zero, norm_flipPoint, norm_eq_zero]

end Internal.PlaneMin

open Internal.PlaneMin

/-- Every chart bound is measurable, axisymmetric and compatible with the flip: `ChartBoundFacts`.
For all chart parameters `P` and every chart bound `B`, `B.eval P` is measurable and invariant under
rotations about the axis, and `B.mirror.eval P (flipPoint y) = B.eval P y` for every `y`. The proof
unfolds `ChartBound.eval` and uses the same three properties of `chartT` and of `planeMinEval`, with
the origin apart, since a rotation about the axis or the flip maps only the origin to the origin. -/
theorem chartBoundFacts : ChartBoundFacts := by
  intro P B
  refine ⟨?_, ?_, ?_⟩
  · have hz : MeasurableSet {y : Space | y = 0} := measurableSet_singleton 0
    exact Measurable.ite hz measurable_const
      (((chartT_measurable P).pow_const _).mul (planeMinEval_measurable P B.data))
  · intro φ y
    simp only [ChartBound.eval, axialRot_eq_zero_iff, chartT_axialRot, planeMinEval_axialRot]
  · intro y
    have hd : B.mirror.data = B.data.mirror := rfl
    have ht : B.mirror.tPower = B.tPower := rfl
    have ho : B.mirror.originValue = B.originValue := rfl
    simp only [ChartBound.eval, flipPoint_eq_zero_iff, chartT_flipPoint, hd, ht, ho, planeMinEval_flip]

end ScalarShape

end CertCell

end Breakdown
