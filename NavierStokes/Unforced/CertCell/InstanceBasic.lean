/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.FracCell.GivenAuxDualParts
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# Chart scalars and step data: measurable, axisymmetric, signed, and their mirror images

The functions that the chart data of a cell system define must be measurable, axisymmetric, of the
right sign and compatible with `flipPoint`. `Breakdown.CertCell.Instance.scalarBasicFacts` says: for
valid chart parameters and every chart scalar `S`, `S.eval P` is measurable and axisymmetric, and
nonnegative if `HasNonnegValues S`. `Breakdown.CertCell.Instance.stepBasicFacts` treats step data,
and `Breakdown.CertCell.Instance.mirrorEval` gives `S.mirror.eval P (flipPoint y) = S.eval P y`, for
a chart scalar under `IsJoinedScalar 0 S` and for a step datum when `y₃ ≠ 0`.
`NavierStokes.Unforced.CertCell.CellLayerConclusion` uses the three.

## Motivation

In a cell system the weights of the coercive estimate are given by chart data: a
`ChartScalar` (two splines in chart coordinates, one for each half space) and a `StepDatum`
(values that are constant on the cells of a grid). The admissibility of the weights asks that
the functions they define are measurable, invariant under rotations about the axis, of the
right sign, and compatible with the reflection `flipPoint`. The module proves the three
propositions `ScalarBasicFacts`, `StepBasicFacts` and `MirrorEval`. It serves the instance
part of the cell layer (question `unforced`).

## The idea

The chart coordinates of a point `y` are `t = |y|/(|y| + L₀)` in `[0, 1)` and the height ratio
`x = y₃/|y|` in `[-1, 1]`. Both depend only on `|y|` and `y₃`. So a rotation about the axis
keeps `t` and `x`, and the reflection `y ↦ (y₁, -y₂, -y₃)` keeps `t` and changes the sign of
`x`. The function of a chart scalar is `(1 - t)^d` times the value of the upper spline at
`(t, x)` if `y₃ ≥ 0` and of the lower spline at `(t, -x)` otherwise. The mirror image
exchanges the two splines. This gives the three propositions. On the plane `y₃ = 0` the
mirror identity needs that the two splines agree there, which is the join condition of order
zero; for step data the identity is stated off this plane.

## Main results

* **all** `Breakdown.CertCell.Instance.scalarBasicFacts`: the proposition `ScalarBasicFacts`.
  For valid chart parameters and every chart scalar `S`, the function `S.eval P` is measurable
  and axisymmetric, and it is nonnegative if the values of the two splines on `[0, 1]²` have
  nonnegative real part (`HasNonnegValues`).
* **all** `Breakdown.CertCell.Instance.stepBasicFacts`: the proposition `StepBasicFacts`. The
  function of a step datum is measurable and axisymmetric, and positive if the datum is a
  positive step (`IsPositiveStep`).
* **all** `Breakdown.CertCell.Instance.mirrorEval`: the proposition `MirrorEval`. For valid
  chart parameters, `S.mirror.eval P (flipPoint y) = S.eval P y` for every `y` if `S` is a
  chart scalar with `IsJoinedScalar 0 S`, and for every `y` with `y₃ ≠ 0` if `S` is a step
  datum.
* **general lemma** `Breakdown.CertCell.Instance.BasicFactsInternal.chartT_axialRot`,
  `Breakdown.CellCert.GivenFields.rot_heightRatio` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`): `t` and `x` are invariant under
  rotations about the axis.
* **general lemma** `Breakdown.CertCell.Instance.BasicFactsInternal.chartT_flipPoint`,
  `Breakdown.CertCell.heightRatio_flipPoint` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`): the reflection keeps `t` and changes
  the sign of `x`.

There are 18 further lemmas: the ranges of `t` and `x`, the index of a grid cell, and the
measurability of `t`, `x`, of a spline half and of the values of a step datum.

## Relations

The three propositions are defined in `NavierStokes.Unforced.CertCell.InstanceStatements`; the
chart coordinates and the splines come from the library for fractional dissipation
(`NavierStokes.Unforced.FracCell.StatementDefs`). The three theorems are fields of
`Breakdown.CertCell.instanceParts_holds` in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`. The lemmas on `t` and `x` are used in
`NavierStokes.Unforced.CertCell.ScalarPlaneMin`.

The module uses the shared lemma `Breakdown.CertCell.Instance.plane_eq` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the three propositions are proved for all chart data. That the chart data of a given
cell system satisfy `IsJoinedScalar`, `HasNonnegValues` or `IsPositiveStep` is a condition of
the cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.GivenFields (ChartParams IsChartParams chartT heightRatio Spline TensorMesh IsTensorMesh
  cellCount cellIndex atSecond xDeriv)

namespace BasicFactsInternal

theorem chartT_axialRot (P : ChartParams) (φ : ℝ) (y : Space) : chartT P (axialRot φ y) = chartT P y := by
  unfold chartT
  rw [rot_norm]

theorem chartT_flipPoint (P : ChartParams) (y : Space) : chartT P (flipPoint y) = chartT P y := by
  unfold chartT
  rw [norm_flipPoint]

theorem heightRatio_nonneg_of (y : Space) (h : 0 ≤ y 2) : 0 ≤ heightRatio y := by
  unfold heightRatio
  exact div_nonneg h (norm_nonneg y)

theorem heightRatio_le_one (y : Space) : heightRatio y ≤ 1 := by
  unfold heightRatio
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one h]
    exact (le_abs_self _).trans (coord_two_le y)

theorem neg_heightRatio_nonneg_of (y : Space) (h : y 2 < 0) : 0 ≤ -heightRatio y := by
  unfold heightRatio
  rw [← neg_div]
  exact div_nonneg (by linarith) (norm_nonneg y)

theorem neg_heightRatio_le_one (y : Space) : -heightRatio y ≤ 1 := by
  unfold heightRatio
  rw [← neg_div]
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one h]
    exact (neg_le_abs _).trans (coord_two_le y)

theorem chartT_measurable (P : ChartParams) : Measurable (fun y : Space => chartT P y) := by
  unfold chartT
  fun_prop

theorem heightRatio_measurable : Measurable (fun y : Space => heightRatio y) := by
  unfold heightRatio
  fun_prop

theorem half_measurable (P : ChartParams) (S : Spline) (sgn : ℝ) :
    Measurable (fun y : Space => (S.evalHalf (chartT P y) (sgn * heightRatio y)).re) := by
  have h := (Breakdown.CellCert.GivenFields.OpenLeavesInternal.evalHalf_measurable S).comp
    ((chartT_measurable P).prodMk (heightRatio_measurable.const_mul sgn))
  exact Complex.measurable_re.comp h

theorem values_measurable (P : ChartParams) (M : TensorMesh) (f : ℕ → ℕ → ℝ) (sgn : ℝ) :
    Measurable (fun y : Space =>
      f (cellIndex M.tBreaks (chartT P y)) (cellIndex M.xBreaks (sgn * heightRatio y))) := by
  have hf : Measurable (fun q : ℕ × ℕ => f q.1 q.2) := measurable_of_countable _
  exact hf.comp (((CellCert.GivenFields.DualPartsInternal.cellIndex_measurable _).comp (chartT_measurable P)).prodMk
    ((CellCert.GivenFields.DualPartsInternal.cellIndex_measurable _).comp
      (heightRatio_measurable.const_mul sgn)))

end BasicFactsInternal

open BasicFactsInternal

/-- For valid chart parameters `P` and every chart scalar `S`, the function `S.eval P` is measurable
and axisymmetric. It is nonnegative if the values of the two splines on `[0, 1]²` have nonnegative
real part (`HasNonnegValues`). This is the proposition `ScalarBasicFacts`. -/
theorem scalarBasicFacts : ScalarBasicFacts := by
  intro P S hP
  refine ⟨?_, ?_, ?_⟩
  · have hu := half_measurable P S.upper 1
    have hl := half_measurable P S.lower (-1)
    simp only [one_mul, neg_one_mul] at hu hl
    have hz : MeasurableSet {y : Space | 0 ≤ y 2} :=
      measurableSet_le measurable_const (by fun_prop)
    have hd : Measurable (fun y : Space => (1 - chartT P y) ^ S.decay) :=
      (measurable_const.sub (chartT_measurable P)).pow_const _
    exact hd.mul (Measurable.ite hz hu hl)
  · intro φ y
    unfold ChartScalar.eval
    rw [chartT_axialRot, CellCert.GivenFields.rot_heightRatio, rot_coord2]
  · intro hN y
    unfold ChartScalar.eval
    have h0 := CellCert.GivenFields.chartT_nonneg P hP y
    have h1 := CellCert.GivenFields.chartT_lt_one P hP y
    refine mul_nonneg (pow_nonneg (by linarith) _) ?_
    split_ifs with h
    · exact (hN _ _ h0 h1.le (heightRatio_nonneg_of y h) (heightRatio_le_one y)).1
    · exact (hN _ _ h0 h1.le (neg_heightRatio_nonneg_of y (not_le.mp h)) (neg_heightRatio_le_one y)).2

/-- For valid chart parameters `P` and every step datum `S`, the function `S.eval P` is measurable
and axisymmetric. It is positive if `S` is a positive step (`IsPositiveStep`). This is the
proposition `StepBasicFacts`. -/
theorem stepBasicFacts : StepBasicFacts := by
  intro P S hP
  refine ⟨?_, ?_, ?_⟩
  · have hu := values_measurable P S.mesh S.upper 1
    have hl := values_measurable P S.mesh S.lower (-1)
    simp only [one_mul, neg_one_mul] at hu hl
    have hz : MeasurableSet {y : Space | 0 ≤ y 2} :=
      measurableSet_le measurable_const (by fun_prop)
    have hb : Measurable (fun y : Space => 1 - chartT P y) := measurable_const.sub (chartT_measurable P)
    have hd : Measurable (fun y : Space => (1 - chartT P y) ^ S.decay) := by
      generalize S.decay = d
      cases d with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        exact hb.pow_const n
      | negSucc n =>
        simp only [zpow_negSucc]
        exact (hb.pow_const (n + 1)).inv
    exact hd.mul (Measurable.ite hz hu hl)
  · intro φ y
    unfold StepDatum.eval StepDatum.upperValue StepDatum.lowerValue
    rw [chartT_axialRot, CellCert.GivenFields.rot_heightRatio, rot_coord2]
  · intro hS y
    unfold StepDatum.eval StepDatum.upperValue StepDatum.lowerValue
    have h1 := CellCert.GivenFields.chartT_lt_one P hP y
    have ht := CellCert.GivenFields.index_lt_count _ hS.1.t_first hS.1.t_last (chartT P y)
    refine mul_pos (zpow_pos (by linarith) _) ?_
    split_ifs
    · exact (hS.2 _ _ ht (CellCert.GivenFields.index_lt_count _ hS.1.x_first hS.1.x_last _)).1
    · exact (hS.2 _ _ ht (CellCert.GivenFields.index_lt_count _ hS.1.x_first hS.1.x_last _)).2

/-- For valid chart parameters `P`, `S.mirror.eval P (flipPoint y) = S.eval P y` for every `y` if
`S` is a chart scalar with `IsJoinedScalar 0 S`. The same identity holds for every `y` with
`y 2 ≠ 0` if `S` is a step datum. This is the proposition `MirrorEval`. -/
theorem mirrorEval : MirrorEval := by
  intro P _
  refine ⟨fun S hS y => ?_, fun S y hy => ?_⟩
  · unfold ChartScalar.eval ChartScalar.mirror
    simp only [chartT_flipPoint, heightRatio_flipPoint, flip_two, neg_neg]
    congr 1
    rcases lt_trichotomy (y 2) 0 with h | h | h
    · have h' : 0 ≤ -y 2 := by linarith
      rw [ite_eq_left h', ite_eq_right (not_le.mpr h)]
    · have hr : heightRatio y = 0 := by
        unfold heightRatio
        rw [h, zero_div]
      rw [ite_eq_left (by rw [h, neg_zero]), ite_eq_left h.ge, hr, neg_zero, plane_eq S hS]
    · have h' : ¬ (0 ≤ -y 2) := by linarith
      rw [ite_eq_right h', ite_eq_left h.le]
  · unfold StepDatum.eval StepDatum.mirror StepDatum.upperValue StepDatum.lowerValue
    simp only [chartT_flipPoint, heightRatio_flipPoint, flip_two, neg_neg]
    congr 1
    rcases lt_or_gt_of_ne hy with h | h
    · have h' : 0 ≤ -y 2 := by linarith
      rw [ite_eq_left h', ite_eq_right (not_le.mpr h)]
    · have h' : ¬ (0 ≤ -y 2) := by linarith
      rw [ite_eq_right h', ite_eq_left h.le]

end Instance

end CertCell

end Breakdown
