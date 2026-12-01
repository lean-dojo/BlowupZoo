/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Measure
public import PDE.Analysis.Calculus.Deriv

/-!
# Basic lemmas on the definitions of `CertCell/StatementDefs.lean`: namespace `Breakdown.CertCell.GivenShape`

The chart coordinate, the keys and the key phase of shape data satisfy a few identities that follow
from their definitions and that several proofs need. For example,
`Breakdown.CertCell.GivenShape.chartRadius_chartCoord` says that
`chartRadius P (chartCoord P y) = ‖y‖` if `0 < P.chartLength`: the radius that belongs to the chart
time of `y` is `‖y‖`. Here `chartCoord P y = ‖y‖ / (‖y‖ + P.chartLength)` and
`chartRadius P t = P.chartLength * t / (1 - t)`. `NavierStokes.Unforced.CertCell.ShapeClosureData`
and `NavierStokes.Unforced.CertCell.ShapeSupportRadius` are among the modules that use these lemmas.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.CertCell.StatementDefs` (The
definitions behind a cell system: labels, cell data, entries and the fifteen conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespace `Breakdown.CertCell.GivenShape`.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are
`Breakdown.CertCell.GivenShape.ShapeParams`, `Breakdown.CertCell.GivenShape.FieldKey`,
`Breakdown.CertCell.GivenShape.FieldKey.label`, `Breakdown.CertCell.GivenShape.chartCoord`,
`Breakdown.CertCell.GivenShape.ShapeParams.chartLength` and
`Breakdown.CertCell.GivenShape.ShapeParams.radialPhase`.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.realPartVec_apply`: for `v : Fin 3 → ℂ` and
  `j : Fin 3`, the coordinate `j` of `realPartVec v` is the real part of `v j` (used in 4 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.chartRadius_chartCoord`: if `0 < P.chartLength`,
  then `chartRadius P (chartCoord P y) = ‖y‖` for every `y` in `ℝ³`, where
  `chartCoord P y = ‖y‖ / (‖y‖ + P.chartLength)` and `chartRadius P t = P.chartLength * t / (1 - t)`
  (used in 3 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.chart_bounds`: if `0 < P.chartLength`, then
  `0 ≤ chartCoord P y` and `chartCoord P y ≤ 1` for every `y` in `ℝ³` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.keyPhase_eq`: the phase `keyPhase P κ σ y` is the
  product of the three exponentials `exp (2 * π * labelTime κ.label * σ * I)`,
  `exp (labelAzimuth P.azimuthOrder κ.label * pointAngle y * I)` and
  `exp (κ.phaseIndex * P.radialPhase (‖y‖ ^ 2) * I)` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.phaseSlope_chartCoord`: if `0 < P.chartLength`,
  then for every `y` in `ℝ³`,
  `phaseSlope P (chartCoord P y) = 2 * ‖y‖ ^ 2 * deriv P.radialPhase (‖y‖ ^ 2)` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.ae_chartCoord_ne`: if `IsShapeParams P` holds,
  then for every real `b`, `chartCoord P y ≠ b` for almost every `y` in `ℝ³` (used in 2 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.edge_lt_chartCoord`: if `0 < P.chartLength`,
  `c < 1` and `P.chartLength * c / (1 - c) < ‖y‖`, then `c < chartCoord P y`, where
  `chartCoord P y = ‖y‖ / (‖y‖ + P.chartLength)` (used in 2 modules).
* **general lemma** `Breakdown.CertCell.GivenShape.flipKey_flipKey`: for every field key `κ`,
  `κ.flipKey.flipKey = κ`, where `flipKey` applies `labelFlip` to the label and keeps the phase
  index (used in 2 modules).

There are 6 further lemmas of the same kind. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.StatementDefs`,
`NavierStokes.Unforced.Space.Coord`, `NavierStokes.Unforced.Space.Measure` and
`PDE.Analysis.Calculus.Deriv`. 21 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.CertCell.ShapeClosureData`,
`NavierStokes.Unforced.CertCell.ShapeCompactSupport` and
`NavierStokes.Unforced.CertCell.ShapeSupportRadius`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.GivenShape

/-- For every field key `κ`, `κ.negKey.negKey = κ`, where `negKey` changes the sign of the label
and of the phase index. -/
theorem negKey_negKey (κ : FieldKey) : κ.negKey.negKey = κ := by
  obtain ⟨⟨a, b⟩, p⟩ := κ
  simp [FieldKey.negKey]

/-- For every field key `κ`, `κ.flipKey.flipKey = κ`, where `flipKey` applies `labelFlip` to the
label and keeps the phase index. -/
theorem flipKey_flipKey (κ : FieldKey) : κ.flipKey.flipKey = κ := by
  obtain ⟨⟨a, b⟩, j⟩ := κ
  simp [FieldKey.flipKey, labelFlip]

/-- If the label of the field key `κ` has first component zero (`κ.label.1 = 0`), then
`κ.flipKey = κ`. -/
theorem flipKey_of_typeTwo {κ : FieldKey} (h : κ.label.1 = 0) : κ.flipKey = κ := by
  obtain ⟨⟨a, b⟩, p⟩ := κ
  simp only at h
  subst h
  simp [FieldKey.flipKey, labelFlip]

/-- Let `κ` be a field key with `κ.label.1 = 0` and `A` an amplitude with `A.axisCoef = 0` whose
stream and swirl splines vanish at all `(t, x)` with `c ≤ t`. Then `reducedComps P κ A t x = 0`
for every `t > c` and every `x`. The stream value vanishes near `t`, so its derivatives in `t`
and in `x` vanish. -/
theorem reducedComps_typeTwo_zero (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (hκ : κ.label.1 = 0)
    (hax : A.axisCoef = 0) {c : ℝ} (hs : ∀ t, c ≤ t → ∀ x, A.stream.evalHalf t x = 0)
    (hw : ∀ t, c ≤ t → ∀ x, A.swirl.evalHalf t x = 0) {t : ℝ} (ht : c < t) (x : ℝ) :
    reducedComps P κ A t x = 0 := by
  have hsv : ∀ t', c ≤ t' → ∀ x', GivenShape.streamValue P A t' x' = 0 := by
    intro t' h x'
    simp only [GivenShape.streamValue, hax, hs t' h x', zero_mul, add_zero]
  have hst : (fun t' => CellCert.GivenFields.weightPoly 1 A.highOrder t' * GivenShape.streamValue P A t' x) =ᶠ[nhds t] fun _ => 0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun t' h => by
      simp only [hsv t' (le_of_lt h) x, mul_zero]
  have hθ : (fun x' => polarFactor x' * GivenShape.streamValue P A t x') = fun _ => 0 := by
    funext x'
    simp only [hsv t ht.le x', mul_zero]
  have hd1 := deriv_eq_zero_of_eventuallyEq_zero hst
  have hd2 : deriv (fun x' => polarFactor x' * GivenShape.streamValue P A t x') x = 0 := by
    rw [hθ]
    exact deriv_const x 0
  simp only [reducedComps, ite_eq_left hκ, shiftedScale, CellCert.GivenFields.radialScale, CellCert.GivenFields.heightDeriv, hd1, hd2,
    hsv t ht.le x, hw t ht.le x, mul_zero, add_zero, neg_zero]
  funext i
  fin_cases i <;> simp

/-- Let `κ` be a field key with `κ.label.1 ≠ 0` and `A` an amplitude whose radial and polar splines
vanish at all `(t, x)` with `c ≤ t`. Then `reducedComps P κ A t x = 0` for every `t > c` and
every `x`. The radial and polar components vanish near `t`, so their derivatives vanish. -/
theorem reducedComps_typeOne_zero (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (hκ : κ.label.1 ≠ 0)
    {c : ℝ} (hr : ∀ t, c ≤ t → ∀ x, A.radial.evalHalf t x = 0)
    (hp : ∀ t, c ≤ t → ∀ x, A.polar.evalHalf t x = 0) {t : ℝ} (ht : c < t) (x : ℝ) :
    reducedComps P κ A t x = 0 := by
  have hur : (fun t' => CellCert.GivenFields.weightPoly A.lowOrder A.highOrder t' * axisFactor x * A.radial.evalHalf t' x)
      =ᶠ[nhds t] fun _ => 0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun t' h => by
      simp only [hr t' (le_of_lt h) x, mul_zero]
  have hθ : (fun x' => polarFactor x' * (CellCert.GivenFields.weightPoly A.lowOrder A.highOrder t * axisFactor x' *
      A.polar.evalHalf t x')) = fun _ => 0 := by
    funext x'
    simp only [hp t ht.le x', mul_zero]
  have hd1 := deriv_eq_zero_of_eventuallyEq_zero hur
  have hd2 : deriv (fun x' => polarFactor x' * (CellCert.GivenFields.weightPoly A.lowOrder A.highOrder t * axisFactor x' *
      A.polar.evalHalf t x')) x = 0 := by
    rw [hθ]
    exact deriv_const x 0
  simp only [reducedComps, ite_eq_right hκ, shiftedScale, CellCert.GivenFields.radialScale, CellCert.GivenFields.heightDeriv, hd1, hd2,
    hr t ht.le x, hp t ht.le x, mul_zero, add_zero, sub_zero]
  funext i
  fin_cases i <;> simp

/-- If `0 < P.chartLength`, `c < 1` and `P.chartLength * c / (1 - c) < ‖y‖`, then
`c < chartCoord P y`, where `chartCoord P y = ‖y‖ / (‖y‖ + P.chartLength)`. -/
theorem edge_lt_chartCoord (P : ShapeParams) (hL : 0 < P.chartLength) {c : ℝ} (hc : c < 1)
    {y : Space} (hy : P.chartLength * c / (1 - c) < ‖y‖) : c < chartCoord P y := by
  unfold chartCoord
  have h1 : 0 < 1 - c := by linarith
  have hd : 0 < ‖y‖ + P.chartLength := by positivity
  rw [lt_div_iff₀ hd]
  rw [div_lt_iff₀ h1] at hy
  nlinarith

open Filter in
open scoped ContDiff Topology in
/-- If `0 < P.chartLength`, then for every `y` in `ℝ³`,
`phaseSlope P (chartCoord P y) = 2 * ‖y‖ ^ 2 * deriv P.radialPhase (‖y‖ ^ 2)`. The chart radius
of `chartCoord P y` is `‖y‖`. -/
theorem phaseSlope_chartCoord (P : ShapeParams) (hL : 0 < P.chartLength) (y : Space) :
    phaseSlope P (GivenShape.chartCoord P y) = 2 * ‖y‖ ^ 2 * deriv P.radialPhase (‖y‖ ^ 2) := by
  have h : GivenShape.chartRadius P (GivenShape.chartCoord P y) = ‖y‖ := by
    unfold GivenShape.chartRadius GivenShape.chartCoord
    have : 0 < ‖y‖ + P.chartLength := by positivity
    have h1 : 1 - ‖y‖ / (‖y‖ + P.chartLength) = P.chartLength / (‖y‖ + P.chartLength) := by
      field_simp; ring
    rw [h1]
    field_simp
  rw [phaseSlope, h]

section

open MeasureTheory

/-- If `IsShapeParams P` holds, then for every real `b`, `chartCoord P y ≠ b` for almost every `y`
in `ℝ³`. A point with `chartCoord P y = b` has `‖y‖ = b * P.chartLength / (1 - b)`, and the set
of such points has measure zero. -/
theorem ae_chartCoord_ne (P : ShapeParams) (hP : IsShapeParams P) (b : ℝ) :
    ∀ᵐ y : Space, chartCoord P y ≠ b := by
  filter_upwards [ae_first_ne_zero, heightSq_ne_ae (fun s => (b * P.chartLength / (1 - b)) ^ 2 - s)
    (by fun_prop)] with y h0 h2
  intro h
  have hL := hP.chartLength_pos
  have hy : y ≠ 0 := fun e => h0 (by simp [e])
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hne : ‖y‖ + P.chartLength ≠ 0 := by positivity
  unfold chartCoord at h
  rw [div_eq_iff hne] at h
  have hb : b ≠ 1 := by
    rintro rfl
    linarith
  have hR : ‖y‖ = b * P.chartLength / (1 - b) := by
    rw [eq_div_iff (sub_ne_zero.2 (Ne.symm hb))]
    linarith
  apply h2
  have hsq := coords_sq y
  rw [← hR]
  nlinarith

/-- If `IsShapeParams P` holds, then `y ↦ P.radialPhase (‖y‖ ^ 2)` is continuous on `ℝ³`. The
radial phase is continuous on an open half line `(-δ, ∞)` with `δ > 0`. -/
theorem radialPhase_continuous (P : ShapeParams) (hP : IsShapeParams P) :
    Continuous (fun y : Space => P.radialPhase (‖y‖ ^ 2)) := by
  obtain ⟨δ, hδ, hf⟩ := hP.phase.smooth
  refine hf.continuousOn.comp_continuous (continuous_norm.pow 2) fun y => ?_
  show -δ < ‖y‖ ^ 2
  nlinarith [sq_nonneg ‖y‖]

/-- For `v : Fin 3 → ℂ` and `j : Fin 3`, the coordinate `j` of `realPartVec v` is the real part of
`v j`. -/
theorem realPartVec_apply (v : Fin 3 → ℂ) (j : Fin 3) : realPartVec v j = (v j).re := rfl

end

open MeasureTheory in
open scoped ContDiff RealInnerProductSpace Topology in
/-- If `0 < P.chartLength`, then `chartRadius P (chartCoord P y) = ‖y‖` for every `y` in `ℝ³`,
where `chartCoord P y = ‖y‖ / (‖y‖ + P.chartLength)` and
`chartRadius P t = P.chartLength * t / (1 - t)`. -/
theorem chartRadius_chartCoord (P : ShapeParams) (hL : 0 < P.chartLength) (y : Space) :
    chartRadius P (chartCoord P y) = ‖y‖ := by
  unfold chartRadius chartCoord
  have h1 : ‖y‖ + P.chartLength ≠ 0 := by positivity
  have h2 : P.chartLength ≠ 0 := hL.ne'
  field_simp
  rw [show ‖y‖ + P.chartLength - ‖y‖ = P.chartLength by ring]
  field_simp

open MeasureTheory Set Filter in
open scoped ContDiff in
/-- If `0 < P.chartLength`, then `0 ≤ chartCoord P y` and `chartCoord P y ≤ 1` for every `y` in
`ℝ³`. -/
theorem chart_bounds (P : ShapeParams) (hL : 0 < P.chartLength) (y : Space) :
    0 ≤ chartCoord P y ∧ chartCoord P y ≤ 1 :=
  ⟨div_nonneg (norm_nonneg _) (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩

section

open Set Filter
open scoped ContDiff Topology

/-- The phase `keyPhase P κ σ y` is the product of the three exponentials
`exp (2 * π * labelTime κ.label * σ * I)`,
`exp (labelAzimuth P.azimuthOrder κ.label * pointAngle y * I)` and
`exp (κ.phaseIndex * P.radialPhase (‖y‖ ^ 2) * I)`. -/
theorem keyPhase_eq (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space) :
    keyPhase P κ σ y = Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℤ) : ℝ) * pointAngle y : ℝ) * Complex.I) *
      Complex.exp ((((κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I)) := by
  rw [keyPhase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- If `IsShapeParams P` holds and the field key `κ` has `κ.label.1 = 0`, then for every `σ` the
phase `y ↦ keyPhase P κ σ y` is of class `C²` on `ℝ³`. The azimuthal number vanishes, so the
phase depends on `y` only through `P.radialPhase (‖y‖ ^ 2)`, which is `C²`. -/
theorem keyPhase_cd (P : ShapeParams) (hP : IsShapeParams P) (κ : FieldKey) (σ : ℝ) (h2 : κ.label.1 = 0) :
    ContDiff ℝ 2 (GivenShape.keyPhase P κ σ) := by
  obtain ⟨δ, hδ, hf⟩ := hP.phase.smooth
  have hr : ContDiff ℝ 2 (fun y : Breakdown.Space => P.radialPhase (‖y‖ ^ 2)) := by
    rw [← contDiffOn_univ]
    exact (hf.of_le (by norm_num)).comp (contDiff_norm_sq ℝ).contDiffOn
      fun y _ => show -δ < ‖y‖ ^ 2 by nlinarith [sq_nonneg ‖y‖]
  have hk : ((CertCell.labelAzimuth P.azimuthOrder κ.label : ℤ) : ℝ) = 0 := by simp [CertCell.labelAzimuth, h2]
  have he : GivenShape.keyPhase P κ σ = fun y => Complex.exp ((((2 * Real.pi * (labelTime κ.label : ℝ) * σ +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2)) : ℝ) : ℂ) * Complex.I) := by
    funext y
    simp only [GivenShape.keyPhase, hk, zero_mul, add_zero]
  rw [he]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul hr))).mul contDiff_const)

end

end Breakdown.CertCell.GivenShape
