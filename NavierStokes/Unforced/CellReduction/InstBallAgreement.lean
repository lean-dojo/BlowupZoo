/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayPhase

/-!
# Moving the radial phase outside a ball does not change the shape fields inside

The profile of a cell system depends on its parameter affinely and through a radial phase moved by a
multiple of a step phase, which vanishes on a ball. The main result is
`Breakdown.CellReduction.Instantiation.ballAgreement_holds`: if `moving s = 0` for `s ≤ r²`, the
shape fields and the shape pressures of `movedParams P moving a` and of `P` agree for `|y| < r`,
with their derivatives. These are the gradient and the second derivative field of the shape field
and the gradient of the pressure, and `NavierStokes.Unforced.CellReduction.InstOffsetIdentity` uses
the result.

## Motivation

The profile of a cell system depends on the parameter `q` in two ways: affinely through the
tangent fields, and through a radial phase that is moved by a multiple of a step phase. The
step phase vanishes on a ball. This module proves that inside that ball the moved fields
agree with the unmoved ones, together with their derivatives and pressures, so that there
the profile is affine in `q`. It serves the cell chain, in the clause `adjoint_offset` of the
step from a cell system to an extended certificate (question `unforced`).

## The idea

`movedParams P moving a` replaces the radial phase `Φ` of the shape parameters by
`Φ + a · moving`. If `moving s = 0` for `s ≤ r²`, then for `|y| < r` the two phases agree at
`|y|²` and near it, so their derivatives agree there, and the phase slope at the chart
coordinate of `y` is the same. A shape field depends on the radial phase only through the
phase factor and the phase slope. Hence the key phases, the reduced components and the key
vectors agree on the open ball. Agreement on an open set gives the agreement of the first and
second derivatives. The same argument applies to the shape pressures.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.ballAgreement_holds`: `BallAgreementHolds`. Let
  the shape parameters `P`, the field data `D` and the pressure data `E` be valid, and let
  `moving` be a radial phase with `moving s = 0` for `s ≤ r²`. Then for every `a`, every time
  and every `y` with `|y| < r`, the shape field, its gradient and its second derivative field
  for the moved parameters equal those for `P`, and so do the shape pressure and its gradient.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.moved_radialPhase_eventuallyEq`,
  `Breakdown.CellReduction.Instantiation.Internal.moved_phaseSlope_eq`: the moved radial phase
  equals the old one near every `s < r²`, and the phase slopes agree at the chart coordinate
  of every `y` with `|y| < r`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.moved_keyVector_eq`,
  `Breakdown.CellReduction.Instantiation.Internal.moved_field_eq`,
  `Breakdown.CellReduction.Instantiation.Internal.moved_secondDeriv_eq`,
  `Breakdown.CellReduction.Instantiation.Internal.moved_pressure_eq`: the key vectors, the
  shape field, its second derivative field and the shape pressure agree for `|y| < r`.

and 8 further lemmas.

## Relations

`Breakdown.CellReduction.Instantiation.BallAgreementHolds` is defined in
`NavierStokes.Unforced.CellReduction.InstanceStatements`, and
`Breakdown.CellReduction.Instantiation.movedParams` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The module imports
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayPhase`.
`NavierStokes.Unforced.CellReduction.InstOffsetIdentity` uses the result.

## What stays open

Nothing: the proposition is proved for all valid data.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

variable {P : ShapeParams} {moving : ℝ → ℝ} {a r : ℝ}

theorem moved_radialPhase_eventuallyEq (hm : ∀ s, s ≤ r ^ 2 → moving s = 0) {s : ℝ} (hs : s < r ^ 2) :
    (movedParams P moving a).radialPhase =ᶠ[𝓝 s] P.radialPhase := by
  filter_upwards [Iio_mem_nhds hs] with u hu
  simp [movedParams, hm u (le_of_lt hu)]

theorem norm_sq_lt_of_norm_lt {y : Space} (hy : ‖y‖ < r) : ‖y‖ ^ 2 < r ^ 2 := by
  nlinarith [norm_nonneg y]

theorem moved_phaseSlope_eq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0) {y : Space}
    (hy : ‖y‖ < r) :
    phaseSlope (movedParams P moving a) (chartCoord P y) = phaseSlope P (chartCoord P y) := by
  have hc : chartRadius (movedParams P moving a) (chartCoord P y) = ‖y‖ :=
    CertCell.GivenShape.chartRadius_chartCoord P hL y
  have hc' : chartRadius P (chartCoord P y) = ‖y‖ :=
    CertCell.GivenShape.chartRadius_chartCoord P hL y
  unfold phaseSlope
  rw [hc, hc', (moved_radialPhase_eventuallyEq (a := a) hm (norm_sq_lt_of_norm_lt hy)).deriv_eq]

theorem moved_reducedComps_eq (κ : FieldKey) (A : KeyAmp) (t x : ℝ)
    (h : phaseSlope (movedParams P moving a) t = phaseSlope P t) :
    reducedComps (movedParams P moving a) κ A t x = reducedComps P κ A t x := by
  simp only [reducedComps, shiftedScale, h]
  rfl

theorem moved_keyPhase_eq (hm : ∀ s, s ≤ r ^ 2 → moving s = 0) (κ : FieldKey) (σ : ℝ) {y : Space}
    (hy : ‖y‖ < r) : keyPhase (movedParams P moving a) κ σ y = keyPhase P κ σ y := by
  simp only [keyPhase, movedParams, hm _ (le_of_lt (norm_sq_lt_of_norm_lt hy)), mul_zero, add_zero]

theorem moved_keyVector_eq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0) (κ : FieldKey)
    (A : KeyAmp) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    keyVector (movedParams P moving a) κ A σ y = keyVector P κ A σ y := by
  have hc : chartCoord (movedParams P moving a) y = chartCoord P y := rfl
  have hr : ∀ x, reducedComps (movedParams P moving a) κ A (chartCoord P y) x =
      reducedComps P κ A (chartCoord P y) x := fun x =>
    moved_reducedComps_eq κ A _ x (moved_phaseSlope_eq hL hm hy)
  funext i
  unfold keyVector
  rw [moved_keyPhase_eq hm κ σ hy, hc, hr]

theorem ball_mem_nhds {y : Space} (hy : ‖y‖ < r) : Metric.ball (0 : Space) r ∈ 𝓝 y :=
  Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)

theorem moved_keyVector_eventuallyEq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (κ : FieldKey) (A : KeyAmp) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    keyVector (movedParams P moving a) κ A σ =ᶠ[𝓝 y] keyVector P κ A σ := by
  filter_upwards [ball_mem_nhds hy] with x hx
  exact moved_keyVector_eq hL hm κ A σ (mem_ball_zero_iff.mp hx)

theorem moved_keySecondDeriv_eq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (κ : FieldKey) (A : KeyAmp) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    keyHess (movedParams P moving a) κ A σ y = keyHess P κ A σ y := by
  unfold keyHess
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [ball_mem_nhds hy] with x hx
  exact (moved_keyVector_eventuallyEq hL hm κ A σ (mem_ball_zero_iff.mp hx)).fderiv_eq

theorem moved_field_eq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (D : TimeFieldData) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    shapeInfoField (movedParams P moving a) D σ y = shapeInfoField P D σ y := by
  unfold shapeInfoField complexField
  congr 1
  exact Finset.sum_congr rfl fun κ _ => moved_keyVector_eq hL hm κ (D.amp κ) σ hy

theorem moved_field_eventuallyEq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (D : TimeFieldData) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    shapeInfoField (movedParams P moving a) D σ =ᶠ[𝓝 y] shapeInfoField P D σ := by
  filter_upwards [ball_mem_nhds hy] with x hx
  exact moved_field_eq hL hm D σ (mem_ball_zero_iff.mp hx)

theorem moved_secondDeriv_eq (hL : 0 < P.chartLength) (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (D : TimeFieldData) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    shapeHess (movedParams P moving a) D σ y = shapeHess P D σ y := by
  unfold shapeHess
  exact Finset.sum_congr rfl fun κ _ => by rw [moved_keySecondDeriv_eq hL hm κ (D.amp κ) σ hy]

theorem moved_pressure_eq (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (E : PressureFieldData) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    shapePressure (movedParams P moving a) E σ y = shapePressure P E σ y := by
  have hc : chartCoord (movedParams P moving a) y = chartCoord P y := rfl
  unfold shapePressure
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold pressureKeyValue
  rw [moved_keyPhase_eq hm κ σ hy, hc]

theorem moved_pressure_eventuallyEq (hm : ∀ s, s ≤ r ^ 2 → moving s = 0)
    (E : PressureFieldData) (σ : ℝ) {y : Space} (hy : ‖y‖ < r) :
    shapePressure (movedParams P moving a) E σ =ᶠ[𝓝 y] shapePressure P E σ := by
  filter_upwards [ball_mem_nhds hy] with x hx
  exact moved_pressure_eq hm E σ (mem_ball_zero_iff.mp hx)

end Internal

/-- Moving the radial phase outside a ball changes no shape field and no shape pressure inside it.
For valid `P`, `D`, `E` and a radial phase with `moving s = 0` for `s ≤ r²`, the shape field, its
gradient, its second derivative field, the shape pressure and its gradient for
`movedParams P moving a` equal those for `P` at every `‖y‖ < r`. The proof collects
`moved_field_eq`, `moved_secondDeriv_eq` and `moved_pressure_eq`, and differentiates the agreement
near `y` for the two gradients. -/
theorem ballAgreement_holds : BallAgreementHolds := by
  intro P moving a r D E hP _ hm _ _ σ y hy
  have hL := hP.chartLength_pos
  exact ⟨Internal.moved_field_eq hL hm D σ hy, (Internal.moved_field_eventuallyEq hL hm D σ hy).fderiv_eq,
    Internal.moved_secondDeriv_eq hL hm D σ hy, Internal.moved_pressure_eq hm E σ hy,
    (Internal.moved_pressure_eventuallyEq hm E σ hy).gradient_eq⟩

end Instantiation

end CellReduction

end Breakdown
