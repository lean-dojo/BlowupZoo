/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveRotation

/-!
# A time shift and a rotation multiply a velocity mode by a phase and turn its components

Shifting the base time by `s` and rotating the base point by `φ` about the axis multiplies a
velocity mode `ξ` by the phase `e^{i(2π ξ₁ s + ξ₂ φ)}` and rotates its three components by `φ`.
`Breakdown.CertCell.Bridge.modeShiftRotate` proves this, the proposition `ModeShiftRotateHolds`, for
every `v` of period one in time that is integrable on the orbit box `[0, 1] × [0, 2π]` of the point.
Five modules use it, among them `NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand`.
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor` has the same rule for the gradient and the
second derivative.

## Motivation

The modes of a field are defined at a base time `σ` and a base point `y`. The cell layer
evaluates them at time `0` and at points of the half plane. This module proves how a mode
changes when the base time is shifted and the base point is rotated about the axis. It
serves the passage from space-time integrals to forms on the half plane in the cell layer
(question `unforced`).

## The idea

The mode `ξ` at `(σ, y)` is the average over `τ ∈ [0, 1]` and `φ ∈ [0, 2π]` of
`e^{-i(2π ξ₁ τ + ξ₂ φ)}` times the components of `v (σ + τ, R_φ y)` in the frame rotated by
`φ`. Replacing `σ` by `σ + s` shifts `τ`; replacing `y` by `R_ψ y` shifts `φ` and turns the
frame. The field has period one in time and the rotation has period `2π`, so the shifted
integrals over a period are the unshifted ones, and the exponential produces the phase
`e^{i(2π ξ₁ s + ξ₂ ψ)}`. The frame components at `R_ψ y` are the rotation by `ψ` of the frame
components at `y`. The exchange of the shifts needs integrability on the orbit box.

## Main results

* **all** `Breakdown.CertCell.Bridge.modeShiftRotate`: the proposition `ModeShiftRotateHolds`.
  For every `v` of period one in time, every `ξ`, `σ`, `s`, `φ` and `y` such that
  `(τ, θ) ↦ v (σ + τ, R_θ y)` is integrable on `[0, 1] × [0, 2π]`, the mode `ξ` at
  `(σ + s, R_φ y)` is `e^{i(2π ξ₁ s + ξ₂ φ)}` times `∑ j, (R_φ e_j)_i · modeVel ξ v σ y j`.
* **all** `Breakdown.CertCell.Bridge.Internal.ShiftRotate.modeVel_time_shift`: for `v` of
  period one in time, with no integrability hypothesis, the mode at the base time `σ + s`
  is `e^{2πi ξ₁ s}` times the mode at the base time `σ`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ShiftRotate.expFactor_sub_time` and
  `Breakdown.Coercive.Internal.ModeRotation.expFactor_add_one` (in
  `NavierStokes.Unforced.Cert.CoerciveModeRotation`): the exponential factor at `τ - s` is `e^{2πi
  ι₁ s}` times the factor at `τ`, and it has period one in `τ`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ShiftRotate.integrable_box_of_integrableOn`:
  integrability on the closed rectangle gives integrability for the measure of the box.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`; the rotation
rule for the modes is taken from `NavierStokes.Unforced.Cert.CoerciveModeRotation` and
`NavierStokes.Unforced.Cert.CoerciveRotation`. The end theorem is used in five modules, among
them `NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand`.
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor` has the same rule for the gradient
and the second derivative.

## What stays open

Nothing: the rule is proved for every field of period one in time, under the stated
integrability on the orbit box.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.ShiftRotate

open Coercive Coercive.Internal.ModeRotation

theorem expFactor_sub_time (ι : ℤ × ℤ) (τ s φ : ℝ) :
    expFactor ι (τ - s) φ = Complex.exp (((2 * Real.pi * ι.1 * s : ℝ) : ℂ) * Complex.I) * expFactor ι τ φ := by
  unfold expFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For `v` of period one in time, with no integrability hypothesis, `modeVel ι v (σ + s) y` is
`e^{2πi ι₁ s}` times `modeVel ι v σ y`. -/
theorem modeVel_time_shift (v : ℝ → Space → Space) (hv : IsTimePeriodic v) (ι : ℤ × ℤ) (σ s : ℝ)
    (y : Space) :
    modeVel ι v (σ + s) y = fun i =>
      Complex.exp (((2 * Real.pi * ι.1 * s : ℝ) : ℂ) * Complex.I) * modeVel ι v σ y i := by
  funext i
  let h : ℝ → ℂ := fun u => ∫ φ in (0 : ℝ)..(2 * Real.pi),
    expFactor ι (u - s) φ * ((axialRot (-φ) (v (σ + u) (axialRot φ y)) i : ℝ) : ℂ)
  have hper : Function.Periodic h 1 := by
    intro u
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [show u + 1 - s = (u - s) + 1 by ring, Coercive.Internal.ModeRotation.expFactor_add_one, show σ + (u + 1) = (σ + u) + 1 by ring,
      hv]
  have hh : ∀ u, h u = Complex.exp (((2 * Real.pi * ι.1 * s : ℝ) : ℂ) * Complex.I) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        expFactor ι u φ * ((axialRot (-φ) (v (σ + u) (axialRot φ y)) i : ℝ) : ℂ) := by
    intro u
    simp only [h]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [expFactor_sub_time]
    ring
  calc modeVel ι v (σ + s) y i
      = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, h (τ + s) := by
        unfold modeVel
        rw [modeAverage_eq]
        congr 1
        refine intervalIntegral.integral_congr fun τ _ => ?_
        refine intervalIntegral.integral_congr fun φ _ => ?_
        rw [add_sub_cancel_right, show σ + (τ + s) = σ + s + τ by ring]
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ u in (0 : ℝ)..1, h u := by
        rw [intervalIntegral.integral_comp_add_right h s, zero_add, add_comm (1 : ℝ) s,
          hper.intervalIntegral_add_eq s 0, zero_add]
    _ = _ := by
        simp_rw [hh]
        rw [intervalIntegral.integral_const_mul]
        unfold modeVel
        rw [modeAverage_eq]
        ring

/-- If `(τ, θ) ↦ v (σ + τ) (axialRot θ y)` is integrable on the closed rectangle `[0, 1] × [0, 2π]`,
then it is integrable for the measure `boxMeasure`. -/
theorem integrable_box_of_integrableOn {v : ℝ → Space → Space} {σ : ℝ} {y : Space}
    (hi : IntegrableOn (fun p : ℝ × ℝ => v (σ + p.1) (axialRot p.2 y))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) :
    Integrable (fun p : ℝ × ℝ => v ((σ, y).1 + p.1) (axialRot p.2 (σ, y).2)) boxMeasure := by
  have e : boxMeasure = (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [e]
  exact hi.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

end Internal.ShiftRotate

open Coercive Coercive.Internal.ModeRotation Internal.ShiftRotate in
/-- The proposition `ModeShiftRotateHolds`. For every `v` of period one in time and all `ξ`, `σ`,
`s`, `φ`, `y` such that `(τ, θ) ↦ v (σ + τ) (axialRot θ y)` is integrable on `[0, 1] × [0, 2π]`,
component `i` of `modeVel ξ v (σ + s) (axialRot φ y)` is `e^{i(2π ξ₁ s + ξ₂ φ)}` times
`∑ j, axialRot φ (unitVector j) i * modeVel ξ v σ y j`. -/
theorem modeShiftRotate : ModeShiftRotateHolds := by
  intro v hv ξ σ s φ y hi
  have hrot := modeVel_rotation_of axialRotationHolds_proof ξ φ (z := (σ, y))
    (integrable_box_of_integrableOn hi)
  funext i
  rw [modeVel_time_shift v hv ξ σ s (axialRot φ y)]
  simp only at hrot
  rw [hrot]
  unfold rotC
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Bridge

end CertCell

end Breakdown
