/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The integral over space of the average of a periodic function over time shifts and rotations

A mode at a fixed time is an average over time shifts `τ` and rotations `R_φ` about the axis, so its
`L²` norm in space leads to the integral over `ℝ³` of such an average.
`Breakdown.Coercive.Internal.ModeSlice.lintegral_box_rot_shift` computes it: for `g` continuous in
`(s, x)` with period one in `s`, and every `σ`,
`∫ dy ∫_box g(σ + τ, R_φ y)² = 2π · periodLIntegral (g²)`. The box is `τ ∈ (0, 1]`, `φ ∈ (0, 2π]`,
and the proof uses the rotation invariance of Lebesgue measure.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsSlice` uses the identity.

## Motivation

A mode at a fixed time is an average over time shifts and rotations about the axis. To bound
its `L²` norm in space by a norm over a period one needs to integrate such an average over
`ℝ³`. This module computes the integral. It serves the coercive theorems (chains coercive and
cell; question `unforced`).

## The idea

Let `g(s, x)` be continuous with period one in `s`. For a fixed rotation angle `φ`, Lebesgue
measure on `ℝ³` is invariant under `y ↦ R_φ y`, so `∫ g(σ + τ, R_φ y)² dy = ∫ g(σ + τ, y)² dy`.
For fixed `y`, the integral of a function of period one over `τ ∈ (0, 1]` does not depend on
the shift `σ`. The integral over `φ ∈ (0, 2π]` gives the factor `2π`.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.ModeSlice.lintegral_box_rot_shift`: for `g`
  continuous in `(s, x)` and time periodic, and every `σ`,
  `∫ dy ∫_box g(σ + τ, R_φ y)² = 2π · periodLIntegral (g²)`, as an identity in `[0, ∞]`.

The module has no further public declarations; two private lemmas are the invariance under
the rotation and under the shift.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveNodes`,
`NavierStokes.Unforced.Cert.CoerciveModeDerivative`, `NavierStokes.Unforced.Cert.CoerciveRotation`
and `NavierStokes.Unforced.Cert.CoerciveModeRotation`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsSlice` uses the identity.

## What stays open

Nothing: the identity is proved as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.ModeSlice

private theorem rot_lintegral (φ : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (axialRot φ y) = ∫⁻ y, f y := by
  have hR := (ModeDerivative.Internal.rotIso axialRotationHolds_proof φ).measurePreserving
  have e : (fun y => f (axialRot φ y))
      = fun y => f (ModeDerivative.Internal.rotIso axialRotationHolds_proof φ y) := by
    funext y
    rw [ModeDerivative.Internal.rotIso_apply]
  rw [e]
  exact hR.lintegral_comp hf

/-- For `g` continuous in `(s, x)` and time periodic, and every `σ`,
`∫ dy ∫_box g(σ + τ, R_φ y)² = 2π · periodLIntegral (g²)`, as an identity in `[0, ∞]`. The box is
`(0, 1] × (0, 2π]` in `(τ, φ)`, and `R_φ` is the rotation `axialRot φ`. -/
theorem lintegral_box_rot_shift (g : ℝ → Space → ℝ) (hg : Continuous (fun z : ℝ × Space => g z.1 z.2))
    (hgp : IsTimePeriodic g) (σ : ℝ) :
    ∫⁻ y, ∫⁻ p, ENNReal.ofReal (g (σ + p.1) (axialRot p.2 y) ^ 2) ∂Internal.ModeRotation.boxMeasure
      = ENNReal.ofReal (2 * Real.pi) * periodLIntegral (fun s x => g s x ^ 2) := by
  have hr : Continuous (fun q : Space × ℝ × ℝ => axialRot q.2.2 q.1) := by
    unfold axialRot
    fun_prop
  have hc : Continuous (fun q : Space × ℝ × ℝ => ENNReal.ofReal (g (σ + q.2.1) (axialRot q.2.2 q.1) ^ 2)) :=
    ENNReal.continuous_ofReal.comp ((hg.comp ((continuous_const.add continuous_snd.fst).prodMk hr)).pow 2)
  rw [lintegral_lintegral_swap hc.measurable.aemeasurable]
  have hg2 : Measurable (fun z : ℝ × Space => ENNReal.ofReal (g z.1 z.2 ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (hg.pow 2)).measurable
  have e1 : ∀ p : ℝ × ℝ, ∫⁻ y, ENNReal.ofReal (g (σ + p.1) (axialRot p.2 y) ^ 2)
      = ∫⁻ y, ENNReal.ofReal (g (σ + p.1) y ^ 2) := fun p =>
    rot_lintegral p.2 (f := fun y => ENNReal.ofReal (g (σ + p.1) y ^ 2))
      (hg2.comp (measurable_const.prodMk measurable_id))
  simp_rw [e1]
  set Φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal (g s y ^ 2) with hΦdef
  have hΦm : Measurable Φ := hg2.lintegral_prod_right'
  have hΦp : Function.Periodic Φ 1 := fun s => by
    simp only [hΦdef]
    refine lintegral_congr fun y => ?_
    rw [hgp s y]
  show ∫⁻ p, Φ (σ + p.1) ∂Internal.ModeRotation.boxMeasure = _
  rw [Internal.ModeRotation.boxMeasure,
    lintegral_prod (fun p : ℝ × ℝ => Φ (σ + p.1))
      ((hΦm.comp (measurable_const.add measurable_fst) : Measurable fun p : ℝ × ℝ => Φ (σ + p.1)).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [lintegral_mul_const' (ENNReal.ofReal (2 * Real.pi)) (fun τ : ℝ => Φ (σ + τ)) ENNReal.ofReal_ne_top,
    lintegral_Ioc_add_left_of_periodic hΦp σ, mul_comm]
  rfl

end Internal.ModeSlice

end Coercive

end Breakdown
