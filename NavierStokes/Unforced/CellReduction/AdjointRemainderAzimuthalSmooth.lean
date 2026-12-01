/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts

/-!
# The Hardy inequality of one angular mode for smooth compactly supported fields

For a smooth compactly supported field `u` on `ℝ³` and an integer `k`, the Hardy integral of the
angular mode `k` of `u₀ + i u₁` is at most `(|k| + 1/2)⁻²` times a gradient energy of that mode.
`Breakdown.AdjointDefect.AzimuthalParts.smoothModeInverseSquare` (`SmoothModeInverseSquareHolds`)
states it as `(|k| + 1/2)² modeInverseSquare (u₀ + i u₁) k ≤ modeGradientSide (∇u) k`.
`Breakdown.AdjointDefect.remainderAzimuthalHolds_proof` passes it to
`Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquareWeak_of` as its first hypothesis.

## Motivation

The first step of the azimuthal dual bound is an inequality for one angular order `k`: for a
smooth compactly supported field `u`, the Hardy integral of the mode `k` of `u₀ + i u₁` is
bounded by a gradient energy of the mode `k`, with the constant `(|k| + 1/2)²`. This module
derives it from results of the folder `FracCell`. It serves the cell chain, in the step from a
cell system to an extended certificate (question `unforced`).

## The idea

The proof combines two results of the folder `FracCell`. `frameModeCalculus'` gives a formula
for the gradient energy of the mode `k` of `∇u`, taken in a frame that turns with the angle,
on each circle. `halfPlaneBound'` is an inequality of Hardy type on the half plane `(ρ, z)` for
the mode of the horizontal part. The terms of the formula that come from the vertical
component `u₂` are nonnegative and are dropped.

## Main results

* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.smoothModeInverseSquare`:
  `SmoothModeInverseSquareHolds`. For every smooth compactly supported `u : ℝ³ → ℝ³` and every
  integer `k`, `(|k| + 1/2)² modeInverseSquare (u₀ + i u₁) k ≤ modeGradientSide (∇u) k`.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.modeWeight_eq_abs`: `modeWeight k` is
  `|k| + 1/2` with the absolute value taken in the integers.

## Relations

`Breakdown.AdjointDefect.AzimuthalParts.SmoothModeInverseSquareHolds` is defined in
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts`, which also imports the
modules of `FracCell` that the proof uses.
`Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquareWeak_of` takes the result as its
first hypothesis.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace AzimuthalParts

open CellCert.Reduction FracInternal.FrameInverseSquareParts

/-- `modeWeight k` is `|k| + 1/2` with the absolute value taken in the integers. -/
theorem modeWeight_eq_abs (k : ℤ) : modeWeight k = ((|k| : ℤ) : ℝ) + 1 / 2 := by
  simp [modeWeight, Int.cast_abs]

/-- For smooth compactly supported `u : ℝ³ → ℝ³` and every integer `k`, `(|k| + 1/2)²
modeInverseSquare (u₀ + i u₁) k ≤ modeGradientSide (∇u) k`. The proof applies `halfPlaneBound'` to
the angular mode of order `k` of the horizontal part, and then the formula of `frameModeCalculus`
for the gradient side on each circle, where the terms of the vertical component are nonnegative and
are dropped. -/
theorem smoothModeInverseSquare : SmoothModeInverseSquareHolds := by
  intro u hu hs k
  obtain ⟨⟨hac, has⟩, -, hfr⟩ := Breakdown.FracInternal.FrameInverseSquareParts.frameModeCalculus u hu hs k
  set a : ℝ × ℝ → ℂ := fun p => angularMode (horizontalPart u) k p.1 p.2 with ha
  have h1 := halfPlaneBound' a k _ hac has (Or.inl rfl)
  have hS : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  calc ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart u) k
      = ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (2 * Real.pi * q.1 *
          ((((|k| : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖a q‖ ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) := by
        unfold modeInverseSquare
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun q => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), modeWeight_eq_abs]
        congr 1
        simp only [ha]
        ring
    _ ≤ _ := h1
    _ ≤ modeGradientSide (fun y => fderiv ℝ u y) k := by
        unfold modeGradientSide
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS] with q hq
        have hρ : 0 < q.1 := hq.1
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hfr q.1 q.2 hρ]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos (mul_pos two_pos Real.pi_pos) hρ).le
        have hv : 0 ≤ ‖fderiv ℝ (fun p : ℝ × ℝ => angularMode (verticalPart u) k p.1 p.2) (q.1, q.2) (1, 0)‖ ^ 2 +
            ‖fderiv ℝ (fun p : ℝ × ℝ => angularMode (verticalPart u) k p.1 p.2) (q.1, q.2) (0, 1)‖ ^ 2 +
            (k : ℝ) ^ 2 * ‖angularMode (verticalPart u) k q.1 q.2‖ ^ 2 / q.1 ^ 2 := by positivity
        simp only [Prod.mk.eta] at hv ⊢
        linarith

end AzimuthalParts

end AdjointDefect

end Breakdown
