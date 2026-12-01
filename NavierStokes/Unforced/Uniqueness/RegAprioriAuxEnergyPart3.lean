/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart1
public import PDE.Analysis.Complex.Definitions

/-!
# Joint measurability in time and frequency of a solution on the Fourier side

## Motivation

The energy bound of the a priori estimate exchanges the integral in time with the integral in
frequency. This needs the measurability of `(t, ξ) ↦ |F(t, ξ)|`, which this module proves. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

For a curve `F` that satisfies the Duhamel formula, `t ↦ F(t, ξ)` is continuous at every
frequency `ξ`, and `F(t)` is measurable at every time. A function that is continuous in one
variable and measurable in the other is measurable in both. The proof makes this precise for
functions that are measurable only up to null sets: it changes them on one null set that works
for all rational times.

## Main results

* **all** `Breakdown.SmoothFlow.aemeasurable_enorm_apply_of_varConst`: for `T > 0` and a curve
  `F` that is continuous in `H¹` on `[0, T]` and satisfies the Duhamel formula, the function
  `(t, ξ) ↦ |F(t, ξ)|` is measurable up to a null set for the product of Lebesgue measure on
  `[0, T]` and on `ℝ³`.

## Relations

Uses `Breakdown.SmoothFlow.hasDerivWithinAt_apply_of_varConst` and
`Breakdown.SmoothFlow.continuousOn_nonlinSymbol_of_hsCurve` through
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart1`. Used by
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergy`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- For a curve `F` that is continuous in `H¹` on `[0, T]`, `T > 0`, and satisfies the Duhamel
formula, `(t, ξ) ↦ |F(t, ξ)|` is measurable up to a null set. The measure is the product of Lebesgue
measure on `[0, T]` and on `ℝ³`, and the hypotheses are `IsHsCurve 1 F 0 T` and
`IsVarConstSymbol F 0 T`. -/
theorem aemeasurable_enorm_apply_of_varConst {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : IsHsCurve 1 F 0 T) (hd : IsVarConstSymbol F 0 T) :
    AEMeasurable (fun p : ℝ × Space => ‖F p.1 p.2‖ₑ) ((volume.restrict (Icc 0 T)).prod volume) := by
  have hN := continuousOn_nonlinSymbol_of_hsCurve hF
  have hc : ∀ ξ, ContinuousOn (fun t => F t ξ) (Icc 0 T) := fun ξ t ht =>
    (hasDerivWithinAt_apply_of_varConst hT hd (hN ξ) ht).continuousWithinAt
  have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) volume := fun t ht => (hF.1 t ht).1
  exact (Freq.power_aesm_uncurry_of_continuousOn hT.le hc hm).eNorm

end Breakdown.SmoothFlow
