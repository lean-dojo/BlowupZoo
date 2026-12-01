/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeld
public import Mathlib
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# The enclosure of the adjusted multiplier in the coordinates that are not active

## Motivation

The zero of the adjusted multiplier is found on a test set that is a box in the active
coordinates and an ellipsoid in the other ones. The abstract zero theorem needs, in the other
coordinates, that the image stays in a ball. This module derives this from a condition of the
certificate. It serves the step "a certificate gives a weak rotating profile" of the analogue
with fractional dissipation (question `unforced`).

## The idea

The adjusted multiplier is `d.multiplier p + κ`. The size of a held solution bounds `κ`:
`multiplierScale · |κ| ≤ heldRadius`. The frame matrix `U` satisfies
`| |U z|² - |z|² | ≤ δ |z|²`, and the same bound holds for its transpose in the form
`|Uᵀ x|² ≤ (1 + δ) |x|²`. So the part of `Uᵀ κ` in the coordinates that are not active has norm
at most `(1 + δ)^{1/2} heldRadius / multiplierScale`. The condition `stiff_inclusion` of a
certificate says that this number plus the norm of `Uᵀ (d.multiplier p) - slope · p` in those
coordinates is at most the radius of the ellipsoid. The triangle inequality concludes.

## Main results

* **all** `Breakdown.SteadyCert.stiffEnclosure`: for `1 < α < 5/4`, data `d` with
  `IsFracCert α d`, a parameter `p` of the test set and a held solution at `p` of size at most
  `d.heldRadius`, the sum over the coordinates `j` that are not active of
  `((frameᵀ (d.heldMultiplier p κ))ⱼ - slopeⱼ pⱼ)²` is at most `ellipsoidRadius²`
  (`StiffEnclosureStatement`).

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StHeld`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to `Breakdown.SteadyCert.heldZero`.
The enclosure in the active coordinates is proved in
`NavierStokes.Unforced.FracCert.ActiveEnclosure`.

The module uses the shared lemmas `PDE.Analysis.sum_sq_transpose_mulVec_le` of
`PDE.Analysis.LinearAlgebra.Matrix`, and `PDE.Analysis.sum_add_sq_le_sq_add_sqrt` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The inequality `stiff_inclusion` is a condition of the data `d` with `IsFracCert α d`, which
is a hypothesis; the module does not prove it for any data.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace StiffEnclosureInternal

end StiffEnclosureInternal

open StiffEnclosureInternal

theorem stiffEnclosure : StiffEnclosureStatement := by
  intro α _ _ k N d hd p hp u G H P κ _ hsize
  have hμ : 0 < d.multiplierScale := hd.multiplierScale_pos
  have hE : 0 ≤ d.energy G H := by
    unfold FracCertData.energy weightedEnergy
    exact add_nonneg (integral_nonneg fun y => sq_nonneg _)
      (integral_nonneg fun y => mul_nonneg (hd.weightMin_pos.le.trans (hd.weight_lower y))
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hκ0 : 0 ≤ ∑ i, κ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS0 : 0 ≤ d.size G H κ := Real.sqrt_nonneg _
  have hR : 0 ≤ d.heldRadius := hS0.trans hsize
  have hsq : d.size G H κ ^ 2 = d.energy G H + d.multiplierScale ^ 2 * ∑ i, κ i ^ 2 :=
    Real.sq_sqrt (add_nonneg hE (mul_nonneg (sq_nonneg _) hκ0))
  have hK : d.multiplierScale ^ 2 * ∑ i, κ i ^ 2 ≤ d.heldRadius ^ 2 := by
    nlinarith [pow_le_pow_left₀ hS0 hsize 2]
  have hK' : ∑ i, κ i ^ 2 ≤ (d.heldRadius / d.multiplierScale) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have hKs : Real.sqrt (∑ i, κ i ^ 2) ≤ d.heldRadius / d.multiplierScale := by
    calc Real.sqrt (∑ i, κ i ^ 2) ≤ Real.sqrt ((d.heldRadius / d.multiplierScale) ^ 2) :=
          Real.sqrt_le_sqrt hK'
      _ = d.heldRadius / d.multiplierScale := Real.sqrt_sq (div_nonneg hR hμ.le)
  have hT := sum_sq_transpose_mulVec_le d.frame d.frameDefect hd.frame_near κ
  have hB : Real.sqrt (∑ j ∈ d.activeSetᶜ, (d.frameᵀ *ᵥ κ) j ^ 2) ≤
      Real.sqrt (1 + d.frameDefect) * d.heldRadius / d.multiplierScale := by
    calc Real.sqrt (∑ j ∈ d.activeSetᶜ, (d.frameᵀ *ᵥ κ) j ^ 2)
        ≤ Real.sqrt (∑ j, (d.frameᵀ *ᵥ κ) j ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => sq_nonneg _)
      _ ≤ Real.sqrt ((1 + d.frameDefect) * ∑ i, κ i ^ 2) := Real.sqrt_le_sqrt hT
      _ = Real.sqrt (1 + d.frameDefect) * Real.sqrt (∑ i, κ i ^ 2) := Real.sqrt_mul' _ hκ0
      _ ≤ Real.sqrt (1 + d.frameDefect) * (d.heldRadius / d.multiplierScale) :=
          mul_le_mul_of_nonneg_left hKs (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + d.frameDefect) * d.heldRadius / d.multiplierScale := by ring
  have hincl := hd.stiff_inclusion p hp
  have heq : d.frameᵀ *ᵥ d.heldMultiplier p κ = d.frameᵀ *ᵥ d.multiplier p + d.frameᵀ *ᵥ κ := by
    rw [← mulVec_add]
    rfl
  have hA0 : 0 ≤ Real.sqrt (∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.multiplier p) j - d.slope j * p j) ^ 2) +
      Real.sqrt (∑ j ∈ d.activeSetᶜ, (d.frameᵀ *ᵥ κ) j ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.heldMultiplier p κ) j - d.slope j * p j) ^ 2
      = ∑ j ∈ d.activeSetᶜ, (((d.frameᵀ *ᵥ d.multiplier p) j - d.slope j * p j) + (d.frameᵀ *ᵥ κ) j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [heq, Pi.add_apply]
        ring
    _ ≤ (Real.sqrt (∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.multiplier p) j - d.slope j * p j) ^ 2) +
          Real.sqrt (∑ j ∈ d.activeSetᶜ, (d.frameᵀ *ᵥ κ) j ^ 2)) ^ 2 := sum_add_sq_le_sq_add_sqrt _ _ _
    _ ≤ d.ellipsoidRadius ^ 2 := pow_le_pow_left₀ hA0 (by linarith) 2

end SteadyCert

end Breakdown
