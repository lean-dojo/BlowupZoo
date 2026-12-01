/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.SixthPowerStatements
public import PDE.Analysis.MeasureTheory.Integral

/-!
# A compactly supported function is bounded by half the integral of its derivative on a line

The Sobolev inequality `‖w‖_{L⁶} ≤ C ‖∇w‖_{L²}` on `ℝ³` is proved from a bound of a function by the
integral of one partial derivative along a line. `Breakdown.lineGradientBound` proves that bound in
full generality: for `u : ℝ³ → ℝ` of class `C¹` with compact support, every direction `i` and every
`y`, `|u(y)| ≤ ½ ∫ |∂_i u(y + t e_i)| dt`, with the integral over `t ∈ ℝ`.
`NavierStokes.Unforced.CertCell.SixthPower` uses it.

## Motivation

The cell layer uses the Sobolev inequality `‖w‖_{L⁶} ≤ C ‖∇w‖_{L²}` on `ℝ³`. Its proof starts
from a bound of a function by the integral of one partial derivative along a line. The
module proves this bound, the proposition `LineGradientBound`. It serves the sixth power
bound of the cell layer (question `unforced`).

## The idea

For `u` of class `C¹` with compact support and a coordinate direction `e_i`, the function
`t ↦ u(y + t e_i)` vanishes for large `|t|`. So `u(y)` is the integral of its derivative
over `(-∞, 0]` and minus the integral over `[0, ∞)`. Adding the two estimates gives
`2 |u(y)| ≤ ∫ |∂_i u(y + t e_i)| dt`.

## Main results

* **general lemma** `Breakdown.lineGradientBound`: the proposition `LineGradientBound`. For every
  `u : ℝ³ → ℝ` of class `C¹` with compact support, every `i` and every `y`,
  `|u(y)| ≤ ½ ∫_ℝ |∂_i u(y + t e_i)| dt`.

The 2 other declarations are private: the bound in one variable, and `e_i ≠ 0`.

## Relations

`Breakdown.LineGradientBound` is defined in
`NavierStokes.Unforced.CertCell.SixthPowerStatements`, with the other steps of the Sobolev
inequality. The theorem is used in `NavierStokes.Unforced.CertCell.SixthPower`.

## What stays open

Nothing: the lemma is a general fact of analysis and is proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown

private lemma unitVector_ne_zero (i : Fin 3) : unitVector i ≠ 0 := by
  intro h
  have h' := congrArg (fun v : Space => v i) h
  simp [unitVector] at h'

/-- The proposition `LineGradientBound`. For every `u : ℝ³ → ℝ` of class `C¹` with compact support,
every `i` and every `y`, `|u(y)| ≤ ½ ∫_ℝ |∂_i u(y + t e_i)| dt`. -/
theorem lineGradientBound : LineGradientBound := by
  intro u hu hc i y
  have he0 : unitVector i ≠ 0 := unitVector_ne_zero i
  set e := unitVector i with he
  let φ : ℝ → Space := fun t => y + t • e
  have hφ : ContDiff ℝ 1 φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hemb : IsClosedEmbedding φ :=
    (Homeomorph.addLeft y).isClosedEmbedding.comp (isClosedEmbedding_smul_left he0)
  have hg : ContDiff ℝ 1 (u ∘ φ) := hu.comp hφ
  have hgc : HasCompactSupport (u ∘ φ) := hc.comp_isClosedEmbedding hemb
  have hder : ∀ t, deriv (u ∘ φ) t = fderiv ℝ u (y + t • e) e := by
    intro t
    have h0 : HasDerivAt φ ((1 : ℝ) • e) t :=
      ((hasDerivAt_id t).smul_const e).const_add y
    have h1 : HasDerivAt φ e t := by
      rw [one_smul] at h0
      exact h0
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1).deriv
  have key := two_abs_le_integral_abs_deriv hg hgc 0
  simp only [hder, Function.comp_apply, φ, zero_smul, add_zero] at key
  linarith

end Breakdown
