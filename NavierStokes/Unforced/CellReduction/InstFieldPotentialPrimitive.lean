/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.InstFieldPotentialParts
public import PDE.Analysis.Calculus.ContDiff

/-!
# The primitive in one variable of a C¹ function of two variables is C¹

For every `C¹` function `g : ℝ × ℝ → ℂ`, the primitive `(t, x) ↦ ∫_{-1}^{x} g(t, u) du` in the
second variable is `C¹` in both variables.
`Breakdown.CellReduction.Instantiation.primitiveSmooth_holds` proves this in full generality: it
writes the primitive as `∫_{-1}^{0} g(t, u) du + x ∫₀¹ g(t, x s) ds`, two integrals over fixed
intervals with `C¹` integrands. `NavierStokes.Unforced.CellReduction.InstFieldPotentialStream`
applies it to the swirl amplitude of a stream key.

## Motivation

The curl potential of the keys with azimuthal label zero uses the primitive in the height
ratio of the swirl amplitude, which is a function of the chart coordinate and of the height
ratio. This module proves that such a primitive is `C¹` in both variables. It serves the cell
chain, in the step from a cell system to an extended certificate (question `unforced`).

## The idea

`∫_{-1}^{x} g(t, u) du = ∫_{-1}^{0} g(t, u) du + x ∫₀¹ g(t, x s) ds`. Both integrals on the
right are over fixed intervals, and their integrands are `C¹` in the parameters. An integral
over a fixed interval of a `C¹` integrand is `C¹` in the parameter: the derivative is the
integral of the derivative, by differentiation under the integral sign with a bound of the
derivative on a compact set.

## Main results

* **general lemma** `Breakdown.CellReduction.Instantiation.primitiveSmooth_holds`:
  `PrimitiveSmoothHolds`. For every `C¹` function `g : ℝ × ℝ → ℂ`, the function
  `(t, x) ↦ ∫_{-1}^{x} g(t, u) du` is `C¹`.

## Relations

`Breakdown.CellReduction.Instantiation.PrimitiveSmoothHolds` is defined in
`NavierStokes.Unforced.CellReduction.InstFieldPotentialParts`.
`NavierStokes.Unforced.CellReduction.InstFieldPotentialStream` uses the result.

The module uses the shared lemmas `PDE.Analysis.contDiff_one_parametric_intervalIntegral` of
`PDE.Analysis.Calculus.ContDiff`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Interval

open MeasureTheory Set Metric

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

/-- For every `C¹` function `g : ℝ × ℝ → ℂ`, the function `(t, x) ↦ ∫_{-1}^{x} g(t, u) du` is `C¹`.
This is the proposition `PrimitiveSmoothHolds`. -/
theorem primitiveSmooth_holds : PrimitiveSmoothHolds := by
  intro g hg
  have hcont := hg.continuous
  have hsplit : (fun z : ℝ × ℝ => ∫ u in (-1 : ℝ)..z.2, g (z.1, u)) =
      fun z => (∫ u in (-1 : ℝ)..0, g (z.1, u)) + z.2 • (∫ s in (0 : ℝ)..1, g (z.1, z.2 * s)) := by
    funext z
    have hint : ∀ c d : ℝ, IntervalIntegrable (fun u => g (z.1, u)) volume c d := fun c d =>
      (hcont.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable c d
    have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun u => g (z.1, u)) z.2
    simp only [mul_zero, mul_one] at hsub
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 z.2), hsub]
  rw [hsplit]
  have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => g (q.1.1, q.2)) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => g (q.1.1, q.1.2 * q.2)) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  exact (contDiff_one_parametric_intervalIntegral _ h1 (-1) 0).add
    (contDiff_snd.smul (contDiff_one_parametric_intervalIntegral _ h2 0 1))

end Instantiation

end CellReduction

end Breakdown
