/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolDefs

/-!
# Radial functions on `ℝ³`: the Laplacian and the radial harmonic functions

## Motivation

The potential of a radial mollifier is identified with the Newtonian kernel outside the
support by an argument about radial harmonic functions (question `unforced`). This module
proves the facts about radial functions that the argument uses, for the uniqueness step of
the chain `space`.

## The idea

For a function `φ` of one variable, the Laplacian of `x ↦ φ(|x|²)` on `ℝ³` is
`6 φ'(|x|²) + 4 |x|² φ''(|x|²)`. If this vanishes for `s = |x|² > a`, the function has the
form `φ(s) = A + B/√s` there. A function of this form that is bounded by `C/s` for large `s`
has `A = 0` and `B = 0`.

## Main results

* **general lemma** `Breakdown.FundSol.Internal.scalarSumSecondPartials_congr_nhds`: the Laplacian
  at a point depends only on the function near the point.
* **general lemma** `Breakdown.FundSol.Internal.scalarSumSecondPartials_comp_norm_sq`: the formula
  for the Laplacian of `φ(|x|²)`, when `φ` is differentiable near `|x|²` and `φ'` is
  differentiable at `|x|²`.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.Uniqueness.FundSolDefs`.
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue` uses all four lemmas, and
`NavierStokes.Unforced.FracCert.DecayPressureVanish` and
`NavierStokes.Unforced.CertTorus.HarmonicMeanValue` reuse one each.

The module uses the shared lemmas `PDE.Analysis.eq_add_div_sqrt_of_radial_ode` of
`PDE.Analysis.Calculus.Deriv`, and `PDE.Analysis.eq_zero_of_add_div_sqrt_le` of
`PDE.Analysis.Calculus.Deriv` and `PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FundSol.Internal

/-- The Laplacian at a point depends only on the function near the point. -/
theorem scalarSumSecondPartials_congr_nhds {θ₁ θ₂ : Space → ℝ} {x : Space} (h : θ₁ =ᶠ[𝓝 x] θ₂) :
    scalarSumSecondPartials θ₁ x = scalarSumSecondPartials θ₂ x := by
  simp only [scalarSumSecondPartials, secondPartial, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- If `φ` is differentiable at `‖y‖²` for all `y` near `x` and `φ'` is differentiable at `‖x‖²`,
then `Δ (φ (‖y‖²))(x) = 6 φ'(‖x‖²) + 4 ‖x‖² φ''(‖x‖²)`. -/
theorem scalarSumSecondPartials_comp_norm_sq {φ : ℝ → ℝ} {x : Space}
    (h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ (‖y‖ ^ 2))
    (h2 : DifferentiableAt ℝ (deriv φ) (‖x‖ ^ 2)) :
    scalarSumSecondPartials (fun y => φ (‖y‖ ^ 2)) x =
      6 * deriv φ (‖x‖ ^ 2) + 4 * ‖x‖ ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) := by
  have hq : ∀ y : Space, HasFDerivAt (fun y : Space => ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ y) y :=
    fun y => (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hD : (fderiv ℝ fun y : Space => φ (‖y‖ ^ 2)) =ᶠ[𝓝 x]
      fun y => (2 * deriv φ (‖y‖ ^ 2)) • innerSL ℝ y := by
    filter_upwards [h1] with y hy
    have h3 : HasFDerivAt (fun y : Space => φ (‖y‖ ^ 2)) (deriv φ (‖y‖ ^ 2) • (2 : ℕ) • innerSL ℝ y) y :=
      hy.hasDerivAt.comp_hasFDerivAt y (hq y)
    rw [h3.fderiv]
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hc := (h2.hasDerivAt.comp_hasFDerivAt x (hq x)).const_mul 2
  have hE := hc.smul (innerSL ℝ (E := Space)).hasFDerivAt
  have key : ∀ v : Space, iteratedFDeriv ℝ 2 (fun y => φ (‖y‖ ^ 2)) x ![v, v] =
      2 * deriv φ (‖x‖ ^ 2) * inner ℝ v v + 4 * deriv (deriv φ) (‖x‖ ^ 2) * inner ℝ x v ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply, hD.fderiv_eq]
    have hE' : HasFDerivAt (fun y => (2 * deriv φ (‖y‖ ^ 2)) • innerSL ℝ y) _ x := hE
    rw [hE'.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Function.comp_apply]
    push_cast
    have hin : ∀ a b : Space, innerSL ℝ a b = inner ℝ a b := fun a b => rfl
    simp only [hin]
    ring
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp
  simp only [scalarSumSecondPartials, secondPartial, key, Fin.sum_univ_three, unitVector,
    EuclideanSpace.inner_single_right]
  simp only [map_one, one_mul, mul_one, PiLp.single_apply, ite_true]
  rw [hn]
  simp
  ring

end Breakdown.FundSol.Internal
