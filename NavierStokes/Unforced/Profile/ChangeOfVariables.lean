/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Profile.StatementsFlow
public import PDE.Analysis.Order.MinMax
public import PDE.Analysis.Calculus.Deriv

/-!
# The substitution `r = 1 - e^{-(σ - s₀)}` in an integral

## Motivation

A profile lives in the self-similar time `s`, and the Navier–Stokes equations in the physical
time `t = 1 - e^{-(s - s₀)}`. To turn the Duhamel formula of a mild solution into the orbit
identity of the self-similar flow, the integral over physical time must be rewritten as an
integral over self-similar time. The module proves this substitution. It serves step 1 of the
chain, from a profile to an orbit (question `unforced`). The chains space, torus, weak, cell
and fractional reach the module.

## The idea

The map `σ ↦ 1 - e^{-(σ - s₀)}` is injective on `(s₀, s]`, has the derivative `e^{-(σ - s₀)}`
and maps `(s₀, s]` onto `(0, 1 - e^{-(s - s₀)}]`. The change of variables formula for the
Lebesgue integral, with the absolute value of the derivative as the Jacobian, gives both the
integrability and the equality of the integrals.

## Main results

* **general lemma** `Breakdown.expChangeOfVariables_holds`: let `g` be a function into a Banach
  space that is interval integrable on `[0, 1 - e^{-(s - s₀)}]`, with `s₀ < s`. Then
  `σ ↦ e^{-(σ - s₀)} g(1 - e^{-(σ - s₀)})` is interval integrable on `[s₀, s]` and its integral is
  `∫₀^{1 - e^{-(s - s₀)}} g(r) dr` (`ExpChangeOfVariables`).

The other two declarations are private.

## Relations

The statement `Breakdown.ExpChangeOfVariables` is defined in
`NavierStokes.Unforced.Profile.StatementsFlow`. `NavierStokes.Unforced.Profile.Orbit` passes
the theorem to `Breakdown.flowOfMild_holds`, and `NavierStokes.Unforced.Frac.PFlow` uses it for
the fractional analogue.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- For `s₀ < s`, the integral of `e^{-(σ - s₀)} g(1 - e^{-(σ - s₀)})` over `σ` in `[s₀, s]` equals
`∫₀^{1 - e^{-(s - s₀)}} g(r) dr`. Here `g` maps `ℝ` into a real Banach space and is interval
integrable on `[0, 1 - e^{-(s - s₀)}]`, and then the first integrand is interval integrable on
`[s₀, s]`. This is the proposition `ExpChangeOfVariables`, proved with no hypothesis. -/
theorem expChangeOfVariables_holds : ExpChangeOfVariables := by
  intro E _ _ _ g s₀ s hs hg
  have hT : 0 ≤ 1 - exp (-(s - s₀)) := by
    have : exp (-(s - s₀)) ≤ exp 0 := exp_le_exp.mpr (by linarith)
    rw [exp_zero] at this
    linarith
  have hder : ∀ x ∈ Ioc s₀ s, HasDerivWithinAt (fun x : ℝ => 1 - exp (-(x - s₀)))
      (exp (-(x - s₀))) (Ioc s₀ s) x := fun x _ => (hasDerivAt_one_sub_exp_neg_sub s₀ x).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => 1 - exp (-(x - s₀))) (Ioc s₀ s) := by
    intro x _ y _ hxy
    have h : exp (-(x - s₀)) = exp (-(y - s₀)) := by
      simp only at hxy
      linarith
    have := Real.exp_injective h
    linarith
  have habs : ∀ x : ℝ, |exp (-(x - s₀))| = exp (-(x - s₀)) := fun x => abs_of_pos (exp_pos _)
  have himg := image_one_sub_exp_neg_Ioc s₀ s
  have key := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hder hinj g
  have key2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hder hinj g
  simp only [habs] at key key2
  rw [himg] at key key2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hg
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact key.mp hg
  · rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hT, key2]

end Breakdown
