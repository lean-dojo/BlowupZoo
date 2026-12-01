/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Field.Basic

/-!
# The derivative of a function with a reflection law

## Motivation

A component of an axisymmetric field of one parity sector is even or odd under `θ ↦ π - θ`. Which
parity does its derivative in `θ` have?

## The idea

If `h (a - t) = c • h t` for every `t`, differentiate both sides: the chain rule gives
`-h' (a - x) = c • h' (x)`. Mathlib's derivative is total, and the chain rule for `t ↦ a - t` and
the rule for a constant factor hold for it without any differentiability, so the statement needs
no hypothesis on `h`.

## Main results

* `deriv_const_sub_of_reflection` (all functions `h` of a variable in a normed field with values
  in a normed space and `h (a - t) = c • h t`, all points): `deriv h (a - x) = -c • deriv h x`.
* `apply_half_eq_zero_of_reflection_neg` (all functions of a real variable with values in a real
  normed space and `h (a - t) = -h t`): the function vanishes at the centre `a / 2` of the
  reflection.

## Relations

Uses Mathlib's `deriv_comp_const_sub` and `deriv_fun_const_smul_field`.
`PDE.Analysis.deriv_eq_zero_of_forall_sub_eq` (`Analysis/Calculus/Deriv/Reflection.lean`) is the
case `c = 1` of the first statement at the centre `x = a / 2`: there
`deriv h (a / 2) = -deriv h (a / 2)`.
`PDE.CoordinateSystems.Spherical` (`MeridianParity`) uses the second statement for the Dirichlet
conditions on the axis and on the equator.
`NavierStokes.Nonuniqueness.Exact.Construction.WeakForms` uses the first with `a = π` for the
reflection signs of the printed operators of Appendix D of arXiv:2509.25116v3.

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

/-- **The derivative under a reflection.** If `h (a - t) = c • h t` for every `t`, then
`deriv h (a - x) = -c • deriv h x` at every `x`. No differentiability is assumed: both sides are
total derivatives, and the chain rule for `t ↦ a - t` holds for them. An even function has an odd
derivative and an odd function an even one. For real functions `c • h t` is `c * h t`. -/
theorem deriv_const_sub_of_reflection {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {h : 𝕜 → E} {a c : 𝕜}
    (hh : ∀ t, h (a - t) = c • h t) (x : 𝕜) : deriv h (a - x) = -c • deriv h x := by
  have h2 := deriv_comp_const_sub h a x
  rw [funext hh, deriv_fun_const_smul_field] at h2
  rw [neg_smul, h2, neg_neg]

/-- **A function that is odd under a reflection vanishes at the centre.** If `h (a - t) = -h t`
for every `t`, then `h (a / 2) = 0`: the centre is fixed by `t ↦ a - t`, so the value there is
its own negative. -/
theorem apply_half_eq_zero_of_reflection_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} {a : ℝ} (hh : ∀ t, h (a - t) = -h t) : h (a / 2) = 0 := by
  have h1 := hh (a / 2)
  rw [sub_half] at h1
  have h2 : (2 : ℝ) • h (a / 2) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end PDE.Analysis
