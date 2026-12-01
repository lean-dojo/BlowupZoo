/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The derivative at a centre of symmetry

## Motivation

A trigonometric basis is chosen so that its functions satisfy a Neumann condition at an end of
the interval. Where does the condition come from, without computing a derivative?

## The idea

If `f (a - x) = f x` for all `x`, then `f` is symmetric about `a / 2`. The derivative of
`x ↦ f (a - x)` at `a / 2` is minus the derivative of `f` there, and the two functions are
equal, so the derivative is its own negative. This needs no differentiability: when `f` is not
differentiable at `a / 2`, `deriv` is zero by convention.

## Main results

* `deriv_eq_zero_of_forall_sub_eq` (all functions of a real variable with values in a real
  normed space): `f (a - x) = f x` for all `x` implies `deriv f (a / 2) = 0`.
* `deriv_zero_eq_zero_of_forall_neg_eq` (all such functions): an even function has derivative
  zero at the origin.

## Relations

Both are consequences of Mathlib's `deriv_comp_const_sub`.
`PDE.Analysis.deriv_const_sub_of_reflection` (`Analysis/Calculus/ReflectionDeriv.lean`) is the
reflection law `deriv h (a - x) = -c • deriv h x` for `h (a - t) = c • h t`. The first statement
here is its case `c = 1` at the centre `x = a / 2`; it is proved directly, and the two modules
are to become one when they move to PDEAtlas.
`NavierStokes.Nonuniqueness.Exact.TrigFamily.deriv_mode_zero_of_signZero` and
`deriv_mode_pi_div_two_of_signEnd` use them for the Neumann conditions of the bases of Section
6.1 of arXiv:2509.25116v3.

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The derivative vanishes at a centre of symmetry**: if `f (a - x) = f x` for all `x`, then
`deriv f (a / 2) = 0`. -/
theorem deriv_eq_zero_of_forall_sub_eq {f : ℝ → E} {a : ℝ} (h : ∀ x, f (a - x) = f x) :
    deriv f (a / 2) = 0 := by
  have hcomp := deriv_comp_const_sub f a (a / 2)
  rw [funext h, show a - a / 2 = a / 2 by ring] at hcomp
  have h2 : (2 : ℝ) • deriv f (a / 2) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hcomp]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An even function has derivative zero at the origin. -/
theorem deriv_zero_eq_zero_of_forall_neg_eq {f : ℝ → E} (h : ∀ x, f (-x) = f x) :
    deriv f 0 = 0 := by
  have h0 := deriv_eq_zero_of_forall_sub_eq (f := f) (a := 0) fun x ↦ by rw [zero_sub, h]
  rwa [zero_div] at h0

end PDE.Analysis
