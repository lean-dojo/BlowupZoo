/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Calculus

/-!
# The first radial derivative of an expansion in odd cosines

## Motivation

Inside the ball the matrix of (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is the
frame matrix of `∇Ū` plus `Q` at the radial variable `t = (11 π / 32) tan β`. The second
derivative in `β` of the composite has the term `∂t Q · t''`, so the estimate of Section 7.4
needs a bound of the first radial derivative of `Q`. Which expansion is it?

## The idea

The radial functions of the November `Q` are `cos((2m+1) t)`. Their derivatives are
`-(2m+1) sin((2m+1) t)`: the family of odd sines with the same index, and the coefficient
times minus the frequency. So `∂t` of every entry is an entry of an expansion of the same size
(`radialFirst`), and bounds for expansions apply to it.

## Main results

* `Expansion.radialFirst` (a construction, for every expansion): the radial family
  `sin((2m+1) t)`, the same angular families, the coefficients times `-(2m+1)` when the radial
  family is `cosOdd`.
* `Expansion.hasDerivAt_normalizedEntry_radial` (all expansions whose radial families are
  `cosOdd`, all entries, all `t`, `θ`): the radial derivative of an entry is the entry of
  `radialFirst`.
* `Expansion.deriv_normalizedMatrix_radial` (the same expansions): the derivative in `t` of
  every entry of `normalizedMatrix` is the entry of the matrix of `radialFirst`.

## Relations

`Expansion.radialSecond` and `deriv_deriv_normalizedEntry_radial` (`Compensation/Calculus.lean`)
are the second derivative, for every family. `TrigFamily.hasDerivAt_mode` gives the derivative
of a radial function. `PDE.Analysis.Approximation.TrigMatrix.matrixCellBound` carries the first
derivative of a matrix of trigonometric sums as `deriv`; `deriv_normalizedMatrix_radial`
identifies it for `Expansion.trigMatrix`. The users are in `Compensation/RadialBounds.lean`:
`Expansion.frobenius_radialFirst_le` bounds the Frobenius norm of
`radialFirst.normalizedMatrix`, and `Expansion.matrixCellBound_comp_tan` takes such a bound as
its `F₁`.

## What stays open

For the even families the derivative moves the index of the mode by one, so the first
derivative is an expansion with one more radial mode; it is not stated. No certificate
evaluates `radialFirst`. The bound for the November `Q`, `November.Bands.q_radialFirst_le`
(`ExactCert/Compensation/Derivatives.lean`), comes from the bound of `∂tt Q`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.Analysis PDE.Analysis.Approximation Finset Set

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- The expansion of `∂t` of the entries when every radial family is `cos((2m+1) t)`: the
radial family `sin((2m+1) t)`, the same angular families, and the coefficient of the radial
mode `m` multiplied by minus its frequency. -/
def radialFirst : Expansion M L where
  radial _ := .sinOdd
  angular := Q.angular
  coefficient s m l := -((Q.radial s).frequency m) * Q.coefficient s m l

/-- **The radial derivative of an entry** of an expansion in odd cosines is the entry of
`radialFirst`. -/
theorem hasDerivAt_normalizedEntry_radial (hQ : ∀ s, Q.radial s = .cosOdd) (s : Fin 6)
    (t θ : ℝ) :
    HasDerivAt (fun z ↦ Q.normalizedEntry s z θ) (Q.radialFirst.normalizedEntry s t θ) t := by
  have h1 : HasDerivAt (fun z ↦ Q.normalizedEntry s z θ)
      (∑ m : Fin M, ∑ l : Fin L,
        Q.coefficient s m l * (Q.radial s).dmode m t * (Q.angular s).mode l θ) t :=
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (((Q.radial s).hasDerivAt_mode m t).const_mul _).mul_const _
  refine h1.congr_deriv (sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_)
  simp only [radialFirst, hQ s, TrigFamily.dmode, TrigFamily.mode, TrigFamily.frequency,
    TrigFamily.isSin, TrigFamily.offset, Bool.cond_false]
  push_cast
  ring

/-- **The radial derivative of the matrix** of an expansion in odd cosines: the derivative in
`t` of the entry `(i, j)` of `normalizedMatrix` is the entry of the matrix of `radialFirst`. -/
theorem deriv_normalizedMatrix_radial (hQ : ∀ s, Q.radial s = .cosOdd) (i j : Fin 3)
    (t θ : ℝ) :
    deriv (fun z ↦ Q.normalizedMatrix z θ i j) t = Q.radialFirst.normalizedMatrix t θ i j := by
  fin_cases i <;> fin_cases j <;> exact (Q.hasDerivAt_normalizedEntry_radial hQ _ t θ).deriv

end Expansion

end NavierStokes.Nonuniqueness.Exact
