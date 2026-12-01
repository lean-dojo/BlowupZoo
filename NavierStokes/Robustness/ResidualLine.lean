/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.BaseForce
import NavierStokes.Robustness.Truncation
import Questions.NavierStokes

/-!
# The residual on a line of flows, and multiples of the difference from the base flow

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`) asks what a change
of the flow does. The flow of Theorem 1.1 is built from the base flow `(u_B, p_B)` of Section 5
of the paper by adding corrections: the waves of Section 7 and the mean corrections of
Section 8. This module asks: what force do the velocities `u_B + s (u - u_B)` need, in which the
difference from the base velocity is multiplied by one real number `s`? The answer also bears on
question `force` (Hou's second question): at viscosity one, for all `s ≠ 1` but at most one,
the force is unbounded near the singular point, whatever the pressure.

## The idea

The answer rests on an identity. At a point where the velocities `a` and `b` are differentiable
in time and twice continuously differentiable in space, and the pressures `p`, `π` and `q` are
differentiable in space, the Navier–Stokes residual on the line `s ↦ a + s b` through two
velocity fields is a quadratic polynomial in `s`, up to the gradient of a pressure,

`R (a + s b, q) = (1 - s) R (a, p) + s R (a + b, p + π) + (s² - s) (b · ∇) b + ∇ (q - p - s π)`.

So two parameters `s₁ ≠ s₂`, both different from `1`, determine the residual of the velocity `a`
with a pressure `p + Π` that is explicit in the pressures used at `s₁` and `s₂`. If the residual
of `a` is unbounded near a point for every pressure, and the residual of `(a + b, p + π)` is
bounded there, then for at most one `s ≠ 1` some pressure gives the velocity `a + s b` a residual
that is bounded near the point.

The base velocity of the construction has a residual that is unbounded near the singular point
`(1, 0)` for every pressure whose space slices are differentiable
(`NavierStokes.BaseForce.residual_unbounded_of_pressure`). Hence, for every flow `(u, p)` that is
regular for `0 < t < 1` and whose residual is bounded near the singular point, in particular for
every flow with the properties of Theorem 1.1 at viscosity one: among the velocities
`u_B + s (u - u_B)` with `s ≠ 1`, all but at most one need a force that is unbounded near the
singular point, whatever the pressure.

## Main results

The names are in the namespace `NavierStokesR3.ResidualLine`. All statements hold for every
viscosity `ν` and all fields with the stated regularity, except
`NavierStokesR3.ResidualLine.unboundedForEveryPressure_strip` and those about
`selectedBaseVelocity`, which are at viscosity one.

* **definition** `NavierStokesR3.ResidualLine.RegularAt`: `RegularAt u t x` says that the time
  slice of the velocity `u` is differentiable at `t` and its space slice is `C²` at `x`.
* **definition** `NavierStokesR3.ResidualLine.linearized`: `linearized ν a b π` is the linearized
  operator `∂ₜ b - ν Δ b + (a · ∇) b + (b · ∇) a + ∇ π`.
* **definition** `NavierStokesR3.ResidualLine.baseCombination`,
  `NavierStokesR3.ResidualLine.lineConstant`: the combination
  `(s₂ - s₁)⁻¹ (s₂ (1 - s₁)⁻¹ (g₁ - s₁ f) - s₁ (1 - s₂)⁻¹ (g₂ - s₂ f))` of three vectors, and a
  constant that bounds its norm by `lineConstant s₁ s₂ (‖g₁‖ + ‖g₂‖ + ‖f‖)`.
* **definition** `NavierStokesR3.ResidualLine.pressureCombination`: the same combination of the
  pressures `q₁ - p - s₁ π` and `q₂ - p - s₂ π`.
* **definition** `NavierStokesR3.ResidualLine.BoundedNear`: `BoundedNear ν Ω z₀ u p` says that the
  residual of `(u, p)` at viscosity `ν` is bounded on the points of `Ω` in some neighbourhood of
  `z₀`.
* **definition** `NavierStokesR3.ResidualLine.UnboundedForEveryPressure`: for every pressure that
  is differentiable in space, the residual of `u` with that pressure exceeds every bound at
  points of `Ω` near `z₀`.
* **definition** `NavierStokesR3.ResidualLine.strip`: the points of space-time with `0 < t < 1`;
  `NavierStokesR3.ResidualLine.selectedBaseVelocity`,
  `NavierStokesR3.ResidualLine.selectedBasePressure`: the base flow of the profile
  `SelectedPrimary` of the construction of Theorem 1.1, with budget `B`.
* **general lemma** `NavierStokesR3.ResidualLine.residual_add`:
  `R (a + b, p + π) = R (a, p) + linearized ν a b π + (b · ∇) b`, at a point where `a` and `b`
  are `RegularAt` and the space slices of `p` and `π` are differentiable.
  `NavierStokesR3.ResidualLine.linearized_smul`: the linearized operator is homogeneous.
* **general lemma** `NavierStokesR3.ResidualLine.residual_add_pressure`:
  `R (u, p + ϖ) = R (u, p) + ∇ ϖ`.
* **general lemma** `NavierStokesR3.ResidualLine.residual_line`: the displayed identity, for every
  pressure `q` at the parameter `s`. `NavierStokesR3.ResidualLine.residual_line_quad`: for
  `q = p + s π + (s² - s) P` the last two terms are `(s² - s) ((b · ∇) b + ∇ P)`.
* **general lemma** `NavierStokesR3.ResidualLine.base_eq_of_two`: for `s₁ ≠ s₂`, both different from
  `1`, and all pressures `q₁`, `q₂`,
  `baseCombination s₁ s₂ (R (a + s₁ b, q₁)) (R (a + s₂ b, q₂)) (R (a + b, p + π))` is the
  residual of `a` with the pressure `p + pressureCombination p π q₁ q₂ s₁ s₂`.
  `NavierStokesR3.ResidualLine.norm_base_le`: so that residual is at most `lineConstant s₁ s₂`
  times the sum of the three norms.
* **all** `NavierStokesR3.ResidualLine.boundedNear_base_of_two`: if the residuals of
  `(a + b, p + π)`, `(a + s₁ b, q₁)` and `(a + s₂ b, q₂)` are bounded near `z₀` on `Ω`, so is
  that of `(a, p + pressureCombination …)`.
* **all** `NavierStokesR3.ResidualLine.UnboundedForEveryPressure.not_boundedNear`: if the
  residual of `u` is unbounded near `z₀` for every pressure, no pressure with differentiable
  space slices gives a bounded residual.
* **all** `NavierStokesR3.ResidualLine.not_both_bounded`,
  `NavierStokesR3.ResidualLine.at_most_one`: if `UnboundedForEveryPressure ν Ω z₀ a` and the
  residual of `(a + b, p + π)` is bounded near `z₀`, then for `s₁ ≠ s₂` different from `1` and
  all pressures `q₁`, `q₂` the residuals of `(a + s₁ b, q₁)` and `(a + s₂ b, q₂)` are not both
  bounded near `z₀`; the set of `s ≠ 1` for which some pressure gives a bounded residual has at
  most one element (and `0` is not in it, by `UnboundedForEveryPressure.not_boundedNear`). No
  pressure is fixed at the parameters `s ≠ 1` or for `a`; the flow at `s = 1` enters with the one
  pressure `p + π`.
* **all** `NavierStokesR3.ResidualLine.boundedNear_of_three`: for the pressures
  `p + s π + (s² - s) P` with one `P`, a residual that is bounded near `z₀` for three distinct
  values of `s` is bounded near `z₀` for every `s`
  (`NavierStokesR3.ResidualLine.quadratic_interpolation`,
  `NavierStokesR3.ResidualLine.norm_quadratic_le`).
* **all** `NavierStokesR3.ResidualLine.unboundedForEveryPressure_strip`: a statement of the form
  "for every pressure and every neighbourhood `U` of `(1, 0)` the viscosity-one residual of `a`
  exceeds every bound at a point of `U` with `t < 1`" gives
  `UnboundedForEveryPressure 1 strip (1, 0) a`.
* **construction** `NavierStokesR3.ResidualLine.selected_unboundedForEveryPressure`: the base
  velocity of the construction has this property, for every budget `B`, by
  `NavierStokes.BaseForce.residual_unbounded_of_pressure`.
* **family** `NavierStokesR3.ResidualLine.selected_not_both_bounded`,
  `NavierStokesR3.ResidualLine.selected_at_most_one`: let `(u, p)` be regular on `strip` with a
  residual that is bounded near `(1, 0)` on `strip`, at viscosity one. For `s₁ ≠ s₂` different
  from `1` and all pressures `q₁`, `q₂` with differentiable space slices on `strip`, the
  velocities `u_B + s₁ (u - u_B)` with `q₁` and `u_B + s₂ (u - u_B)` with `q₂` do not both have a
  residual that is bounded near `(1, 0)` on `strip`; the set of `s ≠ 1` for which some pressure
  gives `u_B + s (u - u_B)` a bounded residual has at most one element. Every flow with the
  properties of Theorem 1.1 at viscosity one satisfies the hypotheses
  (`NavierStokesR3.ResidualLine.candidate_regular`,
  `NavierStokesR3.ResidualLine.candidate_boundedNear`).

## Relations

* `NavierStokesR3.ResidualLine.residual_line` follows from
  `NavierStokesR3.ResidualLine.residual_add`, `NavierStokesR3.ResidualLine.residual_add_pressure`
  and `NavierStokesR3.ResidualLine.linearized_smul`, and
  `NavierStokesR3.ResidualLine.residual_line_quad` is a corollary of it.
  `NavierStokesR3.ResidualLine.residual_add` is the increment identity of Section 3.3 of the
  paper without the hypothesis that the increment is divergence free.
* `NavierStokesR3.ResidualLine.base_eq_of_two` applies `residual_line` at the two parameters;
  `NavierStokesR3.ResidualLine.not_both_bounded` follows from it through
  `NavierStokesR3.ResidualLine.boundedNear_base_of_two`, and
  `NavierStokesR3.ResidualLine.at_most_one` is a corollary of `not_both_bounded`.
* `NavierStokesR3.ResidualLine.selected_not_both_bounded` and
  `NavierStokesR3.ResidualLine.selected_at_most_one` are the corollaries of `not_both_bounded`
  and `at_most_one` for the base flow of the construction. They use
  `NavierStokes.BaseForce.residual_unbounded_of_pressure`
  (`NavierStokes.Robustness.BaseForce`).
* `NavierStokes.Robustness.OriginStrain` uses `residual_add`, `candidate_regular` and
  `candidate_boundedNear` (`NavierStokesR3.norm_spatialDerivative_apply_le`,
  `NavierStokesR3.breakdown_order_zero`), and its `NavierStokesR3.selectedBase` is
  `selectedBaseVelocity` at the budget of the selected construction.
  `NavierStokesR3.AxisCurl.curlZ_residual_cut` uses `residual_add_pressure`,
  `NavierStokes.Experiments.Dependence.residual_diff` uses `residual_add`, and
  `NavierStokes.Experiments.BandCut.not_candidate_at_viscosity` uses `candidate_regular`.

## What stays open

* One value of `s` other than `1` is not excluded. At `s = -1` the term `(b · ∇) b` is unchanged
  and the residual is `f - 2 L` up to a pressure gradient, with `f` the residual of `(u, p)` and
  `L = linearized 1 u_B (u - u_B) (p - p_B)` (a computation by hand from `residual_add` and
  `residual_line`, not a theorem of this file). So `s = -1` is excluded exactly when `L` is
  unbounded near `(1, 0)` for every pressure. This is not proved.
* In the statements `(u, p)` is any flow that is regular for `0 < t < 1` with a viscosity-one
  residual bounded near `(1, 0)`, and `B` is any budget. The difference `u - u_B` is the sum of
  the corrections only for the flow that the construction builds, with
  `B = SelectedCandidateConstruction.selectedBudget`, and no statement of this file uses that
  link (`NavierStokesR3.CoreIsBase` in `NavierStokes.Robustness.OriginStrain` is the property
  that for `t` close to `1` and `‖x‖ < c √(1 - t)` the velocity is the base velocity, rescaled to
  the viscosity; the flows of `NavierStokesR3.breakdown_coreIsBase` have it). The statements are
  about one common constant factor for the whole difference.
  Nothing is said about a factor for the waves alone, for the mean corrections alone or for one
  stage of the construction.
* The pressures at the parameters `s ≠ 1` are arbitrary, but their space slices must be
  differentiable at every point with `0 < t < 1`, not only near the singular point.
* Nothing is said about a fixed force: every statement is about the force that a given field
  needs. Nothing is said about a factor `s` that depends on time.
* The statements about the base velocity are at viscosity one, the normalization of
  `NavierStokes.BaseForce`.
* The identity `residual_line` is elementary.

## Implementation notes

`spatialLaplacian_add` and `residual_add` are the pointwise forms, at every viscosity, of two
lemmas of `NavierStokes.ResidualStability` (`spatialLaplacian_add_on` and
`residual_add_sub_on`), which ask for fields that are smooth on an open set and are at viscosity
one. The first-order pieces are `ResidualCalculus.temporalDerivative_add`,
`spatialDerivative_add`, `advection_add` and `pressureGradient_add`; constant factors are the
case of a constant function of time of the lemmas of `TimeCut`. No private declaration is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.3: the exact increment identity
  `R (u_B + w, p_B + π) = R (u_B, p_B) + L (w, π) + ∇ · (w ⊗ w)` for a divergence-free increment
  (`residual_add` writes the last term as `(w · ∇) w` and does not need `∇ · w = 0`);
  Proposition 5.5: the base flow and its residual (5.41).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialLaplacian pressureGradient coordinateVector)

namespace ResidualLine

/-! ## Regularity at a point -/

/-- The regularity of a velocity field at a space-time point `(t, x)` that the identities of
this file use: the time slice `s ↦ u (s, x)` is differentiable at `t` and the space slice
`y ↦ u (t, y)` is `C²` at `x`. -/
structure RegularAt (u : VelocityField) (t : ℝ) (x : Space) : Prop where
  /-- The time slice through the point is differentiable at `t`. -/
  time : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t
  /-- The space slice through the point is `C²` at `x`. -/
  space : ContDiffAt ℝ 2 (fun y : Space ↦ u (t, y)) x

namespace RegularAt

variable {u w : VelocityField} {t : ℝ} {x : Space}

/-- The space slice of a regular field is differentiable at the point. -/
theorem differentiableAt (h : RegularAt u t x) :
    DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) x :=
  h.space.differentiableAt (by norm_num)

/-- The difference of two regular fields is regular. -/
theorem sub (hu : RegularAt u t x) (hw : RegularAt w t x) : RegularAt (u - w) t x :=
  ⟨hu.time.sub hw.time, hu.space.sub hw.space⟩

/-- A constant multiple of a regular field is regular. -/
theorem const_smul (c : ℝ) (hu : RegularAt u t x) : RegularAt (c • u) t x :=
  ⟨hu.time.const_smul c, hu.space.const_smul c⟩

/-- A velocity field that is `C²` at a space-time point is regular there. -/
theorem of_contDiffAt (h : ContDiffAt ℝ 2 u (t, x)) : RegularAt u t x :=
  ⟨(h.differentiableAt (by norm_num)).comp t (hasFDerivAt_prodMk_left t x).differentiableAt,
    h.comp x (contDiff_prodMk_right t).contDiffAt⟩

end RegularAt

/-! ## The operators of the equation on sums and multiples -/

section Operators

variable {u w : VelocityField} {p q : PressureField} {t : ℝ} {x : Space}

/-- The Laplacian is additive at a point where both space slices are `C²`. -/
theorem spatialLaplacian_add (hu : ContDiffAt ℝ 2 (fun y : Space ↦ u (t, y)) x)
    (hw : ContDiffAt ℝ 2 (fun y : Space ↦ w (t, y)) x) :
    spatialLaplacian (u + w) t x = spatialLaplacian u t x + spatialLaplacian w t x := by
  unfold spatialLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y : Space ↦ spatialDerivative (u + w) t y (coordinateVector i)) =ᶠ[𝓝 x]
      fun y ↦ spatialDerivative u t y (coordinateVector i) +
        spatialDerivative w t y (coordinateVector i) := by
    filter_upwards [hu.eventually (by norm_num), hw.eventually (by norm_num)] with y hyu hyw
    exact congrArg (fun L : Space →L[ℝ] Space ↦ L (coordinateVector i))
      (NavierStokes.ResidualCalculus.spatialDerivative_add u w t y
        (hyu.differentiableAt (by norm_num)) (hyw.differentiableAt (by norm_num)))
  have hdu : DifferentiableAt ℝ
      (fun y : Space ↦ spatialDerivative u t y (coordinateVector i)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (coordinateVector i))
  have hdw : DifferentiableAt ℝ
      (fun y : Space ↦ spatialDerivative w t y (coordinateVector i)) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (coordinateVector i))
  rw [heq.fderiv_eq, fderiv_fun_add hdu hdw]
  rfl

/-- The pressure gradient commutes with constant factors. -/
theorem pressureGradient_smul (c : ℝ) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (c • p) t x = c • pressureGradient p t x :=
  TimeCut.pressureGradient_cut (fun _ ↦ c) p t x

/-- The pressure gradient of a difference, at a point where both space slices are
differentiable. -/
theorem pressureGradient_sub (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hq : DifferentiableAt ℝ (fun y : Space ↦ q (t, y)) x) :
    pressureGradient (p - q) t x = pressureGradient p t x - pressureGradient q t x := by
  have hq' : DifferentiableAt ℝ (fun y : Space ↦ ((-1 : ℝ) • q) (t, y)) x :=
    hq.const_smul (-1 : ℝ)
  have h : pressureGradient (p + (-1 : ℝ) • q) t x =
      pressureGradient p t x + pressureGradient ((-1 : ℝ) • q) t x :=
    NavierStokes.ResidualCalculus.pressureGradient_add p ((-1 : ℝ) • q) t x hp hq'
  rw [sub_eq_add_neg p q, ← neg_one_smul ℝ q, h, pressureGradient_smul, neg_one_smul,
    ← sub_eq_add_neg]

end Operators

/-! ## The residual of a sum -/

section Identities

variable {a b : VelocityField} {p π q P : PressureField} {t : ℝ} {x : Space}

/-- The linearized Navier–Stokes operator at the velocity `a`, applied to a velocity `b` and a
pressure `π`: `∂ₜ b - ν Δ b + (b · ∇) a + (a · ∇) b + ∇ π`. -/
def linearized (ν : ℝ) (a b : VelocityField) (π : PressureField) (t : ℝ) (x : Space) : Space :=
  temporalDerivative b t x - ν • spatialLaplacian b t x + spatialDerivative a t x (b (t, x)) +
    spatialDerivative b t x (a (t, x)) + pressureGradient π t x

/-- **The residual of a sum.** At a point where `a` and `b` are `RegularAt` and the space slices
of `p` and `π` are differentiable, the residual of `(a + b, p + π)` is the residual of `(a, p)`
plus the linearized operator at `a` applied to `(b, π)` plus the advection term `(b · ∇) b`.
For every viscosity and all fields; this is the increment identity of Section 3.3 of the paper,
without the hypothesis that `b` is divergence free.

Why it matters: every statement of this module about the force of a changed flow starts from
this identity; `NavierStokesR3.norm_spatialDerivative_apply_le` uses it too.
Proof idea: the time derivative, the Laplacian and the pressure gradient are additive at the
point, and the advection term of a sum has two cross terms, which go into the linearized
operator. -/
theorem residual_add (ν : ℝ) (ha : RegularAt a t x) (hb : RegularAt b t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x) :
    navierStokesResidual ν (a + b) (p + π) t x =
      navierStokesResidual ν a p t x + linearized ν a b π t x + advection b t x := by
  have h1 : temporalDerivative (a + b) t x =
      temporalDerivative a t x + temporalDerivative b t x :=
    NavierStokes.ResidualCalculus.temporalDerivative_add a b t x ha.time hb.time
  have h2 : advection (a + b) t x = advection a t x + spatialDerivative a t x (b (t, x)) +
      spatialDerivative b t x (a (t, x)) + advection b t x :=
    NavierStokes.ResidualCalculus.advection_add a b t x ha.differentiableAt hb.differentiableAt
  have h3 : spatialLaplacian (a + b) t x = spatialLaplacian a t x + spatialLaplacian b t x :=
    spatialLaplacian_add ha.space hb.space
  have h4 : pressureGradient (p + π) t x = pressureGradient p t x + pressureGradient π t x :=
    NavierStokes.ResidualCalculus.pressureGradient_add p π t x hp hπ
  unfold navierStokesResidual linearized
  rw [h1, h2, h3, h4]
  module

/-- The linearized operator is homogeneous in the pair `(b, π)`. No regularity is needed.

Why it matters: on the line `s ↦ a + s b` the linear part of the residual is `s` times the
linearized operator, so only the advection term `(b · ∇) b` is quadratic in `s`.
Proof idea: each of the five terms of the operator commutes with a constant factor. -/
theorem linearized_smul (ν s : ℝ) (a b : VelocityField) (π : PressureField) (t : ℝ)
    (x : Space) : linearized ν a (s • b) (s • π) t x = s • linearized ν a b π t x := by
  have h1 : temporalDerivative (s • b) t x = s • temporalDerivative b t x :=
    congrArg (fun L : ℝ →L[ℝ] Space ↦ L 1)
      (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun r : ℝ ↦ b (r, x)) s) t)
  have h2 : spatialLaplacian (s • b) t x = s • spatialLaplacian b t x :=
    TimeCut.spatialLaplacian_cut (fun _ ↦ s) b t x
  have h3 : spatialDerivative (s • b) t x = s • spatialDerivative b t x :=
    TimeCut.spatialDerivative_cut (fun _ ↦ s) b t x
  have h4 : spatialDerivative a t x ((s • b) (t, x)) = s • spatialDerivative a t x (b (t, x)) :=
    map_smul (spatialDerivative a t x) s (b (t, x))
  have h5 : (s • spatialDerivative b t x) (a (t, x)) = s • spatialDerivative b t x (a (t, x)) :=
    rfl
  unfold linearized
  rw [h1, h2, h3, h4, h5, pressureGradient_smul]
  module

/-- **A change of the pressure.** At a point where the space slices of `p` and `ϖ` are
differentiable, the residual of `(u, p + ϖ)` is the residual of `(u, p)` plus the gradient of
`ϖ`. For every viscosity and every velocity.

Why it matters: it lets the statements of this module leave the pressure free: a change of the
pressure changes the residual by a gradient only.
Proof idea: the pressure gradient is additive at the point, and the other terms of the residual
do not contain the pressure. -/
theorem residual_add_pressure (ν : ℝ) (u : VelocityField) {ϖ : PressureField}
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hϖ : DifferentiableAt ℝ (fun y : Space ↦ ϖ (t, y)) x) :
    navierStokesResidual ν u (p + ϖ) t x =
      navierStokesResidual ν u p t x + pressureGradient ϖ t x := by
  have h : pressureGradient (p + ϖ) t x = pressureGradient p t x + pressureGradient ϖ t x :=
    NavierStokes.ResidualCalculus.pressureGradient_add p ϖ t x hp hϖ
  unfold navierStokesResidual
  rw [h]
  module

/-- **The residual on a line of flows.** Let `a`, `b` be velocities that are `RegularAt` the
point and `p`, `π`, `q` pressures whose space slices are differentiable there. For every real
`s` the residual of the velocity `a + s b` with the pressure `q` is
`(1 - s) R (a, p) + s R (a + b, p + π) + (s² - s) (b · ∇) b + ∇ (q - p - s π)`:
a quadratic polynomial in `s` up to the gradient of a pressure. For every viscosity.

Why it matters: the residuals at two parameters other than `1`, with the residual at `1`,
determine the residual of `a` up to a pressure gradient (`base_eq_of_two`). This is what limits
the multiples of a difference of two flows that a bounded force allows.
Proof idea: apply `residual_add` to `a + s b` and to `a + b`, use that the linearized operator is
homogeneous (`linearized_smul`) and that `(s b · ∇) (s b) = s² (b · ∇) b`, and move the pressure
to `q` with `residual_add_pressure`. -/
@[answers perturbation : lemma]
theorem residual_line (ν s : ℝ) (ha : RegularAt a t x) (hb : RegularAt b t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hq : DifferentiableAt ℝ (fun y : Space ↦ q (t, y)) x) :
    navierStokesResidual ν (a + s • b) q t x =
      (1 - s) • navierStokesResidual ν a p t x +
          s • navierStokesResidual ν (a + b) (p + π) t x +
        (s ^ 2 - s) • advection b t x + pressureGradient (q - p - s • π) t x := by
  have hsπ : DifferentiableAt ℝ (fun y : Space ↦ (s • π) (t, y)) x := hπ.const_smul s
  have hpsπ : DifferentiableAt ℝ (fun y : Space ↦ (p + s • π) (t, y)) x := hp.add hsπ
  have hϖ : DifferentiableAt ℝ (fun y : Space ↦ (q - p - s • π) (t, y)) x :=
    (hq.sub hp).sub hsπ
  have hsum : p + s • π + (q - p - s • π) = q := by abel
  have h0 := residual_add_pressure ν (a + s • b) hpsπ hϖ
  rw [hsum] at h0
  have h1 := residual_add ν ha (hb.const_smul s) hp hsπ
  have h2 := residual_add ν ha hb hp hπ
  have h3 : advection (s • b) t x = s ^ 2 • advection b t x :=
    TimeCut.advection_cut (fun _ ↦ s) b t x
  rw [h0, h1, h2, linearized_smul, h3]
  module

/-- **The residual on a line, for the quadratic family of pressures.** For the pressure
`p + s π + (s² - s) P` at the parameter `s` the residual of `a + s b` is
`(1 - s) R (a, p) + s R (a + b, p + π) + (s² - s) ((b · ∇) b + ∇ P)`.

Why it matters: for this family of pressures the residual is exactly a quadratic curve in `s`,
so three of its values control all of them (`boundedNear_of_three`).
Proof idea: `residual_line` with `q = p + s π + (s² - s) P`; the last gradient is
`(s² - s) ∇ P`. -/
theorem residual_line_quad (ν s : ℝ) (ha : RegularAt a t x) (hb : RegularAt b t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hP : DifferentiableAt ℝ (fun y : Space ↦ P (t, y)) x) :
    navierStokesResidual ν (a + s • b) (p + s • π + (s ^ 2 - s) • P) t x =
      (1 - s) • navierStokesResidual ν a p t x +
          s • navierStokesResidual ν (a + b) (p + π) t x +
        (s ^ 2 - s) • (advection b t x + pressureGradient P t x) := by
  have hq : DifferentiableAt ℝ (fun y : Space ↦ (p + s • π + (s ^ 2 - s) • P) (t, y)) x :=
    (hp.add (hπ.const_smul s)).add (hP.const_smul (s ^ 2 - s))
  have hd : p + s • π + (s ^ 2 - s) • P - p - s • π = (s ^ 2 - s) • P := by abel
  rw [residual_line ν s ha hb hp hπ hq, hd, pressureGradient_smul]
  module

end Identities

/-! ## Two parameters determine the residual at the base -/

section Combination

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The combination `(s₂ - s₁)⁻¹ (s₂ (1 - s₁)⁻¹ (g₁ - s₁ f) - s₁ (1 - s₂)⁻¹ (g₂ - s₂ f))` of
three vectors. If `s₁ ≠ s₂` are both different from `1` and `g₁`, `g₂`, `f` are the values at
`s₁`, `s₂`, `1` of a curve `s ↦ (1 - s) R + s f + (s² - s) N`, it is `R`, the value at `0`
(`baseCombination_eq` with `e₁ = e₂ = 0`). -/
def baseCombination (s₁ s₂ : ℝ) (g₁ g₂ f : V) : V :=
  (s₂ - s₁)⁻¹ • (s₂ • (1 - s₁)⁻¹ • (g₁ - s₁ • f) - s₁ • (1 - s₂)⁻¹ • (g₂ - s₂ • f))

/-- For `s₁ ≠ s₂`, both different from `1`: the combination of the values at `s₁`, `s₂` and `1`
of the curve `s ↦ (1 - s) R + s f + (s² - s) N`, perturbed by `e₁` at `s₁` and by `e₂` at `s₂`,
is `R` plus the same combination of `e₁`, `e₂` and `0`. In every real vector space. -/
theorem baseCombination_eq {s₁ s₂ : ℝ} (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1)
    (R f N e₁ e₂ : V) :
    baseCombination s₁ s₂ ((1 - s₁) • R + s₁ • f + (s₁ ^ 2 - s₁) • N + e₁)
        ((1 - s₂) • R + s₂ • f + (s₂ ^ 2 - s₂) • N + e₂) f =
      R + (s₂ - s₁)⁻¹ • (s₂ • (1 - s₁)⁻¹ • e₁ - s₁ • (1 - s₂)⁻¹ • e₂) := by
  have hd1 : (1 : ℝ) - s₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd2 : (1 : ℝ) - s₂ ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have hd : s₂ - s₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have e1 : (1 - s₁) • R + s₁ • f + (s₁ ^ 2 - s₁) • N + e₁ - s₁ • f =
      (1 - s₁) • (R - s₁ • N) + e₁ := by module
  have e2 : (1 - s₂) • R + s₂ • f + (s₂ ^ 2 - s₂) • N + e₂ - s₂ • f =
      (1 - s₂) • (R - s₂ • N) + e₂ := by module
  have e3 : s₂ • (R - s₁ • N + (1 - s₁)⁻¹ • e₁) - s₁ • (R - s₂ • N + (1 - s₂)⁻¹ • e₂) =
      (s₂ - s₁) • R + (s₂ • (1 - s₁)⁻¹ • e₁ - s₁ • (1 - s₂)⁻¹ • e₂) := by module
  have i1 : (1 - s₁)⁻¹ • ((1 - s₁) • (R - s₁ • N) + e₁) = R - s₁ • N + (1 - s₁)⁻¹ • e₁ := by
    rw [smul_add, inv_smul_smul₀ hd1]
  have i2 : (1 - s₂)⁻¹ • ((1 - s₂) • (R - s₂ • N) + e₂) = R - s₂ • N + (1 - s₂)⁻¹ • e₂ := by
    rw [smul_add, inv_smul_smul₀ hd2]
  have i3 : (s₂ - s₁)⁻¹ • ((s₂ - s₁) • R + (s₂ • (1 - s₁)⁻¹ • e₁ - s₁ • (1 - s₂)⁻¹ • e₂)) =
      R + (s₂ - s₁)⁻¹ • (s₂ • (1 - s₁)⁻¹ • e₁ - s₁ • (1 - s₂)⁻¹ • e₂) := by
    rw [smul_add, inv_smul_smul₀ hd]
  rw [baseCombination, e1, e2, i1, i2, e3, i3]

/-- **Interpolation of a quadratic curve.** For the curve
`c s = (1 - s) R + s f + (s² - s) N` in a real vector space and all real `s₀`, `s₁`, `s₂`, `s`,
the vector `(s₀ - s₁) (s₀ - s₂) (s₁ - s₂) c s` is the sum of
`(s - s₁) (s - s₂) (s₁ - s₂) c s₀`, `-(s - s₀) (s - s₂) (s₀ - s₂) c s₁` and
`(s - s₀) (s - s₁) (s₀ - s₁) c s₂`: Lagrange interpolation without division.

Why it matters: it is the identity behind `norm_quadratic_le` and `boundedNear_of_three`.
Proof idea: both sides are linear in `R`, `f` and `N`, and the scalar coefficients of each of
the three vectors agree as polynomials in `s₀`, `s₁`, `s₂`, `s`. -/
theorem quadratic_interpolation (R f N : V) (s₀ s₁ s₂ s : ℝ) :
    ((s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)) • ((1 - s) • R + s • f + (s ^ 2 - s) • N) =
      ((s - s₁) * (s - s₂) * (s₁ - s₂)) • ((1 - s₀) • R + s₀ • f + (s₀ ^ 2 - s₀) • N) -
        ((s - s₀) * (s - s₂) * (s₀ - s₂)) • ((1 - s₁) • R + s₁ • f + (s₁ ^ 2 - s₁) • N) +
        ((s - s₀) * (s - s₁) * (s₀ - s₁)) • ((1 - s₂) • R + s₂ • f + (s₂ ^ 2 - s₂) • N) := by
  module

end Combination

/-- The constant of `norm_baseCombination_le`:
`|s₂ - s₁|⁻¹ (|s₂| |1 - s₁|⁻¹ (1 + |s₁|) + |s₁| |1 - s₂|⁻¹ (1 + |s₂|))`. -/
def lineConstant (s₁ s₂ : ℝ) : ℝ :=
  |s₂ - s₁|⁻¹ * (|s₂| * |1 - s₁|⁻¹ * (1 + |s₁|) + |s₁| * |1 - s₂|⁻¹ * (1 + |s₂|))

/-- The constant `lineConstant` is nonnegative. -/
theorem lineConstant_nonneg (s₁ s₂ : ℝ) : 0 ≤ lineConstant s₁ s₂ := by
  unfold lineConstant
  positivity

/-- The norm of `baseCombination s₁ s₂ g₁ g₂ f` is at most
`lineConstant s₁ s₂ (‖g₁‖ + ‖g₂‖ + ‖f‖)`. In every real normed space. -/
theorem norm_baseCombination_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s₁ s₂ : ℝ) (g₁ g₂ f : V) :
    ‖baseCombination s₁ s₂ g₁ g₂ f‖ ≤ lineConstant s₁ s₂ * (‖g₁‖ + ‖g₂‖ + ‖f‖) := by
  have hu₁ : ‖g₁ - s₁ • f‖ ≤ (1 + |s₁|) * (‖g₁‖ + ‖g₂‖ + ‖f‖) := by
    have h := norm_sub_le g₁ (s₁ • f)
    rw [norm_smul, Real.norm_eq_abs] at h
    nlinarith [norm_nonneg g₁, norm_nonneg g₂, norm_nonneg f, abs_nonneg s₁,
      mul_nonneg (abs_nonneg s₁) (norm_nonneg g₁), mul_nonneg (abs_nonneg s₁) (norm_nonneg g₂)]
  have hu₂ : ‖g₂ - s₂ • f‖ ≤ (1 + |s₂|) * (‖g₁‖ + ‖g₂‖ + ‖f‖) := by
    have h := norm_sub_le g₂ (s₂ • f)
    rw [norm_smul, Real.norm_eq_abs] at h
    nlinarith [norm_nonneg g₁, norm_nonneg g₂, norm_nonneg f, abs_nonneg s₂,
      mul_nonneg (abs_nonneg s₂) (norm_nonneg g₁), mul_nonneg (abs_nonneg s₂) (norm_nonneg g₂)]
  calc ‖baseCombination s₁ s₂ g₁ g₂ f‖
      ≤ |s₂ - s₁|⁻¹ * (|s₂| * (|1 - s₁|⁻¹ * ‖g₁ - s₁ • f‖) +
          |s₁| * (|1 - s₂|⁻¹ * ‖g₂ - s₂ • f‖)) := by
        rw [baseCombination, norm_smul, Real.norm_eq_abs, abs_inv]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) (by positivity)
        simp only [norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |s₂ - s₁|⁻¹ * (|s₂| * (|1 - s₁|⁻¹ * ((1 + |s₁|) * (‖g₁‖ + ‖g₂‖ + ‖f‖))) +
          |s₁| * (|1 - s₂|⁻¹ * ((1 + |s₂|) * (‖g₁‖ + ‖g₂‖ + ‖f‖)))) := by gcongr
    _ = lineConstant s₁ s₂ * (‖g₁‖ + ‖g₂‖ + ‖f‖) := by
        rw [lineConstant]
        ring

/-- **A quadratic curve is controlled by three of its values.** If the curve
`c s = (1 - s) R + s f + (s² - s) N` in a real normed space has norm at most `M₀`, `M₁`, `M₂` at
three distinct parameters `s₀`, `s₁`, `s₂`, then at every `s` its norm is at most the sum of
`|(s - s₁) (s - s₂) (s₁ - s₂)| M₀`, `|(s - s₀) (s - s₂) (s₀ - s₂)| M₁` and
`|(s - s₀) (s - s₁) (s₀ - s₁)| M₂`, divided by `|(s₀ - s₁) (s₀ - s₂) (s₁ - s₂)|`.

Why it matters: it gives the bound of `boundedNear_of_three` at each point.
Proof idea: `quadratic_interpolation` and the triangle inequality. -/
theorem norm_quadratic_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (R f N : V)
    {s₀ s₁ s₂ : ℝ} (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) (s : ℝ) {M₀ M₁ M₂ : ℝ}
    (h₀ : ‖(1 - s₀) • R + s₀ • f + (s₀ ^ 2 - s₀) • N‖ ≤ M₀)
    (h₁ : ‖(1 - s₁) • R + s₁ • f + (s₁ ^ 2 - s₁) • N‖ ≤ M₁)
    (h₂ : ‖(1 - s₂) • R + s₂ • f + (s₂ ^ 2 - s₂) • N‖ ≤ M₂) :
    ‖(1 - s) • R + s • f + (s ^ 2 - s) • N‖ ≤
      (|(s - s₁) * (s - s₂) * (s₁ - s₂)| * M₀ + |(s - s₀) * (s - s₂) * (s₀ - s₂)| * M₁ +
        |(s - s₀) * (s - s₁) * (s₀ - s₁)| * M₂) / |(s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)| := by
  have hD : 0 < |(s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)| :=
    abs_pos.2 (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h01) (sub_ne_zero.2 h02))
      (sub_ne_zero.2 h12))
  have hs (c : ℝ) {v : V} {M : ℝ} (hv : ‖v‖ ≤ M) : ‖c • v‖ ≤ |c| * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg c)
  have key : |(s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)| * ‖(1 - s) • R + s • f + (s ^ 2 - s) • N‖ =
      ‖((s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)) • ((1 - s) • R + s • f + (s ^ 2 - s) • N)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [le_div_iff₀' hD, key, quadratic_interpolation R f N s₀ s₁ s₂ s]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hs _ h₀) (hs _ h₁))) (hs _ h₂))

section Base

variable {a b : VelocityField} {p π q₁ q₂ : PressureField} {t : ℝ} {x : Space} {s₁ s₂ : ℝ}

/-- The pressure correction of `base_eq_of_two`: the combination
`(s₂ - s₁)⁻¹ (s₂ (1 - s₁)⁻¹ (q₁ - p - s₁ π) - s₁ (1 - s₂)⁻¹ (q₂ - p - s₂ π))` of the pressures
`q₁`, `q₂` used at the parameters `s₁`, `s₂`. It is not the base pressure `p_B`. -/
def pressureCombination (p π q₁ q₂ : PressureField) (s₁ s₂ : ℝ) : PressureField :=
  (s₂ - s₁)⁻¹ • (s₂ • (1 - s₁)⁻¹ • (q₁ - p - s₁ • π) - s₁ • (1 - s₂)⁻¹ • (q₂ - p - s₂ • π))

/-- The space slice of `pressureCombination` is differentiable where those of the four
pressures are. -/
theorem differentiableAt_pressureCombination (s₁ s₂ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hq₁ : DifferentiableAt ℝ (fun y : Space ↦ q₁ (t, y)) x)
    (hq₂ : DifferentiableAt ℝ (fun y : Space ↦ q₂ (t, y)) x) :
    DifferentiableAt ℝ (fun y : Space ↦ pressureCombination p π q₁ q₂ s₁ s₂ (t, y)) x :=
  (((((hq₁.sub hp).sub (hπ.const_smul s₁)).const_smul (1 - s₁)⁻¹).const_smul s₂).sub
    ((((hq₂.sub hp).sub (hπ.const_smul s₂)).const_smul (1 - s₂)⁻¹).const_smul s₁)).const_smul
    (s₂ - s₁)⁻¹

/-- The gradient of `pressureCombination` is the same combination of the gradients of
`q₁ - p - s₁ π` and `q₂ - p - s₂ π`. -/
theorem pressureGradient_pressureCombination (s₁ s₂ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hq₁ : DifferentiableAt ℝ (fun y : Space ↦ q₁ (t, y)) x)
    (hq₂ : DifferentiableAt ℝ (fun y : Space ↦ q₂ (t, y)) x) :
    pressureGradient (pressureCombination p π q₁ q₂ s₁ s₂) t x =
      (s₂ - s₁)⁻¹ • (s₂ • (1 - s₁)⁻¹ • pressureGradient (q₁ - p - s₁ • π) t x -
        s₁ • (1 - s₂)⁻¹ • pressureGradient (q₂ - p - s₂ • π) t x) := by
  have h₁ : DifferentiableAt ℝ
      (fun y : Space ↦ (s₂ • (1 - s₁)⁻¹ • (q₁ - p - s₁ • π)) (t, y)) x :=
    (((hq₁.sub hp).sub (hπ.const_smul s₁)).const_smul (1 - s₁)⁻¹).const_smul s₂
  have h₂ : DifferentiableAt ℝ
      (fun y : Space ↦ (s₁ • (1 - s₂)⁻¹ • (q₂ - p - s₂ • π)) (t, y)) x :=
    (((hq₂.sub hp).sub (hπ.const_smul s₂)).const_smul (1 - s₂)⁻¹).const_smul s₁
  rw [pressureCombination, pressureGradient_smul, pressureGradient_sub h₁ h₂, pressureGradient_smul,
    pressureGradient_smul, pressureGradient_smul, pressureGradient_smul]

/-- **Two parameters determine the residual of the base velocity.** Let `a`, `b` be `RegularAt`
the point and let the space slices of `p`, `π`, `q₁`, `q₂` be differentiable there. For
`s₁ ≠ s₂`, both different from `1`, the combination `baseCombination s₁ s₂` of the residuals of
`(a + s₁ b, q₁)`, `(a + s₂ b, q₂)` and `(a + b, p + π)` is the residual of the velocity `a` with
the pressure `p + pressureCombination p π q₁ q₂ s₁ s₂`. The pressures `q₁`, `q₂` are arbitrary.

Why it matters: if the forces at two parameters and at `1` are bounded, so is a force of the
velocity `a`; this contradicts a velocity `a` that needs an unbounded force for every pressure.
Proof idea: `residual_line` at `s₁` and at `s₂` gives two values of a quadratic curve with value
`R (a, p)` at `0`, perturbed by pressure gradients; `baseCombination_eq` solves for the value at
`0`, and the gradients combine to the gradient of `pressureCombination`. -/
theorem base_eq_of_two (ν : ℝ) (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1)
    (ha : RegularAt a t x) (hb : RegularAt b t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hq₁ : DifferentiableAt ℝ (fun y : Space ↦ q₁ (t, y)) x)
    (hq₂ : DifferentiableAt ℝ (fun y : Space ↦ q₂ (t, y)) x) :
    baseCombination s₁ s₂ (navierStokesResidual ν (a + s₁ • b) q₁ t x)
        (navierStokesResidual ν (a + s₂ • b) q₂ t x)
        (navierStokesResidual ν (a + b) (p + π) t x) =
      navierStokesResidual ν a (p + pressureCombination p π q₁ q₂ s₁ s₂) t x := by
  rw [residual_line ν s₁ ha hb hp hπ hq₁, residual_line ν s₂ ha hb hp hπ hq₂,
    residual_add_pressure ν a hp (differentiableAt_pressureCombination s₁ s₂ hp hπ hq₁ hq₂),
    pressureGradient_pressureCombination s₁ s₂ hp hπ hq₁ hq₂]
  exact baseCombination_eq h12 h1 h2 _ _ _ _ _

/-- Under the hypotheses of `base_eq_of_two`, the residual of the velocity `a` with the pressure
`p + pressureCombination p π q₁ q₂ s₁ s₂` is at most `lineConstant s₁ s₂` times the sum of the
norms of the residuals of `(a + s₁ b, q₁)`, `(a + s₂ b, q₂)` and `(a + b, p + π)`.

Why it matters: it is the pointwise bound behind `boundedNear_base_of_two`, with a constant that
depends on `s₁` and `s₂` only.
Proof idea: `base_eq_of_two` and the bound `norm_baseCombination_le` for the combination. -/
theorem norm_base_le (ν : ℝ) (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1)
    (ha : RegularAt a t x) (hb : RegularAt b t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hπ : DifferentiableAt ℝ (fun y : Space ↦ π (t, y)) x)
    (hq₁ : DifferentiableAt ℝ (fun y : Space ↦ q₁ (t, y)) x)
    (hq₂ : DifferentiableAt ℝ (fun y : Space ↦ q₂ (t, y)) x) :
    ‖navierStokesResidual ν a (p + pressureCombination p π q₁ q₂ s₁ s₂) t x‖ ≤
      lineConstant s₁ s₂ * (‖navierStokesResidual ν (a + s₁ • b) q₁ t x‖ +
        ‖navierStokesResidual ν (a + s₂ • b) q₂ t x‖ +
        ‖navierStokesResidual ν (a + b) (p + π) t x‖) := by
  rw [← base_eq_of_two ν h12 h1 h2 ha hb hp hπ hq₁ hq₂]
  exact norm_baseCombination_le _ _ _ _ _

end Base

/-! ## Residuals that are bounded near a point -/

/-- The residual of `(u, p)` at viscosity `ν` is bounded near the space-time point `z₀` on the
set `Ω`: one bound holds at every point of `Ω` in some neighbourhood of `z₀`. -/
def BoundedNear (ν : ℝ) (Ω : Set SpaceTime) (z₀ : SpaceTime) (u : VelocityField)
    (p : PressureField) : Prop :=
  ∃ M : ℝ, ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, z ∈ Ω → ‖navierStokesResidual ν u p z.1 z.2‖ ≤ M

/-- Whatever the pressure, the residual of the velocity `u` is not bounded near `z₀` on `Ω`: for
every pressure `π₀`, every neighbourhood `U` of `z₀` at whose points in `Ω` the space slices of
`π₀` are differentiable, and every bound `M`, the residual of `(u, π₀)` exceeds `M` at a point
of `U` in `Ω`. -/
def UnboundedForEveryPressure (ν : ℝ) (Ω : Set SpaceTime) (z₀ : SpaceTime)
    (u : VelocityField) : Prop :=
  ∀ (π₀ : PressureField) (U : Set SpaceTime), U ∈ 𝓝 z₀ →
    (∀ z ∈ U, z ∈ Ω → DifferentiableAt ℝ (fun y : Space ↦ π₀ (z.1, y)) z.2) →
    ∀ M : ℝ, ∃ z ∈ U, z ∈ Ω ∧ M < ‖navierStokesResidual ν u π₀ z.1 z.2‖

section Bounded

variable {ν : ℝ} {Ω : Set SpaceTime} {z₀ : SpaceTime} {a b u : VelocityField}
  {p π q₁ q₂ P : PressureField} {s₁ s₂ : ℝ}

/-- If the residual of `u` is unbounded near `z₀` on `Ω` for every pressure, then no pressure
whose space slices are differentiable on `Ω` gives `u` a residual that is bounded near `z₀` on
`Ω`.

Why it matters: it is the form in which `not_both_bounded` uses the hypothesis on the base
velocity, and it excludes the parameter `s = 0` in `at_most_one`.
Proof idea: a bound on a neighbourhood contradicts the definition at that neighbourhood and
that bound. -/
theorem UnboundedForEveryPressure.not_boundedNear (h : UnboundedForEveryPressure ν Ω z₀ u)
    (hp : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) :
    ¬ BoundedNear ν Ω z₀ u p := by
  rintro ⟨M, U, hU, hM⟩
  obtain ⟨z, hz, hzΩ, hlt⟩ := h p U hU (fun z _ hzΩ ↦ hp z hzΩ) M
  exact lt_irrefl M (hlt.trans_le (hM z hz hzΩ))

/-- **Two bounded residuals on a line bound a residual of the base velocity.** Let `a`, `b` be
`RegularAt` every point of `Ω` and let the space slices of `p`, `π`, `q₁`, `q₂` be
differentiable there. If the residuals of `(a + b, p + π)`, `(a + s₁ b, q₁)` and
`(a + s₂ b, q₂)` are bounded near `z₀` on `Ω`, with `s₁ ≠ s₂` both different from `1`, then so
is the residual of `a` with the pressure `p + pressureCombination p π q₁ q₂ s₁ s₂`.

Why it matters: it is the step from the pointwise identity to a statement near a point; its
contrapositive is `not_both_bounded`.
Proof idea: `norm_base_le` at every point of `Ω` in the intersection of the three
neighbourhoods. -/
theorem boundedNear_base_of_two (ha : ∀ z ∈ Ω, RegularAt a z.1 z.2)
    (hb : ∀ z ∈ Ω, RegularAt b z.1 z.2)
    (hp : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hπ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ π (z.1, y)) z.2)
    (hq₁ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ q₁ (z.1, y)) z.2)
    (hq₂ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ q₂ (z.1, y)) z.2)
    (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1)
    (hf : BoundedNear ν Ω z₀ (a + b) (p + π))
    (h₁ : BoundedNear ν Ω z₀ (a + s₁ • b) q₁) (h₂ : BoundedNear ν Ω z₀ (a + s₂ • b) q₂) :
    BoundedNear ν Ω z₀ a (p + pressureCombination p π q₁ q₂ s₁ s₂) := by
  obtain ⟨F, U₀, hU₀, hF⟩ := hf
  obtain ⟨M₁, U₁, hU₁, hM₁⟩ := h₁
  obtain ⟨M₂, U₂, hU₂, hM₂⟩ := h₂
  refine ⟨lineConstant s₁ s₂ * (M₁ + M₂ + F), U₀ ∩ U₁ ∩ U₂,
    inter_mem (inter_mem hU₀ hU₁) hU₂, fun z hz hzΩ ↦ ?_⟩
  exact (norm_base_le ν h12 h1 h2 (ha z hzΩ) (hb z hzΩ) (hp z hzΩ) (hπ z hzΩ) (hq₁ z hzΩ)
    (hq₂ z hzΩ)).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hM₁ z hz.1.2 hzΩ)
      (hM₂ z hz.2 hzΩ)) (hF z hz.1.1 hzΩ)) (lineConstant_nonneg s₁ s₂))

/-- **Two parameters are not both possible, whatever the pressures.** Let `a`, `b` be
`RegularAt` every point of `Ω` and let the space slices of `p`, `π`, `q₁`, `q₂` be
differentiable there. If the residual of `a` is unbounded near `z₀` on `Ω` for every pressure
and the residual of `(a + b, p + π)` is bounded there, then for `s₁ ≠ s₂`, both different from
`1`, the residuals of `(a + s₁ b, q₁)` and `(a + s₂ b, q₂)` are not both bounded near `z₀` on
`Ω`. The pressures `q₁`, `q₂` are arbitrary; `p` and `π` enter through `p + π` only.

Why it matters: it is the general form of `selected_not_both_bounded`, for every velocity `a`
that needs an unbounded force and every flow `(a + b, p + π)` with a bounded force.
Proof idea: if both were bounded, `boundedNear_base_of_two` would give `a` a bounded residual
with the pressure `p + pressureCombination …`, against
`UnboundedForEveryPressure.not_boundedNear`. -/
theorem not_both_bounded (ha : ∀ z ∈ Ω, RegularAt a z.1 z.2)
    (hb : ∀ z ∈ Ω, RegularAt b z.1 z.2)
    (hp : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hπ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ π (z.1, y)) z.2)
    (hq₁ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ q₁ (z.1, y)) z.2)
    (hq₂ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ q₂ (z.1, y)) z.2)
    (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1)
    (hbase : UnboundedForEveryPressure ν Ω z₀ a) (hf : BoundedNear ν Ω z₀ (a + b) (p + π)) :
    ¬ (BoundedNear ν Ω z₀ (a + s₁ • b) q₁ ∧ BoundedNear ν Ω z₀ (a + s₂ • b) q₂) := by
  rintro ⟨h₁, h₂⟩
  exact hbase.not_boundedNear (p := p + pressureCombination p π q₁ q₂ s₁ s₂)
    (fun z hz ↦ (hp z hz).add
      (differentiableAt_pressureCombination s₁ s₂ (hp z hz) (hπ z hz) (hq₁ z hz) (hq₂ z hz)))
    (boundedNear_base_of_two ha hb hp hπ hq₁ hq₂ h12 h1 h2 hf h₁ h₂)

/-- **At most one parameter, whatever the pressure.** Under the hypotheses of
`not_both_bounded` on `a`, `b`, `p`, `π`: the set of parameters `s ≠ 1` for which some pressure
with differentiable space slices on `Ω` gives the velocity `a + s b` a residual that is bounded
near `z₀` on `Ω` has at most one element. The parameter `0` is not in the set: `a + 0 b = a`,
and the residual of `a` is unbounded for every pressure
(`UnboundedForEveryPressure.not_boundedNear`).

Why it matters: it is the general form of `selected_at_most_one`.
Proof idea: two different elements of the set would contradict `not_both_bounded`. -/
theorem at_most_one (ha : ∀ z ∈ Ω, RegularAt a z.1 z.2) (hb : ∀ z ∈ Ω, RegularAt b z.1 z.2)
    (hp : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hπ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ π (z.1, y)) z.2)
    (hbase : UnboundedForEveryPressure ν Ω z₀ a) (hf : BoundedNear ν Ω z₀ (a + b) (p + π)) :
    {s : ℝ | s ≠ 1 ∧ ∃ q : PressureField,
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ q (z.1, y)) z.2) ∧
        BoundedNear ν Ω z₀ (a + s • b) q}.Subsingleton := by
  rintro s₁ ⟨h1, q₁, hq₁, hb₁⟩ s₂ ⟨h2, q₂, hq₂, hb₂⟩
  by_contra h12
  exact not_both_bounded ha hb hp hπ hq₁ hq₂ h12 h1 h2 hbase hf ⟨hb₁, hb₂⟩

/-- **Three parameters bound the whole line (quadratic family of pressures).** Let `a`, `b` be
`RegularAt` every point of `Ω` and let the space slices of `p`, `π`, `P` be differentiable
there. If the residual of the flow `(a + s b, p + s π + (s² - s) P)` is bounded near `z₀` on `Ω`
for three distinct values of `s`, it is bounded near `z₀` on `Ω` for every `s`.

Why it matters: for the pressures tied to `s` in this way the residual is bounded near the point
either for every `s` or for at most two values of `s`.
Proof idea: `residual_line_quad` writes the residual as a quadratic curve in `s` at each point,
and `norm_quadratic_le` bounds the curve by its values at the three parameters. -/
theorem boundedNear_of_three (ha : ∀ z ∈ Ω, RegularAt a z.1 z.2)
    (hb : ∀ z ∈ Ω, RegularAt b z.1 z.2)
    (hp : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hπ : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ π (z.1, y)) z.2)
    (hP : ∀ z ∈ Ω, DifferentiableAt ℝ (fun y : Space ↦ P (z.1, y)) z.2)
    {s₀ : ℝ} (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (h₀ : BoundedNear ν Ω z₀ (a + s₀ • b) (p + s₀ • π + (s₀ ^ 2 - s₀) • P))
    (h₁ : BoundedNear ν Ω z₀ (a + s₁ • b) (p + s₁ • π + (s₁ ^ 2 - s₁) • P))
    (h₂ : BoundedNear ν Ω z₀ (a + s₂ • b) (p + s₂ • π + (s₂ ^ 2 - s₂) • P)) (s : ℝ) :
    BoundedNear ν Ω z₀ (a + s • b) (p + s • π + (s ^ 2 - s) • P) := by
  obtain ⟨M₀, U₀, hU₀, hM₀⟩ := h₀
  obtain ⟨M₁, U₁, hU₁, hM₁⟩ := h₁
  obtain ⟨M₂, U₂, hU₂, hM₂⟩ := h₂
  refine ⟨(|(s - s₁) * (s - s₂) * (s₁ - s₂)| * M₀ + |(s - s₀) * (s - s₂) * (s₀ - s₂)| * M₁ +
      |(s - s₀) * (s - s₁) * (s₀ - s₁)| * M₂) / |(s₀ - s₁) * (s₀ - s₂) * (s₁ - s₂)|,
    U₀ ∩ U₁ ∩ U₂, inter_mem (inter_mem hU₀ hU₁) hU₂, fun z hz hzΩ ↦ ?_⟩
  have hl (r : ℝ) := residual_line_quad ν r (ha z hzΩ) (hb z hzΩ) (hp z hzΩ) (hπ z hzΩ)
    (hP z hzΩ)
  have e₀ := hM₀ z hz.1.1 hzΩ
  have e₁ := hM₁ z hz.1.2 hzΩ
  have e₂ := hM₂ z hz.2 hzΩ
  rw [hl s₀] at e₀
  rw [hl s₁] at e₁
  rw [hl s₂] at e₂
  rw [hl s]
  exact norm_quadratic_le _ _ _ h01 h02 h12 s e₀ e₁ e₂

end Bounded

/-! ## The base flow of the construction -/

/-- The points of space-time with `0 < t < 1`. -/
def strip : Set SpaceTime := {z | 0 < z.1 ∧ z.1 < 1}

/-- A point is in `strip` when its time is in `(0, 1)`. -/
theorem mem_strip {z : SpaceTime} : z ∈ strip ↔ 0 < z.1 ∧ z.1 < 1 := Iff.rfl

/-- The base velocity `u_B` of the profile `SelectedPrimary` of the construction of Theorem 1.1,
with `upper = SelectedPrimary.upper` and budget `B`. It is not the velocity of the flow of
Theorem 1.1. -/
abbrev selectedBaseVelocity (B : ℕ) : VelocityField :=
  NavierStokes.AnnularSlowBase.velocity
    NavierStokes.CorrectionInitialization.SelectedPrimary.certificate
    NavierStokes.CorrectionInitialization.SelectedPrimary.modulation
    NavierStokes.CorrectionInitialization.SelectedPrimary.upper B

/-- The base pressure `p_B` of the profile `SelectedPrimary`, as `selectedBaseVelocity`. -/
abbrev selectedBasePressure (B : ℕ) : PressureField :=
  NavierStokes.AnnularSlowBase.pressure
    NavierStokes.CorrectionInitialization.SelectedPrimary.certificate
    NavierStokes.CorrectionInitialization.SelectedPrimary.modulation
    NavierStokes.CorrectionInitialization.SelectedPrimary.upper B

/-- A statement of the form of `NavierStokes.BaseForce.residual_unbounded_of_pressure` (for
every pressure `π₀` and every neighbourhood `U` of `(1, 0)` at whose points with `t < 1` the
space slices of `π₀` are differentiable, the viscosity-one residual of `(a, π₀)` exceeds every
bound at a point of `U` with `t < 1`) gives `UnboundedForEveryPressure` at viscosity one on
`strip`.

Why it matters: it translates the statement of `NavierStokes.BaseForce`, which is at the points
with `t < 1`, into the predicate of this module on the points with `0 < t < 1`.
Proof idea: intersect the neighbourhood with the open set `t > 0`, which contains `(1, 0)`. -/
theorem unboundedForEveryPressure_strip {a : VelocityField}
    (h : ∀ (π₀ : PressureField) {U : Set SpaceTime}, U ∈ 𝓝 ((1 : ℝ), (0 : Space)) →
      (∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ π₀ (z.1, y)) z.2) →
      ∀ M : ℝ, ∃ z ∈ U, z.1 < 1 ∧
        M < ‖NavierStokes.ProblemStatement.navierStokesResidual a π₀ z.1 z.2‖) :
    UnboundedForEveryPressure 1 strip ((1 : ℝ), (0 : Space)) a := by
  intro π₀ U hU hπ₀ M
  have hV : U ∩ {z : SpaceTime | 0 < z.1} ∈ 𝓝 ((1 : ℝ), (0 : Space)) :=
    inter_mem hU ((isOpen_lt continuous_const continuous_fst).mem_nhds (by simp))
  obtain ⟨z, hz, hz1, hM⟩ := h π₀ hV (fun z hz hz1 ↦ hπ₀ z hz.1 ⟨hz.2, hz1⟩) M
  exact ⟨z, hz.1, ⟨hz.2, hz1⟩, by rwa [residual_at_viscosity_one]⟩

/-- The base flow of the construction is regular on `strip`: the velocity is `RegularAt` every
point and the space slices of the pressure are differentiable. -/
theorem selected_regular (B : ℕ) {z : SpaceTime} (hz : z ∈ strip) :
    RegularAt (selectedBaseVelocity B) z.1 z.2 ∧
      DifferentiableAt ℝ (fun y : Space ↦ selectedBasePressure B (z.1, y)) z.2 := by
  have hpast : z ∈ NavierStokes.BaseResidual.past := ⟨hz.2, mem_univ _⟩
  have hsv : ContDiffOn ℝ ∞ (selectedBaseVelocity B) NavierStokes.BaseResidual.past :=
    NavierStokes.AnnularSlowBase.velocity_smooth _ _ _ B
  have hsp : ContDiffOn ℝ ∞ (selectedBasePressure B) NavierStokes.BaseResidual.past :=
    NavierStokes.AnnularSlowBase.pressure_smooth _ _ _ B
  have hv : ContDiffAt ℝ 2 (selectedBaseVelocity B) (z.1, z.2) :=
    (hsv.contDiffAt (NavierStokes.BaseResidual.past_isOpen.mem_nhds hpast)).of_le (by simp)
  exact ⟨RegularAt.of_contDiffAt hv,
    NavierStokes.ResidualStability.spatialSlice_differentiable
      NavierStokes.BaseResidual.past_isOpen hsp hpast⟩

/-- **The residual of the base velocity of the construction is unbounded near the singular
point for every pressure.** At viscosity one, on the points with `0 < t < 1`: for every pressure
with differentiable space slices the residual of the base velocity exceeds every bound near
`(1, 0)`. This is `NavierStokes.BaseForce.residual_unbounded_of_pressure` for the profile
`SelectedPrimary`, with every budget `B`.

Why it matters: it is the instance of `UnboundedForEveryPressure`, and the hypothesis on the
velocity `a` in `selected_not_both_bounded` and `selected_at_most_one`.
Proof idea: `unboundedForEveryPressure_strip` applied to
`NavierStokes.BaseForce.residual_unbounded_of_pressure` on the full true cone of the profile. -/
theorem selected_unboundedForEveryPressure (B : ℕ) :
    UnboundedForEveryPressure 1 strip ((1 : ℝ), (0 : Space)) (selectedBaseVelocity B) :=
  unboundedForEveryPressure_strip fun π₀ _ hU hp M ↦
    NavierStokes.BaseForce.residual_unbounded_of_pressure
      NavierStokes.CorrectionInitialization.SelectedPrimary.certificate
      NavierStokes.CorrectionInitialization.SelectedPrimary.modulation
      NavierStokes.CorrectionInitialization.SelectedPrimary.profile.fullTrueCone
      NavierStokes.CorrectionInitialization.SelectedPrimary.upper B π₀ hU hp M

section Candidate

variable {ν : ℝ} {u : VelocityField} {p : PressureField} {f : VelocityField} {K : Set Space}

/-- A flow with the properties of Theorem 1.1 is regular on `strip`.

Why it matters: every flow with the properties of Theorem 1.1 satisfies the regularity
hypotheses of this module.
Proof idea: the velocity and the pressure are smooth at the times `0 < t < 1`. -/
theorem candidate_regular (hc : CandidateProperties ν u p f K) {z : SpaceTime}
    (hz : z ∈ strip) :
    RegularAt u z.1 z.2 ∧ DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2 := by
  have hu : ContDiffAt ℝ 2 u (z.1, z.2) :=
    (NavierStokes.ProblemStatement.smooth_at_interior hc.velocity_smooth ⟨hz.1, hz.2⟩ z.2).of_le
      (by simp)
  have hp : DifferentiableAt ℝ p (z.1, z.2) :=
    (NavierStokes.ProblemStatement.smooth_at_interior hc.pressure_smooth ⟨hz.1, hz.2⟩
      z.2).differentiableAt (by simp)
  exact ⟨RegularAt.of_contDiffAt hu,
    hp.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt⟩

/-- The residual of a flow with the properties of Theorem 1.1 is bounded near the singular
point `(1, 0)` on `strip`: there it is the force, which is continuous.

Why it matters: it is the instance of `BoundedNear`, and the hypothesis on the flow at `s = 1`
in `selected_not_both_bounded` and `selected_at_most_one`, for every flow with the properties of
Theorem 1.1 at viscosity one. -/
theorem candidate_boundedNear (hc : CandidateProperties ν u p f K) :
    BoundedNear ν strip ((1 : ℝ), (0 : Space)) u p := by
  have hev : ∀ᶠ z in 𝓝 ((1 : ℝ), (0 : Space)), ‖f z‖ < ‖f ((1 : ℝ), (0 : Space))‖ + 1 :=
    hc.force_smooth.continuous.norm.continuousAt.tendsto.eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨‖f ((1 : ℝ), (0 : Space))‖ + 1, {z | ‖f z‖ < ‖f ((1 : ℝ), (0 : Space))‖ + 1}, hev,
    fun z hz hzΩ ↦ ?_⟩
  rw [hc.navier_stokes z.1 ⟨hzΩ.1, hzΩ.2⟩ z.2]
  exact le_of_lt hz

end Candidate

/-! ## Multiples of the difference from the base flow -/

section Selected

variable {u : VelocityField} {p : PressureField}

/-- A flow `(u, p)` that is regular on `strip` with a residual bounded near `(1, 0)`, written as
the base flow of the construction plus the difference: the difference is regular on `strip` and
the residual of the sum is bounded near `(1, 0)`. -/
private theorem selected_line (B : ℕ) (hu : ∀ z ∈ strip, RegularAt u z.1 z.2)
    (hp : ∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : BoundedNear 1 strip ((1 : ℝ), (0 : Space)) u p) :
    (∀ z ∈ strip, RegularAt (u - selectedBaseVelocity B) z.1 z.2) ∧
      (∀ z ∈ strip, DifferentiableAt ℝ
        (fun y : Space ↦ (p - selectedBasePressure B) (z.1, y)) z.2) ∧
      BoundedNear 1 strip ((1 : ℝ), (0 : Space))
        (selectedBaseVelocity B + (u - selectedBaseVelocity B))
        (selectedBasePressure B + (p - selectedBasePressure B)) := by
  refine ⟨fun z hz ↦ (hu z hz).sub (selected_regular B hz).1,
    fun z hz ↦ (hp z hz).sub (selected_regular B hz).2, ?_⟩
  rw [add_sub_cancel, add_sub_cancel]
  exact hf

/-- **Two multiples of the difference from the base flow, whatever the pressures.** Let `(u, p)`
be regular on `strip` (the velocity `RegularAt` every point with `0 < t < 1`, the space slices
of the pressure differentiable there) with a viscosity-one residual that is bounded near the
singular point `(1, 0)` on `strip`, and let `u_B` be the base velocity of the construction. Let
`s₁ ≠ s₂` be different from `1` and let `q₁`, `q₂` be pressures whose space slices are
differentiable at every point of `strip`. Then the residuals of `(u_B + s₁ (u - u_B), q₁)` and
`(u_B + s₂ (u - u_B), q₂)` are not both bounded near `(1, 0)` on `strip`: at least one of the two
velocities needs a force that is unbounded near the singular point. Every flow with the
properties of Theorem 1.1 at viscosity one satisfies the hypotheses on `(u, p)`
(`candidate_regular`, `candidate_boundedNear`).

Why it matters: of two different multiples of the difference from the base flow, neither equal
to the flow itself, at least one needs an unbounded force, whatever the pressures.
Proof idea: `not_both_bounded` with `a = u_B`, `b = u - u_B` and the pressures `p_B`, `p - p_B`.
The base velocity needs an unbounded force for every pressure
(`selected_unboundedForEveryPressure`), and `(a + b, p_B + (p - p_B))` is `(u, p)`. -/
theorem selected_not_both_bounded (B : ℕ) (hu : ∀ z ∈ strip, RegularAt u z.1 z.2)
    (hp : ∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : BoundedNear 1 strip ((1 : ℝ), (0 : Space)) u p) {q₁ q₂ : PressureField}
    (hq₁ : ∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ q₁ (z.1, y)) z.2)
    (hq₂ : ∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ q₂ (z.1, y)) z.2)
    {s₁ s₂ : ℝ} (h12 : s₁ ≠ s₂) (h1 : s₁ ≠ 1) (h2 : s₂ ≠ 1) :
    ¬ (BoundedNear 1 strip ((1 : ℝ), (0 : Space))
        (selectedBaseVelocity B + s₁ • (u - selectedBaseVelocity B)) q₁ ∧
      BoundedNear 1 strip ((1 : ℝ), (0 : Space))
        (selectedBaseVelocity B + s₂ • (u - selectedBaseVelocity B)) q₂) := by
  obtain ⟨hb, hπ, hsum⟩ := selected_line B hu hp hf
  exact not_both_bounded (fun z hz ↦ (selected_regular B hz).1) hb
    (fun z hz ↦ (selected_regular B hz).2) hπ hq₁ hq₂ h12 h1 h2
    (selected_unboundedForEveryPressure B) hsum

/-- **At most one multiple of the difference from the base flow, whatever the pressure.** Let
`(u, p)` be regular on `strip` with a viscosity-one residual that is bounded near the singular
point `(1, 0)` on `strip`, and let `u_B` be the base velocity of the construction. Then the set
of real `s ≠ 1` for which some pressure, with differentiable space slices at every point of
`strip`, gives the velocity `u_B + s (u - u_B)` a residual that is bounded near `(1, 0)` on
`strip` has at most one element (and `0` is not in it, by `selected_unboundedForEveryPressure`
and `UnboundedForEveryPressure.not_boundedNear`). No pressure is fixed at the parameters
`s ≠ 1`. Every flow with the properties of Theorem 1.1 at viscosity one satisfies the hypotheses
on `(u, p)` (`candidate_regular`, `candidate_boundedNear`); at `s = 1` the velocity is `u`
itself. The statement is at viscosity one, for every such flow and every budget `B`.

Why it matters: the difference of a flow from the base flow cannot be scaled by a common
factor: for every factor other than `1`, with at most one exception, the scaled velocity needs
a force that is unbounded near the singular point. For the flow of the construction the
difference is the sum of the corrections; the theorem does not use this.
Proof idea: `at_most_one` with `a = u_B`, `b = u - u_B`. The hypothesis on `a` is
`selected_unboundedForEveryPressure`, which rests on
`NavierStokes.BaseForce.residual_unbounded_of_pressure`. -/
@[answers perturbation force : family]
theorem selected_at_most_one (B : ℕ) (hu : ∀ z ∈ strip, RegularAt u z.1 z.2)
    (hp : ∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : BoundedNear 1 strip ((1 : ℝ), (0 : Space)) u p) :
    {s : ℝ | s ≠ 1 ∧ ∃ q : PressureField,
      (∀ z ∈ strip, DifferentiableAt ℝ (fun y : Space ↦ q (z.1, y)) z.2) ∧
        BoundedNear 1 strip ((1 : ℝ), (0 : Space))
          (selectedBaseVelocity B + s • (u - selectedBaseVelocity B)) q}.Subsingleton := by
  obtain ⟨hb, hπ, hsum⟩ := selected_line B hu hp hf
  exact at_most_one (fun z hz ↦ (selected_regular B hz).1) hb
    (fun z hz ↦ (selected_regular B hz).2) hπ (selected_unboundedForEveryPressure B) hsum

end Selected

end ResidualLine

end NavierStokesR3
