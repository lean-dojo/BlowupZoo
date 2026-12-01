/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Euler.Analysis.Curl.MatrixSymmetry
import NavierStokes.AnalyticForce.Slice
import NavierStokes.Relax.Reduction
import NavierStokes.Robustness.AxisCurl
import PDE.Fluid.Incompressible.ParametricPressure
import Questions.NavierStokes

/-!
# A potential for a field without curl, and forces that are not analytic in space

## Motivation

Question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`), for the velocity of Theorem 1.1 itself: can a
force of this velocity, with any smooth pressure, be real-analytic in space on `ℝ³` at the times
before time one, or real-analytic at the point `(1, 0)` as a function of `(t, x)`? For `ν > 0`
this file gives an open interval of times before time one at which no force of the velocity is
real-analytic in space on `ℝ³`. For a flow with `NavierStokesR3.RefinedProperties` it proves
that a force that is real-analytic at `(1, 0)` would make the velocity, with a changed pressure,
an unforced local singularity. Through this reduction the file also serves question `force`
(Hou's second question, "Where does the blowup need the force, and can the force be removed?")
and question `unforced` (how far the forced blowup is from a blowup without a force); the
thought experiment is `relax`, option "no compact support of velocity and pressure".

## The idea

A differentiable field on `ℝ³` whose curl vanishes is a gradient. This file states this for
fields on space-time, with the time as a parameter, and applies it to the forces of a velocity
of Theorem 1.1.

Let `(u, p, f, K)` be a flow with the properties of Theorem 1.1
(`NavierStokesR3.ProblemStatement.CandidateProperties`) at a viscosity `ν > 0`, and let `T` be a
time of `[0, 1)` at which the flow is at rest. The time `T = 0` is one. On `[T, 1) × ℝ³` the force
`f` is not the gradient in space of a smooth function
(`NavierStokesR3.ProblemStatement.CandidateProperties.not_gradient_of_rest`). So there is a time `t`
with `T < t < 1` at which the spatial curl of `f` is not identically zero
(`exists_spatialCurl_ne_zero`). For `0 < t < 1` the curl of the force of a flow of Theorem 1.1 does
not depend on the pressure; so the statements hold for every pressure and force in the sense of
`IsForce`. Let `f'` be a force of the same velocity with any pressure `p'` (`IsForce ν u p' f'`).
If `x ↦ f' (t, x)` were real-analytic on `ℝ³`, its curl would be real-analytic. That curl is the
curl of `f` at the time `t`, which has compact support, so it would vanish
(`IsForce.spatialCurl_eq_zero_of_analyticOnNhd`). So `x ↦ f' (t, x)` is not real-analytic on `ℝ³`.
The curl of `f` is continuous, so it is not zero at one point of space at the times of an open
interval. So there is an open interval of times in `(T, 1)`, which does not depend on the pressure,
at which no force of the velocity is real-analytic in space (`exists_Ioo_not_analyticOnNhd`).

For the force of a flow of Theorem 1.1 the criterion at one time `0 < t < 1` is an equivalence. If
the spatial curl of the force vanishes identically at that time, the force is the gradient of its
potential at that time. The gradient of the potential is absorbed by the pressure
(`IsForce.sub_potential`), and the force of the new pressure is zero at that time.

If some force of the velocity, for any pressure, is real-analytic at `(1, 0)` as a function of
`(t, x)`, and the spatial curl of `f` is flat at `(1, 0)`, then the spatial curl of `f` vanishes
at the points `(t, x)` with `1 - r < t < 1` and `‖x‖ < r`, for some `r > 0`
(`spatialCurl_eq_zero_of_analyticAt`). On a backward parabolic cylinder below `(1, 0)` the force
`f` is then the gradient of its potential, and the velocity with the pressure `p - potential f`
solves the equations without force there (`localSingularity_of_analyticAt`).

## Main results

The statements about an interval of times hold for every flow with the properties of
Theorem 1.1 at a viscosity `ν > 0`. The statements about the potential, the criterion at a fixed
time and the general form of the reduction to a local singularity hold at every real
viscosity, under their hypotheses.

* **definition** `NavierStokes.AnalyticForce.potential f`: the potential of a field `f` on
  space-time, the integral of `f (t, ·)` along the segment from the origin to `x` at each time
  `t`: `(t, x) ↦ ∫ s in 0..1, ⟪f (t, s • x), x⟫`.
* **general lemma** `NavierStokes.AnalyticForce.potential_apply`: the formula
  `potential f (t, x) = ∫ s in 0..1, ⟪f (t, s • x), x⟫`.
* **general lemma** `NavierStokes.AnalyticForce.contDiff_potential`: the potential of a `C^n` field
  on space-time is `C^n` on space-time, for `n` a natural number or `∞`.
* **general lemma** `NavierStokes.AnalyticForce.pressureGradient_potential_of_convex`: let `U` be an
  open convex set of `ℝ³` that contains the origin. At every time `t` at which the slice `f (t, ·)`
  is differentiable on `U` and the spatial curl of `f` vanishes on `U`, the gradient in space of
  `potential f` at `(t, x)` is `f (t, x)`, for every `x` in `U`.
* **general lemma** `NavierStokes.AnalyticForce.pressureGradient_potential`: the case `U = ℝ³`. At
  every time `t` at which the slice `f (t, ·)` is differentiable and the spatial curl of `f`
  vanishes identically, the gradient in space of `potential f` at `(t, x)` is `f (t, x)`, for every
  `x`.
* **general lemma** `NavierStokes.AnalyticForce.exists_spatialCurl_ne_zero_of_not_gradient`: a
  smooth field on space-time that is not the gradient in space of a smooth function on `[a, b) × ℝ³`
  has a spatial curl that is not zero at some point `(t, x)` with `a < t < b`.
* **all** `NavierStokes.AnalyticForce.IsForce.exists_Ioo_not_analyticOnNhd`: let `f₀` be a force
  of a velocity, with any pressure, and let `0 ≤ a₀` and `b₀ ≤ 1`. If the slices of `f₀` at the
  times of `(a₀, b₀)` have compact support and `f₀` is not the gradient in space of a smooth
  function on `[a₀, b₀) × ℝ³`, there are `a₀ ≤ a < b ≤ b₀` such that for EVERY force `f` of the
  same velocity at the same viscosity, with any pressure, and every time `t` with `a < t < b`,
  the slice `f (t, ·)` is not real-analytic on `ℝ³`. The interval does not depend on the
  pressure.
* **all** `NavierStokes.AnalyticForce.exists_spatialCurl_ne_zero`: for every flow with the
  properties of Theorem 1.1 at a viscosity `ν > 0` and every time `T` of `[0, 1)` at which it is
  at rest, the spatial curl of the force is not zero at some point `(t, x)` with `T < t < 1`.
  The time `T = 0` qualifies for every such flow.
* **all** `NavierStokes.AnalyticForce.exists_Ioo_not_analyticOnNhd_of_solution`: for every flow
  with the properties of Theorem 1.1 at a viscosity `ν > 0` and every time `T` of `[0, 1)` such
  that the unforced equations have a global smooth solution of uniformly bounded energy from
  the initial velocity `u (T, ·)`, there are `T ≤ a < b ≤ 1` such that for EVERY pressure and
  force of the same velocity and every time `t` with `a < t < b`, the force is not
  real-analytic in space on `ℝ³`.
* **all** `NavierStokes.AnalyticForce.exists_Ioo_not_analyticOnNhd`: the same conclusion for
  every time `T` of `[0, 1)` at which the flow is at rest.
* **all** `NavierStokes.AnalyticForce.exists_Ioo_not_analyticOnNhd_of_candidate`: the case
  `T = 0`, which needs no hypothesis of rest. For every flow with the properties of Theorem 1.1
  at a viscosity `ν > 0` there are `0 ≤ a < b ≤ 1` such that for EVERY pressure and force of the
  same velocity and every time `t` with `a < t < b`, the force is not real-analytic in space on
  `ℝ³`. The interval does not depend on the pressure and is not located.
* **all** `NavierStokes.AnalyticForce.IsForce.exists_analyticOnNhd_iff`: the criterion at a
  fixed time is an equivalence. Let `f₀` be a force of a velocity, with any pressure, and let
  `0 < t < 1` be a time at which the slice `f₀ (t, ·)` has compact support. Some force of the
  velocity, with some pressure, is real-analytic in space on `ℝ³` at the time `t` if and only if
  the spatial curl of `f₀` vanishes identically at the time `t`.
* **all** `NavierStokes.AnalyticForce.exists_analyticOnNhd_iff`: the same equivalence for the
  force of a flow of Theorem 1.1. For every flow with the properties of Theorem 1.1, at every
  viscosity, and every time `0 < t < 1`: some force of the velocity, with some pressure, is
  real-analytic in space on `ℝ³` at the time `t` if and only if the spatial curl of the force
  vanishes identically at the time `t`. In that case the force is the gradient of its potential at
  that time (`pressureGradient_potential`). The force that the proof gives is zero at the time `t`
  (`IsForce.sub_potential`: the gradient of the potential is absorbed by the pressure). At a time at
  which the force of the flow vanishes both sides hold.
* **family** `NavierStokes.AnalyticForce.localSingularity_of_analyticAt`: the general form of
  the reduction. For every flow with the properties of Theorem 1.1, at every viscosity, such
  that the spatial curl of its force is flat at `(1, 0)` and the speed is unbounded on every
  backward parabolic cylinder below `(1, 0)`: if some force of the velocity, for any pressure,
  is real-analytic at `(1, 0)` as a function of `(t, x)`, the velocity with a changed pressure
  is an unforced local singularity on a backward parabolic cylinder below `(1, 0)`
  (`NavierStokesR3.Reduction.LocalSingularity`).
* **family** `NavierStokes.AnalyticForce.localSingularity_of_analyticAt_of_refined`: the same
  implication for every flow of Theorem 1.1 with `NavierStokesR3.RefinedProperties`, at every
  viscosity, and EVERY smooth pressure and force of its velocity (`IsForce`). No force that is
  real-analytic at `(1, 0)` is exhibited; for the schedules with gaps there is none
  (`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`).
* **construction** `NavierStokes.AnalyticForce.breakdown_localSingularity_of_analyticAt`: for
  every `ν > 0`, the same statement for the flow that `NavierStokesR3.breakdown_refined`
  selects. So flows of Theorem 1.1 with `NavierStokesR3.RefinedProperties` exist for every
  `ν > 0`. The statement is existential and quantifies over hypothetical analytic forces; it
  does not select one.

## Relations

* Used here, of this folder: `IsForce.spatialCurl_eq_zero_of_analyticOnNhd`
  (`NavierStokes.AnalyticForce.Slice`), the criterion at a fixed time; the class `IsForce`,
  `isForce_of_candidate` and `spatialCurl_eq_zero_of_analyticAt`
  (`NavierStokes.AnalyticForce.CurlReduction`); `hasCompactSupport_slice`
  (`NavierStokes.AnalyticForce.Analytic`).
* Used here, of the older library, from `NavierStokes/Relax/Reduction.lean`:
  `NavierStokesR3.ProblemStatement.CandidateProperties.not_gradient_of_solution` and
  `CandidateProperties.not_gradient_of_rest` (for `ν > 0` and a time `T` with their hypothesis,
  the force of a flow of Theorem 1.1 is not the gradient in space of a smooth function on
  `[T, 1) × ℝ³`), `CandidateProperties.localSingularity_of_gradient` (a force that is a gradient
  on a cylinder below a point of unbounded speed gives an unforced local singularity),
  `NavierStokesR3.RefinedProperties.unbounded_cylinder`, and the definitions
  `NavierStokesR3.Reduction.LocalSingularity`, `cylinder`, `potentialForce`, `GlobalSolution`.
* Used here, from other files of the library: `NavierStokesR3.RefinedProperties` and
  `NavierStokesR3.breakdown_refined` (`NavierStokes/Robustness/Theorem.lean`);
  `NavierStokes.ForceCurl.flatAt_spatialCurl` and `NavierStokes.ForceCurl.contDiff_spatialCurl`
  (`NavierStokes/ForceCurl/Gauge.lean`); `NavierStokesR3.AxisCurl.pressureGradient_apply`
  (`NavierStokes/Robustness/AxisCurl.lean`);
  `EulerMeanBoundary.curlLinear_eq_zero_iff_isSymmetric`
  (`Euler/Analysis/Curl/MatrixSymmetry.lean`).
* Used here, of LeanPDE (`PDE/Fluid/Incompressible/ParametricPressure.lean`):
  `IncompressibleFlow.normalizedPressure`, `IncompressibleFlow.contDiff_normalizedPressure` and
  `IncompressibleFlow.hasGradientAt_normalizedPressure`. The statements about the potential
  specialize these to a field on `ℝ × ℝ³` and the base point `0`; the hypothesis of a symmetric
  derivative is stated here as a vanishing curl.
* How the results extend earlier ones. `IsForce.exists_analyticOnNhd_iff` adds the converse to
  `IsForce.spatialCurl_eq_zero_of_analyticOnNhd`. The statements about an interval of times
  turn the fact that the force is not a gradient (`CandidateProperties.not_gradient_of_solution`)
  into a statement for every pressure. `localSingularity_of_analyticAt` applies
  `CandidateProperties.localSingularity_of_gradient` with the function `potential f₀`; the
  hypothesis of that statement, a force that is a gradient on a cylinder, is derived here from
  a force that is real-analytic at `(1, 0)`, for any pressure.
* For the velocities that `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers,
  `NavierStokes.AnalyticForce.not_analyticAt_of_gaps` (`NavierStokes.AnalyticForce.Gaps`)
  excludes the premise of the reduction. See below for what this does not decide.
* No module of this folder imports this file.

## What stays open

No force of the velocity of a flow of Theorem 1.1 that is real-analytic at `(1, 0)` is exhibited
here; `localSingularity_of_analyticAt` says what such a force would give. For the velocities
that `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers (a cutoff schedule with all the
gap hypotheses of that theorem, rescaled to a viscosity `ν > 0`) there is none, so for them, at
the viscosity `ν` of the rescaling, the reduction is an implication with a false premise. That
theorem proves that no force that gives such a velocity the properties of Theorem 1.1, with any
pressure, is real-analytic at `(1, 0)`,
and that for every pressure and every radius the velocity is not an unforced local singularity
at `(1, 0)`; for forces in the sense of `IsForce` the exclusion is
`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`. These results do not decide whether some
velocity with the properties of Theorem 1.1 has a force in the sense of `IsForce` that is
real-analytic at `(1, 0)` as a function of `(t, x)`. The gap hypotheses have not been
established for the flow that `NavierStokesR3.breakdown_refined` selects, so these results do
not settle that flow. For the construction of the paper the regularity theorems cited in
`NavierStokes.AnalyticForce.CurlReduction` exclude such a force in print, conditionally on the
properties of the construction that are recorded there and on the class of solutions of those
theorems.

The interval `(a, b)` is not located further in `(T, 1)`, and no lower bound for its length is
proved. The interval lies after a time `T` that is a time of rest, or a time from whose velocity
the unforced equations have a global smooth solution of uniformly bounded energy; no other
time is known here to qualify. No lower bound for the curl is proved, and no point at which the
curl is not zero is exhibited. In the statements about an interval and in the criterion at a
fixed time, analyticity is in the space variable, on all of `ℝ³`, at one time; a force that is
real-analytic in space on a part of `ℝ³` only is not excluded. The reduction to a local
singularity assumes analyticity in `(t, x)` near `(1, 0)`.

The two general statements ask that a force is not the gradient in space of a smooth function on
a set `[a, b) × ℝ³`. For the force of a flow of Theorem 1.1 this is known here for `b = 1` only:
at a time `a` of rest, and at a time `a` from which the unforced equations have a global smooth
solution of bounded energy
(`NavierStokesR3.ProblemStatement.CandidateProperties.not_gradient_of_solution`). No time at
which the flow is not at rest is known here to have such a solution.

## Implementation notes

The potential is `IncompressibleFlow.normalizedPressure` of LeanPDE with base point `0`, for a
field on `ℝ × ℝ³`. Its regularity and its gradient are
`IncompressibleFlow.contDiff_normalizedPressure` and
`IncompressibleFlow.hasGradientAt_normalizedPressure`, the Poincaré lemma for a field with
symmetric derivative on an open convex set, with a time parameter. A linear map of `ℝ³` has curl
zero exactly when it is symmetric (`EulerMeanBoundary.curlLinear_eq_zero_iff_isSymmetric`). The
lemmas of the first section do not use the equations.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space VelocityField PressureField pressureGradient
  coordinateVector)
open NavierStokesR3.ProblemStatement (CandidateProperties GlobalFiniteEnergySolution)
open NavierStokesR3.Reduction (potentialForce cylinder LocalSingularity)
open NavierStokes.SpatialCurl (spatialCurl)

/-! ## The potential of a field on space-time -/

/-- The potential of a field `f` on space-time: at each time `t`, the integral of `f (t, ·)`
along the segment from the origin to `x`,
`potential f (t, x) = ∫ s in 0..1, ⟪f (t, s • x), x⟫` (`potential_apply`). It is
`IncompressibleFlow.normalizedPressure` with base point `0`, for a field on `ℝ × ℝ³`. -/
def potential (f : VelocityField) : PressureField :=
  fun z ↦ IncompressibleFlow.normalizedPressure (0 : Space) (fun t y ↦ f (t, y)) z.1 z.2

/-- The formula for the potential: `potential f (t, x) = ∫ s in 0..1, ⟪f (t, s • x), x⟫`.

Why it matters: it states the potential without the definition of LeanPDE.

Proof idea: unfold `IncompressibleFlow.normalizedPressure` with the base point `0`; the segment
from `0` to `x` is `s ↦ s • x`. -/
theorem potential_apply (f : VelocityField) (t : ℝ) (x : Space) :
    potential f (t, x) = ∫ s in (0 : ℝ)..1, inner ℝ (f (t, s • x)) x := by
  rw [potential, IncompressibleFlow.normalizedPressure,
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp [AffineMap.lineMap_apply_module]

variable {f : VelocityField}

/-- The potential of a field of class `C^n` on space-time is of class `C^n` on space-time, for
`n` a natural number or `∞`.

Why it matters: the potential of a smooth force is a smooth function on space-time, so it can
be subtracted from a pressure (`IsForce.sub_potential`).

Proof idea: `IncompressibleFlow.contDiff_normalizedPressure` of LeanPDE at every finite order
`m ≤ n`. -/
theorem contDiff_potential {n : ℕ∞} (hf : ContDiff ℝ n f) : ContDiff ℝ n (potential f) :=
  contDiff_iff_forall_nat_le.2 fun m hm ↦
    IncompressibleFlow.contDiff_normalizedPressure m 0 (g := fun t y ↦ f (t, y))
      (hf.of_le (mod_cast hm))

/-- **The gradient of the potential where the curl vanishes.** Let `U` be an open convex set of
`ℝ³` that contains the origin, `f` a field on space-time and `t` a time. If the slice
`x ↦ f (t, x)` is differentiable on `U` and the spatial curl of `f` vanishes at the points
`(t, y)` with `y` in `U`, then the gradient in space of `potential f` at `(t, x)` is `f (t, x)`,
for every `x` in `U`.

Why it matters: where the curl of a force vanishes the force is a gradient, and a gradient is
absorbed by the pressure (`IsForce.sub_potential`). This turns a statement about the curl of a
force into a statement about the equations without that force.

Proof idea: a linear map of `ℝ³` has curl zero exactly when it is symmetric, so the derivative
in space of the slice is symmetric on `U`. The Poincaré lemma of LeanPDE with a time parameter
(`IncompressibleFlow.hasGradientAt_normalizedPressure`) then gives the gradient. -/
theorem pressureGradient_potential_of_convex {t : ℝ} {U : Set Space} (hU : Convex ℝ U)
    (hUo : IsOpen U) (h0 : (0 : Space) ∈ U)
    (hf : DifferentiableOn ℝ (fun y : Space ↦ f (t, y)) U)
    (hcurl : ∀ y ∈ U, spatialCurl f (t, y) = 0) {x : Space} (hx : x ∈ U) :
    pressureGradient (potential f) t x = f (t, x) := by
  have h : HasGradientAt (fun y : Space ↦ potential f (t, y)) (f (t, x)) x :=
    IncompressibleFlow.hasGradientAt_normalizedPressure hU hUo h0 (g := fun s y ↦ f (s, y)) t hf
      (fun y hy u v ↦ ((EulerMeanBoundary.curlLinear_eq_zero_iff_isSymmetric _).1 (hcurl y hy)
        u v).trans (real_inner_comm _ _)) hx
  ext j
  rw [NavierStokesR3.AxisCurl.pressureGradient_apply, h.hasFDerivAt.fderiv]
  simp [coordinateVector, EuclideanSpace.inner_single_right]

/-- **The gradient of the potential at a time without curl.** Let `f` be a field on space-time
and `t` a time such that the slice `x ↦ f (t, x)` is differentiable and the spatial curl of `f`
vanishes at every point of the time `t`. Then the gradient in space of `potential f` at
`(t, x)` is `f (t, x)`, for every `x`. The slices of a field that is differentiable on
space-time are differentiable.

Why it matters: it is the form for a time at which the curl vanishes on all of `ℝ³`; it is used
in `exists_spatialCurl_ne_zero_of_not_gradient` and in `IsForce.exists_analyticOnNhd_iff`.

Proof idea: the case `U = ℝ³` of `pressureGradient_potential_of_convex`. -/
@[answers analytic : lemma]
theorem pressureGradient_potential {t : ℝ} (hf : Differentiable ℝ fun y : Space ↦ f (t, y))
    (hcurl : ∀ x : Space, spatialCurl f (t, x) = 0) (x : Space) :
    pressureGradient (potential f) t x = f (t, x) :=
  pressureGradient_potential_of_convex convex_univ isOpen_univ (mem_univ 0) hf.differentiableOn
    (fun y _ ↦ hcurl y) (mem_univ x)

/-- The spatial curl of a smooth field vanishes at the times in the closure of a set of times at
which it vanishes. -/
private theorem spatialCurl_eq_zero_of_mem_closure (hf : ContDiff ℝ ∞ f) {S : Set ℝ}
    (hcurl : ∀ t ∈ S, ∀ x : Space, spatialCurl f (t, x) = 0) {t : ℝ} (ht : t ∈ closure S)
    (x : Space) : spatialCurl f (t, x) = 0 :=
  closure_minimal (fun s hs ↦ hcurl s hs x)
    (isClosed_eq ((ForceCurl.contDiff_spatialCurl hf).continuous.comp
      (Continuous.prodMk_left x)) continuous_const) ht

/-- If the spatial curl of a smooth field is not zero at a point `(t₀, x)` with `a₀ < t₀ < b₀`,
it is not zero at the points `(t, x)` for the times `t` of an open interval `(a, b)` with
`a₀ ≤ a < b ≤ b₀`. -/
private theorem exists_Ioo_spatialCurl_ne_zero (hf : ContDiff ℝ ∞ f) {a₀ b₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a₀ b₀) {x : Space} (hx : spatialCurl f (t₀, x) ≠ 0) :
    ∃ a b : ℝ, a₀ ≤ a ∧ a < b ∧ b ≤ b₀ ∧ ∀ t ∈ Ioo a b, spatialCurl f (t, x) ≠ 0 := by
  have hopen : IsOpen (Ioo a₀ b₀ ∩ {t : ℝ | spatialCurl f (t, x) ≠ 0}) :=
    isOpen_Ioo.inter (isOpen_ne_fun ((ForceCurl.contDiff_spatialCurl hf).continuous.comp
      (Continuous.prodMk_left x)) continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t₀ ⟨ht₀, hx⟩
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨h₁, h₂⟩ := (Ioo_subset_Ioo_iff (by linarith)).1 fun t ht ↦ (hball ht).1
  exact ⟨t₀ - δ, t₀ + δ, h₁, by linarith, h₂, fun t ht ↦ (hball ht).2⟩

/-- **A smooth field that is not a gradient on a time interval has curl there.** Let `f` be
smooth on space-time and let `a`, `b` be times. If `f` is not the gradient in space of a smooth
function on `[a, b) × ℝ³`, there are a time `t` with `a < t < b` and a point `x` at which the
spatial curl of `f` is not zero. Otherwise `f` would be the gradient in space of `potential f`
at the times of `[a, b)`.

Why it matters: it turns the statement of the older library that the force of a flow of
Theorem 1.1 is not a gradient into a point at which the curl of the force is not zero.

Proof idea: if the curl vanished at the times of `(a, b)`, it would vanish at the time `a` as
well, by continuity. Then `potential f` would be a smooth function whose gradient in space is
`f` on `[a, b) × ℝ³` (`pressureGradient_potential`). -/
theorem exists_spatialCurl_ne_zero_of_not_gradient (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hgrad : ¬ ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (Ico a b ×ˢ univ) ∧
      ∀ t ∈ Ico a b, ∀ x : Space, f (t, x) = potentialForce ψ (t, x)) :
    ∃ t ∈ Ioo a b, ∃ x : Space, spatialCurl f (t, x) ≠ 0 := by
  by_contra hno
  have hcurl : ∀ t ∈ Ioo a b, ∀ x : Space, spatialCurl f (t, x) = 0 := fun t ht x ↦
    by_contra fun hne ↦ hno ⟨t, ht, x, hne⟩
  -- the potential is smooth; it remains to see that its gradient in space is `f` on `[a, b)`
  refine hgrad ⟨potential f, (contDiff_potential hf).contDiffOn, fun t ht x ↦ ?_⟩
  -- every time of `[a, b)` is in the closure of `(a, b)`, so the curl vanishes there as well
  have hmem : t ∈ closure (Ioo a b) := by
    rw [closure_Ioo (ht.1.trans_lt ht.2).ne]
    exact ⟨ht.1, ht.2.le⟩
  exact (pressureGradient_potential
    ((hf.comp (contDiff_prodMk_right t)).differentiable (by simp))
    (spatialCurl_eq_zero_of_mem_closure hf hcurl hmem) x).symm

/-! ## Forces that are not analytic in space, for every pressure -/

variable {ν : ℝ} {u : VelocityField} {p : PressureField} {K : Set Space}

/-- **A force that is not a gradient on a time interval: an open interval of times at which no
force of the velocity is analytic in space, for any pressure.** Let `f₀` be a force of the
velocity `u` at viscosity `ν`, with a pressure `p₀`, and let `0 ≤ a₀` and `b₀ ≤ 1`. Suppose that
the slices in space of `f₀` at the times of `(a₀, b₀)` have compact support, and that `f₀` is not
the gradient in space of a smooth function on `[a₀, b₀) × ℝ³`. Then there are `a < b` with
`a₀ ≤ a` and `b ≤ b₀` such that for EVERY force `f` of the same velocity at the same viscosity,
with any pressure `p`, and every time `t` with `a < t < b`, the function `x ↦ f (t, x)` is not
real-analytic on `ℝ³`. The interval `(a, b)` does not depend on the pressure: at its times the
spatial curl of `f₀` is not zero at one point of space. Nothing is asked of the pressure `p`
beyond smoothness before time one. The interval is not located further in `(a₀, b₀)`.

For the force of a flow with the properties of Theorem 1.1 at a viscosity `ν > 0`, the last
hypothesis holds with `b₀ = 1` and `0 ≤ a₀ < 1` when the flow is at rest at the time `a₀`
(`CandidateProperties.not_gradient_of_rest`), and when the unforced equations have a global
smooth solution of bounded energy from the velocity at the time `a₀`
(`CandidateProperties.not_gradient_of_solution`).

Why it matters: one interval of times serves all pressures, so the exclusion of a force that
is analytic in space does not depend on the choice of the pressure.

Proof idea: the curl of `f₀` is not zero at a point `(t₀, x)` with `a₀ < t₀ < b₀`
(`exists_spatialCurl_ne_zero_of_not_gradient`) and is continuous, so it is not zero at `(t, x)`
for the times `t` of an open interval. At such a time
`IsForce.spatialCurl_eq_zero_of_analyticOnNhd` excludes a force that is analytic on `ℝ³`. -/
theorem IsForce.exists_Ioo_not_analyticOnNhd {p₀ : PressureField} {f₀ : VelocityField}
    (h₀ : IsForce ν u p₀ f₀) {a₀ b₀ : ℝ} (ha : 0 ≤ a₀) (hb : b₀ ≤ 1)
    (hs : ∀ t ∈ Ioo a₀ b₀, HasCompactSupport fun x : Space ↦ f₀ (t, x))
    (hgrad : ¬ ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (Ico a₀ b₀ ×ˢ univ) ∧
      ∀ t ∈ Ico a₀ b₀, ∀ x : Space, f₀ (t, x) = potentialForce ψ (t, x)) :
    ∃ a b : ℝ, a₀ ≤ a ∧ a < b ∧ b ≤ b₀ ∧ ∀ (p : PressureField) (f : VelocityField),
      IsForce ν u p f → ∀ t ∈ Ioo a b, ¬ AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ := by
  obtain ⟨t₀, ht₀, x, hx⟩ := exists_spatialCurl_ne_zero_of_not_gradient h₀.force_smooth hgrad
  obtain ⟨a, b, haa, hab, hbb, hne⟩ := exists_Ioo_spatialCurl_ne_zero h₀.force_smooth ht₀ hx
  refine ⟨a, b, haa, hab, hbb, fun p f h t ht han ↦ hne t ht ?_⟩
  have ht' : t ∈ Ioo a₀ b₀ := ⟨haa.trans_lt ht.1, ht.2.trans_le hbb⟩
  exact h₀.spatialCurl_eq_zero_of_analyticOnNhd h ⟨ha.trans_lt ht'.1, ht'.2.trans_le hb⟩
    (hs t ht') han x

/-- **The force of a flow of Theorem 1.1 has curl after every time of rest.** Let `(u, p, f, K)`
have the properties of Theorem 1.1 at a viscosity `ν > 0`, and let the flow be at rest at a time
`T` with `0 ≤ T < 1`. Then there are a time `t` with `T < t < 1` and a point `x` at which the
spatial curl of `f` is not zero. The time `T = 0` qualifies for every such flow. The time `t` is
not located further, and no lower bound for the curl is proved.

Why it matters: at the times `0 < t < 1` the spatial curl is the same for every force of the
velocity (`IsForce.spatialCurl_eq`), so a point at which it is not zero is a fact about the
velocity and not about the pressure.

Proof idea: after a time of rest the force is not the gradient in space of a smooth function
(`CandidateProperties.not_gradient_of_rest`), and `exists_spatialCurl_ne_zero_of_not_gradient`
applies. -/
@[answers analytic : all]
theorem exists_spatialCurl_ne_zero (hν : 0 < ν) (hc : CandidateProperties ν u p f K) {T : ℝ}
    (hT : T ∈ Ico (0 : ℝ) 1) (hrest : ∀ x : Space, u (T, x) = 0) :
    ∃ t ∈ Ioo T 1, ∃ x : Space, spatialCurl f (t, x) ≠ 0 :=
  exists_spatialCurl_ne_zero_of_not_gradient hc.force_smooth
    (hc.not_gradient_of_rest hν hT hrest)

/-- **After a time from which the unforced equations are solvable: an open interval of times at
which no force of the velocity is analytic in space, for any pressure.** Let `(u, p, f, K)` have
the properties of Theorem 1.1 at a viscosity `ν > 0`, and let `0 ≤ T < 1`. Suppose that the
unforced equations at viscosity `ν` have a global smooth solution of uniformly bounded energy
from the datum `u (T, ·)` (`NavierStokesR3.Reduction.GlobalSolution ν 0`). Then there are
`a < b` with `T ≤ a` and `b ≤ 1` such that for EVERY force `f'` of the same velocity `u` at the
same viscosity, with any pressure `p'` (`IsForce ν u p' f'`), and every time `t` with
`a < t < b`, the function `x ↦ f' (t, x)` is not real-analytic on `ℝ³`. The interval does not
depend on the pressure.

Read the other way: if for some pressure the force of the velocity `u` were real-analytic on
`ℝ³` at the times of a set that is dense in `(T, 1)`, the unforced equations would have no such
solution from the datum `u (T, ·)`. The hypothesis is proved here only at the times at which
the flow is at rest (`exists_Ioo_not_analyticOnNhd`).

Why it matters: it is the form with the weakest hypothesis on the time `T` that this file has;
the statements for a time of rest are its cases.

Proof idea: under the hypothesis the force is not a gradient on `[T, 1) × ℝ³`
(`CandidateProperties.not_gradient_of_solution`) and its slices have compact support, so
`IsForce.exists_Ioo_not_analyticOnNhd` applies with `a₀ = T` and `b₀ = 1`. -/
theorem exists_Ioo_not_analyticOnNhd_of_solution (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    (hsol : Nonempty (NavierStokesR3.Reduction.GlobalSolution ν 0 fun x ↦ u (T, x))) :
    ∃ a b : ℝ, T ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ (p' : PressureField) (f' : VelocityField),
      IsForce ν u p' f' → ∀ t ∈ Ioo a b, ¬ AnalyticOnNhd ℝ (fun x : Space ↦ f' (t, x)) univ :=
  (isForce_of_candidate hc).exists_Ioo_not_analyticOnNhd hT.1 le_rfl
    (fun t _ ↦ hasCompactSupport_slice hc.force_support.1 t)
    (hc.not_gradient_of_solution hν hT hsol)

/-- **After a time of rest: an open interval of times at which no force of the velocity is
analytic in space, for any pressure.** Let `(u, p, f, K)` have the properties of Theorem 1.1 at
a viscosity `ν > 0`, and let the flow be at rest at a time `T` with `0 ≤ T < 1`. Then there are
`a < b` with `T ≤ a` and `b ≤ 1` such that for EVERY force `f'` of the same velocity `u` at the
same viscosity, with any pressure `p'` (`IsForce ν u p' f'`: the pressure is smooth on
`[0, 1) × ℝ³`, the force is smooth on space-time, and the equation holds at the times
`0 < t < 1`), and every time `t` with `a < t < b`, the function `x ↦ f' (t, x)` is not
real-analytic on `ℝ³`. The interval does not depend on the pressure.

The time `T = 0` qualifies for every such flow (`exists_Ioo_not_analyticOnNhd_of_candidate`).
The interval is not located further in `(T, 1)`. Nothing is said about the times close to one
unless the flow is at rest at a time close to one. Analyticity is in the space variable, on all
of `ℝ³`, at one time.

Why it matters: for the velocity of a flow of Theorem 1.1 at a viscosity `ν > 0`, a change of
the pressure does not give a force that is real-analytic in space on `ℝ³` at every time before
time one. The companions of `NavierStokes.AnalyticForce.Theorem` change the velocity.

Proof idea: from a state of rest the unforced equations have a global solution
(`NavierStokesR3.Reduction.nonempty_globalSolution_of_rest`), so
`exists_Ioo_not_analyticOnNhd_of_solution` applies. -/
theorem exists_Ioo_not_analyticOnNhd (hν : 0 < ν) (hc : CandidateProperties ν u p f K) {T : ℝ}
    (hT : T ∈ Ico (0 : ℝ) 1) (hrest : ∀ x : Space, u (T, x) = 0) :
    ∃ a b : ℝ, T ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ (p' : PressureField) (f' : VelocityField),
      IsForce ν u p' f' → ∀ t ∈ Ioo a b, ¬ AnalyticOnNhd ℝ (fun x : Space ↦ f' (t, x)) univ :=
  exists_Ioo_not_analyticOnNhd_of_solution hν hc hT
    (NavierStokesR3.Reduction.nonempty_globalSolution_of_rest ν hrest)

/-- **For every flow of Theorem 1.1: an open interval of times before time one at which no force
of the velocity is analytic in space, for any pressure.** Let `(u, p, f, K)` have the properties
of Theorem 1.1 at a viscosity `ν > 0`. Then there are `a < b` with `0 ≤ a` and `b ≤ 1` such that
for EVERY force `f'` of the same velocity `u` at the same viscosity, with any pressure `p'`
(`IsForce ν u p' f'`), and every time `t` with `a < t < b`, the function `x ↦ f' (t, x)` is not
real-analytic on `ℝ³`. The interval does not depend on the pressure. This is
`exists_Ioo_not_analyticOnNhd` at the time `T = 0`, at which the flow is at rest. The interval
is not located further in `(0, 1)`.

Why it matters: it needs no hypothesis beyond the properties of Theorem 1.1 and `ν > 0`.

Proof idea: a flow of Theorem 1.1 starts from rest, so `exists_Ioo_not_analyticOnNhd` applies
at the time `T = 0`. -/
@[answers analytic : all]
theorem exists_Ioo_not_analyticOnNhd_of_candidate (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ (p' : PressureField) (f' : VelocityField),
      IsForce ν u p' f' → ∀ t ∈ Ioo a b, ¬ AnalyticOnNhd ℝ (fun x : Space ↦ f' (t, x)) univ :=
  exists_Ioo_not_analyticOnNhd hν hc ⟨le_rfl, zero_lt_one⟩ hc.zero_initial_velocity

/-! ## A converse at a fixed time -/

/-- **The gradient of the potential of a force is absorbed by the pressure.** If `f` is a force
of the velocity `u` with the pressure `p` at viscosity `ν`, then `f - ∇ (potential f)` is a force
of `u` with the pressure `p - potential f` at the same viscosity.

Why it matters: at a time at which the force is the gradient of its potential, the new force
vanishes; this gives the converse direction of the criterion at a fixed time.
Proof idea: the residual contains the pressure only through its gradient, and the potential of
a smooth force is smooth. -/
theorem IsForce.sub_potential (h : IsForce ν u p f) :
    IsForce ν u (fun z ↦ p z - potential f z)
      (fun z ↦ f z - potentialForce (potential f) z) := by
  have hψ : ContDiff ℝ ∞ (potential f) := contDiff_potential h.force_smooth
  refine ⟨h.pressure_smooth.sub hψ.contDiffOn,
    h.force_smooth.sub (NavierStokesR3.Reduction.potentialForce_contDiff hψ), fun t ht x ↦ ?_⟩
  rw [NavierStokesR3.Reduction.residual_sub_potential ν u
    ((h.pressure_smooth.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).differentiable (by simp) x)
    ((hψ.comp (contDiff_prodMk_right t)).differentiable (by simp) x), h.navier_stokes t ht x]

/-- **At a time at which one force has a slice with compact support, a force that is analytic in
space exists exactly when the curl vanishes at that time.** Let `f₀` be a force of the velocity
`u` at viscosity `ν`, with a pressure `p₀`, and let `0 < t < 1` be a time at which the slice
`x ↦ f₀ (t, x)` has compact support. Then the velocity `u` has a force `f`, with some pressure
`p`, whose slice `x ↦ f (t, x)` is real-analytic on `ℝ³`, if and only if the spatial curl of `f₀`
vanishes at every point of the time `t`. In that case the force `f₀ - ∇ (potential f₀)` of the
pressure `p₀ - potential f₀` vanishes at the time `t`.

Why it matters: at a fixed time the criterion of `NavierStokes.AnalyticForce.Slice` is exact:
the vanishing of the curl is necessary and sufficient.

Proof idea: one direction is `IsForce.spatialCurl_eq_zero_of_analyticOnNhd`. For the other, a
force without curl at the time `t` is the gradient of its potential at that time
(`pressureGradient_potential`), so the force of `IsForce.sub_potential` is zero at that time,
and the zero function is analytic. -/
theorem IsForce.exists_analyticOnNhd_iff {p₀ : PressureField} {f₀ : VelocityField}
    (h₀ : IsForce ν u p₀ f₀) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : HasCompactSupport fun x : Space ↦ f₀ (t, x)) :
    (∃ (p : PressureField) (f : VelocityField), IsForce ν u p f ∧
        AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ) ↔
      ∀ x : Space, spatialCurl f₀ (t, x) = 0 := by
  refine ⟨fun ⟨p, f, h, ha⟩ x ↦ h₀.spatialCurl_eq_zero_of_analyticOnNhd h ht hs ha x,
    fun hcurl ↦ ⟨_, _, h₀.sub_potential, ?_⟩⟩
  have hzero : (fun x : Space ↦ f₀ (t, x) - potentialForce (potential f₀) (t, x)) =
      fun _ ↦ 0 := funext fun x ↦ sub_eq_zero.2 (pressureGradient_potential
    ((h₀.force_smooth.comp (contDiff_prodMk_right t)).differentiable (by simp)) hcurl x).symm
  rw [hzero]
  exact analyticOnNhd_const

/-- **For a flow of Theorem 1.1: a force of the velocity that is analytic in space at a time
exists exactly when the curl of the force vanishes at that time.** Let `(u, p, f, K)` have the
properties of Theorem 1.1 at a viscosity `ν`, and let `0 < t < 1`. Then the velocity `u` has a
force `f'`, with some pressure `p'`, whose slice `x ↦ f' (t, x)` is real-analytic on `ℝ³`, if
and only if the spatial curl of `f` vanishes at every point of the time `t`.

Why it matters: for the velocity of a flow of Theorem 1.1 the question at a fixed time is
decided by the curl of the force of the flow at that time.

Proof idea: `IsForce.exists_analyticOnNhd_iff` for the force of the flow, whose slices in space
have compact support. -/
@[answers analytic : all]
theorem exists_analyticOnNhd_iff (hc : CandidateProperties ν u p f K) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ (p' : PressureField) (f' : VelocityField), IsForce ν u p' f' ∧
        AnalyticOnNhd ℝ (fun x : Space ↦ f' (t, x)) univ) ↔
      ∀ x : Space, spatialCurl f (t, x) = 0 :=
  (isForce_of_candidate hc).exists_analyticOnNhd_iff ht
    (hasCompactSupport_slice hc.force_support.1 t)

/-! ## An analytic force at the point `(1, 0)` would give an unforced local singularity -/

section LocalSingularity

variable {p₀ : PressureField} {f₀ : VelocityField}

/-- **A force that is analytic at the point `(1, 0)`, for any pressure, would give an unforced
local singularity.** Let `(u, p₀, f₀, K)` have the properties of Theorem 1.1 at a viscosity `ν`.
Suppose that the spatial curl of `f₀` is flat at `(1, 0)` and that the speed is unbounded on
every backward parabolic cylinder below `(1, 0)`. If some force `f` of the velocity `u`, with any
pressure `p`, is real-analytic at `(1, 0)` as a function of `(t, x)`, then there is `0 < ρ ≤ 1`
such that `u` with the pressure `p₀ - potential f₀` is an unforced local singularity on the
backward parabolic cylinder of radius `ρ` below `(1, 0)`
(`NavierStokesR3.Reduction.LocalSingularity`): there the fields are smooth and solve the
equations without force, the energy in the ball is bounded, and the speed is unbounded. No
such force is exhibited here. For the velocities that
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers there is none
(`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`), and the conclusion is false for them with
every pressure. These results do not decide whether some velocity with the properties of
Theorem 1.1 has such a force.

Why it matters: it ties the question of an analytic force to the equations without force. A
force that is real-analytic at `(1, 0)`, for any pressure, would make the velocity a solution
of the unforced equations with unbounded speed on a cylinder below `(1, 0)`.

Proof idea: an analytic force makes the curl of `f₀` vanish at the points `(t, x)` with
`1 - r < t < 1` and `‖x‖ < r` (`spatialCurl_eq_zero_of_analyticAt`). On the cylinder of radius
`min r 1` the force `f₀` is then the gradient of `potential f₀`, and
`CandidateProperties.localSingularity_of_gradient` gives the conclusion. -/
theorem localSingularity_of_analyticAt (hc : CandidateProperties ν u p₀ f₀ K)
    (hflat : FlatAt (spatialCurl f₀) ((1 : ℝ), (0 : Space)))
    (hunb : ∀ ρ : ℝ, 0 < ρ → ∀ M : ℝ, ∃ w ∈ cylinder ((1 : ℝ), (0 : Space)) ρ, M < ‖u w‖)
    {p : PressureField} {f : VelocityField} (h : IsForce ν u p f)
    (ha : AnalyticAt ℝ f ((1 : ℝ), (0 : Space))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      LocalSingularity ν u (fun z ↦ p₀ z - potential f₀ z) ((1 : ℝ), (0 : Space)) ρ := by
  -- an analytic force makes the curl of `f₀` vanish for `1 - r < t < 1` and `‖x‖ < r`
  obtain ⟨r, hr0, hcurl⟩ :=
    spatialCurl_eq_zero_of_analyticAt (isForce_of_candidate hc) hflat h ha
  have hρ : 0 < min r 1 := lt_min hr0 one_pos
  have hρ1 : min r 1 ≤ 1 := min_le_right _ _
  -- on the cylinder of radius `min r 1` it remains to see that `f₀` is the gradient of its
  -- potential; the older library then gives the unforced local singularity
  refine ⟨min r 1, hρ, hρ1, hc.localSingularity_of_gradient hρ hρ1
    (contDiff_potential hc.force_smooth).contDiffOn (fun w hw ↦ ?_) hunb⟩
  -- the times of the cylinder are later than `1 - r`
  have ht : 1 - r < w.1 := by
    have h1 : (1 : ℝ) - min r 1 ^ 2 < w.1 := hw.1.1
    have h2 : min r 1 ^ 2 ≤ min r 1 := by nlinarith
    linarith [min_le_left r 1]
  -- the curl vanishes on the ball of radius `min r 1` at such a time, and the ball is convex
  exact (pressureGradient_potential_of_convex (convex_ball (0 : Space) (min r 1))
    Metric.isOpen_ball (Metric.mem_ball_self hρ)
    ((hc.force_smooth.comp (contDiff_prodMk_right w.1)).differentiable (by simp)).differentiableOn
    (fun y hy ↦ hcurl w.1 y ht hw.1.2
      ((mem_ball_zero_iff.1 hy).trans_le (min_le_left r 1))) hw.2).symm

/-- **For a flow of Theorem 1.1 with `RefinedProperties`: a force that is analytic at the point
`(1, 0)`, for any pressure, would give an unforced local singularity.** Let `(u, p₀, f₀, K)` have
the properties of Theorem 1.1 at a viscosity `ν` and `NavierStokesR3.RefinedProperties`. For
EVERY pressure `p` and force `f` of the same velocity (`IsForce ν u p f`): if `f` is
real-analytic at `(1, 0)` as a function of `(t, x)`, then `u` with the pressure
`p₀ - potential f₀` is an unforced local singularity on a backward parabolic cylinder below
`(1, 0)`. No such pair `(p, f)` is exhibited here. For the velocities that
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers there is none
(`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`). These results do not decide whether
some velocity with the properties of Theorem 1.1 has such a pair; the gap hypotheses have not
been established for the flow that `NavierStokesR3.breakdown_refined` selects, so these
results do not settle that flow. In print a force that vanishes on such a cylinder is excluded
for the construction of the paper, conditionally (see the module docstring and
`NavierStokesR3.ProblemStatement.CandidateProperties.localSingularity_of_gradient`).

Why it matters: `RefinedProperties` gives the two hypotheses of `localSingularity_of_analyticAt`,
and `NavierStokesR3.breakdown_refined` gives a flow with these properties for every `ν > 0`.

Proof idea: the force is flat at `(1, 0)`, so its spatial curl is flat there
(`NavierStokes.ForceCurl.flatAt_spatialCurl`), and the speed is unbounded on every cylinder
below `(1, 0)` (`NavierStokesR3.RefinedProperties.unbounded_cylinder`). -/
@[answers analytic force unforced : family]
theorem localSingularity_of_analyticAt_of_refined (hc : CandidateProperties ν u p₀ f₀ K)
    (hr : NavierStokesR3.RefinedProperties u p₀ f₀) {p : PressureField} {f : VelocityField}
    (h : IsForce ν u p f) (ha : AnalyticAt ℝ f ((1 : ℝ), (0 : Space))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      LocalSingularity ν u (fun z ↦ p₀ z - potential f₀ z) ((1 : ℝ), (0 : Space)) ρ :=
  localSingularity_of_analyticAt hc
    (ForceCurl.flatAt_spatialCurl hc.force_smooth.contDiffAt hr.force_flat)
    hr.unbounded_cylinder h ha

/-- **The instance for every positive viscosity.** For every viscosity `ν > 0` there are fields
`(u, p₀, f₀, K₀)` with the properties of Theorem 1.1, without a global smooth solution of bounded
energy for `f₀` from rest, and with `NavierStokesR3.RefinedProperties`, such that for EVERY
pressure `p` and force `f` of the same velocity (`IsForce ν u p f`): if `f` is real-analytic at
`(1, 0)` as a function of `(t, x)`, then `u` with the pressure `p₀ - potential f₀` is an unforced
local singularity on a backward parabolic cylinder below `(1, 0)`. This is
`localSingularity_of_analyticAt_of_refined` for the flow of
`NavierStokesR3.breakdown_refined`. It is not shown in Lean that such a pair `(p, f)` exists
for this flow, or that none exists: the gap hypotheses of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, which exclude it, have not been established
for the schedule of this flow.

Why it matters: it shows that the hypotheses on the flow can be met for every `ν > 0`. It does
not show that the premise on the force can be met.
Proof idea: apply `localSingularity_of_analyticAt_of_refined` to the fields of
`NavierStokesR3.breakdown_refined`. -/
theorem breakdown_localSingularity_of_analyticAt (ν : ℝ) (hν : 0 < ν) :
    ∃ (u : VelocityField) (p₀ : PressureField) (f₀ : VelocityField) (K₀ : Set Space),
      CandidateProperties ν u p₀ f₀ K₀ ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f₀) ∧
      NavierStokesR3.RefinedProperties u p₀ f₀ ∧
      ∀ (p : PressureField) (f : VelocityField), IsForce ν u p f →
        AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) →
          ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ LocalSingularity ν u (fun z ↦ p₀ z - potential f₀ z)
            ((1 : ℝ), (0 : Space)) ρ := by
  obtain ⟨u, p₀, f₀, K₀, h₀, hno, hr⟩ := NavierStokesR3.breakdown_refined ν hν
  exact ⟨u, p₀, f₀, K₀, h₀, hno, hr, fun p f h ha ↦
    localSingularity_of_analyticAt_of_refined h₀ hr h ha⟩

end LocalSingularity

end NavierStokes.AnalyticForce
