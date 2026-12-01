/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Gauge
import NavierStokes.Quantitative.Theorem
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# The curl of a force that is analytic at the point `(1, 0)`, for every pressure

## Motivation

Question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`): can some pressure give the velocity of a blowup a
force that is real-analytic at the singular point `(1, 0)`? Changing the pressure changes the
force by a gradient for `0 < t < 1`, so a statement about one force is not yet a statement
about the others. This module proves what holds for every smooth pressure (the class
`IsForce`). It also serves question `force` (Hou's second question, "Where does the blowup need
the force, and can the force be removed?"): it says which part of the force is a property of
the velocity alone.

## The idea

Let `f₀` be a force of a velocity `u` at a viscosity `ν` with a pressure `p₀`, before time one;
a flow with the properties of Theorem 1.1 gives one. If `f` is a force of the same velocity with
another pressure `p`, then `f = f₀ + ∇ (p - p₀)` at the times `0 < t < 1`. So the force depends
on the pressure. Its curl in space, at the times `0 < t < 1`, does not: the curl of a gradient
vanishes. No support or energy hypothesis is asked of the pair `(p, f)`. In Lean the two
hypotheses are `IsForce ν u p₀ f₀` and `IsForce ν u p f`.

Suppose that the spatial curl of `f₀` is flat at the point `(1, 0)`: all its derivatives in
`(t, x)`, of every order, vanish there (`NavierStokes.FlatAt`). This holds when `f₀` itself is
flat at `(1, 0)`. The statements do not assume that the point is a singular point of the flow;
in the two instances it is. The curls of `f` and `f₀` are smooth and agree before time one, so
the spatial curl of `f` is flat at `(1, 0)` too. If `f` is real-analytic at `(1, 0)`, as a
function of `(t, x)`, its curl is real-analytic and flat there, so it vanishes on a
neighbourhood of `(1, 0)`. Then the spatial curl of `f₀` vanishes at every point `(t, x)` with
`1 - r < t < 1` and `‖x‖ < r`, for some `r > 0`.

The general statements ask less than the properties of Theorem 1.1: `IsForce ν u p f` says
that the pressure is smooth on `[0, 1) × ℝ³`, the force is smooth on space-time, and the equation
holds for `0 < t < 1`. No support, energy bound or blowup of the velocity is used.

## Main results

All statements are for every viscosity and for all fields with the stated properties, except
the two instances at the end.

* **definition** `NavierStokes.AnalyticForce.IsForce ν u p f`: `f` is a force of the velocity
  `u` with the pressure `p` at viscosity `ν` before time one.
* **general lemma** `NavierStokes.AnalyticForce.flatAt_of_eqOn_of_mem_closure`: if two smooth
  functions on a real normed space agree on an open set and one is flat at a point of the closure of
  that set, so is the other.
* **all** `NavierStokes.AnalyticForce.IsForce.sub_eq_pressureGradient`: if `f₀` with `p₀` and
  `f` with `p` are forces of one velocity, then `f (t, x) - f₀ (t, x) = ∇ (p - p₀) (t, x)` for
  `0 < t < 1`.
* **all** `NavierStokes.AnalyticForce.IsForce.spatialCurl_eq`: so `f` and `f₀` have the same
  spatial curl at the times `0 < t < 1`.
* **all** `NavierStokes.AnalyticForce.IsForce.flatAt_spatialCurl`: if the spatial curl of `f₀`
  is flat at a point `z₀` with time coordinate in `[0, 1]`, the spatial curl of `f` is flat at
  `z₀`.
* **all** `NavierStokes.AnalyticForce.spatialCurl_eventuallyEq_zero_of_analyticAt`: the
  reduction. If the spatial curl of `f₀` is flat at `(1, 0)` and `f` is real-analytic at
  `(1, 0)`, the spatial curl of `f` vanishes on a neighbourhood of `(1, 0)`.
* **all** `NavierStokes.AnalyticForce.spatialCurl_eq_zero_of_analyticAt`: then the spatial
  curl of `f₀` vanishes at the points `(t, x)` with `1 - r < t < 1` and `‖x‖ < r`, for some
  `r > 0`.
* **all** `NavierStokes.AnalyticForce.not_analyticAt_of_spatialCurl_ne_zero`: the
  contrapositive. If the spatial curl of `f₀` is flat at `(1, 0)` and is not zero at points
  `z l` with time coordinate less than `1`, for infinitely many `l`, and `z l → (1, 0)`, then `f`
  is not real-analytic at `(1, 0)`.
* **construction** `NavierStokes.AnalyticForce.breakdown_curl_of_analyticAt`: an instance. The
  fields of `NavierStokesR3.breakdown_refined` satisfy the hypotheses on `(u, p₀, f₀, K₀)`, at
  every viscosity `ν > 0`, so the two conclusions hold for every pressure `p` and force `f` of
  their velocity (`IsForce`) with `f` real-analytic at `(1, 0)`. The statement is existential:
  one flow for each `ν > 0`, the witness of that theorem.
* **construction** `NavierStokes.AnalyticForce.breakdown_quantitative_curl_of_analyticAt`: a
  second instance, for the named velocity of `NavierStokesR3.breakdown_quantitative`, with
  every force that gives the velocity and the pressure of that construction the properties of
  Theorem 1.1 as `f₀`, and every pressure and force of the same velocity as `(p, f)`. The
  statement is existential in the schedule: one schedule for each lower bound and each gap
  function, the witness of that theorem.

## Relations

Used here. The facts about the spatial curl that do not involve two forces are those of
`NavierStokes.ForceCurl` (`NavierStokes/ForceCurl/Gauge.lean`) and are not proved again here.
At a point where the spatial slice of a pressure is `C²`, its gradient has zero curl, and adding
that gradient to a field does not change the curl of the field
(`spatialCurl_pressureGradient`, `spatialCurl_add_pressureGradient`). The curl of a field that
is smooth at a point and flat there is flat there (`flatAt_spatialCurl`), and the curl of a
field that is real-analytic at a point is real-analytic there (`analyticAt_spatialCurl`). From
the older library: a function that is flat and real-analytic at a point vanishes near it
(`NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt`), a smooth function that vanishes on an
open set is flat on its closure (`NavierStokes.flatAt_of_mem_closure`), and the two flows of
the instances (`NavierStokesR3.breakdown_refined`, `NavierStokesR3.breakdown_quantitative`).

Generalized here. `NavierStokes/ForceCurl/Gauge.lean` also compares two forces that both give
the velocity the properties of Theorem 1.1 (`spatialCurl_eq_of_candidate`, and
`flatAt_spatialCurl_congr_of_candidate` at the point `(1, 0)`). This file compares two forces of
the class `IsForce`, which has no compact set, no energy bound and no blowup:
`IsForce.spatialCurl_eq` compares the curls for `0 < t < 1`, and `IsForce.flatAt_spatialCurl`
transfers flatness at every point with time coordinate in `[0, 1]`. The two statements of that
file for flows of Theorem 1.1 follow from these through `isForce_of_candidate`, the second one
at the point `(1, 0)`; `NavierStokes.AnalyticForce.Relations` proves both links. The invariance
under the pressure is also `NavierStokes.ForceCurl.spatialCurl_residual_congr`, for the
residuals of one velocity with two pressures.

Used later. `NavierStokes.AnalyticForce.Slice` uses `IsForce` and `IsForce.spatialCurl_eq` at
one time; `NavierStokes.AnalyticForce.Potential` uses `spatialCurl_eq_zero_of_analyticAt` for
the reduction to a local singularity; `NavierStokes.AnalyticForce.Gaps` uses it against the
lower bound of the curl for the schedules with gaps; `NavierStokes.AnalyticForce.Theorem` uses
`flatAt_of_eqOn_of_mem_closure` for the force of a companion.

## What stays open

This is a reduction, not an obstruction. No lower bound for the curl of a force is proved here,
and no point is exhibited at which the curl of a force of Theorem 1.1 is not zero. The theorems
say: for a velocity that has one force whose spatial curl is flat at `(1, 0)`, a force that is
real-analytic at `(1, 0)`, for any pressure, would make the curl of every force of the same
velocity vanish near the point `(1, 0)` before time one. No pair `(p, f)` with a force that is
real-analytic at `(1, 0)` is exhibited here for a flow of Theorem 1.1. For the velocities that
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers there is none. These are the
velocities of the construction, rescaled to a viscosity `ν > 0`, for a cutoff schedule `a` with
all hypotheses of that theorem: the properties of Theorem 1.1 at viscosity one with a flat
force (`Flow`), one fixed `γ > 2` with `γ a_J ≤ a_(J+1)` for every `J`, and the stage
thresholds `2^(N J) ≤ a_J` of that `γ`. The theorem bounds the curl of their force from below at
one point, with `0 < t < 1`, of every band `n` with `3 a₀ < 2^(n+1)`, for every pressure that
gives the velocity the properties of Theorem 1.1, so no such force is real-analytic at
`(1, 0)`; and for a force in the sense of `IsForce`, `spatialCurl_eq_zero_of_analyticAt` would
make that curl vanish near `(1, 0)` before time one, against the lower bound
(`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`, in `NavierStokes.AnalyticForce.Gaps`). For
those velocities, at the viscosity `ν` of the rescaling, the reductions of this file are
implications with a false premise. These results do not decide whether some velocity with the
properties of Theorem 1.1 has a force in the sense of `IsForce` that is real-analytic at
`(1, 0)` as a function of `(t, x)`. The gap hypotheses have not been established for the flow
that `NavierStokesR3.breakdown_refined` selects, so these results do not settle that flow.

In print: by Corollary 2.3 of Constantin, Ignatova and Vicol the force of a suitable weak
solution with their conditions (1.5), (1.7), (1.8) and a singular terminal point violates their
condition (1.6) and does not vanish identically on any cylinder below the point; and Theorem 1
of Ingimarson, Kukavica and Xu gives regularity at the terminal point, for a suitable weak
solution that is smooth inside the cylinder, with a force bounded in `C²` in space, the same
bounds for the angular mean with `0 < h < 1/2` and an exactly axisymmetric core, when the curl
of the force is invariant under the rotations about the axis on the cylinder, in particular
when it vanishes there. That the construction of the paper has these properties is recorded in
Appendix A of the first paper; it is not proved in Lean, and neither theorem is. Both theorems
are for the pressures of their class of solutions; `IsForce` admits every smooth pressure. The
statements of this file are the elementary part of such an argument. The premise of
`not_analyticAt_of_spatialCurl_ne_zero`, a sequence of points with nonzero curl that tends to
`(1, 0)`, is not established in this file for any flow; the lower bound of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` gives such points for the schedules that it
covers.

The hypothesis `AnalyticAt ℝ f (1, 0)` is analyticity in `(t, x)` together, on a full
neighbourhood of the point `(1, 0)`. That neighbourhood contains times after time one, where
the properties of Theorem 1.1 ask only that the force is smooth with compact support. Nothing
is proved here for a force with Gevrey bounds; for a force that is analytic in space at one
fixed time see `NavierStokes.AnalyticForce.Slice`. A converse, from the vanishing of the curl of
`f₀` near `(1, 0)` before the singular time to a pressure whose force is real-analytic at
`(1, 0)`, is not proved.

The two instances show that the hypotheses on the first triple, the properties of Theorem 1.1
and a force that is flat at `(1, 0)`, can be met. They do not show that the premise on the second
pair, a force that is real-analytic at `(1, 0)`, can be met: no such pair is exhibited. In the
second instance a force that gives the fields of the construction, with the pressure of the
construction, the properties of Theorem 1.1 is not real-analytic at `(1, 0)`
(`NavierStokesR3.QuantitativeProperties.force_not_analytic`).

## Implementation notes

`IsForce.spatialCurl_eq` is `IsForce.sub_eq_pressureGradient` followed by
`NavierStokes.ForceCurl.spatialCurl_add_pressureGradient`; it also follows from
`NavierStokes.ForceCurl.spatialCurl_residual_congr`, the invariance for the residuals of one
velocity with two pressures. `IsForce.flatAt_spatialCurl` is `flatAt_of_eqOn_of_mem_closure` for
the two curls, which are smooth and agree at the times `0 < t < 1`. That lemma states once, for
two functions, what `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate` and
`NavierStokes.StageWindow.flatAt_of_candidate` prove for two forces of Theorem 1.1. Its proof is
that of the first: the difference is smooth and vanishes on the open set, so it is flat on the
closure (`NavierStokes.flatAt_of_mem_closure`), and flatness passes to sums
(`NavierStokes.ForceCurl.flatAt_add`). `AnalyticCompanion.flatAt_force` of
`NavierStokes.AnalyticForce.Theorem` uses it too.

## References

* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Corollary 2.3.
* B. Ingimarson, I. Kukavica and Q. Xu, *Regularity of asymptotically axisymmetric
  Navier-Stokes flows with rotationally invariant curl of the force*,
  [arXiv:2610.25531v1](https://arxiv.org/abs/2610.25531v1). Theorem 1.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokesR3.ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient)
open NavierStokes.SpatialCurl (spatialCurl)

/-! ## Flatness on the closure of a set where two functions agree -/

/-- **Flatness passes between smooth functions that agree on an open set.** Let `g₁` and `g₂` be
smooth functions on a real normed space that agree on an open set `U`. If all derivatives of
`g₁` vanish at a point of the closure of `U`, so do all derivatives of `g₂`.

Why it matters: the spatial curls of two forces of one velocity agree for `0 < t < 1`, and the
singular point lies on the boundary of that set; this lemma carries flatness to the boundary.
Proof idea: the difference is smooth and vanishes on `U`, so it is flat on the closure of `U`,
and a sum of two flat functions is flat. -/
@[answers analytic : lemma]
theorem flatAt_of_eqOn_of_mem_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : E → F} (h₁ : ContDiff ℝ ∞ g₁)
    (h₂ : ContDiff ℝ ∞ g₂) {U : Set E} (hU : IsOpen U) (heq : ∀ x ∈ U, g₂ x = g₁ x) {x₀ : E}
    (hx : x₀ ∈ closure U) (hflat : FlatAt g₁ x₀) : FlatAt g₂ x₀ := by
  have hsub : ContDiff ℝ ∞ (g₂ - g₁) := h₂.sub h₁
  have hsum := ForceCurl.flatAt_add hsub.contDiffAt h₁.contDiffAt
    (flatAt_of_mem_closure hsub hU (fun x hxU ↦ sub_eq_zero.2 (heq x hxU)) hx) hflat
  rwa [sub_add_cancel] at hsum

/-! ## Two forces of one velocity -/

section Force

variable {ν : ℝ} {u : VelocityField} {p₀ p : PressureField} {f₀ f : VelocityField}

/-- `f` is a force of the velocity `u` with the pressure `p` at viscosity `ν` before time one:
the pressure is smooth on `[0, 1) × ℝ³`, the force is smooth on space-time, and the equation
holds at the times `0 < t < 1`. Nothing is asked of the velocity beyond the equation: no
smoothness, no divergence condition, no support, no energy bound, no blowup. A flow with the
properties of Theorem 1.1 gives one (`isForce_of_candidate`). -/
structure IsForce (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField) :
    Prop where
  /-- The pressure is smooth on `[0, 1) × ℝ³`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  /-- The force is smooth on space-time. -/
  force_smooth : ContDiff ℝ ∞ f
  /-- The momentum equation holds at the times `0 < t < 1`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)

/-- The force of a flow with the properties of Theorem 1.1 is a force of its velocity with its
pressure. -/
theorem isForce_of_candidate {K : Set Space} (h : CandidateProperties ν u p f K) :
    IsForce ν u p f :=
  ⟨h.pressure_smooth, h.force_smooth, h.navier_stokes⟩

/-- **Two forces of one velocity differ by a pressure gradient.** If `f₀` with the pressure
`p₀` and `f` with the pressure `p` are forces of the velocity `u` at viscosity `ν`, then
`f (t, x) - f₀ (t, x)` is the gradient in space of `p - p₀` at `(t, x)`, for `0 < t < 1` and
every `x`.

Why it matters: it says exactly how the force depends on the pressure.
Proof idea: both forces are the residual of the velocity with their pressure, and the residual
contains the pressure only through its gradient. -/
theorem IsForce.sub_eq_pressureGradient (h₀ : IsForce ν u p₀ f₀) (h : IsForce ν u p f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    f (t, x) - f₀ (t, x) = pressureGradient (p - p₀) t x := by
  have hp₀ : DifferentiableAt ℝ (fun y : Space ↦ p₀ (t, y)) x :=
    (h₀.pressure_smooth.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).differentiable (by simp) x
  have hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x :=
    (h.pressure_smooth.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).differentiable (by simp) x
  rw [← h.navier_stokes t ht x, ← h₀.navier_stokes t ht x,
    NavierStokesR3.ResidualLine.pressureGradient_sub hp hp₀]
  unfold navierStokesResidual
  abel

/-- **At the times `0 < t < 1` the curl of the force does not depend on the pressure.** Two forces
`f₀` and `f` of one velocity at one viscosity, with any pressures, have the same spatial curl at
every point `(t, x)` with `0 < t < 1`: at the time `t` the force `f` is `f₀` plus the gradient of
`p - p₀`, and adding a gradient does not change the curl
(`NavierStokes.ForceCurl.spatialCurl_add_pressureGradient`).

This is the statement of `NavierStokes.ForceCurl.spatialCurl_eq_of_candidate` for the larger
class `IsForce`: nothing is asked of the velocity beyond the equation, and no compact set,
energy bound or blowup enters. That statement is the case in which both forces give the
velocity the properties of Theorem 1.1, each with its pressure and its compact set
(`isForce_of_candidate`). The invariance itself is
`NavierStokes.ForceCurl.spatialCurl_residual_congr`, for the residuals of one velocity with two
pressures whose spatial slices are `C²` at the point; this statement is its form for two
forces.

Why it matters: at the times `0 < t < 1` the curl of the force is a property of the velocity
alone, so statements about it hold for every pressure.
Proof idea: the two forces differ by the gradient of `p - p₀` (`sub_eq_pressureGradient`), and
adding a gradient does not change the curl. -/
@[answers analytic : all]
theorem IsForce.spatialCurl_eq (h₀ : IsForce ν u p₀ f₀) (h : IsForce ν u p f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) : spatialCurl f (t, x) = spatialCurl f₀ (t, x) := by
  have hq : ContDiffAt ℝ 2 (fun y : Space ↦ (p - p₀) (t, y)) x :=
    ((ForceCurl.contDiff_slice_of_contDiffOn h.pressure_smooth ht).sub
      (ForceCurl.contDiff_slice_of_contDiffOn h₀.pressure_smooth ht)).contDiffAt
  -- at the time `t` the force `f` is `f₀` plus the gradient of `p - p₀`
  have hslice : spatialCurl f (t, x) =
      spatialCurl (fun z ↦ f₀ z + pressureGradient (p - p₀) z.1 z.2) (t, x) :=
    congrArg (fun A : Space → Space ↦ Core.SpatialCurl.curl A x) (funext fun y ↦
      eq_add_of_sub_eq' (h₀.sub_eq_pressureGradient h ht y))
  exact hslice.trans (ForceCurl.spatialCurl_add_pressureGradient f₀ hq)

/-- **The curl of every force of the velocity is flat where the curl of one force is flat.**
Let `f₀` and `f` be forces of one velocity at one viscosity, with any pressures, and let `z₀` be
a point of space-time with time coordinate in `[0, 1]`. If all derivatives in `(t, x)` of the
spatial curl of `f₀` vanish at `z₀`, then all derivatives of the spatial curl of `f` vanish at
`z₀`. So flatness of the curl of the force at such a point is a property of the velocity. It
holds when `f₀` itself is flat at `z₀` (`NavierStokes.ForceCurl.flatAt_spatialCurl`). Flatness
of `f` itself at `z₀` is not claimed.

This is the statement of `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate` for the
larger class `IsForce` and for every point with time coordinate in `[0, 1]`; that statement is
the case, at the point `(1, 0)`, in which both forces give the velocity the properties of
Theorem 1.1.

Why it matters: flatness of the curl at the singular point passes from the force of the
construction to the force of every other pressure.
Proof idea: the two curls are smooth and agree at the times `0 < t < 1`, whose closure contains
the point (`flatAt_of_eqOn_of_mem_closure`). -/
theorem IsForce.flatAt_spatialCurl (h₀ : IsForce ν u p₀ f₀) (h : IsForce ν u p f)
    {z₀ : SpaceTime} (hz₀ : z₀.1 ∈ Icc (0 : ℝ) 1) (hflat : FlatAt (spatialCurl f₀) z₀) :
    FlatAt (spatialCurl f) z₀ := by
  have hmem : z₀ ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := by
    rw [closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_univ]
    exact ⟨hz₀, mem_univ _⟩
  exact flatAt_of_eqOn_of_mem_closure (ForceCurl.contDiff_spatialCurl h₀.force_smooth)
    (ForceCurl.contDiff_spatialCurl h.force_smooth) (isOpen_Ioo.prod isOpen_univ)
    (fun w hw ↦ h₀.spatialCurl_eq h hw.1 w.2) hmem hflat

/-- **The reduction: the curl of an analytic force vanishes near the point `(1, 0)`, for every
pressure.** Let `f₀` be a force of the velocity `u` at viscosity `ν`, with a pressure `p₀`,
whose spatial curl is flat at the point `(1, 0)` (for example because `f₀` is flat there). Let
`f` be any force of the same velocity at the same viscosity, with any pressure `p`. If `f` is
real-analytic at `(1, 0)`, as a function of `(t, x)`, then the spatial curl of `f` vanishes on a
neighbourhood of `(1, 0)`.

This is a reduction. It does not show that such a force does not exist, and no lower bound for
a curl is proved.

Why it matters: it turns "some pressure gives an analytic force" into a statement about the curl,
which does not depend on the pressure at the times `0 < t < 1`.
Proof idea: the curl of `f` is flat at `(1, 0)` (`IsForce.flatAt_spatialCurl`) and real-analytic
there, and a function that is flat and real-analytic at a point vanishes near it. -/
@[answers analytic : all]
theorem spatialCurl_eventuallyEq_zero_of_analyticAt (h₀ : IsForce ν u p₀ f₀)
    (hflat : FlatAt (spatialCurl f₀) ((1 : ℝ), (0 : Space))) (h : IsForce ν u p f)
    (ha : AnalyticAt ℝ f ((1 : ℝ), (0 : Space))) :
    spatialCurl f =ᶠ[𝓝 ((1 : ℝ), (0 : Space))] fun _ ↦ 0 :=
  (h₀.flatAt_spatialCurl h ⟨zero_le_one, le_rfl⟩ hflat).eventuallyEq_zero_of_analyticAt
    (ForceCurl.analyticAt_spatialCurl ha)

/-- **The curl of the first force before time one.** Let `f₀` be a force of the velocity `u`
at viscosity `ν`, with a pressure `p₀`, whose spatial curl is flat at `(1, 0)`, and let `f` be
any force of the same velocity at the same viscosity, with any pressure. If `f` is
real-analytic at `(1, 0)`, there is `r > 0` such that the spatial curl of `f₀` vanishes at every
point `(t, x)` with `1 - r < t < 1` and `‖x‖ < r`.

Why it matters: this is the form that the later modules use; a lower bound for the curl of `f₀`
near `(1, 0)` contradicts it (`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`).
Proof idea: the curl of `f` vanishes on a ball around `(1, 0)`, and before time one it is the
curl of `f₀`. -/
theorem spatialCurl_eq_zero_of_analyticAt (h₀ : IsForce ν u p₀ f₀)
    (hflat : FlatAt (spatialCurl f₀) ((1 : ℝ), (0 : Space))) (h : IsForce ν u p f)
    (ha : AnalyticAt ℝ f ((1 : ℝ), (0 : Space))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ∀ x : Space, 1 - r < t → t < 1 → ‖x‖ < r →
      spatialCurl f₀ (t, x) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (spatialCurl_eventuallyEq_zero_of_analyticAt h₀ hflat h ha)
  refine ⟨min ε 1, lt_min hε one_pos, fun t x ht ht1 hx ↦ ?_⟩
  have ht0 : 0 < t := by linarith [min_le_right ε 1]
  have hd : dist ((t, x) : SpaceTime) ((1 : ℝ), (0 : Space)) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right, abs_lt]
    exact ⟨⟨by linarith [min_le_left ε 1], by linarith⟩, hx.trans_le (min_le_left ε 1)⟩
  rw [← h₀.spatialCurl_eq h ⟨ht0, ht1⟩ x]
  exact hball hd

/-- **The contrapositive: a curl that is not zero near the point `(1, 0)` excludes an analytic
force, for every pressure.** Let `f₀` be a force of the velocity `u` at viscosity `ν`, with a
pressure `p₀`, whose spatial curl is flat at `(1, 0)`. Suppose that the spatial curl of `f₀` is
not zero at `z l` for infinitely many `l`, along a sequence of points `z l` with time coordinate
less than `1` that tends to `(1, 0)`. Then no force `f` of the same velocity at the same
viscosity, with any pressure, is real-analytic at `(1, 0)`.

The hypothesis on the curl of `f₀` is not established here for any flow.

Why it matters: it is the form in which a lower bound for the curl excludes an analytic force
for every pressure.
Proof idea: the contrapositive of `spatialCurl_eventuallyEq_zero_of_analyticAt` along the
sequence. -/
@[answers analytic : all]
theorem not_analyticAt_of_spatialCurl_ne_zero (h₀ : IsForce ν u p₀ f₀)
    (hflat : FlatAt (spatialCurl f₀) ((1 : ℝ), (0 : Space))) (h : IsForce ν u p f)
    (z : ℕ → SpaceTime) (hz : Tendsto z atTop (𝓝 ((1 : ℝ), (0 : Space))))
    (hlt : ∀ l, (z l).1 < 1) (hne : ∃ᶠ l in atTop, spatialCurl f₀ (z l) ≠ 0) :
    ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) := by
  intro ha
  have hpos : ∀ᶠ y : SpaceTime in 𝓝 ((1 : ℝ), (0 : Space)), 0 < y.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds one_pos)
  refine hne ?_
  filter_upwards [hz.eventually (spatialCurl_eventuallyEq_zero_of_analyticAt h₀ hflat h ha),
    hz.eventually hpos] with l hl hl0
  exact not_not.2 ((h₀.spatialCurl_eq h ⟨hl0, hlt l⟩ (z l).2).symm.trans hl)

end Force

/-! ## Instances -/

/-- **An instance: the flow of `NavierStokesR3.breakdown_refined`.** For every viscosity
`ν > 0` there are a velocity `u`, a pressure `p₀`, a force `f₀` and a compact set `K₀` with the
properties of Theorem 1.1, without a global smooth solution of bounded energy for `f₀` from
rest, and with `NavierStokesR3.RefinedProperties` (in particular `f₀` is flat at `(1, 0)`),
such that the following holds for EVERY pressure `p` and force `f` of the same velocity `u`
(`IsForce ν u p f`: the pressure is smooth before time one, the force is smooth on space-time,
and the equation holds for `0 < t < 1`). If `f` is real-analytic at `(1, 0)`, then
the spatial curl of `f` vanishes on a neighbourhood of `(1, 0)`, and there is `r > 0` such that
the spatial curl of `f₀` vanishes at every point `(t, x)` with `1 - r < t < 1` and `‖x‖ < r`.

The statement is existential and does not name the fields. The proof takes them from
`NavierStokesR3.breakdown_refined`. It is not shown that a pair `(p, f)` with an analytic
force exists, or that none exists.

Why it matters: it shows that the hypotheses of the reduction on the first triple can be met
at every `ν > 0`.
Proof idea: the force of that flow is flat at `(1, 0)`, so its curl is flat there, and the two
general statements apply. -/
@[answers analytic : construction]
theorem breakdown_curl_of_analyticAt (ν : ℝ) (hν : 0 < ν) :
    ∃ (u : VelocityField) (p₀ : PressureField) (f₀ : VelocityField) (K₀ : Set Space),
      CandidateProperties ν u p₀ f₀ K₀ ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f₀) ∧
      NavierStokesR3.RefinedProperties u p₀ f₀ ∧
      ∀ (p : PressureField) (f : VelocityField),
        IsForce ν u p f → AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) →
          (spatialCurl f =ᶠ[𝓝 ((1 : ℝ), (0 : Space))] fun _ ↦ 0) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ∀ x : Space, 1 - r < t → t < 1 → ‖x‖ < r →
            spatialCurl f₀ (t, x) = 0 := by
  obtain ⟨u, p₀, f₀, K₀, h₀, hno, hr⟩ := NavierStokesR3.breakdown_refined ν hν
  exact ⟨u, p₀, f₀, K₀, h₀, hno, hr, fun p f h ha ↦
    ⟨spatialCurl_eventuallyEq_zero_of_analyticAt (isForce_of_candidate h₀)
        (ForceCurl.flatAt_spatialCurl h₀.force_smooth.contDiffAt hr.force_flat) h ha,
      spatialCurl_eq_zero_of_analyticAt (isForce_of_candidate h₀)
        (ForceCurl.flatAt_spatialCurl h₀.force_smooth.contDiffAt hr.force_flat) h ha⟩⟩

/-- **An instance with the fields named: the flows of
`NavierStokesR3.breakdown_quantitative`.** There is a constant `C ≥ 1` such that for every
natural number `lower` and every gap function `G` there is a schedule `a` of cutoff scales with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` for every `j`, such that the following
holds for every viscosity `ν > 0`, with `u = NavierStokesR3.scheduleVelocity ν a` and
`p₀ = NavierStokesR3.schedulePressure ν a`.

* Some force and some compact set give `(u, p₀)` the properties of Theorem 1.1.
* Every force `f₀` that gives `(u, p₀)` these properties, with any compact set, has
  `NavierStokesR3.QuantitativeProperties ν a₀ C u p₀ f₀`, and for EVERY pressure `p` and force
  `f` of the same velocity `u` (`IsForce ν u p f`): if `f` is
  real-analytic at `(1, 0)`, then the spatial curl of `f` vanishes on a neighbourhood of
  `(1, 0)`, and there is `r > 0` such that the spatial curl of `f₀` vanishes at every point
  `(t, x)` with `1 - r < t < 1` and `‖x‖ < r`.

The schedule and the constant are those of `NavierStokesR3.breakdown_quantitative`. The gaps
of the schedule are not used for the clause on the curl. For `p = p₀` and a force `f` that gives
the fields the properties of Theorem 1.1 the premise of that clause is false: such a force has
`QuantitativeProperties`, so it is not real-analytic at `(1, 0)`
(`NavierStokesR3.QuantitativeProperties.force_not_analytic`). The lower bounds in
`QuantitativeProperties` are for the force `f₀` and not for its curl. No lower bound for the
curl of `f₀` is proved.

Why it matters: it is the instance for a velocity that is named, with the pressure of the
construction.
Proof idea: every force that gives the fields the properties of Theorem 1.1 is flat at
`(1, 0)` (`QuantitativeProperties`), so the two general statements apply. -/
theorem breakdown_quantitative_curl_of_analyticAt :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      ∀ ν : ℝ, 0 < ν →
        (∃ (f₀ : VelocityField) (K₀ : Set Space),
          CandidateProperties ν (NavierStokesR3.scheduleVelocity ν a)
            (NavierStokesR3.schedulePressure ν a) f₀ K₀) ∧
        ∀ (f₀ : VelocityField) (K₀ : Set Space),
          CandidateProperties ν (NavierStokesR3.scheduleVelocity ν a)
            (NavierStokesR3.schedulePressure ν a) f₀ K₀ →
          NavierStokesR3.QuantitativeProperties ν (a 0) C (NavierStokesR3.scheduleVelocity ν a)
            (NavierStokesR3.schedulePressure ν a) f₀ ∧
          ∀ (p : PressureField) (f : VelocityField),
            IsForce ν (NavierStokesR3.scheduleVelocity ν a) p f →
            AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) →
              (spatialCurl f =ᶠ[𝓝 ((1 : ℝ), (0 : Space))] fun _ ↦ 0) ∧
              ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ∀ x : Space, 1 - r < t → t < 1 → ‖x‖ < r →
                spatialCurl f₀ (t, x) = 0 := by
  obtain ⟨C, hC, hall⟩ := NavierStokesR3.breakdown_quantitative
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, hν⟩ := hall lower G
  refine ⟨a, hlower, hG, hgap, fun ν hpos ↦ ⟨(hν ν hpos).1, fun f₀ K₀ h₀ ↦ ?_⟩⟩
  have hq := ((hν ν hpos).2 f₀ K₀ h₀).2
  exact ⟨hq, fun p f h ha ↦
    ⟨spatialCurl_eventuallyEq_zero_of_analyticAt (isForce_of_candidate h₀)
        (ForceCurl.flatAt_spatialCurl h₀.force_smooth.contDiffAt hq.refined.force_flat) h ha,
      spatialCurl_eq_zero_of_analyticAt (isForce_of_candidate h₀)
        (ForceCurl.flatAt_spatialCurl h₀.force_smooth.contDiffAt hq.refined.force_flat) h ha⟩⟩

end NavierStokes.AnalyticForce
