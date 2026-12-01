/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.Analytic
import NavierStokes.AnalyticForce.CurlReduction
import Questions.NavierStokes

/-!
# A force that is real-analytic in space at one time, for every pressure

## Motivation

Question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`), at one fixed time: what follows if a force of
the velocity of a flow of Theorem 1.1, with any smooth pressure, is real-analytic in space on
`ℝ³` at a time before time one? A flow with the properties of Theorem 1.1 has a force with
compact support. Another pressure for the same velocity changes the force by a gradient, and
the new force need not have compact support. This file proves the statement about the curl
that holds for every pressure, at one fixed time before time one.

## The idea

A real-analytic function with compact support on `ℝ³` is zero. So the force of a flow with the
properties of Theorem 1.1 is real-analytic in space only at the times at which it vanishes.
Another pressure for the same velocity changes the force by a gradient. Its curl in space is the
curl of the old force. If the new force is real-analytic in space at a time, its curl is
real-analytic in space at that time. That curl is the curl of the old force, which has compact
support. So it vanishes at that time.

## Main results

* **general lemma** `NavierStokes.AnalyticForce.eq_zero_of_analyticOnNhd_of_hasCompactSupport`: a
  function on a real normed space that is not compact, real-analytic at every point and with compact
  support, is zero.
* **all** `NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd`: a slice in space of the
  force of a flow with the properties of Theorem 1.1 that is real-analytic on `ℝ³` is zero.
  This holds for every such flow, at every viscosity and every time.
* **general lemma** `NavierStokes.AnalyticForce.analyticAt_spatialCurl_slice`: the spatial curl of a
  field whose slice in space at a time is real-analytic at a point is real-analytic in space at that
  point.
* **all** `NavierStokes.AnalyticForce.IsForce.spatialCurl_eq_zero_of_analyticOnNhd`: let `f₀` and
  `f` be forces of one velocity at one viscosity, with any pressures, and let `0 < t < 1`. If the
  slice `f₀ (t, ·)` has compact support and the slice `f (t, ·)` is real-analytic on `ℝ³`, then
  the spatial curl of `f₀` vanishes at the time `t`.

The last statement uses the analyticity of the force in the space variable at the one time `t`
only.

## Relations

* Used here, of this folder: `hasCompactSupport_slice` (`NavierStokes.AnalyticForce.Analytic`);
  the class `IsForce` and `IsForce.spatialCurl_eq` (`NavierStokes.AnalyticForce.CurlReduction`:
  two forces of one velocity have the same spatial curl at the times `0 < t < 1`).
* Used here, of the older library: the properties of Theorem 1.1
  (`NavierStokesR3.ProblemStatement.CandidateProperties`; its field `force_support` gives the
  compact support of the force) and the spatial curl `NavierStokes.SpatialCurl.spatialCurl`.
* Used here, of Mathlib: the identity theorem
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, `AnalyticAt.fderiv` and
  `HasCompactSupport.fderiv`.
* `NavierStokes.AnalyticForce.CurlReduction` has the statement for a force that is
  real-analytic at the point `(1, 0)` as a function of `(t, x)`
  (`spatialCurl_eq_zero_of_analyticAt`).
* Used later in this folder: `NavierStokes.AnalyticForce.Potential` applies
  `IsForce.spatialCurl_eq_zero_of_analyticOnNhd` in `IsForce.exists_Ioo_not_analyticOnNhd` and
  in `IsForce.exists_analyticOnNhd_iff`; `NavierStokes.AnalyticForce.Theorem` applies
  `eq_zero_of_analyticOnNhd_of_hasCompactSupport` in `not_analyticBlowup_of_candidate`.

## What stays open

No time at which the curl of the force of a flow of Theorem 1.1 is not zero is exhibited in this
file. `NavierStokes.AnalyticForce.Potential` proves that such a time exists before time one, for
`ν > 0`, without locating it. At a time at which the force of the flow vanishes the hypotheses
of the last statement hold with the force itself, and its conclusion is trivial.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField)
open NavierStokesR3.ProblemStatement (CandidateProperties)
open NavierStokes.SpatialCurl (spatialCurl)
open Core.SpatialCurl (curlLinear)

/-- **An analytic function with compact support vanishes.** On a real normed space that is not
compact, a function that is real-analytic at every point and has compact support is zero.

Why it matters: the force of a flow of Theorem 1.1 has compact support in space, and so has its
curl. So neither is real-analytic on `ℝ³` at a time at which it is not zero.

Proof idea: the support is compact and the space is not, so the function vanishes near some
point. The identity theorem for analytic functions on the whole space, which is connected,
gives that it vanishes everywhere. -/
@[answers analytic : lemma]
theorem eq_zero_of_analyticOnNhd_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NoncompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (ha : AnalyticOnNhd ℝ g univ) (hs : HasCompactSupport g) (x : E) : g x = 0 := by
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem _).1 hs.isCompact.ne_univ
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀)
    (notMem_tsupport_iff_eventuallyEq.1 hx₀) (mem_univ x)

/-- **An analytic slice of a force of Theorem 1.1 vanishes.** For a flow with the properties of
Theorem 1.1, whose force has compact support, and every time `t`: if the force `x ↦ f (t, x)` is
real-analytic on `ℝ³`, then `f (t, x) = 0` for every `x`. So the force of such a flow is
real-analytic in space only at the times at which it vanishes. The statement is about the force
`f` of the flow; for the forces of the same velocity with other pressures see
`IsForce.spatialCurl_eq_zero_of_analyticOnNhd`.

Why it matters: with the compact support of Theorem 1.1 the force is not real-analytic in space
at any time at which it is not zero. The companions of `NavierStokes.AnalyticForce.Theorem` give
up the compact support.

Proof idea: the slice of the force at the time `t` has compact support
(`hasCompactSupport_slice`), so `eq_zero_of_analyticOnNhd_of_hasCompactSupport` applies. -/
theorem force_eq_zero_of_analyticOnNhd {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : CandidateProperties ν u p f K) {t : ℝ}
    (ha : AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ) (x : Space) : f (t, x) = 0 :=
  eq_zero_of_analyticOnNhd_of_hasCompactSupport ha (hasCompactSupport_slice h.force_support.1 t) x

/-- **The curl of a field with an analytic slice.** If the slice in space at the time `t` of a
field `g` is real-analytic at `x`, then the spatial curl of `g` at the time `t` is real-analytic
in space at `x`.

Why it matters: it carries the analyticity in space of a force at one time to its curl, and
the curl is the same for all forces of one velocity at the times `0 < t < 1`
(`IsForce.spatialCurl_eq`).

Proof idea: the spatial curl at the time `t` is a linear map (`curlLinear`) applied to the
derivative in space of the slice, and the derivative of an analytic function is analytic. -/
theorem analyticAt_spatialCurl_slice {g : VelocityField} {t : ℝ} {x : Space}
    (hg : AnalyticAt ℝ (fun y : Space ↦ g (t, y)) x) :
    AnalyticAt ℝ (fun y : Space ↦ spatialCurl g (t, y)) x :=
  (curlLinear.analyticAt _).comp hg.fderiv

variable {ν : ℝ} {u : VelocityField} {p₀ p : PressureField} {f₀ f : VelocityField}

/-- **The curl reduction at a fixed time, for every pressure.** Let `f₀` with the pressure `p₀`
and `f` with the pressure `p` be forces of one velocity `u` at viscosity `ν`, and let `0 < t < 1`.
If the slice `x ↦ f₀ (t, x)` has compact support and the slice `x ↦ f (t, x)` is real-analytic on
`ℝ³`, then the spatial curl of `f₀` vanishes at every point of the time `t`. The spatial curl of
`f` at the time `t` is the same function (`IsForce.spatialCurl_eq`). Nothing is asked of the
pressure `p` beyond smoothness before time one.

Why it matters: the conclusion is about the force `f₀` alone. So a time at which the curl of
`f₀` is not zero is a time at which no force of the velocity, with any pressure, is
real-analytic in space on `ℝ³`; `NavierStokes.AnalyticForce.Potential` uses it in this way.

Proof idea: the curl of `f` at the time `t` is real-analytic in space
(`analyticAt_spatialCurl_slice`). It is the curl of `f₀`, which has compact support. So it
vanishes by `eq_zero_of_analyticOnNhd_of_hasCompactSupport`. -/
@[answers analytic : all]
theorem IsForce.spatialCurl_eq_zero_of_analyticOnNhd (h₀ : IsForce ν u p₀ f₀)
    (h : IsForce ν u p f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : HasCompactSupport fun x : Space ↦ f₀ (t, x))
    (ha : AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ) (x : Space) :
    spatialCurl f₀ (t, x) = 0 := by
  have heq : (fun y : Space ↦ spatialCurl f (t, y)) = fun y ↦ spatialCurl f₀ (t, y) :=
    funext fun y ↦ h₀.spatialCurl_eq h ht y
  have han : AnalyticOnNhd ℝ (fun y : Space ↦ spatialCurl f₀ (t, y)) univ :=
    heq ▸ fun y _ ↦ analyticAt_spatialCurl_slice (ha y (mem_univ y))
  have hsc : HasCompactSupport fun y : Space ↦ spatialCurl f₀ (t, y) :=
    (hs.fderiv (𝕜 := ℝ)).comp_left (g := curlLinear) (map_zero _)
  exact eq_zero_of_analyticOnNhd_of_hasCompactSupport han hsc x

end NavierStokes.AnalyticForce
